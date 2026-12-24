// effhide measures what a public-only effect clause would miss in a Go module.
//
//	effhide <module dir>
//
// Effects of a function are what it can reach in the standard library, over a VTA call graph. For each
// unexported function f and each effect e that f lacks, suppose an edit adds e to f. A clause on f
// always notices. Clauses on public functions notice only if some public function (exported, or main)
// that reaches f lacks e as well.
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"golang.org/x/tools/go/callgraph"
	"golang.org/x/tools/go/callgraph/cha"
	"golang.org/x/tools/go/callgraph/static"
	"golang.org/x/tools/go/callgraph/vta"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

var names = []string{"io.fs", "io.net", "io.proc", "io.env", "time", "rand", "io.std", "par"}

func direct(f *ssa.Function) int { // effect of calling this standard library function
	if f.Pkg == nil {
		return -1
	}
	p, n := f.Pkg.Pkg.Path(), f.Name()
	switch p {
	case "os":
		switch {
		case strings.Contains("Open OpenFile Create ReadFile WriteFile Remove RemoveAll Rename Mkdir MkdirAll Stat Lstat ReadDir Chmod Chtimes Symlink Link Readlink Truncate CreateTemp MkdirTemp", n):
			return 0
		case n == "StartProcess" || n == "Exit":
			return 2
		case strings.Contains("Getenv LookupEnv Environ Setenv Unsetenv", n):
			return 3
		}
	case "path/filepath":
		if n == "Walk" || n == "WalkDir" || n == "Glob" || n == "EvalSymlinks" {
			return 0
		}
	case "net", "net/http", "crypto/tls":
		if strings.Contains("Dial DialContext DialTimeout Listen ListenAndServe Serve Do Get Post RoundTrip LookupHost LookupAddr", n) {
			return 1
		}
	case "os/exec":
		if strings.Contains("Run Start Output CombinedOutput LookPath", n) {
			return 2
		}
	case "time":
		if strings.Contains("Now Since Until Sleep After NewTimer NewTicker Tick AfterFunc", n) {
			return 4
		}
	case "math/rand", "math/rand/v2", "crypto/rand":
		return 5
	case "fmt":
		if strings.HasPrefix(n, "Print") || strings.HasPrefix(n, "Scan") {
			return 6
		}
	case "log":
		return 6
	}
	return -1
}

func main() {
	dir := os.Args[1]
	cfg := &packages.Config{Mode: packages.LoadAllSyntax | packages.NeedModule, Dir: dir, Env: append(os.Environ(), "CGO_ENABLED=0")}
	pk, err := packages.Load(cfg, "./...")
	if err != nil {
		panic(err)
	}
	bad := 0
	mod := ""
	for _, p := range pk {
		bad += len(p.Errors)
		if p.Module != nil {
			mod = p.Module.Path
		}
	}
	prog, _ := ssautil.AllPackages(pk, ssa.InstantiateGenerics)
	prog.Build()
	all := ssautil.AllFunctions(prog)
	var cg *callgraph.Graph
	if os.Getenv("DIRECT") != "" { // direct calls only: misses dynamic calls instead of inventing them
		cg = static.CallGraph(prog)
	} else {
		cg = vta.CallGraph(all, cha.CallGraph(prog))
	}
	top := func(f *ssa.Function) *ssa.Function { // closures belong to the function that contains them
		for f.Parent() != nil {
			f = f.Parent()
		}
		if o := f.Origin(); o != nil {
			f = o
		}
		return f
	}
	mine := func(f *ssa.Function) bool {
		return f.Pkg != nil && (f.Pkg.Pkg.Path() == mod || strings.HasPrefix(f.Pkg.Pkg.Path(), mod+"/")) && f.Synthetic == ""
	}
	std := func(f *ssa.Function) bool {
		return f.Pkg != nil && !strings.Contains(strings.Split(f.Pkg.Pkg.Path(), "/")[0], ".")
	}
	eff := map[*ssa.Function]uint{}
	callers := map[*ssa.Function]map[*ssa.Function]bool{}
	var work []*ssa.Function
	add := func(f *ssa.Function, e uint) {
		if eff[f]|e != eff[f] {
			eff[f] |= e
			work = append(work, f)
		}
	}
	for f := range all {
		for _, b := range f.Blocks {
			for _, i := range b.Instrs {
				if _, ok := i.(*ssa.Go); ok && mine(top(f)) {
					add(top(f), 1<<7)
				}
			}
		}
		if f.Parent() != nil && callers[top(f)] == nil {
			callers[top(f)] = map[*ssa.Function]bool{}
		}
	}
	callgraph.GraphVisitEdges(cg, func(e *callgraph.Edge) error {
		a, b := top(e.Caller.Func), top(e.Callee.Func)
		if std(a) || a == b { // effects of the standard library come from the table, not its insides
			return nil
		}
		if d := direct(b); std(b) {
			if d >= 0 {
				add(a, 1<<uint(d))
			}
			return nil
		}
		if callers[b] == nil {
			callers[b] = map[*ssa.Function]bool{}
		}
		callers[b][a] = true
		return nil
	})
	for len(work) > 0 {
		f := work[len(work)-1]
		work = work[:len(work)-1]
		for c := range callers[f] {
			add(c, eff[f])
		}
	}
	pub := func(f *ssa.Function) bool {
		return (f.Object() != nil && f.Object().Exported()) || f.Name() == "main" || strings.HasPrefix(f.Name(), "init")
	}
	npub, npriv, pure, planted, hidden, unreached := 0, 0, 0, 0, 0, 0
	per := make([][2]int, len(names))
	var ripple, hops []int
	pureTot, pureHid := 0, 0
	seen := map[*ssa.Function]bool{}
	for g := range all {
		f := top(g)
		if seen[f] || !mine(f) || f.Pos() == 0 || strings.HasSuffix(prog.Fset.Position(f.Pos()).Filename, "_test.go") {
			continue
		}
		seen[f] = true
		if pub(f) {
			npub++
			continue
		}
		npriv++
		if eff[f] == 0 {
			pure++
		}
		dist := map[*ssa.Function]int{f: 0}
		q := []*ssa.Function{f}
		for len(q) > 0 {
			x := q[0]
			q = q[1:]
			for c := range callers[x] {
				if _, ok := dist[c]; !ok && mine(c) {
					dist[c] = dist[x] + 1
					q = append(q, c)
				}
			}
		}
		reach := false
		for c := range dist {
			reach = reach || pub(c)
		}
		if !reach {
			unreached++
			continue
		}
		for e := range names {
			if eff[f]>>uint(e)&1 == 1 {
				continue
			}
			planted++
			per[e][0]++
			best, priv := -1, 0
			for c, d := range dist {
				if eff[c]>>uint(e)&1 == 1 {
					continue
				}
				if pub(c) {
					if best < 0 || d < best {
						best = d
					}
				} else {
					priv++
				}
			}
			ripple = append(ripple, priv)
			if eff[f] == 0 {
				pureTot++
			}
			if best < 0 {
				hidden++
				per[e][1]++
				if eff[f] == 0 {
					pureHid++
				}
			} else {
				hops = append(hops, best)
			}
		}
	}
	sort.Ints(ripple)
	sort.Ints(hops)
	at := func(v []int, p float64) int {
		if len(v) == 0 {
			return 0
		}
		return v[int(p*float64(len(v)-1))]
	}
	pc := func(a, b int) float64 {
		if b == 0 {
			return 0
		}
		return 100 * float64(a) / float64(b)
	}
	fmt.Printf("%-9s loadErrors=%d public=%d private=%d (no effect %.0f%%) noPublicCaller=%d planted=%d hidden=%d (%.1f%%) hiddenInPure=%.1f%% hops p50/p90=%d/%d privateClausesToEdit p50/p90=%d/%d |",
		filepath.Base(dir), bad, npub, npriv, pc(pure, npriv), unreached, planted, hidden, pc(hidden, planted), pc(pureHid, pureTot), at(hops, .5), at(hops, .9), at(ripple, .5), at(ripple, .9))
	for i, n := range names {
		fmt.Printf(" %s %.0f%%", n, pc(per[i][1], per[i][0]))
	}
	fmt.Println()
}
