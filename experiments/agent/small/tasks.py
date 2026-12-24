"""The tasks: what is asked, examples the model sees, questions it does not, and one planted mistake for each language.

A case is the argument, what must be printed, and the exit code."""

TASKS = {
    "runs": dict(
        ask="Print the argument with each run of equal characters written as its length and then the character. `aaab` gives `3a1b`. An empty argument prints an empty line. The argument has only ASCII characters.",
        seen=[("aaab", "3a1b\n", 0), ("abc", "1a1b1c\n", 0)],
        hidden=[("", "\n", 0), ("zzzzzzzzzzzz", "12z\n", 0), ("aabbaa", "2a2b2a\n", 0), ("x", "1x\n", 0), ("11 22", "211 22\n", 0), ("{{}", "2{1}\n", 0)],
        bug=dict(wave=("i = j\n", "i = j + 1\n"), go=("i = j\n", "i = j + 1\n"), rs=("i = j;\n    }", "i = j + 1;\n    }")),
    ),
    "ledger": dict(
        ask="The argument is a list of transfers, `ann>bob:30,bob>cy:10`: ann gives bob 30, then bob gives cy 10. Everybody starts at 0. Print each person's balance as `name: balance`, one per line, sorted by name. If any transfer is malformed (a missing `>` or `:`, an empty name, or an amount that is not a whole number), print only a message to standard error and exit with code 2.",
        seen=[("ann>bob:30,bob>cy:10", "ann: -30\nbob: 20\ncy: 10\n", 0), ("ann>bob", "", 2)],
        hidden=[("z>a:5", "a: 5\nz: -5\n", 0), ("a>b:1,b>a:1", "a: 0\nb: 0\n", 0), ("a>b:1,c>b:2,b>d:7", "a: -1\nb: -4\nc: -2\nd: 7\n", 0), ("a>b:x", "", 2), (">b:3", "", 2), ("a>:3", "", 2), ("a>b:1,", "", 2), ("a>b:1,c", "", 2)],
        bug=dict(wave=("{ b -= amount }", "{ b = 0 - amount }"), go=("balances[from] -= n", "balances[from] = -n"), rs=("or_insert(0) -= n", "or_insert(0) = -n")),
    ),
    "brackets": dict(
        ask="Check that the brackets `()`, `[]` and `{}` in the argument match. Print `ok` if they do. If a closing bracket has no partner or the wrong partner, print its position, counted from 0, and stop. If the text ends while brackets are still open, print the position of the one opened last. Other characters are ignored.",
        seen=[("(a[b]{c})", "ok\n", 0), ("(a]", "2\n", 0), ("a(b[", "3\n", 0)],
        hidden=[("", "ok\n", 0), (")", "0\n", 0), ("()()", "ok\n", 0), ("([)]", "2\n", 0), ("(()", "0\n", 0), ("{{}", "0\n", 0), ("x}", "1\n", 0), ("[{()}]{", "6\n", 0), ("((", "1\n", 0), ("([x{}", "1\n", 0)],
        bug=dict(wave=("if len(open) > 0 { some(pop(mut open)) } else { none }", "if len(open) > 0 { some(open[0]) } else { none }"), go=("fmt.Println(open[len(open)-1])", "fmt.Println(open[0])"), rs=("    open.pop()\n}", "    open.first().copied()\n}")),
    ),
    "robot": dict(
        ask="A robot starts at 0 0 and faces north. The argument is a string of commands: `F` one step forward, `B` one step back without turning, `L` and `R` a quarter turn left and right. North makes y larger, east makes x larger. Print x, y, the direction it faces as `N`, `E`, `S` or `W`, and how many different places it has been, the start included, separated by spaces. For any other command, print only a message to standard error and exit with code 2.",
        seen=[("FFRF", "1 2 E 4\n", 0), ("FBX", "", 2)],
        hidden=[("", "0 0 N 1\n", 0), ("L", "0 0 W 1\n", 0), ("LF", "-1 0 W 2\n", 0), ("RRF", "0 -1 S 2\n", 0), ("FRFRFRFR", "0 0 N 4\n", 0), ("BB", "0 -2 N 3\n", 0), ("LLLLLB", "1 0 W 2\n", 0), ("f", "", 2)],
        bug=dict(wave=("(facing + 3) % 4", "(facing + 2) % 4"), go=("(facing + 3) % 4", "(facing + 2) % 4"), rs=("(facing + 3) % 4", "(facing + 2) % 4")),
    ),
    "stock": dict(
        ask="The argument is a list of commands separated by `;`. `add NAME N` puts N pieces of NAME in stock, `take NAME N` takes N out, and `show` prints a line with everything ever added, in the order first added, as `name=count` separated by single spaces, or `empty` if nothing was. Taking more than there is, or something never added, prints a message to standard error and exits with code 3. A malformed command exits with code 2 in the same way. What `show` printed before that stays. There may be extra spaces between words and around commands.",
        seen=[("add apple 5; take apple 2; show", "apple=3\n", 0), ("show; add a 1; take a 2; show", "empty\n", 3)],
        hidden=[("show", "empty\n", 0), ("add b 1; add a 2; add b 3; show", "b=4 a=2\n", 0), ("add a 2; take a 2; show", "a=0\n", 0), ("take x 1", "", 3), ("add a", "", 2), ("add a x", "", 2), ("drop a 1", "", 2), ("add a 1; show; show; hello", "a=1\na=1\n", 2), ("  add   a  1 ;  show  ", "a=1\n", 0)],
        bug=dict(wave=("if n > have {", "if n >= have {"), go=("if n > stock[name] {", "if n >= stock[name] {"), rs=("if n > have {", "if n >= have {")),
    ),
}
