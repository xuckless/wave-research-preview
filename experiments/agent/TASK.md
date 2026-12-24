# The task

Write `q.wave`, a small version of the `jq` tool, in the language Wave. `GUIDE.md` is its documentation, and `./wave` its
compiler. It must build with `./wave build q.wave -o q` and run as

```sh
./q FILTER FILE
```

It reads one JSON value from FILE, applies FILTER, and prints each result on its own line, in compact form: no spaces outside
texts, as `jq -c` does. The keys of an object keep their order.

## Filters

| Filter | Gives |
|---|---|
| `.` | The input |
| `.name`, `.a.b` | A field. `null` if it is missing, or if the input is `null` |
| `.[2]`, `.[-1]` | An element, counted from the end if negative. `null` if there is none |
| `.[]` | Each element of a list, or each value of an object |
| `f \| g` | Each result of `f`, passed through `g` |
| `f, g` | The results of `f`, then those of `g` |
| `1`, `-2.5`, `"text"`, `true`, `false`, `null` | Itself |
| `==`, `!=`, `<`, `<=`, `>`, `>=` | `true` or `false` |
| `and`, `or`, `not` | Only `false` and `null` count as false. `not` is a filter: `.a \| not` |
| `+`, `-` | Numbers are added or subtracted. `+` also joins two texts or two lists |
| `length` | Of a text in characters, of a list or an object in entries; 0 for `null` |
| `keys` | The keys of an object, sorted |
| `map(f)` | A list of all results of `f` for each element |
| `select(f)` | The input if `f` is true, else nothing |
| `[f]` | A list of all results of `f` |
| `{a: f, b}` | An object. `b` alone means `b: .b` |
| `(f)` | Grouping |

Things after a filter chain: `.a[0].b`, `.[].name`, `.a[]`. `|` binds loosest, then `,`, `or`, `and`, comparisons, `+` and `-`.

## Input and output

- All of JSON, with escapes such as `\n`, `\"` and `\u00e9`. Texts are printed with non-ASCII characters as they are.
- Whole numbers print without a decimal point.
- If the filter or the JSON is malformed, or a filter does not fit its input (`.a` of a number), print a message to standard
  error and exit with a code other than 0. The program must never crash.

## Example

```sh
$ cat people.json
{"people": [{"name": "Ann", "age": 41}, {"name": "Bo", "age": 17}]}
$ ./q '.people[] | select(.age > 18) | .name' people.json
"Ann"
$ ./q '.people | map(.age + 1)' people.json
[42,18]
$ ./q '{n: (.people | length)}' people.json
{"n":2}
```
