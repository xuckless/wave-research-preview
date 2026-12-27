# The contracts that matter most

Nothing here is proved. Each is checked while running: the plain ones in every build, the `audit` ones in `check`, in
tests, and in a `wave build --audit`, where `self verify` runs the passes on every file of the repository.

| Contract | What breaks if it does not hold | What a prover would need |
|---|---|---|
| `lex.in_order`: tokens lie in the file, one behind the other, and the last is `t_end` | The parser reads past the list, or a place points outside the file | Loop invariants over a list that grows, and over the second list that leaves lines out |
| `lex.covers`: between tokens there is only blank, comment and a slipped `;` | `fmt` writes from tokens and comments, so text that no token covers is deleted | All of the above, and facts about slices of text |
| `lex.read`: each step is wider than 0 and ends inside | The lexer loops for ever, or a slice traps | Ranges through `literal.closing` and `value`, which call each other |
| `parse.sound`: the place of each part lies in that of the whole, and `refused` says why | Messages of every later pass point at the wrong text; `fmt` opens the wrong brace; a program fails with no reason | Induction over trees held in stores by id: that an id was added before what holds it |
| `cursor.since`: from where it was asked to the last token taken | The same as `sound`, at its source | Only `0 <= i <= len(toks)`, which it requires |
| `span.past`: the start moves by the length of the text | Every place behind it is wrong | Plain integer ranges: the first candidate for a prover |
| `literal.character` requires the start of a character | A slice of text traps on someone's file | That each step ends on a character boundary |
| `names.intern`: the symbol shows as the text | Two names become one, or one two, in every later pass | That a map and a store stay in step |
| `kinds.intern`: the id it gives stands for what was asked | Two types count as one, or one as two, in every check of 2b and 2c | That the map and the store stay in step |
| `collect.resolved`: where nothing was refused, every name in a field, signature or constant is a type that there is | 2b looks up a type that is not there | That each name went through `world.whole` and was found, or a mistake was said |
| `typedump.tree_text`: a definition that is neither refused nor unbuilt has no `bad` expression | 2c and the backend meet an expression that stands for nothing | That every `bad` is made with a mistake said, or a reason why it is not built |
| `load.one_each`: a module is one part | Two files define under one name, and a private name is taken for its neighbour's | That `found` has every file that was read |
| `owning.traced`: a view that the walk of ownership finds to refer into nothing is of a kind that has no roots. It is said as an internal error, in every build | A rule about views is missing, and a program that reads freed memory is accepted | Induction over the kinds of expression, with what each takes its roots from |
| `fmt.same_meaning`: the same tree and comments, and a second time changes nothing | `fmt` changes what a program does | A relation between two runs of the parser. The hardest of the list |
| `arithmetic.binary`: a number that an operator gives is one of its type | A constant holds what its type cannot, and the C backend writes it down as it is | The bit operations keep the sign that is carried through 64 bits; a case for each operator |

`sound` is read off the printed tree (`dump.nested`), so that no second walk over the tree can forget a part.
