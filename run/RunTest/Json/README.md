# The JSON reader's corpus

`corpus.tsv` holds the 318 files of `test_parsing/` in
[JSONTestSuite](https://github.com/nst/JSONTestSuite) at commit
`1ef36fa01286573e846ac449e8683f8833c5b26a`, used under its MIT licence (`LICENSE`). Each row is one
file:

| Column | Holds |
|---|---|
| 1 | the file's name. `y_` must be accepted by a JSON parser, `n_` must be refused, `i_` is open |
| 2 | its bytes in hex. In two long files a repeated piece is `<hex>*<count>`, and `+` joins it to the rest |
| 3 | what Python's `json` reads under Mitos's restrictions, written as the codec writes it, in hex; or `refused` |

The restrictions are those of `Mitos.JsonText`: no `null`, no negative, fractional or exponent
number, no repeated name in an object, numbers up to 2^53 - 1, nesting up to 32.

`corpus.py <checkout of JSONTestSuite>` prints the table.
