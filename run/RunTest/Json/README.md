# The JSON reader's corpus

The corpus is the 318 files of `test_parsing/` in
[JSONTestSuite](https://github.com/nst/JSONTestSuite) (MIT licence). None of them is committed here.
`corpus.py` fetches them and prints one row for each, and the suite `JsonText` reads what it prints:

| Column | Holds |
|---|---|
| 1 | the file's name. `y_` must be accepted by a JSON parser, `n_` must be refused, `i_` is open |
| 2 | its bytes in hex. In two long files a repeated piece is `<hex>*<count>`, and `+` joins it to the rest |
| 3 | what Python's `json` reads under Mitos's restrictions, written as the codec writes it, in hex; or `refused` |

The restrictions are those of `Mitos.JsonText`: no `null`, no negative, fractional or exponent
number, no repeated name in an object, numbers up to 2^53 - 1, nesting up to 32.

**The pin.** `corpus.py` names the repository, the commit, the folder and Git's hash of the folder, which
covers every name and byte. It also holds the SHA-256 of all that it prints, which covers the third
column. It prints nothing and fails when the fetch fails three times or when a hash differs, and then the
suite fails.

**The network.** The first run needs it. The files stay in `run/.lake/JSONTestSuite/`, which Git ignores.
Each run checks them, and fetches them again when one is missing, added or changed.

```sh
python3 run/RunTest/Json/corpus.py
```

**To move the pin,** change the commit, run the script, read what changed upstream, and copy in the hash
that it reports, first the folder's and then the corpus's.
