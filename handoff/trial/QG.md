# Questions G (the readers in Go and TypeScript under `cli/readers/`), asked while planning a refactor
Name each user as function or method with its file. Ignore tests, `examples/` and `testdata/`.

- G1. `func (r *reader) hole` (`cli/readers/go/main.go`) gets one more parameter. Which functions call it?
- G2. The same for `func (v *values) hole` (`cli/readers/go/values.go`).
- G3. Which functions write the field `reader.dynamic`, and which read it?
- G4. Which functions and methods of the package does `(*values).solve` reach, directly or through others?
- G5. Does `(*reader).registrations` lead to `(*values).hub`? Does `(*reader).brokenHoles` lead to `(*reader).emit`? Give a shortest way for a yes.
- G6. There is a function `fits` and a method `(*library).fits`. Who calls each?
- G7. Who hands a function to `(*reader).each`, and what does `each` then run (name the named functions that the handed closures call directly)?
- G8. Which functions or methods in `cli/readers/go` does nobody use?
- G9. `registrations` (`services.go`) moves to a file or package of its own. Which functions and methods of the package does it use directly, by file?
- G10. TypeScript: `close` and the other methods of the class `Out` (`cli/readers/ts/out.ts`) will be split into two files. Who uses each method directly?
- G11. TypeScript: which functions does `main.ts` lead to, that nothing else leads to?
- G12. Where is the text `nice-grpc` or `connectrpc` looked for, in both languages, and what does each place decide?
