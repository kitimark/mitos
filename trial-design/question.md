
## The questions

Each of these functions will get one more parameter. Which functions have to be edited because they call it, also through an interface or as a
value? List every function that contains such a use. Leave out tests (`_test.go`), code in `vendor/` and the function itself.

<questions>

## The answer

1. First: `date > <arm>/start`.
2. Do the questions in order. Stop when you would trust the answer in your own work.
3. Write `<arm>/answer.txt`, one line for each function that needs an edit, and nothing else in these lines. A closure counts as the function
   around it:

       Q1 path/of/file.go Type.Method
       Q1 path/of/file.go function

   A question with no user has the line `Q1 none none`.
4. Write `<arm>/notes.md`: for each question whether you are sure, and what was hard, wrong or slow. This stays on this computer.
5. Final message: only "done".

Work only in `<arm>/`. Send nothing anywhere, and do not read the folders next to it.
