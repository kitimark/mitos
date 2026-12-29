# Race: answer the questions with one kind of tool
Read `/tmp/claude-0/s/454364024775/scratchpad/BASE.md` first. You are one of two arms that get the same questions. The answers are compared with what the compilers say, so be right and
complete, and be economical: count is taken of your calls, the output that you read, and the time.
Method: one sample, the questions in order. Start EVERY Bash command with `: <ID>;` (such as `: L3;`), so that a script can count per question. Use only Bash.
A user of the tool would stop when they trust the answer. Do the same. If you do not trust it, check with your arm's tools and say so.
Write `answers.md` in your out2 folder: per question the full answer (each name with its file), then one line `sure`, `mostly` or `not sure` and why.
Final message: a table of question, answer in short, confidence, and what was hard or wasteful. Do not guess about the other arm.
