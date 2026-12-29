# Common setup (round 2)
Revision: `a93d300dba405e641cc7114fb6927d7907dce961` (main 622027e6 plus the open stack that deletes the old mitos, #1809-#1822). Your own checkout, already built:
`/tmp/claude-0/s/454364024775/scratchpad/w/<slice>`. Record `git rev-parse HEAD`. Shell state is lost between calls, so start with
`export PATH=/tmp/claude-0/s/454364024775/scratchpad/tc/lean-4.37.1-linux/bin:$PATH; cd /tmp/claude-0/s/454364024775/scratchpad/w/<slice>`. The program: `cli/.lake/build/bin/mitos` (`--help` has the usage; Lean needs no
flag here, Go and TypeScript need `--use grpc`). Rebuild: `lake --dir cli build --wfail mitos-cli-test Mitos`.
Rules: work only in that checkout and in your folder `/tmp/claude-0/s/454364024775/scratchpad/out2/<slice>`. No commit, push or GitHub post, no agents of your own.
The machine has 4 cores for 8 workers: one heavy command at a time, no full test runs, commands of about a minute.
Never read other folders below `/tmp/claude-0/s/454364024775/scratchpad/out2` or `/tmp/claude-0/s/454364024775/scratchpad/w`. Final message at most 700 words, first line `PASS`, `ISSUES` or `BLOCKED`, then the SHA.
