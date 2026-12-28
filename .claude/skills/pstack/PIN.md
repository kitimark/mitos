# pstack pin

`.claude/scripts/sync-pstack.sh` wrote this file and every other file in this folder, a copy of
`harness/pstack/claude-code` from upstream. `.claude/scripts/check-pstack.sh` fails when one of those
files differs from upstream by a byte. Never edit a file here by hand. To move the pin, run the
sync script with the new commit. A change mitos needs goes in a mitos-owned skill or agent.

repository: https://github.com/cursor/plugins
commit: d618077ddf2fa8e8f35e0616b18c8692677a4efb
version: 0.15.51
copy: harness/pstack/claude-code 345e9e6a7408d5ef3c5467b141ca678be1854231 .claude/skills/pstack
