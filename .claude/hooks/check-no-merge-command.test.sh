#!/usr/bin/env bash
# shellcheck disable=SC2016
set -u
here=$(cd "$(dirname "$0")" && pwd)
hook=${HOOK_UNDER_TEST:-$here/check-no-merge-command.sh}
failed=0

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/scratch"
printf '/land\n' >"$work/land.md"
printf '\n  /land \r\n\n' >"$work/scratch/only-here.md"
printf 'Green at abc123. The owner can type /land when ready.\n' >"$work/prose.md"
printf '/land\n\nGreen at abc123.\n' >"$work/first-line.md"
jq -n '{body:"/land\n"}' >"$work/land.json"
jq -n '{body:"Type /land when ready."}' >"$work/prose.json"

bash_in() {
  jq -cn --arg c "$1" --arg cwd "$work" '{tool_name:"Bash", cwd:$cwd, tool_input:{command:$c}}'
}
mcp_in() {
  jq -cn --arg t "$1" --argjson i "$2" --arg cwd "$work" '{tool_name:$t, cwd:$cwd, tool_input:$i}'
}
check() {
  local err code
  err=$("$hook" <<<"$2" 2>&1 >/dev/null)
  code=$?
  if [ "$3" = block ]; then
    if [ "$code" -eq 2 ] && [ -n "$err" ] && { [ -z "${4:-}" ] || grep -qF -- "$4" <<<"$err"; }; then
      echo "ok    $1: blocked"
    else echo "FAIL  $1: wanted a block${4:+ with '$4'}, got exit $code: $err"; failed=1; fi
  else
    if [ "$code" -eq 0 ] && [ -z "$err" ]; then echo "ok    $1: allowed"
    else echo "FAIL  $1: wanted allowed, got exit $code: $err"; failed=1; fi
  fi
}
comments=repos/o/r/issues/5/comments

# A comment whose whole body is /land, from Bash.
check "gh pr comment -b /land" "$(bash_in "gh pr comment 5 -b /land")" block "merge command"
check "gh pr comment --body '/land'" "$(bash_in "gh pr comment 5 --body '/land'")" block "merge command"
check "gh pr comment --body \"/land\"" "$(bash_in 'gh pr comment 5 --body "/land"')" block "merge command"
check "gh pr comment --body=/land" "$(bash_in "gh pr comment 5 --body=/land")" block "merge command"
check "gh pr comment --body='/land'" "$(bash_in "gh pr comment 5 --body='/land'")" block "merge command"
check "gh pr comment -b/land" "$(bash_in "gh pr comment 5 -b/land")" block "merge command"
check "gh issue comment with spaces around /land" "$(bash_in "gh issue comment 5 -b ' /land '")" block "merge command"
check "gh pr comment with \$'/land\\n'" "$(bash_in "gh pr comment 5 --body \$'/land\\n'")" block "merge command"
check "gh pr comment with newlines inside the quotes" "$(bash_in $'gh pr comment 5 --body "\n/land\n"')" block "merge command"
check "gh pr comment with an escaped slash" "$(bash_in 'gh pr comment 5 --body \/land')" block "merge command"
check "gh pr comment by full path" "$(bash_in "/opt/homebrew/bin/gh pr comment 5 -b /land")" block "merge command"
check "gh in quotes" "$(bash_in "'gh' pr \"comment\" 5 -b /land")" block "merge command"
check "gh pr comment with -R before comment" "$(bash_in "gh pr -R o/r comment 5 -b /land")" block "merge command"
check "gh pr comment after another command" "$(bash_in "git push && gh pr comment 5 -b /land")" block "merge command"
check "gh api -f body=/land" "$(bash_in "gh api $comments -f body=/land")" block "merge command"
check "gh api -f 'body=/land'" "$(bash_in "gh api $comments -f 'body=/land'")" block "merge command"
check "gh api -F \"body=/land\"" "$(bash_in "gh api $comments -F \"body=/land\"")" block "merge command"
check "gh api -fbody=/land" "$(bash_in "gh api $comments -fbody=/land")" block "merge command"
check "gh api --raw-field=body=/land" "$(bash_in "gh api $comments --raw-field=body=/land")" block "merge command"
check "gh api --field body=' /land'" "$(bash_in "gh api -X POST $comments --field body=' /land'")" block "merge command"

# A review whose whole body is /land merges too (docs/land.md).
check "gh pr review --comment -b /land" "$(bash_in "gh pr review 5 --comment -b /land")" block "merge command"
check "gh pr review --approve --body=' /land '" "$(bash_in "gh pr review 5 --approve --body=' /land '")" block "merge command"
check "gh pr review -F <file holding /land>" "$(bash_in "gh pr review 5 -c -F land.md")" block "land.md"
check "gh api on the reviews route" "$(bash_in "gh api repos/o/r/pulls/5/reviews -f event=COMMENT -f body=/land")" block "merge command"
check "gh api that submits a draft review" "$(bash_in "gh api repos/o/r/pulls/5/reviews/9/events -f event=COMMENT -f body=/land")" block "merge command"
check "gh api --input of a review" "$(bash_in "gh api repos/o/r/pulls/5/reviews --input land.json")" block "land.json"
check "a review with prose that mentions /land" "$(bash_in "gh pr review 5 --comment -b 'The owner can type /land when ready.'")" allow

# A body file that strips to /land.
check "gh pr comment -F <file holding /land>" "$(bash_in "gh pr comment 5 -F $work/land.md")" block "land.md"
check "gh pr comment --body-file, relative to cwd" "$(bash_in "gh pr comment 5 --body-file land.md")" block "land.md"
check "gh issue comment --body-file=, after cd" "$(bash_in "cd scratch && gh issue comment 5 --body-file=only-here.md")" block "only-here.md"
check "gh issue comment -F, quoted" "$(bash_in "gh issue comment 5 -F '$work/land.md'")" block "land.md"
check "gh api -F body=@file" "$(bash_in "gh api $comments -F body=@land.md")" block "land.md"
check "gh api -F 'body=@file'" "$(bash_in "gh api $comments -F 'body=@$work/land.md'")" block "land.md"
check "gh api --input <JSON whose body is /land>" "$(bash_in "gh api $comments --input land.json")" block "land.json"
check "gh pr comment -F - with a heredoc of /land" \
  "$(bash_in $'gh pr comment 5 -F - <<\'EOF\'\n/land\nEOF')" block "merge command"
check "gh api --input - with a tab-stripped heredoc" \
  "$(bash_in $'gh api '"$comments"$' -F body=@- <<-EOF\n\t/land\n\tEOF\necho done')" block "merge command"

# The hook reads the command 256 bytes at a time: each quoting form must work across a boundary.
for ((pad = 215; pad <= 250; pad++)); do
  sp=$(printf '%*s' "$pad" '')
  for form in "-b '/land'" '-b "/land"' "--body \$'/land\\n'" '-b \/land' "--body='/land'" "-F - <<-'EOF'"$'\n\t/land\n\tEOF'; do
    check "pad $pad, ${form%%$'\n'*}" "$(bash_in "true$sp&& gh pr comment 5 $form")" block "merge command"
  done
  check "pad $pad, prose" "$(bash_in "true$sp&& gh pr comment 5 -b '/land now' -F - <<EOF"$'\nsee /land\nEOF')" allow
done
long=$(for i in $(seq 1 400); do printf 'Line %s says "/land" and it'\''s prose.\n' "$i"; done)
check "a long body of prose" "$(bash_in "gh pr comment 5 --body '${long//\'/\'\\\'\'}'")" allow
check "a long body before a /land body" "$(bash_in "gh pr comment 5 --body \"${long//\"/\\\"}\" && gh pr comment 6 -b /land")" block "merge command"

# Enabling auto-merge.
check "gh pr merge --auto" "$(bash_in "gh pr merge 5 --auto --squash")" block "auto-merge"
check "gh pr merge --auto first" "$(bash_in "gh pr merge --auto 5")" block "auto-merge"
check "gh pr merge --auto last" "$(bash_in "gh pr merge 5 --squash --match-head-commit abc --auto")" block "auto-merge"
check "gh pr merge --auto=true" "$(bash_in "gh pr merge 5 --squash --auto=true")" block "auto-merge"
check "gh api graphql enablePullRequestAutoMerge" \
  "$(bash_in "gh api graphql -f query='mutation { enablePullRequestAutoMerge(input: {pullRequestId: \"x\"}) { clientMutationId } }'")" block "auto-merge"
check "enablePullRequestAutoMerge in any case" \
  "$(bash_in "gh api graphql -F query=@q.graphql # ENABLEPULLREQUESTAUTOMERGE")" block "auto-merge"

# Block messages say why and what to do instead.
check "the /land message names the owner's account" "$(bash_in "gh pr comment 5 -b /land")" block "owner's account"
check "the /land message names the workflow" "$(bash_in "gh pr comment 5 -b /land")" block "land-command.yml"
check "the /land message names the handoff" "$(bash_in "gh pr comment 5 -b /land")" block "Handing over to the owner"
check "the /land message names the squash merge" "$(bash_in "gh pr comment 5 -b /land")" block "--squash --match-head-commit"
check "the auto-merge message says why" "$(bash_in "gh pr merge 5 --auto")" block "lands whatever head turns green"
check "the auto-merge message names the handoff" "$(bash_in "gh pr merge 5 --auto")" block "Handing over to the owner"
check "the auto-merge message names docs/process.md, Roles" "$(bash_in "gh pr merge 5 --auto")" block "docs/process.md, Roles"

# Allowed: /land in prose, merges without --auto, reads, and commands that are not gh calls.
check "a comment that mentions /land in a sentence" \
  "$(bash_in "gh pr comment 5 --body 'Green at abc123. The owner can type /land when ready.'")" allow
check "a comment with \`/land\` inside a sentence" \
  "$(bash_in 'gh pr comment 5 --body "Comment `/land` to merge."')" allow
check "a comment of /land in backticks" "$(bash_in 'gh pr comment 5 --body "`/land`"')" allow
check "a comment of /landing" "$(bash_in "gh pr comment 5 -b /landing")" allow
check "a comment of /land now" "$(bash_in "gh pr comment 5 -b '/land now'")" allow
check "a comment of /hold" "$(bash_in "gh pr comment 5 -b /hold")" allow
check "gh api -f body= with prose" "$(bash_in "gh api $comments -f body='Ready; the owner may /land it.'")" allow
check "a body file with prose that mentions /land" "$(bash_in "gh pr comment 5 -F $work/prose.md")" allow
check "a body file whose first line is /land" "$(bash_in "gh pr comment 5 --body-file first-line.md")" allow
check "gh api --input JSON with prose" "$(bash_in "gh api $comments --input prose.json")" allow
check "a heredoc with prose that mentions /land" \
  "$(bash_in $'gh pr comment 5 -F - <<\'EOF\'\nGreen at abc123.\n/land\nEOF')" allow
check "a missing body file" "$(bash_in "gh pr comment 5 -F nothing-here.md")" allow
check "a gh api read with a jq filter for /land" \
  "$(bash_in "gh api $comments --jq '.[] | select(.body == \"/land\") | .id'")" allow
check "gh pr merge --squash" "$(bash_in "gh pr merge 5 --squash")" allow
check "gh pr merge pinned to the head" "$(bash_in "gh pr merge 5 --squash --match-head-commit abc123")" allow
check "gh pr merge --disable-auto" "$(bash_in "gh pr merge 5 --disable-auto")" allow
check "gh pr view" "$(bash_in "gh pr view 5")" allow
check "gh pr view --comments" "$(bash_in "gh pr view 5 --comments")" allow
check "a commit message that mentions /land" "$(bash_in "git commit -m 'Block a /land comment from agents'")" allow
check "a commit message of /land is not a gh call" "$(bash_in "git commit -m /land")" allow
check "a commit message that mentions gh pr merge --auto" \
  "$(bash_in "git commit -m 'Never run gh pr merge --auto'")" allow
check "echo of a whole gh comment command" "$(bash_in "echo 'gh pr comment 5 -b /land'")" allow
check "grep for /land" "$(bash_in "grep -rn /land .claude docs")" allow

# The GitHub MCP tools.
mcp_body() { jq -cn --arg b "$1" '{owner:"o",repo:"r",issue_number:5,body:$b}'; }
check "MCP add_issue_comment /land" "$(mcp_in mcp__github__add_issue_comment "$(mcp_body /land)")" block "merge command"
check "MCP add_issue_comment ' /land\\n'" "$(mcp_in mcp__github__add_issue_comment "$(mcp_body $' /land\n')")" block "merge command"
check "MCP plugin server add_issue_comment /land" \
  "$(mcp_in mcp__plugin_github_github__add_issue_comment "$(mcp_body /land)")" block "merge command"
check "MCP comment field /land" \
  "$(mcp_in mcp__github__add_comment '{"owner":"o","repo":"r","number":5,"comment":"/land"}')" block "merge command"
check "MCP pull_request_review_write /land" \
  "$(mcp_in mcp__github__pull_request_review_write '{"method":"create","event":"COMMENT","pullNumber":5,"body":"/land"}')" block "merge command"
check "MCP graphql input with enablePullRequestAutoMerge" \
  "$(mcp_in mcp__github__graphql '{"query":"mutation { enablePullRequestAutoMerge(input: {pullRequestId: \"x\"}) { clientMutationId } }"}')" block "auto-merge"
check "MCP tool that enables auto-merge" \
  "$(mcp_in mcp__github__enable_pull_request_auto_merge '{"owner":"o","repo":"r","pullNumber":5}')" block "auto-merge"
check "MCP tool that disables auto-merge" \
  "$(mcp_in mcp__github__disable_pull_request_auto_merge '{"owner":"o","repo":"r","pullNumber":5}')" allow
check "MCP add_issue_comment with prose" \
  "$(mcp_in mcp__github__add_issue_comment "$(mcp_body 'The owner can type /land when ready.')")" allow
check "MCP merge_pull_request squash" \
  "$(mcp_in mcp__github__merge_pull_request '{"owner":"o","repo":"r","pullNumber":5,"merge_method":"squash"}')" allow
check "MCP search_issues for /land is a read" \
  "$(mcp_in mcp__github__search_issues '{"query":"/land","body":"/land"}')" allow
check "MCP get_issue_comments is a read" "$(mcp_in mcp__github__get_issue_comments "$(mcp_body /land)")" allow
check "MCP pull_request_read is a read" \
  "$(mcp_in mcp__github__pull_request_read '{"method":"get","body":"/land"}')" allow

settings=$here/../settings.json
matchers=$(jq -r '.hooks.PreToolUse[] | select(any(.hooks[]; .command | endswith("/check-no-merge-command.sh"))) | .matcher' "$settings")
for t in Bash mcp__github__add_issue_comment mcp__plugin_github_github__add_issue_comment; do
  if [ -n "$matchers" ] && grep -qE "^($matchers)\$" <<<"$t"; then echo "ok    settings.json runs it before $t"
  else echo "FAIL  settings.json does not run it before $t (matchers: $matchers)"; failed=1; fi
done
for t in Read Agent Edit; do
  if [ -n "$matchers" ] && grep -qE "^($matchers)\$" <<<"$t"; then echo "FAIL  settings.json runs it before $t"; failed=1
  else echo "ok    settings.json does not run it before $t"; fi
done

check "another tool" '{"tool_name":"Read","tool_input":{"file_path":"/x"}}' allow
check "input that is not JSON" 'not json' allow
check "empty input" '' allow

exit "$failed"
