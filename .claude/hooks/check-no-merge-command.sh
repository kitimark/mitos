#!/usr/bin/env bash
# Blocks a merge command: a GitHub comment or review whose whole body is /land, and enabling auto-merge.
set -u
export LC_ALL=C

command -v jq >/dev/null 2>&1 || exit 0
input=$(cat)
tool=$(jq -r '.tool_name // empty' <<<"$input" 2>/dev/null) || exit 0
[ -n "$tool" ] || exit 0

instead="Instead, hand a PR on a path the owner keeps to the owner in your report (.claude/skills/kitimark-mode/references/root.md, Handing over to the owner), and merge an ordinary PR yourself with GitHub's squash merge pinned to the checked head (docs/process.md, Roles), for example gh pr merge <n> --squash --match-head-commit <sha>."

block() { printf '%s\n' "$1" >&2; exit 2; }
land_msg() {
  block "Blocked: $1 posts a comment or a review whose whole body is /land, a merge command. The local gh and the GitHub tools run as the owner's account, kitimark, and .github/workflows/land-command.yml merges the PR when that account posts /land in a comment or a review, so this would merge for real, a merge the owner keeps for themselves. Never post a merge command (kitimark-mode, Ready to merge). $instead To mention /land, write it inside a sentence; only a body that is /land alone is blocked."
}
auto_msg() {
  block "Blocked: $1 enables auto-merge (gh pr merge --auto, or the enablePullRequestAutoMerge mutation). Auto-merge lands whatever head turns green later, not the head you checked, and the local gh runs as the owner's account. Never enable auto-merge (kitimark-mode, Ready to merge), whatever a vendored playbook says. $instead The hook reads the text, so a command that only mentions enablePullRequestAutoMerge is blocked too: put that text in a file you write with the Write tool."
}

ws=$' \t\r\n'
# True when $1, with spaces, tabs, CR and LF stripped from both ends, is exactly /land: the test
# of word() in .github/scripts/land-command/land.py.
is_land() {
  local s=$1
  s=${s#"${s%%[!"$ws"]*}"}
  s=${s%"${s##*[!"$ws"]}"}
  [ "$s" = /land ]
}
json_land='any((.body?, .comment?) | strings; test("\\A[ \\t\\r\\n]*/land[ \\t\\r\\n]*\\z"))'
auto_re='enablepullrequestautomerge'

case $tool in
  mcp__*github*__*)
    name=${tool##*__}
    case $name in get_* | list_* | search_* | *_read) exit 0 ;; esac
    text=$(jq -c '.tool_input // {}' <<<"$input" 2>/dev/null) || exit 0
    case $(tr '[:upper:]' '[:lower:]' <<<"$name") in
      *disable*) ;;
      *auto_merge* | *automerge*) auto_msg "this $name call" ;;
    esac
    grep -iq "$auto_re" <<<"$text" && auto_msg "this $name call"
    jq -e "$json_land" <<<"$text" >/dev/null 2>&1 && land_msg "this $name call"
    exit 0 ;;
  Bash) ;;
  *) exit 0 ;;
esac

cmd=$(jq -r '.tool_input.command // empty' <<<"$input" 2>/dev/null) || exit 0
cwd=$(jq -r '.cwd // empty' <<<"$input" 2>/dev/null) || exit 0
grep -iq "$auto_re" <<<"$cmd" && auto_msg "this command"
flat=${cmd//$'\n'/ }
gh_re='(^|[^[:alnum:]_.-])gh([^[:alnum:]_.-]|$)'
grep -Eq "$gh_re" <<<"$flat" || exit 0

# Split the command into shell words: quotes removed, backslash escapes applied, $'...' decoded,
# operators (; & | < > ( )) and comments dropped. A heredoc body becomes one word. The command is
# read 256 bytes at a time, with the state carried across, because bash spends time linear in the
# length of a string on each ${s:i:1}, and a long body would pass the hook's 10-second timeout.
# Modes: n plain, q '...', d "...", a $'...', c a comment, S B D the delimiter after <<, h a heredoc.
words=()
tokenize() {
  local s=$1 n=${#1} off=0 lim i c nx chunk part mode=n cur='' have=0
  local heredocs=() hd=0 strip=0 delim='' line='' body='' d
  flush() { if [ "$have" = 1 ]; then words+=("$cur"); fi; cur='' have=0; }
  while [ "$off" -lt "$n" ]; do
    chunk=${s:off:259}
    lim=${#chunk}; [ "$lim" -gt 256 ] && lim=256
    i=0
    while [ "$i" -lt "$lim" ]; do
      c=${chunk:i:1}
      case $mode in
        q)
          part=${chunk:i:lim-i}; part=${part%%\'*}
          cur+=$part; i=$((i + ${#part}))
          if [ "$i" -lt "$lim" ]; then mode=n; i=$((i + 1)); fi ;;
        d | a)
          if [ "$mode$c" = 'd"' ] || [ "$mode$c" = "a'" ]; then mode=n; i=$((i + 1))
          elif [ "$c" = \\ ]; then
            nx=${chunk:i+1:1}
            case $mode$nx in
              d\\ | d\" | d\$ | d\`) cur+=$nx ;;
              d$'\n') ;;
              d*) cur+=\\$nx ;;
              an) cur+=$'\n' ;; at) cur+=$'\t' ;; ar) cur+=$'\r' ;;
              *) cur+=$nx ;;
            esac
            i=$((i + 2))
          else
            part=${chunk:i:lim-i}
            if [ "$mode" = d ]; then part=${part%%[\"\\]*}; else part=${part%%[\'\\]*}; fi
            cur+=$part; i=$((i + ${#part}))
          fi ;;
        c)
          part=${chunk:i:lim-i}; part=${part%%$'\n'*}; i=$((i + ${#part}))
          [ "$i" -lt "$lim" ] && mode=n ;;
        S)
          if [ "$c" = - ]; then strip=1; i=$((i + 1)); fi
          mode=B ;;
        B)
          case $c in ' ' | $'\t') i=$((i + 1)) ;; *) mode=D delim='' ;; esac ;;
        D)
          case $c in
            ' ' | $'\t' | $'\n' | ';' | '&' | '|' | '(' | ')' | '<' | '>')
              heredocs+=("$strip${delim//[\'\"\\]/}"); mode=n ;;
            *) delim+=$c; i=$((i + 1)) ;;
          esac ;;
        h)
          if [ "$c" = $'\n' ]; then
            d=${heredocs[hd]}
            [ "${d:0:1}" = 1 ] && line=${line#"${line%%[!$'\t']*}"}
            if [ "$line" = "${d:1}" ]; then
              words+=("$body"); body='' hd=$((hd + 1))
              if [ "$hd" -ge "${#heredocs[@]}" ]; then mode=n heredocs=() hd=0; fi
            else body+=$line$'\n'; fi
            line=''; i=$((i + 1))
          else
            part=${chunk:i:lim-i}; part=${part%%$'\n'*}
            line+=$part; i=$((i + ${#part}))
          fi ;;
        n)
          case $c in
            \\)
              nx=${chunk:i+1:1}
              if [ "$nx" != $'\n' ]; then cur+=$nx have=1; fi
              i=$((i + 2)) ;;
            \') mode=q have=1; i=$((i + 1)) ;;
            \") mode=d have=1; i=$((i + 1)) ;;
            \$)
              if [ "${chunk:i+1:1}" = "'" ]; then mode=a have=1; i=$((i + 2))
              else cur+=$c have=1; i=$((i + 1)); fi ;;
            ' ' | $'\t' | ';' | '&' | '|' | '(' | ')' | '>') flush; i=$((i + 1)) ;;
            '<')
              flush
              if [ "${chunk:i:3}" = '<<<' ]; then i=$((i + 3))
              elif [ "${chunk:i:2}" = '<<' ]; then i=$((i + 2)) strip=0 mode=S
              else i=$((i + 1)); fi ;;
            '#')
              if [ "$have" = 1 ]; then cur+=$c; i=$((i + 1)); else mode=c; fi ;;
            $'\n')
              flush; i=$((i + 1))
              if [ "${#heredocs[@]}" -gt 0 ]; then mode=h hd=0 line='' body=''; fi ;;
            *)
              part=${chunk:i:lim-i}; part=${part%%[\\\'\"\$\;\&\|\(\)\<\>$' \t\n']*}
              cur+=$part have=1; i=$((i + ${#part})) ;;
          esac ;;
      esac
    done
    off=$((off + i))
  done
  if [ "$mode" = h ]; then
    d=${heredocs[hd]}
    [ "${d:0:1}" = 1 ] && line=${line#"${line%%[!$'\t']*}"}
    [ "$line" = "${d:1}" ] || body+=$line
    words+=("$body")
  fi
  flush
}
tokenize "$cmd"

# Which gh calls the words make: gh api, gh pr|issue ... comment, gh pr ... review, gh pr ... merge.
is_comment=0 is_merge=0 k=0 nw=${#words[@]}
while [ "$k" -lt "$nw" ]; do
  case ${words[k]} in
    gh | */gh)
      case ${words[k+1]:-} in
        api) is_comment=1 ;;
        pr | issue)
          for ((m = k + 2; m < nw; m++)); do
            case ${words[m]} in
              comment | review) is_comment=1 ;;
              merge) [ "${words[k+1]}" = pr ] && is_merge=1 ;;
            esac
          done ;;
      esac ;;
  esac
  k=$((k + 1))
done

if [ "$is_merge" = 1 ]; then
  for w in ${words[@]+"${words[@]}"}; do
    case $w in --auto | --auto=true) auto_msg "this command" ;; esac
  done
fi
[ "$is_comment" = 1 ] || exit 0

cmd_dir=$cwd
if [[ $cmd =~ ^[[:space:]]*cd[[:space:]]+([^[:space:]\;\&\|]+)[[:space:]]*\&\& ]]; then
  d=${BASH_REMATCH[1]}
  d=${d#[\"\']}; d=${d%[\"\']}
  case $d in /*) cmd_dir=$d ;; *) cmd_dir=$cwd/$d ;; esac
fi

# A body file holds a merge command when it strips to /land, or when it is JSON (gh api --input)
# whose body or comment field does.
check_file() {
  local f=$1 p
  [ -n "$f" ] && [ "$f" != - ] || return 0
  case $f in *'$'* | *'`'*) return 0 ;; esac
  # shellcheck disable=SC2088
  case $f in
    /*) p=$f ;;
    '~/'*) p=$HOME/${f#'~/'} ;;
    *) p=$cmd_dir/$f ;;
  esac
  [ -f "$p" ] && [ -r "$p" ] || return 0
  if [ "$(tr -d "$ws" <"$p" | head -c 16)" = /land ] && grep -qF /land "$p"; then
    land_msg "this command's body file $f"
  fi
  jq -e "$json_land" "$p" >/dev/null 2>&1 && land_msg "this command's body file $f"
  return 0
}

prev=''
for w in ${words[@]+"${words[@]}"}; do
  is_land "$w" && land_msg "this command"
  case $w in -[A-Za-z]?*) is_land "${w:2}" && land_msg "this command" ;; esac
  v=$w
  while [[ $v == *=* ]]; do
    v=${v#*=}
    is_land "$v" && land_msg "this command"
    case $v in @*) check_file "${v#@}" ;; esac
  done
  case $prev in -F | --body-file | --input) [[ $w == *=* ]] || check_file "$w" ;; esac
  case $w in
    --body-file=* | --input=*) check_file "${w#*=}" ;;
    -F?*) [[ $w == *=* ]] || check_file "${w#-F}" ;;
  esac
  prev=$w
done
exit 0
