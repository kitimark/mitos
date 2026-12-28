#!/usr/bin/env bash
set -u

command -v jq >/dev/null 2>&1 || exit 0
input=$(cat)
tool=$(jq -r '.tool_name // empty' <<<"$input" 2>/dev/null) || exit 0
[ -n "$tool" ] || exit 0

link_re='claude\.ai/code/(session_|project/)'
trailer_re='(^|\\n|["'\''])[[:space:]>]*Claude-Session:'
open_pr_msg="Blocked: this command creates a PR, and the session proxy adds a session link to the body of every PR create. Open it with .claude/scripts/open-pr.sh --head <branch> --title <title> --body-file <file>, which reads the body back and cleans it."

block() { printf '%s\n' "$1" >&2; exit 2; }
link_msg() {
  block "Blocked: $1 holds a session link (claude.ai/code/session_) or a project link (claude.ai/code/project/), and this repository is public. Remove the whole private URL, including any query string, then retry. Use a --- line followed by the footer for your posting tool in CLAUDE.md, Attribution. To find either kind, search with the extended regular expression '$link_re'."
}
trailer_msg() {
  block "Blocked: $1 holds a Claude-Session line, which the owner dropped from commits and posts (CLAUDE.md, Attribution). Remove the line and retry, for example with sed -i '/^Claude-Session/d' <file>, or leave it out of the -m message."
}

case $tool in
  mcp__*github*__*)
    name=${tool##*__}
    case $name in get_* | list_* | search_* | *_read) exit 0 ;; esac
    [ "$name" = create_pull_request ] && block "$open_pr_msg"
    text=$(jq -c '.tool_input // {}' <<<"$input" 2>/dev/null) || exit 0
    grep -Eq "$link_re" <<<"$text" && link_msg "this $name call"
    grep -Eq "$trailer_re" <<<"$text" && trailer_msg "this $name call"
    exit 0 ;;
  Bash) ;;
  *) exit 0 ;;
esac

cmd=$(jq -r '.tool_input.command // empty' <<<"$input" 2>/dev/null) || exit 0
cwd=$(jq -r '.cwd // empty' <<<"$input" 2>/dev/null) || exit 0
gh_re='(^|[^[:alnum:]_.-])gh[[:space:]]+(api|pr|issue)([[:space:]]|$)'
commit_re='(^|[^[:alnum:]_.-])git([[:space:]]+-[Cc][[:space:]]+[^[:space:]]+)*[[:space:]]+commit([[:space:]]|$)'
is_gh=0 is_commit=0
grep -Eq "$gh_re" <<<"$cmd" && is_gh=1
grep -Eq "$commit_re" <<<"$cmd" && is_commit=1

if [ "$is_gh" = 1 ] || [ "$is_commit" = 1 ]; then
  grep -Eq "$link_re" <<<"$cmd" && link_msg "this command"
  if [ "$is_commit" = 1 ]; then
    grep -q 'Claude-Session:' <<<"$cmd" && trailer_msg "this commit message"
  fi
  grep -Eq "$trailer_re" <<<"$cmd" && trailer_msg "this command"
fi

# Exits 1 when a command in the text creates a PR: gh pr create, gh api with a write to the pulls
# list or with createPullRequest, or curl with one. It splits the text into commands and words as a
# shell does, so a quoted sentence or a heredoc that only mentions a create passes. So does a create
# inside a string that another program runs, such as bash -c or python3 -c.
creates_no_pr() {
  LC_ALL=C awk '
    function flush() { if (have) w[++n] = cur; cur = ""; have = 0 }
    function push(m,   k) {
      for (k = 1; k <= n; k++) saved[depth, k] = w[k]
      size[depth] = n; word[depth] = cur; had[depth] = have; back[depth] = mode; close_with[depth++] = m
      n = 0; cur = ""; have = 0; mode = "n"
    }
    function pop(   k) {
      end(); depth--
      n = size[depth]; for (k = 1; k <= n; k++) w[k] = saved[depth, k]
      cur = word[depth] "$"; have = 1; mode = back[depth]
    }
    function flags(j) { while (w[j] ~ /^-/) j += (w[j] ~ /^(-R|--repo)$/) ? 2 : 1; return j }
    function creates(i,   j, k, route, method, body) {
      j = flags(i + 1)
      if (w[i] ~ /(^|\/)gh$/ && tolower(w[j]) == "pr") return tolower(w[flags(j + 1)]) ~ /^(create|new)$/
      if (w[i] !~ /(^|\/)curl$/ && !(w[i] ~ /(^|\/)gh$/ && w[j] == "api")) return 0
      for (k = i + 1; k <= n; k++) {
        if (tolower(w[k]) ~ /createpullrequest/) return 1
        if (w[k] ~ /\/pulls\/?([?#].*)?$/) route = 1
        else if (w[k] ~ /^(-X|--method|--request)$/) method = w[k + 1]
        else if (w[k] ~ /^(-X|--method=|--request=)./) { method = w[k]; sub(/^(-X|--method=|--request=)/, "", method) }
        else if (w[k] ~ /^(-[a-zA-Z]*[fFd]|--(field|raw-field|input|data|json|form))/) body = 1
      }
      return route && (method == "" ? body : toupper(method) !~ /^(GET|HEAD)$/)
    }
    function end(   i) { flush(); for (i = 1; i <= n; i++) if (creates(i)) exit 1; for (i in w) delete w[i]; n = 0 }
    { text = text $0 "\n" }
    END {
      mode = "n"; depth = 0; len = length(text)
      for (i = 1; i <= len; i++) {
        c = substr(text, i, 1); nx = substr(text, i + 1, 1)
        if (mode == "q") { if (c == "\047") mode = "n"; else cur = cur c; continue }
        if (c == "\\") { if (nx != "\n") { cur = cur nx; have = 1 }; i++; continue }
        if (c == "$" && nx == "(") { push(")"); i++; continue }
        if (c == "`") { if (depth && close_with[depth - 1] == "`") pop(); else push("`"); continue }
        if (mode == "d") { if (c == "\"") mode = "n"; else cur = cur c; continue }
        if (c == "\047") { mode = "q"; have = 1 }
        else if (c == "\"") { mode = "d"; have = 1 }
        else if (c == "(") push(")")
        else if (c == ")") { if (depth && close_with[depth - 1] == ")") pop(); else end() }
        else if (c == "#" && !have) { while (i < len && substr(text, i + 1, 1) != "\n") i++ }
        else if (c == "<" && nx == "<" && substr(text, i + 2, 1) != "<") {
          rest = substr(text, i + 2)
          if (match(rest, /^-?[ \t]*[^ \t\n;&|<>()]+/)) {
            i += 1 + RLENGTH; doc = substr(rest, 1, RLENGTH)
            sub(/^-?[ \t]*/, "", doc); gsub(/[\047"\\]/, "", doc); docs[++waiting] = doc
          }
        }
        else if (c == "\n" && waiting) {
          end()
          for (k = 1; k <= waiting; k++)
            while (i < len) {
              rest = substr(text, i + 1); line = substr(rest, 1, index(rest, "\n") - 1)
              i += length(line) + 1; sub(/^\t+/, "", line)
              if (line == docs[k]) break
            }
          waiting = 0
        }
        else if (c ~ /[;&|\n]/) end()
        else if (c ~ /[ \t<>]/) flush()
        else { cur = cur c; have = 1 }
      }
      while (depth) pop()
      end()
    }' <<<"$1"
}
creates_no_pr "$cmd" || block "$open_pr_msg"

[ "$is_gh" = 1 ] || [ "$is_commit" = 1 ] || exit 0

cmd_dir=$cwd
if [[ $cmd =~ ^[[:space:]]*cd[[:space:]]+([^[:space:]\;\&\|]+)[[:space:]]*\&\& ]]; then
  d=${BASH_REMATCH[1]}
  d=${d#[\"\']}; d=${d%[\"\']}
  case $d in /*) cmd_dir=$d ;; *) cmd_dir=$cwd/$d ;; esac
fi

# Where `git -C <dir> commit` reads its message file: each -C joined to the one before, from cmd_dir.
git_c_commit_dirs() {
  local g flag dir d
  while IFS= read -r g; do
    [ -n "$g" ] || continue
    d=$cmd_dir
    while read -r flag dir; do
      [ "$flag" = -C ] || continue
      dir=${dir#[\"\']}; dir=${dir%[\"\']}
      case $dir in /*) d=$dir ;; *) d=$d/$dir ;; esac
    done < <(grep -oE -- '-[Cc][[:space:]]+[^[:space:]]+' <<<"$g")
    printf '%s\n' "$d"
  done < <(grep -oE -- '(^|[^[:alnum:]_.-])git([[:space:]]+-[Cc][[:space:]]+[^[:space:]]+)+[[:space:]]+commit([[:space:]]|$)' <<<"$cmd")
}
file_dirs=("$cmd_dir")
while IFS= read -r d; do file_dirs+=("$d"); done < <(git_c_commit_dirs)
files=$(
  {
    grep -oE -- '(-F|--field)[[:space:]=]+['\''"]?[A-Za-z_][A-Za-z0-9_]*(\[\])?=@[^[:space:]'\''"]+' <<<"$cmd" | sed -E 's/.*=@//'
    grep -oE -- '--(body-file|input)[[:space:]=]+['\''"]?[^[:space:]'\''"]+' <<<"$cmd" | sed -E 's/^--(body-file|input)[[:space:]=]+['\''"]?//'
    # `-F <file>` is the body file of gh pr and gh issue and the message file of git commit. A
    # path with `=` in it is left out, so gh api's `-F name=value` fields never match.
    grep -oE -- '(^|[[:space:]])(-F|--file)[[:space:]=]+['\''"]?[^[:space:]'\''"=]+([[:space:]'\''"]|$)' <<<"$cmd" \
      | sed -E 's/^[[:space:]]*(-F|--file)[[:space:]=]+['\''"]?//; s/['\''"[:space:]]+$//'
  } 2>/dev/null
)
while IFS= read -r f; do
  [ -n "$f" ] && [ "$f" != - ] || continue
  case $f in *'$'* | *'`'*) continue ;; esac
  # shellcheck disable=SC2088
  case $f in
    /*) cands=("$f") ;;
    '~/'*) cands=("$HOME/${f#'~/'}") ;;
    *) cands=(); for b in "${file_dirs[@]}"; do cands+=("$b/$f"); done ;;
  esac
  for p in "${cands[@]}"; do
    [ -f "$p" ] && [ -r "$p" ] || continue
    grep -Eq "$link_re" "$p" && link_msg "$f"
    grep -Eq '^[[:space:]>]*Claude-Session:' "$p" && trailer_msg "$f"
  done
done <<<"$files"
exit 0
