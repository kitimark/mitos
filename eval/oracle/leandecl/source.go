package leandecl

import (
	"regexp"
	"strings"
	"unicode"
	"unicode/utf8"
)

// What a byte of a Lean file belongs to.
const (
	code    = 'c'
	comment = '-'
	doc     = 'd'
	text    = 's'
)

func identRune(r rune) bool {
	return r == '_' || r == '\'' || r == '!' || r == '?' || unicode.IsLetter(r) && r != 'λ' || unicode.IsDigit(r) || r >= '₀' && r <= '₉'
}

var rawString = regexp.MustCompile(`^r(#*)"`)
var charLiteral = regexp.MustCompile(`^'(\\(x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'])'`)

// lex gives each byte its kind. The braces of an s!, m! or f! string hold code.
func lex(src string) []byte {
	out := make([]byte, 0, len(src))
	mark := func(n int, kind byte) {
		for range n {
			out = append(out, kind)
		}
	}
	var holes []int // the open braces inside each hole of an interpolated string
	quoted := func(interpolated bool) {
		for i := len(out); i < len(src); i = len(out) {
			switch {
			case src[i] == '\\' && i+1 < len(src):
				mark(2, text)
			case src[i] == '"':
				mark(1, text)
				return
			case src[i] == '{' && interpolated:
				mark(1, text)
				holes = append(holes, 0)
				return
			default:
				mark(1, text)
			}
		}
	}
	for len(out) < len(src) {
		rest := src[len(out):]
		r, size := utf8.DecodeRuneInString(rest)
		switch raw := rawString.FindStringSubmatch(rest); {
		case strings.HasPrefix(rest, "--"):
			n := strings.IndexByte(rest, '\n')
			if n < 0 {
				n = len(rest)
			}
			mark(n, comment)
		case strings.HasPrefix(rest, "/-"):
			kind := byte(comment)
			if strings.HasPrefix(rest, "/--") || strings.HasPrefix(rest, "/-!") {
				kind = doc
			}
			depth, n := 1, 2
			for depth > 0 && n < len(rest) {
				switch {
				case strings.HasPrefix(rest[n:], "/-"):
					depth, n = depth+1, n+2
				case strings.HasPrefix(rest[n:], "-/"):
					depth, n = depth-1, n+2
				default:
					n++
				}
			}
			mark(n, kind)
		case raw != nil:
			end := strings.Index(rest[len(raw[0]):], `"`+raw[1])
			mark(len(raw[0])+end+1+len(raw[1]), text)
		case strings.HasPrefix(rest, `s!"`), strings.HasPrefix(rest, `m!"`), strings.HasPrefix(rest, `f!"`):
			mark(3, text)
			quoted(true)
		case r == '"':
			mark(1, text)
			quoted(false)
		case charLiteral.MatchString(rest):
			mark(len(charLiteral.FindString(rest)), text)
		case r == '«':
			mark(strings.Index(rest, "»")+len("»"), code)
		case identRune(r):
			n := strings.IndexFunc(rest, func(r rune) bool { return !identRune(r) })
			if n < 0 {
				n = len(rest)
			}
			mark(n, code)
		case r == '{' && len(holes) > 0:
			holes[len(holes)-1]++
			mark(1, code)
		case r == '}' && len(holes) > 0 && holes[len(holes)-1] > 0:
			holes[len(holes)-1]--
			mark(1, code)
		case r == '}' && len(holes) > 0:
			holes = holes[:len(holes)-1]
			mark(1, text)
			quoted(true)
		default:
			mark(size, code)
		}
	}
	return out
}

var name = regexp.MustCompile(`(?:«[^»]*»|[\pL_][\pL\pN_'!?₀-₉]*)(?:\.(?:«[^»]*»|[\pL_][\pL\pN_'!?₀-₉]*))*`)

func plain(s string) string { return strings.NewReplacer("«", "", "»", "").Replace(s) }

// spelled lists every dotted name of the source that ends with one of the names, in any text.
func spelled(src string, names []string) []token {
	var out []token
	for _, m := range name.FindAllStringIndex(src, -1) {
		t := plain(src[m[0]:m[1]])
		for _, n := range names {
			if t == n || strings.HasSuffix(t, "."+n) {
				out = append(out, token{m[0], src[m[0]:m[1]]})
				break
			}
		}
	}
	return out
}

var command = regexp.MustCompile(`(?m)^(@\[[^\]\n]*\] *)?((public|private|protected|noncomputable|meta|partial|local|scoped) +)*(import|namespace|section|end|open|export|variable|include|def|abbrev|theorem|instance|example|axiom|structure|class|inductive|opaque|notation|set_option|run_cmd|#[a-z]+)\b`)

// segment gives the command that holds byte at: its keyword, where that starts, and its first byte.
func segment(src string, kinds []byte, at int) (keyword string, start, from int) {
	for _, m := range command.FindAllStringSubmatchIndex(src, -1) {
		if m[0] <= at && kinds[m[0]] == code {
			keyword, start, from = src[m[8]:m[9]], m[8], m[0]
		}
	}
	return
}

var body = regexp.MustCompile(`^(:=|where\b|\| )`)

// inBody says whether the code from byte start reaches its :=, where or first | alternative outside
// all brackets before byte at.
func inBody(src string, kinds []byte, start, at int) bool {
	depth := 0
	for i := start; i < at; i++ {
		if kinds[i] != code {
			continue
		}
		switch src[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		default:
			if depth == 0 && body.MatchString(src[i:]) && strings.ContainsAny(src[i-1:i], " \n") {
				return true
			}
		}
	}
	return false
}

var importLine = regexp.MustCompile(`(?m)^(?:public +)?(?:meta +)?import +(?:all +)?(\S+)`)

func importsOf(src string) []string {
	var out []string
	for _, m := range importLine.FindAllStringSubmatch(src, -1) {
		out = append(out, m[1])
	}
	return out
}
