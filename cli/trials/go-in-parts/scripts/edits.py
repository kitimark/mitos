# edits.py <name> : one edit in the current folder (a clone of Argo CD)
import sys,os,re
def r(f): return open(f).read()
def w(f,s):
    os.makedirs(os.path.dirname(f),exist_ok=True); open(f,'w').write(s)
def sub(f,a,b):
    s=r(f); assert a in s,(f,a); w(f,s.replace(a,b,1))
M='github.com/argoproj/argo-cd/v3/'
T='pkg/apis/application/v1alpha1/types.go'
E={}
def body_leaf(): sub('util/hash/hash.go','func FNVa(s string) uint32 {','func FNVa(s string) uint32 {\n\t_, _ = JsonObjectHash(s)')
def body_wide(): sub(T,'func (c *Cluster) Equals(other *Cluster) bool {','func (c *Cluster) Equals(other *Cluster) bool {\n\t_ = c.Sanitized()')
def lines_wide(): sub(T,'package v1alpha1','// one line more\n// and one more\npackage v1alpha1')
def new_func(): w('util/env/env.go',r('util/env/env.go')+'\nfunc Added() int { return ParseNumFromEnv("X", 1, 0, 2) }\n')
def field_func(): 
    w('util/io/closer.go',r('util/io/closer.go').replace('type inlineCloser struct {','type Hooked struct {\n\tHook func()\n}\n\nfunc (h Hooked) Run() { h.Hook() }\n\ntype inlineCloser struct {\n\tother func() error'))
def new_impl(): w('util/hash/more.go','package hash\n\ntype More struct{}\n\nfunc (More) Close() error { FNVa("x"); return nil }\nfunc (More) HashPassword(s string) (string, error) { return s, nil }\nfunc (More) VerifyPassword(a, b string) bool { return FNVa(a) == FNVa(b) }\n')
def lose_impl(): sub('util/hash/more.go','(More) VerifyPassword(a, b string)','(More) VerifyPassword(a, b, c string)')
def stored_elsewhere():
    s=r('util/helm/cmd.go'); assert 'util/exec"' in s
    al=re.search(r'(\w+)? ?"'+re.escape(M)+'util/exec"',s).group(1) or 'exec'
    w('util/helm/cmd.go',s+f'\nfunc init() {{ {al}.DefaultCmdOpts.Redactor = redactor }}\n')
def generic_func(): w('util/hash/gen.go','package hash\n\nfunc Keep[T any](x T) T { return x }\n\nfunc keepIt() func(string) uint32 { return Keep(FNVa) }\n\nfunc CallIt() { keepIt()("x") }\n')
def generic_wide(): w('util/hash/gen2.go','package hash\n\nimport "'+M+'util/collections"\n\nfunc AllFuncs() map[string]func(string) uint32 {\n\treturn collections.Merge(map[string]func(string) uint32{"a": FNVa}, nil)\n}\n\nfunc RunAll() {\n\tfor _, f := range AllFuncs() {\n\t\tf("x")\n\t}\n}\n')
def new_pkg():
    w('util/brandnew/a.go','package brandnew\n\nimport "'+M+'util/io"\n\ntype T struct{}\n\nfunc (T) Close() error { return nil }\n\nfunc New() io.Closer { return T{} }\n')
    sub('util/helm/cmd.go','import (','import (\n\t"'+M+'util/brandnew"'); w('util/helm/cmd.go',r('util/helm/cmd.go')+'\nvar fresh = brandnew.New()\n')
def param_name(): sub('util/io/closer.go','func NewCloser(closeFn func() error) Closer {\n\treturn &inlineCloser{close: closeFn}','func NewCloser(fn func() error) Closer {\n\treturn &inlineCloser{close: fn}')
def param_new(): sub('util/io/closer.go','func Close(c Closer) {','func Close(c Closer, then ...func()) {\n\tfor _, f := range then {\n\t\tf()\n\t}')
def iface_method():
    sub('util/password/password.go','	VerifyPassword(string, string) bool\n}','	VerifyPassword(string, string) bool\n	OnUse(func(string) uint32)\n}')
    w('util/password/more.go','package password\n\nfunc (DummyPasswordHasher) OnUse(f func(string) uint32) { f("d") }\nfunc (BcryptPasswordHasher) OnUse(f func(string) uint32) { f("b") }\n\nfunc use(h PasswordHasher, f func(string) uint32) { h.OnUse(f) }\n')
def del_file(): os.remove('util/hash/more.go')
def readme(): w('./README.md',r('README.md')+'\nmore\n')
def broken(): sub('util/hash/hash.go','_, _ = JsonObjectHash(s)','_, _ = JsonObjectHashh(s)')
def anon_use():
    w('util/hash/anon.go','package hash\n\nvar Table = struct {\n\tRun func(string) uint32\n\tIn  struct{ Deep []func() }\n}{Run: FNVa}\n')
    w('util/helm/anon.go','package helm\n\nimport "'+M+'util/hash"\n\nfunc runs() { hash.Table.Run("x"); for _, f := range hash.Table.In.Deep { f() } }\n\nfunc fills() { hash.Table.In.Deep = append(hash.Table.In.Deep, runs) }\n')
def anon_shift(): sub('util/hash/anon.go','package hash','// a line\n\npackage hash')
def embed_use():
    w('util/hash/emb.go','package hash\n\ntype Base struct{ On func() }\n\nfunc (b *Base) Fire() { b.On() }\n')
    w('util/rand/emb.go','package rand\n\nimport "'+M+'util/hash"\n\ntype Mid struct{ hash.Base }\n')
    w('util/helm/emb.go','package helm\n\nimport "'+M+'util/rand"\n\nfunc firing(m *rand.Mid) { m.Fire() }\n\nfunc setting(m *rand.Mid) { m.On = func() { firing(m) } }\n')
def embed_deep(): sub('util/hash/emb.go','type Base struct{ On func() }','type Root struct{ On func() }\n\nfunc (r *Root) Fire() { r.On() }\n\ntype Base struct{ Root }'); sub('util/hash/emb.go','func (b *Base) Fire() { b.On() }\n','')
def const_change(): w('util/hash/hash.go',r('util/hash/hash.go').replace('\n\nconst Op = "a.B/C"','')+'\nconst Op = "a.B/C"\n')
def revert():
    for f in ['anon','emb']: os.remove(f'util/helm/{f}.go')
def all_back(): os.system('git checkout -q . && git clean -fdq util')
def touch_all():
    import subprocess
    for f in subprocess.run(['git','ls-files','*.go'],capture_output=True,text=True).stdout.split():
        if not f.endswith('_test.go') and os.path.exists(f): open(f,'a').write('\n// x\n')
globals()[sys.argv[1]]()
