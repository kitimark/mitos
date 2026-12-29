import subprocess,re
D='cli/Cli/Direct.lean'; W='cli/Cli/Wired.lean'
ms=[
(D,"c.meets d)","c.hasFolder d)"),
('unknown-place-is-outside',D,"    | [] => true\n    | hs","    | [] => false\n    | hs"),
('anywhere-not-said',D,"++ anywhere ++ text","++ text"),
('unread-only-own-folder',D,"|| (homes.of n).any (fun | .folder d => d == folderOf f | _ => true) ||","|| false ||"),
('linkname-ignored',D,'|| (text.splitOn "go:linkname").length > 1',''),
('func-dedupe-by-name-only',D,'!lines.contains (".func".intercalate ps.dropLast, h.link.at_)','false'),
('group-files-ignored',D,"g.files.all (·.any c.hasFile) &&","g.files.all (·.all c.hasFile) &&"),
('further-dropped',W,"links := hand ++ further","links := hand"),
('begin-only-plain',W,"(marked.contains ·.point)","(fun _ => false)"),
('at-start-read-by-new-code',W,"(!w.newCode || atStart r)","!w.newCode"),
('marked-shown-twice',W,"let shown (s : State) := s == shownState s || !a.marks.contains (shownState s)","let shown (_ : State) := true"),
]
for n,f,a,b in [m for m in ms if m[0] in ('group-files-ignored',)]:
    s=open(f).read(); assert s.count(a)==1,(n,s.count(a))
    open(f,'w').write(s.replace(a,b))
    try:
        r=subprocess.run("sed -i 's/warningAsError = true/warningAsError = false/' cli/lakefile.toml; lake --dir cli build mitos-cli-test 2>&1 | grep -m3 error; lake --dir cli test -- Lean LeanActs LeanUnfolds --jobs 2 2>&1 | grep -E 'FAIL|failed' | head -4",shell=True,capture_output=True,text=True,timeout=300)
        print('##',n,'\n',r.stdout[:600],flush=True)
    finally: open(f,'w').write(s); subprocess.run("git checkout -q cli/lakefile.toml",shell=True)
