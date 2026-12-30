// writes the lines of a reader in other formats, and gives the seconds of each (without parsing the JSON)
package main

import ("bufio";"bytes";"compress/gzip";"database/sql";"encoding/binary";"encoding/json";"fmt";"os";"path";"sort";"strconv";"strings";"time"
 _ "modernc.org/sqlite"; "github.com/vmihailenco/msgpack/v5")

type L struct{ Unit string `json:"unit,omitempty"`; Rel string `json:"rel,omitempty"`; Reader string `json:"reader,omitempty"`; From string `json:"from,omitempty"`; To string `json:"to,omitempty"`; At string `json:"at,omitempty"`
 Hole string `json:"hole,omitempty"`; Name string `json:"name,omitempty"`; Read bool `json:"read,omitempty"`; Call bool `json:"call,omitempty"`; FromAmong string `json:"from-among,omitempty"`; Among string `json:"among,omitempty"`
 Group string `json:"group,omitempty"`; Under []string `json:"under,omitempty"`; Words []string `json:"words,omitzero"`; Loosely bool `json:"loosely,omitempty"`; In json.RawMessage `json:"in,omitempty"`; Apart string `json:"apart,omitempty"`; Names []string `json:"names,omitempty"`
 file string; files []string; path string; line int }

func split(at string) (string,int){ i:=strings.LastIndexByte(at,':'); if i<0 {return at,0}; n,e:=strconv.Atoi(at[i+1:]); if e!=nil||n<=0||strconv.Itoa(n)!=at[i+1:] {return at,0}; return at[:i],n }

type W struct{ ids map[string]uint64; tab []string; b []byte }
func (w *W) s(x string){ i,ok:=w.ids[x]; if !ok {i=uint64(len(w.tab)); w.ids[x]=i; w.tab=append(w.tab,x)}; w.b=binary.AppendUvarint(w.b,i) }
func (w *W) n(x int){ w.b=binary.AppendUvarint(w.b,uint64(x)) }
func (w *W) bo(x bool){ if x {w.n(1)} else {w.n(0)} }
func (w *W) o(x string){ if x=="" {w.n(0)} else {w.n(1);w.s(x)} }
func (w *W) l(xs []string){ w.n(len(xs)); for _,x:=range xs {w.s(x)} }
func (w *W) ol(xs []string){ if xs==nil {w.n(0)} else {w.n(1);w.l(xs)} }
func (w *W) side(n,g string){ if n!="" {w.n(1);w.s(n)} else if g!="" {w.n(2);w.s(g)} else {w.n(0)} }
func (w *W) row(l *L){ switch {
 case l.Group!="": w.n(5);w.s(l.Group);w.o("");w.l(l.Under);w.ol(l.files);w.ol(l.Names);w.ol(l.Words);w.bo(false);w.bo(l.Loosely)
 case l.Apart!="": w.n(6);w.s(l.Apart);w.l(l.Names)
 case l.Name!="": w.n(4);w.s(l.Unit);w.s(l.Rel);w.s(l.Name);w.o(l.file);w.n(0);w.n(0);w.n(0)
 case l.Hole!="": w.n(2);w.s(l.Unit);w.s(l.Rel);w.side(l.From,l.FromAmong);w.side(l.To,l.Among);w.s(l.Hole)
 case l.Read: w.n(3);w.s(l.Unit);w.s(l.Rel);w.s(l.Reader)
 default: w.n(1);w.s(l.Unit);w.s(l.Rel);w.s(l.From);w.s(l.To);w.s(l.path);w.n(l.line) } }
func table(ls []L, shared *W) []byte { w:=&W{ids:map[string]uint64{}}; if shared!=nil {w.ids=shared.ids; w.tab=shared.tab}; for i:=range ls {w.row(&ls[i])}
 if shared!=nil { shared.tab=w.tab; return w.b }
 var h []byte; h=append(h,"MTF\x01........"...); h=binary.AppendUvarint(h,uint64(len(w.tab))); for _,s:=range w.tab {h=binary.AppendUvarint(h,uint64(len(s)));h=append(h,s...)}
 h=binary.AppendUvarint(h,uint64(len(ls))); h=append(h,w.b...); return seal(h) }
func seal(h []byte) []byte { binary.LittleEndian.PutUint32(h[4:],uint32(len(h))); s:=uint32(2166136261); for _,c:=range h[12:] {s=(s^uint32(c))*16777619}; binary.LittleEndian.PutUint32(h[8:],s); return h }

// fixed: kind + six numbers of 4 bytes for each row; long lists as one text with a zero byte between
func fixed(ls []L) []byte { ids:=map[string]uint32{}; var tab []string; id:=func(s string)uint32{ i,ok:=ids[s]; if !ok {i=uint32(len(tab));ids[s]=i;tab=append(tab,s)}; return i}
 rows:=make([]byte,0,len(ls)*28); p:=func(xs ...uint32){for i:=range 7 { x:=uint32(0); if i<len(xs){x=xs[i]}; rows=binary.LittleEndian.AppendUint32(rows,x)}}
 side:=func(n,g string)uint32{ if n!="" {return id(n)*4+1}; if g!="" {return id(g)*4+2}; return 0 }
 for i:=range ls { l:=&ls[i]; switch {
 case l.Group!="": j,_:=json.Marshal(l); p(5,id(string(j)))
 case l.Apart!="": j,_:=json.Marshal(l); p(5,id(string(j)))
 case l.Name!="": f:=uint32(0); if l.file!="" {f=id(l.file)+1}; p(4,id(l.Unit),id(l.Rel),id(l.Name),f)
 case l.Hole!="": p(2,id(l.Unit),id(l.Rel),side(l.From,l.FromAmong),side(l.To,l.Among),id(l.Hole))
 case l.Read: p(3,id(l.Unit),id(l.Rel),id(l.Reader))
 default: p(1,id(l.Unit),id(l.Rel),id(l.From),id(l.To),id(l.path),uint32(l.line)) } }
 h:=[]byte("MFX\x01........"); le:=binary.LittleEndian; h=le.AppendUint32(h,uint32(len(tab))); h=le.AppendUint32(h,uint32(len(ls))); o:=uint32(0); for _,s:=range tab {h=le.AppendUint32(h,o);o+=uint32(len(s))}; h=le.AppendUint32(h,o)
 h=append(h,rows...); for _,s:=range tab {h=append(h,s...)}; return seal(h) }

func pack(ls []L) []byte { var b bytes.Buffer; e:=msgpack.NewEncoder(&b); e.EncodeArrayLen(len(ls)); for i:=range ls { l:=&ls[i]; s:=func(k int,xs ...string){ e.EncodeArrayLen(len(xs)+1); e.EncodeInt(int64(k)); for _,x:=range xs {e.EncodeString(x)}}
 switch { case l.Group!=""||l.Apart!="": j,_:=json.Marshal(l); s(5,string(j)); case l.Name!="": s(4,l.Unit,l.Rel,l.Name,l.file)
 case l.Hole!="": s(2,l.Unit,l.Rel,l.From,l.FromAmong,l.To,l.Among,l.Hole); case l.Read: s(3,l.Unit,l.Rel,l.Reader); default: s(1,l.Unit,l.Rel,l.From,l.To,l.At)} }; return b.Bytes() }

func lite(ls []L, f string) { os.Remove(f); d,e:=sql.Open("sqlite",f); ck(e); defer d.Close()
 _,e=d.Exec(`pragma journal_mode=off; pragma synchronous=off; create table s(id integer primary key,t text not null); create table r(k int,a int,b int,c int,d int,e int,f int)`); ck(e)
 tx,_:=d.Begin(); is,_:=tx.Prepare("insert into s values(?,?)"); ir,_:=tx.Prepare("insert into r values(?,?,?,?,?,?,?)"); ids:=map[string]int{}
 id:=func(s string)int{ i,ok:=ids[s]; if !ok {i=len(ids)+1; ids[s]=i; _,e:=is.Exec(i,s); ck(e)}; return i}
 side:=func(n,g string)int{ if n!="" {return id(n)*4+1}; if g!="" {return id(g)*4+2}; return 0 }
 for i:=range ls { l:=&ls[i]; var x [7]any; for i:=range x {x[i]=0}; p:=func(v ...any){copy(x[:],v)}
 switch { case l.Group!=""||l.Apart!="": j,_:=json.Marshal(l); p(5,id(string(j))); case l.Name!="": f:=0; if l.file!="" {f=id(l.file)}; p(4,id(l.Unit),id(l.Rel),id(l.Name),f)
 case l.Hole!="": p(2,id(l.Unit),id(l.Rel),side(l.From,l.FromAmong),side(l.To,l.Among),id(l.Hole)); case l.Read: p(3,id(l.Unit),id(l.Rel),id(l.Reader)); default: p(1,id(l.Unit),id(l.Rel),id(l.From),id(l.To),id(l.path),l.line)}
 _,e:=ir.Exec(x[:]...); ck(e) }; ck(tx.Commit()) }
func ck(e error){ if e!=nil {panic(e)} }
func folder(n string) string { i:=strings.LastIndexByte(n,'/')+1; if j:=strings.IndexByte(n[i:],'.'); j>=0 {return n[:i+j]}; return n }

func main(){ in,out:=os.Args[1],os.Args[2]; f,_:=os.Open(in); sc:=bufio.NewScanner(f); sc.Buffer(make([]byte,1<<20),1<<28); var ls []L
 for sc.Scan(){ var l L; ck(json.Unmarshal(sc.Bytes(),&l)); if len(l.In)>0 { if l.In[0]=='[' {json.Unmarshal(l.In,&l.files)} else {json.Unmarshal(l.In,&l.file)} }; l.path,l.line=split(l.At); ls=append(ls,l) }
 ck(sc.Err()); runs:=3; if len(os.Args)>3 {runs,_=strconv.Atoi(os.Args[3])}
 t:=func(name string, g func()[]byte){ var ts []float64; var b []byte; for range runs { a:=time.Now(); b=g(); if b!=nil {ck(os.WriteFile(out+"."+name,b,0644))}; ts=append(ts,time.Since(a).Seconds())}; sort.Float64s(ts); st,_:=os.Stat(out+"."+name); fmt.Printf("%s\t%d\t%.3f (%.3f-%.3f)\n",name,st.Size(),ts[len(ts)/2],ts[0],ts[len(ts)-1]) }
 js:=func()[]byte{ var b bytes.Buffer; e:=json.NewEncoder(&b); e.SetEscapeHTML(false); for i:=range ls {ck(e.Encode(&ls[i]))}; return b.Bytes() }
 gz:=func(x []byte)[]byte{ var b bytes.Buffer; w,_:=gzip.NewWriterLevel(&b,1); w.Write(x); w.Close(); return b.Bytes() }
 t("jsonl",js); t("jsonl.gz",func()[]byte{return gz(js())}); t("mtf",func()[]byte{return table(ls,nil)}); t("mtf.gz",func()[]byte{return gz(table(ls,nil))}); t("fix",func()[]byte{return fixed(ls)}); t("msgpack",func()[]byte{return pack(ls)}); t("sqlite",func()[]byte{lite(ls,out+".sqlite");return nil})
 // parts
 cut:=map[string][]L{}; for _,l:=range ls { k:="-"; if l.From!="" {k=folder(l.From)} else if l.Name!="" {k=folder(l.Name)}; if strings.Contains(in,".ts.") && k!="-" { k=path.Dir(k) }; k="p_"+strings.ReplaceAll(k,"/","_"); if len(k)>200 {k=k[:200]}; cut[k]=append(cut[k],l) }
 for _,d:=range []string{"own","shared"} { a:=time.Now(); dir:=out+".parts-"+d; os.RemoveAll(dir); ck(os.MkdirAll(dir,0755)); sum,disk:=0,0; var sh *W; if d=="shared" {sh=&W{ids:map[string]uint64{}}}
  for k,x:=range cut { b:=table(x,sh); if sh!=nil {b=append([]byte("MTP\x01........"),append(binary.AppendUvarint(nil,uint64(len(x))),b...)...)}; sum+=len(b); disk+=(len(b)+4095)/4096*4096; ck(os.WriteFile(dir+"/"+k,b,0644)) }
  if sh!=nil { var h []byte; h=append(h,"MTS\x01........"...); h=binary.AppendUvarint(h,uint64(len(sh.tab))); for _,s:=range sh.tab {h=binary.AppendUvarint(h,uint64(len(s)));h=append(h,s...)}; sum+=len(h); disk+=(len(h)+4095)/4096*4096; ck(os.WriteFile(dir+"/!names",h,0644)) }
  fmt.Printf("parts-%s\t%d\t%.3f\tfiles %d, on disk in blocks %d\n",d,sum,time.Since(a).Seconds(),len(cut),disk) } }
