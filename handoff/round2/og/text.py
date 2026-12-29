import json,subprocess,statistics as st,time,os
O='/tmp/claude-0/s/454364024775/scratchpad/out2/og/'; os.chdir('/tmp/claude-0/s/454364024775/scratchpad/w/og')
R=json.load(open(O+'runs.json'))
for lang in 'go','ts':
    b=[];gt=[]
    for r in R:
        if r['lang']!=lang: continue
        p=subprocess.run(['cli/.lake/build/bin/mitos','uses',r['full'],'--use','grpc','--in','cli/readers/'+lang],capture_output=True); b.append(len(p.stdout))
        t=time.time(); subprocess.run(['grep','-rnw','--',r['name'].split('.')[-1],'cli/readers/'+lang],capture_output=True); gt.append(time.time()-t)
    print(lang,'text --in bytes median',st.median(b),'sum',sum(b),'grep s median',round(st.median(gt),4))
