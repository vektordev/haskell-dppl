import csv,sys
d,col,step=sys.argv[1],sys.argv[2],int(sys.argv[3])
tl=sys.argv[4] if len(sys.argv)>4 else d+'/timeline.log'
r=[x for x in csv.DictReader(open(d+'/samples.csv')) if x['nproc']]; t0=float(r[0]['t'])
ev=[l.rstrip('\n').split(' ',2) for l in open(tl,errors='replace')]
top=0;last=-99
for x in r:
    v=int(x[col]); t=float(x['t'])
    if v>top+step and t0<t:
        live=set()
        for p in ev:
            if len(p)<3 or p[0] not in 'SE' or float(p[1])>t: continue
            live.add(p[2]) if p[0]=='S' else live.discard(p[2])
        print(round(t-t0),top,'->',v,[k[6:95] for k in live]); 
    top=max(top,v)
