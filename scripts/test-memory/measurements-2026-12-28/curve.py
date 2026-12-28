import csv,sys
r=list(csv.DictReader(open(sys.argv[1]+'/samples.csv')));r=[x for x in r if x['nproc'] is not None]
w=float(sys.argv[2]) if len(sys.argv)>2 else 120
t0=float(r[0]['t']);b={}
for x in r:
    k=int((float(x['t'])-t0)//w)
    if k not in b or int(x['anon_mb'])>int(b[k]['anon_mb']): b[k]=x
print('+s   anon  hs   py   jl  other cache')
for k,x in sorted(b.items()): print(int(k*w),x['anon_mb'],x['hs_mb'],x['python_mb'],x['julia_mb'],x['other_mb'],x['cache_mb'])
