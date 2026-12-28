#!/usr/bin/env python3
"""cgroup-v1 adaptation of test_memory.py's capped timeline run.
usage: cgrun.py --repo R --out DIR [--cap 11G] [--binary B] [--rts '..'] [-p PAT] [-- tasty args]
Samples every --interval s: memory.stat total_rss (anon), total_cache, usage, and RSS by
process kind (Haskell test binary / python / julia / other). Writes samples.csv, run.log, timeline.log,
head.txt (outcome, peaks, RTS -t figures). Renders with test_memory.py timeline --from
(timeline-samples.csv has its columns)."""
import argparse,os,re,subprocess,sys,time,csv
ap=argparse.ArgumentParser()
ap.add_argument('--repo',required=True);ap.add_argument('--out',required=True)
ap.add_argument('--cap',default='11G');ap.add_argument('--binary');ap.add_argument('--rts',default='')
ap.add_argument('-p',dest='pat');ap.add_argument('--interval',type=float,default=0.5)
ap.add_argument('--timeout',type=float,default=7000)
ap.add_argument('--stack-test',action='store_true',help='run `stack test` (all suites) instead of the main binary')
ap.add_argument('tasty',nargs='*')
a=ap.parse_args()
os.makedirs(a.out,exist_ok=True)
sp=lambda w:subprocess.run(['stack','path',w],cwd=a.repo,capture_output=True,text=True,check=True).stdout.strip()
binp=a.binary or os.path.join(a.repo,sp('--dist-dir'),'build/haskell-dppl-test/haskell-dppl-test')
exe=os.path.join(sp('--local-install-root'),'bin')
root='/sys/fs/cgroup/memory/m%d'%os.getpid(); os.makedirs(root)
def w(f,v): open(os.path.join(root,f),'w').write(v)
w('memory.limit_in_bytes',a.cap)
def stat():
    d={}
    for l in open(root+'/memory.stat'):
        k,v=l.split(); d[k]=int(v)
    return d
env=dict(os.environ); env['PATH']=exe+':'+env['PATH']
tl=os.path.join(a.out,'timeline.log'); rts=os.path.join(a.out,'rts.txt')
for f in(tl,rts):
    if os.path.exists(f): os.remove(f)
env['NEST_TEST_TIMELINE']=tl
cmd=[binp]+(['-p',a.pat] if a.pat else [])+a.tasty+['+RTS','-t'+rts,'--machine-readable']+a.rts.split()+['-RTS']
if a.stack_test: cmd=['stack','test']
def pre(): open(root+'/cgroup.procs','w').write(str(os.getpid()))
log=open(os.path.join(a.out,'run.log'),'wb'); t0=time.time()
p=subprocess.Popen(cmd,cwd=a.repo,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=pre)
PG=os.sysconf('SC_PAGE_SIZE'); M=1<<20
def kinds():
    r={'hs':0,'python':0,'julia':0,'other':0,'nestir':0}; n=0
    try: pids=open(root+'/cgroup.procs').read().split()
    except OSError: return r,0
    for q in pids:
        try:
            c=open('/proc/%s/comm'%q).read().strip()
            s=open('/proc/%s/statm'%q).read().split(); m=(int(s[1])-int(s[2]))*PG
        except (OSError,IndexError): continue
        k='hs' if c.startswith('haskell-dppl-te') else 'nestir' if c.startswith('nest-ir-test') else 'python' if c.startswith('python') else 'julia' if 'julia' in c else 'other'
        r[k]+=m; n+=1
    return r,n
f=open(os.path.join(a.out,'samples.csv'),'w'); g=open(os.path.join(a.out,'timeline-samples.csv'),'w')
f.write('t,anon_mb,cache_mb,usage_mb,hs_mb,python_mb,julia_mb,other_mb,nestir_mb,nproc\n'); g.write('t,current_mb,anon_mb\n')
best=dict(a=0); pk={'hs':0,'python':0,'julia':0,'other':0,'nestir':0}; killed=False
while p.poll() is None:
    now=time.time()
    try: d=stat(); u=int(open(root+'/memory.usage_in_bytes').read())
    except OSError: continue
    k,n=kinds(); an=d['total_rss']
    for x in pk: pk[x]=max(pk[x],k[x])
    if an>best['a']: best=dict(a=an,t=now-t0,k=k,n=n)
    f.write('%.2f,%d,%d,%d,%d,%d,%d,%d,%d,%d\n'%(now,an/M,d['total_cache']/M,u/M,k['hs']/M,k['python']/M,k['julia']/M,k['other']/M,k['nestir']/M,n)); f.flush()
    g.write('%.2f,%d,%d\n'%(now,u/M,an/M)); g.flush()
    if now-t0>a.timeout: p.kill(); killed=True
    time.sleep(a.interval)
wall=time.time()-t0
oom=[l for l in open(root+'/memory.oom_control') if l.startswith('oom_kill ')]
mx=int(open(root+'/memory.max_usage_in_bytes').read())
r=dict(re.findall(r'\("([^"]+)", "([^"]*)"\)',open(rts).read())) if os.path.exists(rts) else {}
tail=open(os.path.join(a.out,'run.log'),errors='replace').read()[-4000:]
m=re.search(r'\d+ out of \d+ tests failed|All \d+ tests passed',tail)
h=['cmd: '+' '.join(cmd),'NEST env: '+str({k:v for k,v in env.items() if k.startswith('NEST_')}),
 'exit %s%s %s; %s'%(p.returncode,' (TIMEOUT)' if killed else '',m.group(0) if m else '',(oom or ['?'])[0].strip()),
 'wall %.0f s; anon peak %d MB at +%.0f s; max_usage (cache incl.) %d MB'%(wall,best['a']/M,best.get('t',0),mx/M),
 'at the anon peak, RSS by kind: %s (%d procs)'%({k:v//M for k,v in best.get('k',{}).items()},best.get('n',0)),
 'peak RSS by kind (each its own time): %s'%{k:v//M for k,v in pk.items()},
 'RTS: max residency %d MB, max mem in use %d MB, allocated %d GB, major GCs %s'%(int(r.get('max_bytes_used',0))/M,int(r.get('max_mem_in_use_bytes',0))/M,int(r.get('bytes allocated',0))>>30,r.get('num_byte_usage_samples','?'))]
open(os.path.join(a.out,'head.txt'),'w').write('\n'.join(h)+'\n'); open(os.path.join(a.out,'timeline-head.txt'),'w').write('\n'.join(h)+'\n')
print('\n'.join(h))
time.sleep(1)
for q in open(root+'/cgroup.procs').read().split(): print('left over:',q,open('/proc/%s/cmdline'%q).read().replace('\0',' ')[:200])
try: os.rmdir(root)
except OSError as e: print(e)
