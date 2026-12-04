import json, csv, sys, shutil, gzip, subprocess, hashlib
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
root=Path.cwd()
sys.path.insert(0,str(root/'scripts'))
import release_matrix as m
base=Path(__file__).resolve().parent
out=base/'run'
archive=Path(sys.argv[2]) if len(sys.argv)>2 else Path('/Volumes/SSD/.t3/worktrees/sailspan/agent-pr4-xdp-equivalen-670f7377e73d6f02/.work/all-v013')
names='bsort copy fletcher32 log2 matmul noop prime strcmp'.split()
if sys.argv[1]=='prepare':
 out.mkdir()
 shutil.copy(root/'model/xdp.ir',out)
 for file,size,sha,_ in csv.reader(m.ASSETS.open(),delimiter='\t'):
  n=Path(file).stem
  if n in names:
   inv,pairs=m.prepare(archive/file,int(size),sha.split(':')[1],out)
   m.write_json(out/(n+'.inventory.json'),inv)
   pair=json.loads((out/(n+'-ebpf.pair.json')).read_text())
   assert pair['contract']=={'max_packet_length':8258}
   b=(out/pair['right']['program']).read_bytes()
   cert=json.loads((out/pair['ranked_certificate']).read_text()) if 'ranked_certificate' in pair else {}
   pcs=list(map(int,cert['cuts'])) if cert else [pair['loop_invariant']['header_pc']]
   print(n,sha,hashlib.sha256(b).hexdigest(),[(pc,b[pc:pc+8].hex()) for pc in pcs],flush=True)
elif sys.argv[1]=='verify':
 def run(n):
  pair=out/(n+'-ebpf.pair.json')
  binary=root/'target/debug/sailspan'
  data=subprocess.check_output([binary,'verify',pair]); (out/(n+'.json.gz')).write_bytes(gzip.compress(data,mtime=0)); d=json.loads(data)
  print(n,d['result']['verdict'],flush=True)
  queries=[]
  def scan(t,path=''):
   if isinstance(t,dict):
    if 'smtlib' in t and 'result' in t: queries.append((path,t))
    else:
     for k,v in t.items():scan(v,path+'/'+k)
   elif isinstance(t,list):
    for k,v in enumerate(t):scan(v,path+'/'+str(k))
  scan(d)
  with (out/(n+'.z3.tsv')).open('w',1) as f:
   for p,q in queries:
    sol=subprocess.run(['z3','-in','-smt2'],input=q['smtlib'],capture_output=True,text=True,check=True)
    print(p,q['purpose'],hashlib.sha256(q['smtlib'].encode()).hexdigest(),sol.stdout.strip(),sep='\t',file=f)
    assert sol.stdout.splitlines()[0]==q['result'].splitlines()[0],(p,q['purpose'],sol.stdout)
  print(n,len(queries),'replayed',flush=True)
 with ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(run,names))
