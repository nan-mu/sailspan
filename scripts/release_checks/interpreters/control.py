import json,gzip,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
out=Path(__file__).resolve().parent/'run'
def run(control,n):
 pair=json.loads((out/(n+'-ebpf.pair.json')).read_text())
 cert=json.loads((out/pair['ranked_certificate']).read_text())
 if control=='stride-wrap':
  inv=cert['cuts']['1552']['invariant']
  term=next(x['eq'][1]['mul'] for x in inv if x.get('eq',[None])[0]=={'stack':{'offset':928,'width':8}})
  assert term[0]=={'constant':8}
  term[0]={'constant':(1<<63)+8}
 if control=='lex-flat':
  for cut in cert['cuts'].values():cut['rank']=[{'constant':0} for _ in cut['rank']]
 if control=='cut-hole':
  del cert['cuts']['1704']
 (out/(control+'.cert.json')).write_text(json.dumps(cert))
 pair['ranked_certificate']=control+'.cert.json'
 p=out/(control+'.pair.json');p.write_text(json.dumps(pair))
 raw=subprocess.check_output(['target/debug/sailspan','verify',p]); (out/(control+'.json.gz')).write_bytes(gzip.compress(raw,mtime=0))
 d=json.loads(raw); print(control,d['result']['verdict'],d['termination']['left'],d['termination']['right'],flush=True)
 assert d['result']['verdict']=='undecided' and all('unavailable' in d['termination'][s] for s in ['left','right'])
with ThreadPoolExecutor(max_workers=2) as pool:list(pool.map(lambda x:run(*x),[('stride-wrap','matmul'),('lex-flat','copy'),('cut-hole','bsort')]))
