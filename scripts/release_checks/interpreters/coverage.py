from pathlib import Path
import gzip,json,struct,hashlib,math
base=Path(__file__).resolve().parent
out=base/'run'
for path in sorted(out.glob('*-ebpf.pair.json')):
 n=path.name.split('-')[0];p=json.loads(path.read_text());d=json.load(gzip.open(out/(n+'.json.gz')))
 b=(out/p['right']['program']).read_bytes()
 legal={};i=0
 while i<len(b):
  op,regs,off,imm=struct.unpack_from('<BBhi',b,i)
  nxt=i+(16 if op==24 else 8)
  dest=i+8+8*off
  if op==149:succ=[]
  elif op==5:succ=[dest]
  elif op&7 in (5,6):
   assert op>>4 not in (0,8,9),op
   succ=[nxt,dest]
  else:succ=[nxt]
  legal[i]=set(succ);i=nxt
 l,r=[d['termination'][s]['established'] for s in ['left','right']]
 assert all(l[k]==r[k] for k in l if k!='queries')
 for side in ['left','right']:
  for key in ('program','layout','model'):
   if key in p[side]:assert hashlib.sha256((out/p[side][key]).read_bytes()).hexdigest()==d[side][key+'_sha256']
 assert d['equal_step']['established']=={'entry_pc':0,'instructions':len(legal)}
 assert d['result']['verdict']=='equivalent' and not d['result']['obligations']
 assert d['contract']=={'min_packet_length':0,'max_packet_length':8258,'fixed_bytes':{},'fixed_inputs':{},'map':None,'parameters':{}}
 assert l['modeled_packet_prefix']==8258 and l['logical_packet_capacity']==8258
 pcs=set(l['modeled_pcs']);edges={tuple(e) for e in l['modeled_edges']}
 assert all(v in legal[u] and u in pcs and v in pcs for u,v in edges)
 assert pcs=={0}|{v for u,v in edges}
 for u in pcs:assert (not legal[u])==(not any(x==u for x,y in edges))
 traces=json.load(gzip.open(base/(n+'.traces.json.gz')))
 dynamic={e for t in traces.values() for e in zip(t['pcs'],t['pcs'][1:])}
 assert dynamic<=edges,dynamic-edges
 cuts=set(map(int,l['cut_segments'])) if 'cut_segments' in l else {p['loop_invariant']['header_pc']}
 dynpcs={x for t in traces.values() for x in t['pcs']};assert cuts<=dynpcs,(n,cuts-dynpcs)
 if 'ranked_certificate' in p:
  bounds=json.loads((out/p['ranked_certificate']).read_text())['rank_bounds']
  seg=lambda v:max(v['max_finish_steps'],v['max_cut_steps'])
  assert seg(l['entry_segment'])+math.prod(x+1 for x in bounds)*max(map(seg,l['cut_segments'].values()))==int(l['max_machine_steps'])
 ind=[q for s in ['left','right'] for q in d['termination'][s]['established']['queries']]
 assert all(q['result']=='unsat' for q in ind) and [q['result'] for q in d['result']['queries']]==['sat']
 print(n,len(legal),len(pcs),len(edges),len(dynamic),len(cuts),len(ind),1,l['max_machine_steps'],flush=True)
