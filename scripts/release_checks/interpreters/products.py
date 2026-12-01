# Solve whether any product in a supplied cut can exceed an unsigned 32-bit word.
from pathlib import Path
import json,subprocess
out=Path(__file__).resolve().parent
for f in sorted((out/'run').glob('*-ranked.json')):
 for pc,cut in json.loads(f.read_text())['cuts'].items():
  decl={};products=set()
  def term(t):
   if isinstance(t,str): k,v=t,0
   else: k,v=next(iter(t.items()))
   if k=='constant':return f'(_ bv{v} 64)'
   if k in ['register','low32','length','stack']:
    name='length' if k=='length' else ('r'+str(v) if k!='stack' else 'stack'+str(v['offset'])+'x'+str(v['width']))
    width=64 if k!='stack' else 8*v['width']
    decl[name]=width
    if k=='low32':return f'((_ zero_extend 32) ((_ extract 31 0) {name}))'
    if width!=64:return f'((_ zero_extend {64-width}) {name})'
    return name
   a,b=map(term,v)
   if k=='mul':products.add(f'(bvugt (bvmul ((_ zero_extend 64) {a}) ((_ zero_extend 64) {b})) (_ bv4294967295 128))')
   op={'add':'bvadd','sub':'bvsub','mul':'bvmul','eq':'=','lt':'bvult','le':'bvule'}[k]
   return f'({op} {a} {b})'
  cond=[term(t) for t in cut['invariant']]
  list(map(term,cut['rank']))
  if not products:continue
  smt='(set-logic QF_BV)\n'+'\n'.join(f'(declare-const {n} (_ BitVec {w}))' for n,w in decl.items())+'\n'+'\n'.join(f'(assert {s})' for s in cond)+'\n(check-sat)\n(assert (or '+' '.join(sorted(products))+'))\n(check-sat)\n'
  fsm=out/f'{f.stem}-{pc}.smt2';fsm.write_text(smt)
  r=subprocess.check_output(['z3',fsm],text=True).splitlines()
  print(f.stem,pc,len(products),r,flush=True);assert r==['sat','unsat']
