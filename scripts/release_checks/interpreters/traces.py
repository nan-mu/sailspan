from pathlib import Path
import gzip,struct,sys,subprocess,json
sys.path.insert(0,str(Path.cwd()/'scripts'))
import exb2_concrete as c
out=Path(__file__).resolve().parent
oracle=out/'oracle';oracle.mkdir(exist_ok=True)
c.build_interpreter('/Volumes/SSD/bs/libbpf-mcu',oracle)
src=oracle/'bpf_vm.rs';text=src.read_text()
src.write_text(text.replace('let insn = insns[pc];','eprintln!("{}", pc * 8);\n        let insn = insns[pc];',1))
subprocess.run(['rustc','--edition=2024','-O','-A','dead_code',oracle/'main.rs','-o',oracle/'traced'],check=True)
for name,case in c.CASES.items():
 cases={'two-round':c.request(case),'short':c.request(case)[:-1],'bad-header':bytes(8258)}
 if name=='log2':
  b=bytearray(c.request((2,3,24,0)));struct.pack_into('<I',b,20,1);struct.pack_into('<6I',b,64,0,0,1,1,0xffffffff,0xffffffff);cases['wide']=bytes(b)
 if name=='prime':cases['more-divisors']=c.request((1,97,0,0))
 if name=='strcmp':
  for key,s in [('equal',b'abc\0abc\0'),('first',b'zbc\0abc\0')]:
   b=bytearray(cases['two-round']);b[64:72]=s;cases[key]=bytes(b)
 if name=='bsort':
  for key,items in [('sorted',[1,2,3]),('reverse',[3,2,1])]:
   b=bytearray(cases['two-round']);struct.pack_into('<3I',b,64,*items);cases[key]=bytes(b)
 alltr={}
 for k,p in cases.items():
  (oracle/'pkt.bin').write_bytes(p)
  r=subprocess.run([oracle/'traced',out/'run/artifacts'/name/'images/ebpf.bin',oracle/'pkt.bin',oracle/'final.bin'],capture_output=True,text=True,check=True)
  pc=list(map(int,r.stderr.splitlines()))
  if k not in ('short','bad-header'):
   assert r.stdout.splitlines()[-1]=='2' and struct.unpack_from('<II',(oracle/'final.bin').read_bytes(),36)==(0,2),(name,k)
  alltr[k]={'pcs':pc,'stdout':r.stdout,'input_sha256':c.digest(p)}
 (out/(name+'.traces.json.gz')).write_bytes(gzip.compress(json.dumps(alltr).encode(),mtime=0))
 print(name,[(k,len(t['pcs'])) for k,t in alltr.items()],flush=True)
