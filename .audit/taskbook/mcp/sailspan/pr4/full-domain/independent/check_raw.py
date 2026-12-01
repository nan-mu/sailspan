"""Run the eight archived mapless EXB2 witnesses with LLVM decoding and integer RV32 semantics."""
import collections
import gzip
import json
import operator
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path('scripts').resolve()))
from exb2_concrete import CASES, build_interpreter

def rv32(package, packet):
    raw = (package / 'images/llvm-aot.bin').read_bytes()
    obj, = (package / 'objects').glob('*_rv32.o')
    asm = subprocess.check_output(['llvm-objdump', '-d', '-M', 'no-aliases', obj], text=True)
    inst = {}
    for pc, word, op, args in re.findall(r'^\s*([0-9a-f]+): ([0-9a-f]+)\s+([\w.]+)\s+([^\n]+)', asm, re.M):
        pc, width = int(pc, 16), len(word)//2
        assert raw[pc:pc+width] == int(word, 16).to_bytes(width, 'little')
        inst[pc] = width, op.removeprefix('c.'), args.split(' <')[0].split(', ')
    ctx, packet_base, stack, sentinel = 8192, 131072, 16384, 0xfffffffe
    reg = collections.defaultdict(int, a0=ctx, sp=stack, ra=0xffffffff)
    mask = 0xffffffff
    memory = bytearray(packet_base + len(packet))
    memory[packet_base:] = packet
    struct.pack_into('<II', memory, ctx, packet_base, len(memory))
    writes = []
    pc = 0
    alu = {'add': operator.add, 'addi': operator.add, 'sub': operator.sub,
           'or': operator.or_, 'xor': operator.xor, 'xori': operator.xor,
           'and': operator.and_, 'andi': operator.and_, 'mul': operator.mul,
           'sltu': operator.lt, 'sltiu': operator.lt,
           'sll': lambda a,b: a << (b&31), 'slli': lambda a,b: a << (b&31),
           'srl': lambda a,b: a >> (b&31), 'srli': lambda a,b: a >> (b&31),
           'divu': lambda a,b: a//b if b else mask, 'remu': lambda a,b: a%b if b else a}
    for _ in range(100000):
        width, op, args = inst[pc]
        dst = args[0]
        following = pc+width
        def value(x):
            return int(x, 0)&mask if x.startswith(('-', '0')) else reg[x]
        if op in ('lui','li','mv'):
            reg[dst] = value(args[1]) << (12 if op=='lui' else 0)
        elif op in ('addi16sp','addi4spn') or op in alu:
            left, right = args[-2:]
            reg[dst] = alu.get(op,operator.add)(value(left),value(right))
        elif op in ('lw','lwsp','lbu','swsp','sb'):
            imm, base = re.fullmatch(r'(-?0x[0-9a-f]+)\((\w+)\)', args[1]).groups()
            addr = (reg[base]+int(imm,0))&mask
            n = 1 if op in ('sb','lbu') else 4
            assert (ctx<=addr<=ctx+16-n or stack-1024<=addr<=stack-n or packet_base<=addr<=len(memory)-n)
            if op.startswith('s'):
                val = reg[dst]&((1<<(8*n))-1)
                memory[addr:addr+n] = val.to_bytes(n,'little')
                if addr>=packet_base: writes.append((pc,addr-packet_base,n,val))
            else: reg[dst]=int.from_bytes(memory[addr:addr+n],'little')
        elif op in ('beq','bne','bltu','bgeu','beqz','bnez','j','jr'):
            if op=='jr':
                assert dst=='ra' and (reg[dst]&~1)==sentinel
                return writes,reg['a0'],memory[packet_base:]
            if op=='j': following=value(dst)
            else:
                rhs=0 if op.endswith('z') else value(args[1])
                pred={'beq':operator.eq,'beqz':operator.eq,'bne':operator.ne,'bnez':operator.ne,'bltu':operator.lt,'bgeu':operator.ge}[op]
                if pred(reg[dst],rhs): following=value(args[-1])
        else: raise ValueError(op)
        reg[dst] &= mask
        assert reg['zero']==0
        pc=following
    raise RuntimeError('missing return')

def run():
    p=Path(sys.argv[1])
    archive=Path('.audit/taskbook/mcp/sailspan/pr4/full-domain/reports')
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        build_interpreter(Path(sys.argv[2]), tmp)
        for name in CASES:
            row=json.load(gzip.open(archive/(name+'-llvm-aot.json.gz')))['result']['counterexample']
            packet=bytes(int(row['input'][f'packet_{i}'][2:],16) for i in range(8258))
            package=p/'artifacts'/name
            (tmp/'input').write_bytes(packet)
            lines=subprocess.check_output([tmp/'interpreter',package/'images/ebpf.bin',tmp/'input',tmp/'out'],text=True).splitlines()
            left=[tuple(map(int,line.split())) for line in lines[:-1]]
            right,action,end=rv32(package,packet)
            for side,actual,ret in [('left',left,int(lines[-1])),('right',right,action)]:
                expected=[]
                for e in row[side][:-1]:
                    assert e['kind']=='packet_write'
                    fields=e['fields']
                    values=tuple(int(fields[k][2:],16) for k in ('offset','width','value'))
                    expected.append((e['pc'],)+values if side=='right' else values)
                assert actual==expected and row[side][-1]['kind']=='finish'
                assert ret==int(next(iter(row[side][-1]['fields'].values()))[2:],16)
            assert (tmp/'out').read_bytes()==end
            print(name,len(left),len(right),left[0],right[0],action,flush=True)
if __name__=='__main__': run()
