"""Smaller SAT encoding and solver heuristics for residual 59-vertex cases."""
from orderproof import gen
from balanced import base59,payload59
from orderly import entry
from cut60 import source
from lower import payload
from choices import pack
from batch import solve_batch,checked
from pathlib import Path
import subprocess,tempfile,argparse,random
from functools import lru_cache

def source2(k,i,t,mode):
    if mode=='n59':return payload(i,t,59)+pack([])
    if mode=='bal':return base59(i,t)+pack([])
    if mode.startswith('bal'):return payload59(i,t,mode[3:])
    if mode.startswith('ord'):return entry(i,t,k,mode[3:])
    return source(59,i,t,mode)
def solver(exe):
    subprocess.run(['clang++','-std=c++17','-Wall','-O3','-I/opt/homebrew/include','direct59.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('kind',choices=['four','five','A'])
    p.add_argument('mode')
    p.add_argument('flags',type=int)
    p.add_argument('out',type=Path)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--cap',type=int,default=720000)
    p.add_argument('--only',nargs='+',type=int,required=True)
    a=p.parse_args()
    L=gen(a.kind)
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as f:
        exe=Path(d)/'s'
        solver(exe)
        solve_batch(((i,source2(a.kind,i,L[i],a.mode))for i in a.only),[str(exe),str(a.cap),str(a.flags)],a.jobs,f)
    print('verified',len(checked(a.out)),'of',len(a.only))
