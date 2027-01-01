"""Literal-for-literal comparison between Lean and the production
C++ CNF generators. No refutations are consumed by this program.
Use python3 -B compareFormula.py nm x 5 p 4 for the final lists.
For an incomplete snapshot of p/4, add --snapshot SNAPSHOT.
The checksums bind the inputs and record the ordered streams; the
comparisons themselves are made on the original bytes.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,run,PIPE
from shutil import copyfile
from contextlib import ExitStack,redirect_stdout
from hashlib import sha256
from collections import Counter
from zipfile import ZipFile
from array import array
import json,sys,argparse,io
from evidence59 import archive,logs
from contactRecord import Atlas
from cut59record import export,inputs

engines=['live','choice','direct59']
def compile_cpp(d):
    copyfile('graph.hpp',d/'graph.hpp')
    copyfile('collectFormula.hpp',d/'live.hpp')
    for eng in engines:
        name=eng+'.cpp'
        copyfile(name,d/name)
        run(['clang++','-std=c++17','-O3','-I/opt/homebrew/include',d/name,'-o',d/eng],check=True)

def samples(tag,d,spec):
    if tag=='p':
        if spec: f=d/'contacts-partial.txt'
        else:
            from contactAtlas import generate
            (d/'contacts.dat').write_bytes(b''.join(generate()))
            f=archive('一色十六の排除.tsv')
        A=Atlas(d/'contacts.dat',True)
        for line in f.read_text().splitlines():
            k,w,i,c,z,p,e,n,h=line.split()
            data=A.data(int(k),int(w),int(i))
            assert sha256(data).hexdigest()==h
            yield ('p',k,w),i,'direct59',data
        return
    for b in (['S','S+','E','E+'] if tag=='nm' else [tag.upper()]):
        f=archive(logs[b])
        if b=='4' and spec:
            f=d/'four'
            with redirect_stdout(io.StringIO()):
                export('4',[m+'='+str(d/(name+'.tsv'))for m,L in spec['4'].items()for name in L],f,True)
        for line in f.read_text().splitlines():
            fam,m,j,i,c,z,p,h=line.split()
            assert fam==b
            engine,data=inputs(b,m,int(i))
            assert sha256(data).hexdigest()==h
            yield (b,m),i,engine,data

def receive(p):
    header=p.stdout.read(4)
    assert len(header)==4,('truncated header',p.args)
    n=int.from_bytes(header,'little')
    assert 0<n<16_000_000 and n%4==0,n
    b=p.stdout.read(n)
    assert len(b)==n
    return b

def check(s,cpp,lean,smoke,tag):
    seen=Counter()
    ident=sha256()
    clauses=lits=0
    for key,i,eng,data in s:
        if smoke and key in seen:continue
        c=cpp[eng]
        c.stdin.write(data)
        c.stdin.flush()
        a=receive(c)
        lean.stdin.write(f'{engines.index(eng)}\n'.encode()+data+(b'0\n' if eng=='live' else b''))
        lean.stdin.flush()
        b=receive(lean)
        if a!=b:
            A,B=array('I',a),array('I',b)
            k=next((k for k,(x,y) in enumerate(zip(A,B)) if x!=y),min(len(A),len(B)))
            raise AssertionError((key,i,eng,len(A),len(B),k,A[max(0,k-12):k+12],B[max(0,k-12):k+12]))
        assert a[-4:]==bytes(4)
        n=array('I',a).count(0)
        clauses+=n
        lits+=len(a)//4-n
        ident.update(len(data).to_bytes(4,'little'))
        ident.update(data)
        ident.update(len(a).to_bytes(4,'little'))
        ident.update(a)
        seen[key]+=1
        if seen.total()%500==0:print('compared',tag,seen.total(),clauses,lits,file=sys.stderr,flush=True)
    assert seen
    print('PASS',tag,'sample'if smoke else 'selected',seen.total(),'inputs',clauses,'clauses',lits,'literals',sorted(seen.items()),'sha256',ident.hexdigest(),flush=True)

def main():
    assert __debug__ and sys.byteorder=='little' and array('I').itemsize==4
    p=argparse.ArgumentParser()
    p.add_argument('families',nargs='+',choices=['nm','x','5','p','4'])
    p.add_argument('--snapshot',type=Path)
    p.add_argument('--smoke',action='store_true')
    p.add_argument('--exe',type=Path,default=Path('../Lean/.lake/build/bin/formulacheck'))
    args=p.parse_args()
    with TemporaryDirectory()as temp,ExitStack()as stack:
        d=Path(temp)
        spec=None
        if args.snapshot:
            print('partial snapshot',args.snapshot,flush=True)
            with ZipFile(args.snapshot)as z:
                for name in z.namelist():
                    assert Path(name).name==name and name not in ('','.','..')
                    with (d/name).open('xb')as h:h.write(z.read(name))
            spec=json.loads((d/'encoding.json').read_text())
        compile_cpp(d)
        def launch(cmd):
            return stack.enter_context(Popen(cmd,stdin=PIPE,stdout=PIPE))
        cpp={eng:launch([d/eng,'1']+(['9']if eng=='direct59'else [])) for eng in engines}
        lean=launch([args.exe])
        for tag in args.families:
            check(samples(tag,d,spec),cpp,lean,args.smoke,tag)
        for proc in [lean,*cpp.values()]:
            proc.stdin.close()
            assert proc.stdout.read()==b'' and proc.wait()==0
if __name__=='__main__':main()
