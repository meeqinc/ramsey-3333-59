"""A self-describing manifest for the four ordered exclusions on 60 vertices.
Only recorded successes count. fast audit reconstructs every input and checks
case coverage. replay runs CaDiCaL and validates all new LRAT additions."""
from pathlib import Path
from collections import defaultdict,Counter
from hashlib import sha256
from functools import lru_cache
from flat16 import L,N,rep,cycles,greedy
from families60 import familyD
from batch import checked,make,solve_batch
from swap import allswaps
from cut60 import source
from fixW import package
from choices import problem
import tempfile,subprocess,argparse

@lru_cache(None)
def D():return list(familyD())
@lru_cache(None)
def revD():return allswaps(D())
def case(f,i):
    return min(i,revD()[i])if f=='D'else rep(i)
def classes(f):
    if f=='D':return {case('D',i)for i in range(len(D()))}
    assert f in ('S','E','X')
    def where(t):return 'X' if N(t[2])==15 else ('S'if N(t[0])==16 else'E')
    return {rep(i)for i,t in enumerate(L())if where(t)==f}
def inputs(f,mode,k):
    if f=='D':
        if mode=='proj59':
            from lower import payload
            return 'live',payload(k,D()[k],59)
        if mode in ('proj59cut','stable9cut'):
            return ('choice' if mode=='proj59cut' else 'direct59'),source(59,k,D()[k],'cutsortthird')
        if mode=='direct':return 'live',make(k,D()[k],'D')
        if mode in ('both','onlyD','third'):return 'choice',problem(k,D()[k],mode)
        if mode=='W':return 'choice',package(k//100,D()[k//100],'D',k%100)
        raise AssertionError(mode)
    if mode=='n59':return 'live',make(k,L()[k],'A')
    if mode=='W':
        assert f=='E'
        return 'choice',package(k//100,L()[k//100],'A',k%100)
    if f=='E':assert mode in ('sort','flatsortthird','sorttwothird')
    if f=='X':assert mode in ('sort','cutsortguard','sorttwothird','cutsortthirdguard')
    if f=='S':assert mode in ('sort','sorttwothird')
    return 'choice',source(60,k,L()[k],mode)
def export(f,files,out,partial=False):
    wanted=classes(f);todo=set(wanted);records={}
    split=defaultdict(dict);size=84 if f=='D'else 66
    for entry in files:
        mode,path=entry.split('=',1)
        for k,line in checked(Path(path)).items():
            i=k if mode!='W'else k//100
            j=case(f,i)
            if j not in todo:continue
            if mode=='W':
                assert k%100<size
                split[i][k]=line
                if len(split[i])<size:continue
                records[j]=[(mode,w)for kk,w in sorted(split[i].items())]
            else:records[j]=[(mode,line)]
            todo.remove(j)
    if f=='E':
        H=cycles(set(records));print('remaining E triples',len(H),sum(H.values()),'sufficient',list(greedy(H))[:25],flush=True)
        if not H:todo.clear()
    print('group',f,'recorded projections',len(records),'total',len(wanted),'missing',len(todo),sorted(todo)[:20],flush=True)
    if not partial:assert not todo
    with out.open('x')as file:
        for j,R in sorted(records.items()):
            for mode,v in R:
                k,flag,c,z,p,t,_=v.split()
                assert flag=='20'
                engine,data=inputs(f,mode,int(k))
                h=sha256(data).hexdigest()
                print(f,mode,j,k,c,z,p,h,file=file)
def validated(f,path,extra=True):
    have={};seen=set();splits=defaultdict(set)
    count=Counter();size,adds=0,0
    wanted=classes(f)
    for line in path.read_text().splitlines():
        family,mode,j,k,c,z,p,h=line.split()
        j,k,c,z,p=map(int,(j,k,c,z,p))
        assert f==family and (mode,k)not in seen and j in wanted and z>0 and p>0 and c>=0
        seen.add((mode,k));count[mode]+=1;size+=z;adds+=p
        i=k if mode!='W'else k//100
        assert case(f,i)==j
        if mode=='W':splits[i].add(k%100)
        engine,data=inputs(f,mode,k)
        assert sha256(data).hexdigest()==h
        assert int(data.split(maxsplit=1)[0])==k
        have[mode,k]=(engine,c,z,p)
    for i,S in splits.items():assert S==set(range(84 if f=='D'else 66))
    done={case(f,k if mode!='W'else k//100)for mode,k in have}
    if f=='E':
        hist=cycles(done,extra)
        assert not hist,(len(hist),list(greedy(hist))[:20])
    else:assert done==wanted
    print('PASS coverage and inputs',f,'projections',len(done),'of',len(wanted),'formulas',len(have),
        'bytes',size,'additions',adds,'modes',sorted(count.items()),flush=True)
    return have

def replay(f,path,have,jobs,only,where,factory=inputs):
    # Rebuild from the manifest, never relying on the saved proof statistics.
    repeat={(mode,k):v for (mode,k),v in have.items()if not only or k in only}
    if only:assert set(only)=={k for mode,k in repeat}
    with tempfile.TemporaryDirectory()as d,where.open('x')as out:
        for engine in {v[0]for v in repeat.values()}:
            exe=Path(d)/engine
            subprocess.run(['clang++','-O3','-std=c++17','-Wall','-I/opt/homebrew/include',engine+'.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
            for mode in sorted({m for (m,k),v in repeat.items()if v[0]==engine}):
                T={k:row for (m,k),row in repeat.items()if m==mode}
                rows=Path(d)/('out-'+mode)
                cap=max(row[1] for row in T.values())*2+1000000
                with rows.open('x')as fp:
                    cmd=[str(exe),str(cap)]
                    if engine=='direct59':
                        assert mode in ('stable9','stable9cut','stable9high') or (f=='4' and mode in {'star9w'+str(j) for j in range(5)})
                        cmd.append('9')
                    solve_batch(((k,factory(f,mode,k)[1])for k in T),cmd,jobs,fp)
                ok=checked(rows)
                assert set(ok)==set(T)
                same=0
                for k,line in sorted(ok.items()):
                    print(mode,line,file=out,flush=True)
                    same+=tuple(map(int,line.split()[2:5]))==T[k][1:]
                print('PASS replay',f,mode,len(T),'identical counts',same,flush=True)

def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('f',choices=['S','E','X','D'])
    p.add_argument('path',type=Path)
    p.add_argument('--from-logs',nargs='+')
    p.add_argument('--partial',action='store_true')
    p.add_argument('--replay',type=Path)
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--only',type=int,nargs='+')
    a=p.parse_args()
    if a.from_logs:export(a.f,a.from_logs,a.path,a.partial)
    if a.partial:return
    records=validated(a.f,a.path)
    if a.replay:replay(a.f,a.path,records,a.jobs,a.only,a.replay)
if __name__=='__main__':main()
