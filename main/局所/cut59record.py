"""Manifests for crossings at order 59. S,X include at least one full
receiver colour plus another high colour. E,B use two 15-point sets.
No claim about a single high receiver follows from these four families.
No record of an unsolved case is accepted."""
from cutrecords import L,N,rep,D,revD,checked,sha256,lru_cache,Path,Counter,replay
from swap import allswaps
from more59 import missing
from cut60 import source
from lower import payload
import argparse

@lru_cache(None)
def short():return list(missing())
@lru_cache(None)
def revshort():return allswaps(short())
def table(f):
    if f=='5':return D()
    if f=='4':return short()
    assert f in ('S','E','X','S+','E+')
    return L()
def name(f,k):
    if f=='5':return min(k,revD()[k])
    if f=='4':return min(k,revshort()[k])
    return rep(k)
@lru_cache(None)
def classes(f):
    if f in ('S+','E+'):return classes(f[:-1])
    T=table(f)
    if f in ('4','5'):return {name(f,k)for k in range(len(T))}
    def where(t):return 'X'if N(t[2])==15 else 'S'if N(t[0])==16 else 'E'
    return {rep(k)for k,t in enumerate(T)if where(t)==f}
def inputs(f,mode,k):
    t=table(f)[k]
    if mode=='n59':return 'live',payload(k,t,59)
    if f in ('S+','E+'):
        if mode=='stable9high':return 'direct59',source(59,k,t,'hightwo')
        assert mode=='hightwo'
        return 'choice',source(59,k,t,mode)
    if mode.startswith('star9w'):
        from fixedStars import makeCase
        assert f=='4' and mode in {'star9w'+str(i) for i in range(5)}
        return 'direct59',makeCase(k,t,int(mode[-1]))
    if mode in ('stable9','stable9cut'):
        from direct59 import source2
        if mode=='stable9':
            assert f=='4'
            return 'direct59',source2('four',k,t,'balz')
        assert f in ('X','5','4')
        return 'direct59',source2('five'if f=='5'else 'four'if f=='4'else 'A',k,t,'cutsortthird')
    if mode=='balanced':
        from balanced import payload59
        assert f=='4'
        return 'choice',payload59(k,t,'zw2')
    assert mode in ('cutsortthird','cutsort','sorttwothird','sort')
    return 'choice',source(59,k,t,mode)

def export(f,logs,file,partial):
    need=classes(f).copy();chosen=[]
    for pair in logs:
        mode,path=pair.split('=',1)
        for k,line in checked(Path(path)).items():
            j=name(f,k)
            if j not in need:continue
            need.remove(j)
            _,result,c,size,p,_,_=line.split();assert result=='20'
            h=sha256(inputs(f,mode,k)[1]).hexdigest()
            chosen.append((j,mode,k,c,size,p,h))
    print('remaining',len(need),'first',sorted(need)[:12],flush=True)
    if not partial:assert not need
    with file.open('x')as out:
        for j,mode,k,c,size,p,h in sorted(chosen):print(f,mode,j,k,c,size,p,h,file=out)
def validate(f,file):
    need=classes(f).copy();H={};counts=Counter();s=0;steps=0
    for row in file.read_text().splitlines():
        fam,mode,j,k,c,n,p,h=row.split()
        j,k,c,n,p=map(int,(j,k,c,n,p))
        assert f==fam and j in need and name(f,k)==j and min(n,p)>0 and c>=0
        need.remove(j)
        engine,buf=inputs(f,mode,k)
        assert sha256(buf).hexdigest()==h and int(buf.split(maxsplit=1)[0])==k
        H[mode,k]=engine,c,n,p
        counts[mode]+=1;s+=n;steps+=p
    assert not need
    print('PASS coverage and inputs',f,len(H),sorted(counts.items()),'bytes',s,'additions',steps,flush=True)
    return H
def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('f',choices=['S','E','X','4','5','S+','E+'])
    p.add_argument('path',type=Path)
    p.add_argument('--from-logs',nargs='+')
    p.add_argument('--partial',action='store_true')
    p.add_argument('--only',nargs='+',type=int)
    p.add_argument('--replay',type=Path)
    p.add_argument('--jobs',type=int,default=2)
    a=p.parse_args()
    if a.from_logs:export(a.f,a.from_logs,a.path,a.partial)
    if a.partial:return
    H=validate(a.f,a.path)
    if a.replay:
        replay(a.f,a.path,H,a.jobs,a.only,a.replay,inputs)
if __name__=='__main__':main()
