"""In the degree-16 marked family, reuse a refuted formula at all
of its valid Z sizes when its two inputs coincide byte for byte.
A repeated stream digest alone is not used as the equality check.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import argparse
from sourceAudit import variable,run
from replayLive import records
from evidence59 import archive,logs

bin=Path('../Lean/.lake/build/bin')
tags=['S','S+','E','E+']

def fold(exe=bin/'sourcecheck'):
    seen={}
    for (b,m),t,a,data,D in variable('nm',exe):
        i=int(data.split(maxsplit=1)[0])
        assert t==6 and a==int(b.endswith('+'))
        if m!='n59':
            yield [(b,m,i)],data,D
            continue
        assert data.endswith(b'0\n')
        # Look up only the exact input (including the terminal zero).
        if data not in seen:seen[data]=([],[])
        cases,coords=seen[data]
        cases.append((b,m,i));coords.extend(D)
    for data,(cases,coords) in seen.items():
        if len(cases)>1:
            (b,m,i),(u,g,j)=cases
            assert u==b+'+' and i==j and m==g
        assert len(set(coords))==len(coords)
        yield cases,data,coords

def unique(files):
    raw=[v for b in tags for v in records(b,files[b])]
    metadata={v[:3]:v for v in raw}
    assert len(raw)==len(metadata)==3192
    for cases,data,coords in fold():
        master,*other=[metadata.pop(k)for k in cases]
        orig=data[:-2]if master[1]=='n59'else data
        assert sha256(orig).hexdigest()==master[3]
        for v in other:assert v[1:]==master[1:]
        yield master,cases,data,coords
    assert not metadata

def check(target,exe):
    n=Counter();seen=Counter()
    files={b:archive(logs[b])for b in tags}
    def stream():
        with target.open('x')as f:
            for master,cases,data,D in unique(files):
                b,m,i,h,z,p=master
                seen[len(cases)]+=1
                n['bytes']+=z;n['adds']+=p;n['keys']+=len(D)
                n['savedbytes']+=z*(len(cases)-1);n['savedadds']+=p*(len(cases)-1)
                zs=[int(u.split()[3])for u in D]
                assert len(zs)==len(set(zs))
                print(','.join(q[0]for q in cases),m,i,h,','.join(map(str,sorted(zs))),z,p,file=f)
                yield (b,m),6,0,data,D
    run(stream(),bin/'sourcecheck',False,exe,'nm')
    assert n['keys']==8260 and sum(k*v for k,v in seen.items())==3192
    print('PASS bytewise merged',sum(seen.values()),'multiplicities',dict(sorted(seen.items())),dict(n))

if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('--exe',type=Path,default=bin/'ledgercheck')
    a=p.parse_args()
    check(a.out,a.exe)
