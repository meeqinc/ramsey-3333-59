"""Verify colour-labelled three-colour K14 prototypes, then allow permutations of colours."""
from pathlib import Path
from generate import extend
from itertools import permutations,combinations
from collections import Counter,defaultdict
from functools import lru_cache
from subprocess import run,Popen,PIPE
from tempfile import TemporaryDirectory

def matrix(s):
    t=[[3]*14 for i in range(14)];pos=0
    for i in range(14):
        for j in range(i):t[i][j]=t[j][i]=int(s[pos]);pos+=1
    return tuple(map(tuple,t))

def signature(K):
    deg=[tuple(row.count(i)for i in range(3))for row in K]
    return tuple(sorted(tuple(sorted(zip(r,deg)))for r in K))
def moved(K,p):
    return tuple(tuple(p[i]for i in row)for row in K)
def validate(rows):
    db=defaultdict(list)
    T=[]
    for a in rows.splitlines():
        e,x,y,z,w=a.split()
        k=matrix(w);assert len(w)==91
        for i,j,t in combinations(range(14),3):assert not k[i][j]==k[i][t]==k[j][t]
        key=signature(k)
        assert all(next(extend(k,T[j]),None)is None for j in db[key])
        db[key].append(len(T));T.append(k)
    done=set();hist=Counter()
    for i,k in enumerate(T):
        if i in done:continue
        orbit=set()
        for p in permutations(range(3)):
            l=moved(k,p+(3,))
            candidates=[j for j in db[signature(l)]if next(extend(l,T[j]),None)is not None]
            assert len(candidates)==1
            orbit.add(candidates[0])
        assert i in orbit and not done&orbit
        done.update(orbit);hist[len(orbit)]+=1
    assert done==set(range(len(T)))
    print('colour-labelled',len(T),'colour-permuted',sum(hist.values()),'orbit sizes',sorted(hist.items()))
    print('extensions histogram',sorted(Counter(int(z.split()[0])for z in rows.splitlines()).items()))
def generate():
    with TemporaryDirectory()as d:
        for stem in ('template14','classify14'):
            run(['clang++','-std=c++17','-O3','-Wall',stem+'.cpp','-o',d+'/'+stem],check=True)
        with Popen([d+'/template14','rows'],stdout=PIPE,stderr=PIPE)as p:
            a=run([d+'/classify14'],stdin=p.stdout,stdout=PIPE,check=True)
            assert p.stderr.read()==Path('検査記録/14正規化.txt').read_bytes() and p.wait()==0
            assert a.stdout==Path('検査記録/14原型.txt').read_bytes()
        rows=[]
        for z in a.stdout.decode().splitlines():
            ex,_,_,_,s=z.split()
            for p in permutations('012'):
                rows.append(ex+' '+s.translate(str.maketrans('012',''.join(p)))+'\n')
        b=run([d+'/classify14'],input=''.join(rows),text=True,stdout=PIPE,check=True)
        assert b.stdout==Path('検査記録/14色名固定.txt').read_text()
        return b.stdout
if __name__=='__main__':
    assert __debug__
    import sys
    rows=generate()if '--regen'in sys.argv else Path('検査記録/14色名固定.txt').read_text()
    validate(rows)
