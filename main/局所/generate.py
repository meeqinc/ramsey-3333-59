from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
from itertools import permutations
p=Path('template15.cpp')
def gen15():
    text=p.read_text()
    with TemporaryDirectory() as d:
        run(['clang++','-std=c++17','-O3','-x','c++','-','-o',d+'/gen'],input=text.encode(),check=True)
        data=check_output([d+'/gen']).decode().splitlines()
    G=[tuple(x[i:i+16] for i in range(0,256,16))for x in data if len(x)==256]
    assert len(G)==600
    return G
def extend(X,Y,start=()):
    n=len(X)
    idx=[-1]*n
    for x,y in start:idx[x]=y
    free={u for u in range(n)if idx[u]==-1}
    avail=set(range(n))-set(idx)
    def dfs():
        if not free:
            yield tuple(idx);return
        z=min(free)
        free.remove(z)
        for y in sorted(avail):
            if all(X[z][x]==Y[y][i] for x,i in enumerate(idx)if i>=0):
                idx[z]=y
                avail.remove(y)
                yield from dfs()
                avail.add(y)
                idx[z]=-1
        free.add(z)
    yield from dfs()
def classify():
    G=gen15()
    bases=[]
    count=[]
    for X in G:
        for j,Y in enumerate(bases):
            if next(extend(X,Y,[(15,15)]),None) is not None:
                count[j]+=1;break
        else:
            bases.append(X);count.append(1)
    print('fix 15',len(bases),count)
    for j,X in enumerate(bases):
        a=list(extend(X,X))
        assert {p[0]for p in a}==set(range(16))
        for t in permutations('012'):
            Y=tuple(s.translate(str.maketrans('012',''.join(t)))for s in X)
            assert next(extend(X,Y,[(15,15)]),None) is not None
        print(j,len(a))
        out=Path('U.txt'if len(a)==160 else 'T.txt')
        if out.exists():assert out.read_text().splitlines()==list(X)
        else:out.write_text('\n'.join(X)+'\n')
    assert len(bases)==2
if __name__=='__main__':classify()
