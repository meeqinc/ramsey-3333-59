"""Necessary 16-by-14 block for a common colour of degree 16 and all others 14."""
from universal import *
from audit14 import matrix,moved
from pathlib import Path
import subprocess,tempfile
from collections import Counter
@lru_cache(None)
def data():
    return [moved(matrix(s.split()[-1]),(0,2,3,4))for s in Path('検査記録/14色名固定.txt').read_text().splitlines()]

def independent(M,n,c,m):
    for Q in combinations(range(n),m):
        if not any(M[x][y]==c for x,y in combinations(Q,2)):yield Q

def test(X,lab):
    A=make(X,0)
    B=data()[lab]
    cn=CNF()
    e=[[[cn.new()for c in range(4)] for y in range(14)]for x in range(16)]
    for row in e:
        for edge in row:
            cn.add(*edge)
            for p,q in combinations(edge,2):cn.add(-p,-q)
    P=list(independent(B,14,0,5))
    for x in range(16):
        for a,b in combinations(range(14),2):
            c=B[a][b];cn.add(-e[x][a][c],-e[x][b][c])
        sel=[]
        for Q in P:
            g=cn.new();sel.append(g)
            for b in range(14):cn.add(-g,e[x][b][0] if b in Q else -e[x][b][0])
        cn.add(*sel)
    for y in range(14):
        for i,j in combinations(range(16),2):
            c=A[i][j];cn.add(-e[i][y][c],-e[j][y][c])
        # At least three neighbours in colour 1 because the colour-1 neighbourhood
        # has 14 or more vertices and the root sees at most five each in colours 2,3.
        sel=[]
        for Q in independent(A,16,1,3):
            g=cn.new();sel.append(g)
            for i in Q:cn.add(-g,e[i][y][1])
        cn.add(*sel)
        # The anchor in Y and all the colour-0 neighbours in X embed together in U or T.
        W=[i for i in range(14)if B[y][i]==0]
        V=compatible(B,W,0)
        length=16-len(W)
        choose=[cn.new()for _ in V];cn.add(*choose)
        member=[[cn.new()for _ in range(length)]for i in range(16)]
        for i in range(16):
            cn.add(-e[i][y][0],*member[i])
            for k,L in enumerate(member[i]):
                cn.add(-L,e[i][y][0])
                for j,q in enumerate(W):
                    colors=[p[k][j]for p,t in V]
                    if len(set(colors))==1:cn.add(-L,e[i][q][colors[0]])
                    else:
                        for lit,c in zip(choose,colors):cn.add(-lit,-L,e[i][q][c])
        for i,j in combinations(range(16),2):
            for k,l in product(range(length),repeat=2):
                bad=[g for g,(_,t)in zip(choose,V)if t[k][l]!=A[i][j]]
                u=member[i][k];v=member[j][l]
                if len(bad)==len(choose):cn.add(-u,-v)
                else:
                    for g in bad:cn.add(-g,-u,-v)
    return cn
def main():
    import sys
    assert __debug__
    with tempfile.TemporaryDirectory()as d:
        exe=Path(d)/'solve'
        subprocess.run(['clang++','-Wall','-O3','-std=c++17','-I/opt/homebrew/include','manual.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
        for a in sys.argv[2:]:
            X=a[0];i=int(a[1:])
            m=test(X,i)
            buf=(f'p cnf {m.vars} {len(m.rows)}\n'+''.join(m.rows)).encode()
            size=m.vars,len(m.rows);del m
            p=subprocess.run([exe,sys.argv[1]],input=buf,capture_output=True,check=True)
            print(X,i,*size,p.stdout.decode().strip(),flush=True)
if __name__=='__main__':main()
