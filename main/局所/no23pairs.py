"""Colour 0 on uv, with three common neighbours in colour 1.
Each of the 13 other vertices has its ordered pair of colours to u,v.
In a triangle-free ternary K15 all degrees lie in {4,5}; an off-diagonal
class avoids two colours and has at most two vertices."""
import itertools,subprocess,tempfile,time
from collections import Counter
from pathlib import Path

def profiles():
    for a,b,c,d,e,f,g,h in itertools.product(range(1,3),range(1,3),range(1,3),range(3,6),range(3),range(1,3),range(3),range(6)):
        if sum([a,b,c,d,e,f,g,h])!=13:continue
        row=[1+a+b,c+d+e,f+g+h];col=[1+c+f,a+d+g,b+e+h]
        if min(*row,*col)<4 or max(*row,*col)>5:continue
        yield (0,a,b,c,d,e,f,g,h)

def cells(t):
    return [divmod(w,3) for w,m in enumerate(t) for _ in range(m)]
def formula(t):
    labels=cells(t)
    pairs=list(itertools.combinations(range(13),2))
    def mask(a,b):return [c for c in range(3) if not any(c==i==j for i,j in zip(labels[a],labels[b]))]
    G=[];keys={}
    for a,b in pairs:
        M=mask(a,b)
        for c in M:keys[a,b,c]=len(keys)+1
        G.append(tuple(keys[a,b,c]for c in M))
    for a,b,c in itertools.combinations(range(13),3):
        for k in range(3):
            if all((u,v,k)in keys for u,v in ((a,b),(a,c),(b,c))):
                G.append(tuple(-keys[u,v,k]for u,v in ((a,b),(a,c),(b,c))))
    return 'p cnf '+str(len(keys))+' '+str(len(G))+'\n'+''.join(' '.join(map(str,row))+' 0\n'for row in G)

if __name__=='__main__':
    P=list(profiles())
    print(len(P),flush=True)
    with tempfile.TemporaryDirectory()as dr:
        d=Path(dr);a=d/'g.cnf';p=d/'s.lrat'
        accum=0
        for j,t in enumerate(P):
            a.write_text(formula(t))
            r=subprocess.run(['cadical','--lrat','--no-binary','--no-factor',str(a),str(p)],text=True,capture_output=True)
            n=sum(1 for s in p.read_text().splitlines()if ' d 'not in s)
            print(j,''.join(map(str,t)),r.returncode,n,p.stat().st_size,flush=True)
            accum+=n
        print('add',accum)
