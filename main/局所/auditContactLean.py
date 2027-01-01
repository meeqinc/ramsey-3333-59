"""Match actual Contact.placements to SAT representatives point by point.
Y permutation columns are images of SAT positions 17..30 in Lean chart slots.
No dependency on the proposed moves or the enumeration of raw pentagons."""
from pathlib import Path
import argparse,tempfile,subprocess
from itertools import combinations,permutations,product
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from contactRecord import Atlas
ROOT=Path(__file__).resolve().parent
def paint(t,a,b):return (t>>(32*a+2*b))%4
def chart16(t,label):
    lines=(ROOT/(label+'.txt')).read_text().splitlines()
    assert len(lines)==16
    for a in range(16):
        assert len(lines[a])==16
        for b in range(16):assert paint(t,a,b)==int(lines[a][b])
def readY(t,p):
    # The input lists the lower triangle, in the order 10 20 21 30 ...
    assert len(p)==91
    B=[[4]*14 for i in range(14)]
    for c,(a,b) in zip(p,((a,b)for a in range(14) for b in range(a)),strict=True):
        assert paint(t,a,b)==paint(t,b,a)==int(c)
        B[a][b]=B[b][a]=(0,2,3)[int(c)]
    return tuple(map(tuple,B))
def run(file,A,out=None,manifest=None):
    rows=A.rows;index={x:h for h,x in enumerate(rows)}
    assert len(index)==len(rows)==44035 and len(A.needs)==115905
    Ys=(ROOT/'検査記録/14色名固定.txt').read_text().splitlines()
    assert len(Ys)==651
    matrices={}
    @lru_cache(None)
    def position(y,Q):
        B=matrices[y]
        assert len(set(Q))==len(Q)==5 and all(0<=u<14 for u in Q)
        for a,b in combinations(range(5),2):
            assert B[Q[a]][Q[b]]==(0 if b-a in (1,4)else 3)
        classes={}
        for x in range(14):
            if x not in Q:classes.setdefault(bytes(B[x][z] for z in Q),[]).append(x)
        prefix=b''.join(w*len(classes[w]) for w in sorted(classes))
        def choices():
            for group in product(*(permutations(classes[w])for w in sorted(classes))):
                S=tuple(i for a in group for i in a)
                yield bytes(B[i][j]for i,j in combinations(S,2)),S
        tail,S=min(choices())
        h=index[prefix+tail]
        perm=Q+S
        assert sorted(perm)==list(range(14))
        # Re-read the 81 entries as SAT positions, independently of the sort.
        row=rows[h]
        assert len(row)==81
        for u in range(5):
            for v in range(5,14):assert B[perm[u]][perm[v]]==row[5*(v-5)+u]
        for i,(u,v) in enumerate(combinations(range(5,14),2)):
            assert B[perm[u]][perm[v]]==row[45+i]
        return h,''.join('%x'%u for u in perm)
    pending=set(A.needs);seen=set();frames=set();hist=Counter();records=[]
    with file.open()as f:
        assert next(f).strip()=='L 1 2 3 4 5'
        assert next(f).strip()=='D 6 8 10 7 9'
        for s in f:
            kind,*ns=s.split()
            if kind=='F':
                e,x,t,*q=map(int,ns)
                assert e not in frames and e in (0,1,2,3,5)
                X,T,p,d,_=A.F[e]
                chart16(x,X);chart16(t,T)
                assert tuple(q)==p and d==(0,3,1,4,2)
                assert tuple(i for i in range(1,16)if paint(t,0,i)==0)==(1,2,3,4,5)
                assert tuple(i for i in range(1,16)if paint(t,0,i)==1)==(6,7,8,9,10)
                for u,v in combinations(range(5),2):
                    assert (1,2,3)[paint(x,q[u],q[v])]==(0,1,3)[paint(t,u+1,v+1)]
                frames.add(e)
            elif kind=='Y':
                y,t=map(int,ns)
                assert 0<=y<651 and y not in matrices
                matrices[y]=readY(t,Ys[y].split()[-1])
            else:
                assert kind=='P'
                e,y,a,*Q=map(int,ns)
                assert e in frames and a>=0 and (e,y,a)not in seen
                seen.add((e,y,a))
                h,pi=position(y,tuple(Q))
                pending.remove((e,h));hist[e]+=1
                records.append(f'{e} {y} {a} {h} {pi}\n')
    assert not pending and len(seen)==115905 and len(matrices)==651 and len(frames)==5
    assert position.cache_info().currsize==44035
    result=''.join(records)
    print('Lean output sha256',sha256(file.read_bytes()).hexdigest())
    print('PASS all ordered pairs of 5 frame charts and 651 named Y charts')
    print('PASS bijection',len(seen),'by frame',sorted(hist.items()),'Y words',position.cache_info().currsize)
    print('SAT labels and Y permutations sha256',sha256(result.encode()).hexdigest())
    if manifest:A.validate(manifest,audit=True)
    if out:
        with out.open('x')as f:f.write(result)
def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('data',type=Path)
    p.add_argument('--from-lean',type=Path)
    p.add_argument('--out',type=Path)
    p.add_argument('--manifest',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory()as tmp:
        f=a.from_lean
        if not f:
            f=Path(tmp)/'ContactExport.txt'
            with f.open('wb')as h:
                subprocess.run(['lake','env','lean','--run','ContactExport.lean'],
                    cwd=ROOT.parent/'Lean',stdout=h,check=True)
        run(f,Atlas(a.data,True),a.out,a.manifest)
if __name__=='__main__':main()
