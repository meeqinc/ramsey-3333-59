from proofs import *
def extra(t):
    # 61, two chosen 15-groups. If the other non-marked group has 16
    # members it can be one of the first two instead.
    X,Y,T,J=t
    assert order(X)==order(Y)==15
    start=31
    for lab in ('U','T','U-','T-'):
        for pos in marks(lab,2):
            G=instance(X,Y,T,J,order(lab),61)
            R=make(lab,2)
            p=[pos]+[u for u in range(order(lab))if u!=pos]
            for i,j in combinations(range(order(lab)),2):
                assert G.setdefault((start+i,start+j),R[p[i]][p[j]])==R[p[i]][p[j]]
            M={e:1<<v for e,v in G.items()}
            for a in range(61):
                if a!=start:M.setdefault((min(a,start),max(a,start)),11)
            yield lab,pos,M
def data(i,M):
    return (f'{i} 61 {len(M)}\n'+''.join(f'{x} {y} {v}\n' for(x,y),v in M.items())).encode()
if __name__=='__main__':
    import sys
    t=list(cases())[int(sys.argv[1])]
    for i,(lab,pos,M)in enumerate(extra(t)):
        if len(sys.argv)>2 and str(i)not in sys.argv[2:]:continue
        sys.stdout.buffer.write(data(i,M))
