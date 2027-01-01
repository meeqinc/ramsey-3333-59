"""Coverage and consistency checks on raw rectangle outputs.
No SAT certificate is inferred from these files. The exhaustive programs
must still be executed to reproduce their NO entries."""
import argparse
from pathlib import Path
from collections import Counter
from auditTwinMaps import tables, verify

def row_counts(source,chosen):
    lines=source.read_text().splitlines()
    assert lines[0]=='full cycles 320 representatives 6'
    assert lines[1]=='supports 36 injections 11520'
    N={}
    for s in lines[2:-2]:
        tag,i,a,b=s.split();i,a,b=map(int,(i,a,b))
        assert tag=='rows' and min(a,b)>0 and i not in N
        N[i]=a,b
    assert set(N)==set(chosen)
    for i,t in enumerate(lines[-2:]):
        label,w,tested,p,valid,q=t.split()
        assert (label,w,tested,valid)==('total',str(5-i),'tested','valid')
        assert int(p)>=int(q)==sum(k[i]for k in N.values())
        print('length',w,'tested',p,'eligible',q)
    return N

def holes(path,height,rows):
    points=0;probes=0;types=Counter()
    missing={(i,h)for i in rows for h in 'UT'}
    for line in path.read_text().splitlines():
        i,h,out,d,k,test,n,nodes,cpu,ends,passes,checks,*tail=line.split()
        i,d,k,n,nodes,ends,passes,checks=map(int,(i,d,k,n,nodes,ends,passes,checks))
        assert (i,h)in missing and d==height and test=='1'and out=='NO'
        missing.remove((i,h))
        assert (d==15 and k in (7,15)) or (d==14 and k in (1,2))
        assert n==rows[i][0] and float(cpu)>=0
        levels=tuple(map(int,tail))
        assert len(levels)==d+1 and levels[0]==1 and min(levels)>=0 and sum(levels)==nodes
        assert levels[-1]==ends and 0<=passes<=ends and checks>=passes
        # expand() counts assigned long rows, not recursion depth. A call
        # dropping a hole or an orbit stays at the same level. At the first
        # level the stabilizer selects a 5-orbit (U) or a 2-orbit (T).
        # Only two holes on T allow the latter to be dropped. In that case
        # every initial assignment contributes exactly two level-one calls.
        factor=2 if (d,h)==(14,'T') else 1
        assert levels[1]%factor==0 and levels[1]//factor<=n
        # At most one same-level successor per call, consuming at least one
        # of 16-d holes. No same-level calls once all d rows are present.
        for j in range(2,d+1):
            assert levels[j]<=levels[j-1]*n*(1 if j==d else 17-d)
        types[k]+=1;points+=nodes;probes+=checks
    assert not missing,(len(missing),sorted(missing)[:10])
    print('PASS',height,'long rows',sum(types.values()),'bounds',dict(sorted(types.items())),
          'nodes',points,'last checks',probes)

def dense(path,prof,rows,first=None,threshold=30000):
    N={}
    for s in prof.read_text().splitlines():
        i,a,b,n,D,*tail=map(int,s.split())
        assert i in rows and i not in N and (a,b-a)==rows[i] and 0<D<=b
        assert len(tail)==36 and min(tail)>=0 and sum(tail)==n<=b
        assert sum(tail[12:])==a
        N[i]=n
    assert N.keys()==rows.keys()
    # firstDense.cpp reconstructs the first level without setting up
    # recursive domains. Column order is ordinary U,T then STRONG_FOUR U,T.
    level={}
    if first is not None:
        for line in first.read_text().splitlines():
            i,n,u,t,s,v=map(int,line.split())
            assert i in N and i not in level and N[i]==n and min(u,t,s,v)>=0
            level[i]=(u,t,s,v)
        assert level.keys()==N.keys()
    pool={(i,t)for i in rows for t in 'UT'}
    firsts=Counter();rule=Counter();distinguished=0
    nodes=0;arcs=0
    for s in path.read_text().splitlines():
        i,t,state,n,r,l,b,c,d,*depth=s.split()
        i,n,r,l=map(int,(i,n,r,l));depth=list(map(int,depth))
        assert state=='NO' and (i,t)in pool and n==N[i] and min(map(float,(b,c,d)))>=0
        assert len(depth)==17 and depth[0]==1 and depth[16]==0 and min(depth)>=0
        assert sum(depth)==r<=l+1
        if first is not None:
            k='UT'.index(t)
            # Match the mode chosen *before* the run, not whichever
            # reconstructed count happens to match the output.
            strong=n>threshold
            expected=level[i][2*int(strong)+k]
            assert depth[1]==expected,(i,t,n,depth[1],expected,level[i])
            label='strong' if strong else 'ordinary'
            rule[label]+=1
            firsts[label]+=expected
            distinguished+=level[i][k]!=level[i][2+k]
        pool.remove((i,t))
        nodes+=r;arcs+=l
    assert not pool,(len(pool),sorted(pool)[:10])
    print('PASS weighted',2*len(N),'nodes',nodes,'arcs',arcs)
    if first is not None:
        print('PASS first level, strong above',threshold,'cases',dict(rule),
              'level-one nodes',dict(firsts),'distinct between rules',distinguished)

def main():
    p=argparse.ArgumentParser()
    base=Path('検査記録')
    p.add_argument('--maps',type=Path,default=base/'59二色を変える写像.txt')
    p.add_argument('--counts',type=Path,default=base/'59行と列の全照合.txt')
    p.add_argument('--one',type=Path);p.add_argument('--two',type=Path)
    p.add_argument('--weighted',type=Path);p.add_argument('--profile',type=Path)
    p.add_argument('--first-dense',type=Path)
    p.add_argument('--strong-above',type=int,default=30000)
    a=p.parse_args()
    if a.first_dense and not a.weighted:p.error('--first-dense needs --weighted')
    if a.weighted and not a.profile:p.error('--weighted needs --profile')
    chosen=verify(tables(),a.maps);R=row_counts(a.counts,chosen)
    if a.one:holes(a.one,15,R)
    if a.two:holes(a.two,14,R)
    if a.weighted:dense(a.weighted,a.profile,R,a.first_dense,a.strong_above)
if __name__=='__main__':
    assert __debug__
    main()
