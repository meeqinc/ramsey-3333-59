"""Audit the two separate 14-sets in a four-five instance.
First reconstruct the whole domain map as in audit_balanced, then test
the two stars. The unused names in each group are interchangeable."""
from auditContacts import checkStar
from audit_choices import parse
from itertools import combinations
from fixedStars import makeCase
from balanced import base59
from more59 import missing
from audit_balanced import check
from functools import lru_cache
import argparse

@lru_cache(None)
def check_stars(signature,suffix,w):
    D=dict(signature)
    z,u=parse(suffix,b'')
    checkStar(D,z,31,45,1,(0,1,3),31)
    checkStar(D,u,45,59,5,(0,1,2),45+w)
    return True

def inspect(i,t,anchors):
    check(i,t)
    data=base59(i,t)
    lines=data.splitlines()
    M={(x,y):v for x,y,v in (map(int,s.split())for s in lines[1:])}
    assert len(M)==int(lines[0].split()[2])
    for L in (range(32,45),range(50,59)):
        for x in L:
            assert {y for y in range(59)if y!=x and (min(y,x),max(y,x)) in M}=={0,31}
            assert M[0,x]==(4 if x<45 else 8) and M[31,x]==11
    signature=tuple(sorted((k,v) for k,v in M.items() if 31<=k[0]))
    for w in anchors:
        p=makeCase(i,t,w)
        assert p.startswith(data)
        assert check_stars(signature,p[len(data):],w)

if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('--anchors',nargs='+',type=int,default=[0])
    p.add_argument('--only',nargs='+',type=int)
    a=p.parse_args();assert all(0<=j<5 for j in a.anchors)
    L=list(missing());assert len(L)==28980
    todo=a.only if a.only else range(len(L))
    for i in todo:inspect(i,L[i],a.anchors)
    print('PASS full edge domains, free slots in both groups and stars',len(todo),
          'anchors',a.anchors,'distinct labelled tests',check_stars.cache_info().currsize)
