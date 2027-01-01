"""Combine labelled P16 groups at several degrees of refinement.
Numbering is local to a level. Parent-child containment is checked on the
actual set of labelled tables, independently of prefix generation.
Use one variant K:W=LOG for prefix length K, anchor index W (0..4)."""
from pathlib import Path
from itertools import groupby
from collections import Counter,defaultdict
from hashlib import sha256
from functools import lru_cache
import argparse,random,tempfile,subprocess
from contactAtlas import load,frames,entrypoints
from contacts import body
from batch import checked,solve_batch
from direct59 import solver

class Atlas:
    def __init__(self,path,swap13=False):
        self.rows=load(path);self.F=list(frames())
        self.all={(f,h) for f,H in self.ids(3)for h in H}
        assert len(self.all)==159940
        self.needs=self.all
        if swap13:
            from contactSwap import swap13 as checkSwap
            checkSwap(self.F)
            self.needs={(f,h)for f,h in self.all if f!=4}
            assert len(self.needs)==115905 and sum(f!=4 for f,H in self.ids(3))==5101
    @lru_cache(None)
    def ids(self,k):
        if k in (2,3,4,5):return entrypoints(self.rows,k)
        assert k==6
        return [(f,(h,))for f,h in sorted(self.all)]
    @lru_cache(None)
    def parents(self,k,lo):
        assert k>=lo
        P=self.ids(lo)
        M={(f,h):i for i,(f,Q) in enumerate(P)for h in Q}
        assert set(M)==self.all
        out=[]
        for f,H in self.ids(k):
            i,={M[f,h]for h in H}
            out.append(i)
        return out
    def data(self,k,w,i,audit=False):
        f,H=self.ids(k)[i]
        if audit:
            from auditContacts import checkBody
            return checkBody(i,self.F[f],H,self.rows,w)
        return body(i,self.F[f],H,self.rows,w)
    def logs(self,paths):
        good={};failed=set()
        for item in paths:
            kw,path=item.split('=',1)
            k,w=map(int,kw.split(':'))
            assert k in (2,3,4,5,6) and 0<=w<=4
            f=Path(path)
            for i,line in checked(f).items():
                assert 0<=i<len(self.ids(k))
                v=line.split()
                assert v[1]=='20'
                n,c,z,p=map(int,(v[0],v[2],v[3],v[4]))
                assert i==n and z>0 and p>0
                if (k,i)not in good or z<good[k,i][2]:good[k,i]=w,c,z,p
            for line in f.read_text().splitlines():
                i,v,*_=map(int,line.split()[:2]);assert v in (0,20)
                if not v:failed.add((k,i))
        return good,failed-set(good)
    def select(self,good):
        left=set(self.needs)
        selected=[]
        for (k,i),(w,c,z,p)in sorted(good.items()):
            f,H=self.ids(k)[i]
            area={(f,h)for h in H}
            if area.isdisjoint(left):continue
            assert area<=left
            selected.append((k,w,i,c,z,p))
            left-=area
        return selected,left
    def target(self,k,good,failed,lo=None):
        avoid=self.all-self.needs
        filt={i for l,i in failed if l==lo}
        for l,i in good:
            f,H=self.ids(l)[i]
            avoid.update((f,h)for h in H)
        J=[i for i,(f,H)in enumerate(self.ids(k))
           if (lo==None or self.parents(k,lo)[i]in filt)
           and any((f,h)not in avoid for h in H)]
        print('needed at',k,len(J),'from',lo,'parents',len(filt),flush=True)
        return J
    def export(self,S,file):
        with file.open('x')as t:
            for k,w,i,c,z,p in S:
                data=self.data(k,w,i)
                f,H=self.ids(k)[i]
                print(k,w,i,c,z,p,f,len(H),sha256(data).hexdigest(),file=t)
    def validate(self,file,audit=False,partial=False):
        if audit:
            from auditContacts import checkFrames
            assert self.all=={(i,h)for i,S in checkFrames(self.F,self.rows).items()for h in S}
        left=set(self.needs);S=[];seen=set()
        for s in file.read_text().splitlines():
            k,w,i,c,z,p,f,n,h=s.split()
            k,w,i,c,z,p,f,n=map(int,(k,w,i,c,z,p,f,n))
            assert 0<=w<5 and 0<=i<len(self.ids(k)) and min(z,p,n)>0 and c>=0 and (k,i)not in seen
            seen.add((k,i))
            g,H=self.ids(k)[i]
            assert g==f and len(H)==n
            for y in H:left.remove((f,y))
            data=self.data(k,w,i,audit)
            assert sha256(data).hexdigest()==h
            S.append((k,w,i,c,z,p))
        assert not left or partial
        print('PASS inputs',len(S),'by prefix',sorted(Counter(t[0]for t in S).items()),'placements left',len(left),
              'LRAT bytes',sum(t[4]for t in S),'additions',sum(t[5]for t in S),flush=True)
        return S
    def replay(self,S,path,jobs):
        with tempfile.TemporaryDirectory()as d,path.open('x')as f:
            exe=Path(d)/'s';solver(exe)
            for (k,w),it in groupby(sorted(S),key=lambda t:t[:2]):
                L=list(it)
                cap=max(t[3]for t in L)*2+1000000
                rep=Path(d)/f'pass-{k}-{w}'
                with rep.open('x')as fd:
                    for b in range(0,len(L),250):
                        solve_batch(((i,self.data(k,w,i))for _,_,i,*rest in L[b:b+250]),[str(exe),str(cap),'9'],jobs,fd)
                V=checked(rep);assert set(V)=={q[2]for q in L}
                for i,s in V.items():print(k,w,s,file=f)
                f.flush()
                print('PASS replay',k,w,len(L),flush=True)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('atlas',type=Path)
    p.add_argument('--logs',nargs='+')
    p.add_argument('--out',type=Path)
    p.add_argument('--partial',action='store_true')
    p.add_argument('--swap13',action='store_true')
    p.add_argument('--audit',action='store_true')
    p.add_argument('--replay',type=Path)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--next',type=int)
    p.add_argument('--parent',type=int)
    p.add_argument('--tried',nargs='*',type=Path,default=[])
    p.add_argument('--seed',type=int,default=1325)
    a=p.parse_args()
    T=Atlas(a.atlas,a.swap13)
    if a.logs:
        good,failed=T.logs(a.logs)
        S,left=T.select(good)
        print('formulas',len(S),'by prefix',sorted(Counter(r[0]for r in S).items()),'labelled left',len(left),
              'failed',len(failed),flush=True)
        if a.next:
            tried=set()
            for f in a.tried:tried.update(map(int,f.read_text().split()))
            J=T.target(a.next,good,failed,a.parent)
            J=[i for i in J if i not in tried]
            random.Random(a.seed).shuffle(J)
            if a.out and J:
                with a.out.open('x')as f:print(*J,file=f)
            print('after skips',len(J),J[:12])
            return
        assert not left or a.partial
        if a.out:T.export(S,a.out)
    if a.out:
        S=T.validate(a.out,a.audit,a.partial)
        if a.replay:T.replay(S,a.replay,a.jobs)
if __name__=='__main__':
    assert __debug__
    main()
