"""Reconcile successful outputs of paired59.py run on disjoint pieces.
Input records and keys are receipts, not trusted proof objects. This program
does not replace solver runs or their LRAT validation. It recomputes the
expected coordinates from the recorded formulae and audits the union.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from contextlib import ExitStack
from collections import Counter
import argparse,math
from paired59 import prepared,parts,engine,compare
from replayLive import manifest,records
from contactAtlas import generate
from foldMarked import unique

def files(root,family):
    return {tag:manifest(tag,root,None)for tag in parts[family]}

def read(paths):
    fam={v:k for k,values in parts.items()for v in values}
    rows={};streams={};tot=Counter()
    for path,directory in paths:
        assert directory.is_dir()and path.is_file()
        with ExitStack()as ctx:
            readers={}
            for line in path.read_text().splitlines():
                (t,m,i,digest,solver,result,clauses,nb,na,same,sec,n,h,g)=line.split()
                k=(t,m,int(i))
                assert k not in rows,('duplicate',k)
                assert result=='PASS'and solver==engine(t,m)
                assert min(map(int,(clauses,nb,na,n)))>0 and same in ('0','1')
                assert 0<=float(sec)<math.inf
                f=fam[t]
                if f not in readers:readers[f]=ctx.enter_context((directory/(f+'.txt')).open('rb'))
                keys=b''.join(readers[f].readline()for _ in range(int(n)))
                assert keys.count(b'\n')==int(n) and sha256(keys).hexdigest()==g,(k,'keys')
                rows[k]=(digest,int(nb),int(na),int(same),h,keys)
                streams.setdefault(f,bytearray()).extend(keys)
                tot['proofs']+=1;tot['coordinates']+=int(n)
                tot['additions']+=int(na);tot['bytes']+=int(nb)
            assert readers and all(z.read(1)==b'' for z in readers.values())
            assert {p.name for p in directory.iterdir() if p.suffix=='.txt'}=={f+'.txt'for f in readers}
    return rows,streams,tot

def expected(f,d,fold):
    paths=files(d,f)
    if f=='nm'and fold:
        for record,cases,data,coords in unique(paths):
            yield record,data,b'6 0 %d\n'%len(coords)+b''.join(coords)
        return
    by_key={}
    for t,path in paths.items():
        for rec in records(t,path):
            assert rec[:3] not in by_key
            by_key[rec[:3]]=rec
    for key,data,task in prepared(f,paths,d):
        yield by_key.pop(key),data,task
    assert not by_key

def review(row,r,data,task):
    tag,m,i,digest,size,added=r
    h,nb,na,same,taskh,keys=row
    content=data
    if engine(tag,m)=='live':
        assert data.endswith(b'0\n')
        content=data[:-2]
    assert sha256(content).hexdigest()==h==digest
    assert (nb==size and na==added)==bool(same)
    assert sha256(task).hexdigest()==taskh
    header,*lines=task.splitlines()
    t,a,n=map(int,header.split())
    assert n==len(lines)
    out=[]
    for line in lines:
        e,x,y,*labels=map(int,line.split())
        z=labels.pop(0) if t in (5,6)else 14
        assert sorted(labels)==list(range(59))
        out.append(b'%d %d %d %d %d\n'%(t,e,x,y,z))
    assert b''.join(out)==keys,(tag,m,i)

def audit(paths,fold,partial,requested):
    rows,streams,tot=read(paths)
    assert set(requested)==streams.keys()and len(requested)==len(set(requested))
    with TemporaryDirectory()as tmp:
        d=Path(tmp)
        if 'p'in requested:(d/'contacts.dat').write_bytes(b''.join(generate()))
        for f in requested:
            found=n=0
            for r,data,task in expected(f,d,fold):
                n+=1
                if r[:3]in rows:
                    review(rows.pop(r[:3]),r,data,task);found+=1
                elif not partial:raise ValueError(('missing',f,r[:3]))
            print(f,found,'of',n,'records',streams[f].count(b'\n'),'keys',flush=True)
            if not partial:
                assert found==n
                compare(f,streams[f])
        assert not rows,('unknown',next(iter(rows)))
    print('SUBSET'if partial else'PASS combined receipts for '+','.join(requested),dict(tot))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('families',choices=list(parts),nargs='+')
    p.add_argument('--piece',required=True,nargs=2,action='append',type=Path,metavar=('RECORD','KEY_DIR'))
    p.add_argument('--fold',action='store_true')
    p.add_argument('--partial',action='store_true')
    a=p.parse_args()
    audit(a.piece,a.fold,a.partial,a.families)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main()
