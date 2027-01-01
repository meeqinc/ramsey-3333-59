"""Recreate a family in decreasing proof-size order with immediate receipts.
The proof and coordinate checks are exactly those of paired59. A --skip
receipt only skips work and always makes this one run a partial run.
Use joinPaired.py with every disjoint receipt to check completeness after
resuming. The aggregate receipts are not a proof by themselves.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor,as_completed
from time import monotonic
from collections import Counter
import argparse
from paired59 import parts,paired,paired_proof,compare
from joinPaired import expected,review,read
from replayLive import compile_tools
from contactAtlas import generate

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('family',choices=list(parts))
    p.add_argument('--fold',action='store_true')
    p.add_argument('--skip',type=Path,nargs=2,action='append',metavar=('OLD','KEYS'))
    p.add_argument('--jobs',type=int,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--keys',type=Path,required=True)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--all',action='store_true')
    g.add_argument('--shard',nargs=2,type=int,metavar=('INDEX','TOTAL'))
    g.add_argument('--small',type=int,help='only the N smallest proofs in bytes')
    g.add_argument('--pick',nargs='+',metavar='TAG:METHOD:ID',help='explicit individual formulas, always a subset run')
    a=p.parse_args()
    assert a.jobs>0 and paired.is_file()
    f=a.family
    if a.fold:assert f=='nm'
    with TemporaryDirectory()as tmp:
        d=Path(tmp)
        if f=='p':(d/'contacts.dat').write_bytes(b''.join(generate()))
        compile_tools(d)
        work=sorted(expected(f,d,a.fold),key=lambda x:(-x[0][4],x[0][:3]))
        assert work and len(work)==len({r[:3]for r,_,_ in work})
        print('full queue',f,len(work),'bytes',sum(r[4]for r,_,_ in work),flush=True)
        if a.skip:
            receipts,_,_=read(a.skip)
            left=[]
            for job in work:
                k=job[0][:3]
                if k in receipts:review(receipts.pop(k),*job)
                else:left.append(job)
            assert not receipts and len(left)<len(work)
            work=left
        if a.pick:
            requested=set()
            for token in a.pick:
                tag,method,key=token.split(':')
                assert tag and method and key.isdecimal()
                requested.add((tag,method,int(key)))
            assert len(requested)==len(a.pick)
            work=[job for job in work if job[0][:3] in requested]
            assert len(work)==len(requested), 'missing selected input'
        if a.small is not None:
            assert 0<a.small<=len(work)
            work=work[-a.small:]
        if a.shard:
            i,n=a.shard
            assert 0<=i<n<=len(work)
            work=work[i::n]
        assert work and not a.out.exists()
        a.keys.mkdir()
        jobcount=len(work);stream=bytearray();stats=Counter()
        print('selected',f,jobcount,'bytes',sum(r[4] for r,_,_ in work),flush=True)
        start=monotonic()
        with a.out.open('x')as out,(a.keys/(f+'.txt')).open('xb')as keys,ThreadPoolExecutor(a.jobs)as pool:
            futures={pool.submit(paired_proof,*job,d):job for job in work}
            for fut in as_completed(futures):
                r,data,task=futures.pop(fut)
                row,new=fut.result()
                assert row[:3]==r[:3]and row[5]=='PASS'
                review((row[3],row[7],row[8],row[9],row[12],new),r,data,task)
                stream.extend(new)
                keys.write(new);keys.flush()
                print(*row,file=out,flush=True)
                stats.update(count=1,coordinates=row[11],traces=row[7],additions=row[8],equal=row[9])
                if stats['count']<=3 or stats['count']%25==0 or not futures:
                    print('checked',f,stats['count'],'of',jobcount,
                          'wall',round(monotonic()-start,2),dict(stats),flush=True)
        assert stats['count']==jobcount
        assert stream==(a.keys/(f+'.txt')).read_bytes()
        assert stats['coordinates']==stream.count(b'\n')
        if a.all and not a.skip:compare(f,stream)
        else:print('SUBSET',f,stats['count'],'of selected family')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main()
