"""Replay with the SAT inputs, all their coordinate witnesses and the
fresh proof bound together inside one compiled Lean process. Full runs
also compare the multiset of emitted keys against Lean's required list.
Samples, shards and snapshots do not establish full coverage.
Run with cwd here, after 'lake build pairedcheck sourcecheck' in ../Lean.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run, Popen, PIPE
from tempfile import TemporaryDirectory
from time import monotonic
from zipfile import ZipFile
import json
from replayLive import manifest, records, tools, compile_tools
from sourceAudit import contact, four, variable

programs=Path('../Lean/.lake/build/bin')
paired=programs/'pairedcheck'
parts={'nm':['S','S+','E','E+'], 'x':['X'], '5':['5'], '4':['4'], 'p':['p']}

def engine(tag,m):
    if tag=='p' or m.startswith(('star9w','stable9')):return 'direct59'
    if m=='n59':return 'live'
    assert m in ('cutsortthird','hightwo'),m
    return 'choice'

def prepared(family,files,d):
    if family=='p':rows=contact(d/'contacts.dat',files['p'])
    elif family=='4':rows=four(files['4'])
    else:rows=variable(family,programs/'sourcecheck')
    for ix,t,w,data,coords in rows:
        if t==16:
            tag='p';m='%d-%d'%ix
        elif t==4:
            tag='4';m=ix
        else:tag,m=ix
        i=int(data.split(maxsplit=1)[0])
        assert tag in parts[family] and coords
        yield (tag,m,i),data,b'%d %d %d\n'%(t,w,len(coords))+b''.join(coords)

def compare(family,keys):
    p=run([paired,'compare',family],input=keys,stdout=PIPE,check=True)
    print(p.stdout.decode().strip(),flush=True)

def paired_proof(row,data,task,d):
    tag,m,i,h,old_size,old_count=row
    eng=engine(tag,m)
    n,tool=tools[eng]
    if n==0:assert data.endswith(b'0\n')
    assert sha256(data[:-2] if n==0 else data).hexdigest()==h
    coords=task.splitlines()
    t,a,num=map(int,coords[0].split())
    assert len(coords)==num+1
    with TemporaryDirectory(dir=d)as sub:
        x=Path(sub)/'formula';x.write_bytes(data)
        y=Path(sub)/'coordinates';y.write_bytes(task)
        start=monotonic()
        with x.open('rb')as src,Popen([d/tool],stdin=src,stdout=PIPE)as solver:
            with Popen([paired,str(n),x,y],stdin=solver.stdout,stdout=PIPE)as checker:
                solver.stdout.close()
                out=checker.communicate()[0]
                assert checker.returncode==0,(row,out[:220])
            assert solver.wait()==0,row
        head,keys=out.split(b'\n',1)
        status,idx,cnf,size,count=head.split()
        assert status==b'PASS' and int(idx)==i and min(int(cnf),int(size),int(count))>0
        assert len(keys.splitlines())==num
        for supplied,line in zip(coords[1:],keys.splitlines(),strict=True):
            e,q,r,z,*rest=map(int,supplied.split())
            assert list(map(int,line.split()))==[t,e,q,r,z if t in (5,6)else 14]
        record=(tag,m,i,h,eng,'PASS',int(cnf),int(size),int(count),int((int(size),int(count))==(old_size,old_count)),
                round(monotonic()-start,3),num,sha256(task).hexdigest(),sha256(keys).hexdigest())
        return record,keys

def batch(family,a,d,spec,out,pool):
    files={tag:manifest(tag,d,spec)for tag in parts[family]}
    rows=[v for tag,f in files.items() for v in records(tag,f)]
    assert rows and len(rows)==len({v[:3]for v in rows})
    if a.fold and family=='nm':
        from foldMarked import unique
        keep=list(unique(files))
        rows=[v[0]for v in keep]
        def merged():
            for master,cases,data,D in keep:
                yield master[:3],data,b'6 0 %d\n'%len(D)+b''.join(D)
        stream=merged()
    else:
        stream=prepared(family,files,d)
    if a.sample:
        buckets=defaultdict(list)
        for v in rows:
            buckets[v[0],v[1] if a.per_method else engine(*v[:2])].append(v)
        rows=[v for l in buckets.values() for v in sorted(l,key=lambda v:v[4])[:a.sample]]
    if a.shard:
        i,k=a.shard
        assert 0<=i<k
        rows=rows[i::k]
    select={v[:3]:v for v in rows}
    assert select
    print('selected',family,len(rows),'original bytes',sum(v[4] for v in rows),flush=True)
    todo=[]
    keys=bytearray()
    def flush():
        for task in todo:
            record,new=task.result()
            print(*record,file=out,flush=True)
            keys.extend(new)
        todo.clear()
    for key,data,task in stream:
        if key not in select:continue
        todo.append(pool.submit(paired_proof,select.pop(key),data,task,d))
        if len(todo)>=2*a.jobs:flush()
        if not select:break
    assert not select,list(select)[:4]
    flush()
    if (a.sample or a.shard or spec):
        print('SUBSET',family,len(rows),'proofs',keys.count(b'\n'),'coordinates',flush=True)
    else:
        compare(family,keys)
    if a.keys:
        with (a.keys/(family+'.txt')).open('xb')as k:k.write(keys)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('families',nargs='+',choices=list(parts))
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--keys',type=Path,help='optional directory for the key lists returned by Lean')
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--snapshot',type=Path)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument('--sample',type=int,help='shortest recorded proofs per family and generator')
    group.add_argument('--shard',type=int,nargs=2,metavar=('NUMBER','TOTAL'))
    group.add_argument('--all',action='store_true',help='long run, all inputs in each requested family')
    p.add_argument('--fold',action='store_true',help='reuse byte-identical nm inputs for all valid sizes')
    p.add_argument('--per-method',action='store_true',help='sample separately for every method')
    a=p.parse_args()
    assert __debug__ and a.jobs>0 and (a.sample is None or a.sample>0)
    assert not a.per_method or a.sample
    assert len(a.families)==len(set(a.families)) and paired.is_file()
    if a.keys:a.keys.mkdir()
    with TemporaryDirectory()as tmp:
        d=Path(tmp);spec=None
        if a.snapshot:
            print('INCOMPLETE snapshot',a.snapshot,flush=True)
            with ZipFile(a.snapshot)as f:
                for k in f.namelist():
                    assert Path(k).name==k and k not in ('','.','..')
                    with (d/k).open('xb')as g:g.write(f.read(k))
            spec=json.loads((d/'encoding.json').read_text())
        elif 'p'in a.families:
            from contactAtlas import generate
            (d/'contacts.dat').write_bytes(b''.join(generate()))
        with a.out.open('x')as out,ThreadPoolExecutor(a.jobs)as pool:
            compile_tools(d)
            for family in a.families:batch(family,a,d,spec,out,pool)
if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    main()
