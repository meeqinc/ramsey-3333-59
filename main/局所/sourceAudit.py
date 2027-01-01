"""Rebuild the selected inputs and check them with Lean's Source checker.
The input maps are witnesses, not trusted to preserve any colours.
Call snapshot59.py first for partial coverage, or evidence59.py for final lists.
The runtime test of checkFixed/checkVar is separate from the LRAT replays.
"""
from pathlib import Path
import argparse, subprocess, gzip, json, contextlib, io
from collections import Counter
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from hashlib import sha256
from cut59record import inputs,export
from contactRecord import Atlas
from evidence59 import archive,logs

def digits(s):
    p=[int(x,16)for x in s]
    assert sorted(p)==list(range(len(s)))
    return p

def inverse(p):
    a=[0]*len(p)
    for x,y in enumerate(p):a[y]=x
    return a

def coordinates(key,p):
    assert len(key) in (3,4) and sorted(p)==list(range(59))
    return (' '.join(map(str,(*key,*p)))+'\n').encode()

def flats():
    d={}
    with gzip.open(archive('十五人三表のLeanとの対応.tsv.gz'),'rt')as f:
        for line in f:
            b,e,a,t,k,x,y=line.split()
            key=(b,int(k))
            assert key not in d
            X,Y=digits(x),digits(y)
            assert len(X)==len(Y)==15
            d[key]=(tuple(map(int,(e,a,t))),[0]+[1+i for i in X]+[16+i for i in Y])
    assert len(d)==6558+16680
    return d

def mix(z,w):
    s=59-z-w
    v=42-(s-1)
    return list(range(s,s+v))+list(range(s+2*v,s+v+z))+list(range(s+v,s+2*v))+list(range(s+v+z,59))

def contact(path,manifest):
    A=Atlas(path,True)
    loc={}
    with gzip.open(archive('一色十六のLeanとの対応.tsv.gz'),'rt')as f:
        for line in f:
            e,q,r,h,y=line.split()
            ix=(int(e),int(h))
            assert ix not in loc
            loc[ix]=(tuple(map(int,(e,q,r))),y)
    assert set(loc)==A.needs
    for line in manifest.read_text().splitlines():
        k,w,i,_,_,_,e,n,h=line.split()
        k,w,i=map(int,(k,w,i))
        x,H=A.ids(k)[i]
        assert x==int(e)and len(H)==int(n)
        data=A.data(k,w,i)
        assert sha256(data).hexdigest()==h
        D=[]
        for y in H:
            key,p=loc.pop((x,y))
            f=list(range(59))
            f[17:31]=[17+a for a in inverse(digits(p))]
            D.append(coordinates(key,f))
        yield (k,w),16,w,data,D

def four(manifest):
    d=flats()
    for line in manifest.read_text().splitlines():
        b,m,i,k,c,z,p,h=line.split()
        assert b=='4'and i==k
        key,g=d.pop((b,int(k)))
        data=inputs(b,m,int(k))[1]
        assert sha256(data).hexdigest()==h
        w=int(m[-1])if m.startswith('star9w')else 0
        if m=='n59':data+=b'0\n'
        f=g+(mix(14,14) if m=='n59' else list(range(31,59)))
        yield m,4,w,data,[coordinates(key,f)]

def variable(k,exe):
    if k=='5':
        fs=flats()
        names=['5']
    else:
        labels={}
        for row in subprocess.check_output([exe,'labels']).splitlines():
            e,i,x,y,t=map(int,row.split())
            assert i not in labels and e==len(labels)
            labels[i]=e,x,y,t
        assert len(labels)==5918
        names=['S','S+','E','E+'] if k=='nm' else ['X']
    for b in names:
        seen=set()
        for line in archive(logs[b]).read_text().splitlines():
            n,m,i,j,c,z,p,h=line.split()
            assert b==n and i==j
            j=int(j)
            assert j not in seen
            seen.add(j)
            data=inputs(b,m,j)[1]
            assert sha256(data).hexdigest()==h
            if m=='n59':data+=b'0\n'
            a=int(b.endswith('+'))
            if k=='5':
                key,g=fs.pop((b,j))
                t=5
            else:
                e,nx,ny,nt=labels[j]
                assert nt==(15 if b=='X' else 16)
                key=(e,0,0)
                g=list(range(1+nx+ny))
                t=6
            D=[]
            for nz in range(10,17):
                nw=59-len(g)-nz
                if (nz>14)==bool(a) and 10<=nw<=16:
                    D.append(coordinates((*key,nz),g+mix(nz,nw)))
            assert D
            yield (b,m),t,a,data,D
        if k=='5':
            assert len(seen)==6558 and all(b!='5' for b,_ in fs)
        else:
            assert seen=={i for i,(e,nx,ny,nt) in labels.items()
                          if ('X' if nt==15 else 'S' if nx==16 else 'E')==b.rstrip('+')}

def run(S,exe,smoke,ledger=None,family=None):
    num=0
    seen=Counter()
    stream=sha256()
    command=[ledger,family] if ledger else [exe]
    with subprocess.Popen(command,stdin=subprocess.PIPE,stdout=subprocess.PIPE)as p:
        for key,t,w,data,D in S:
            if smoke and seen[key]:continue
            num+=len(D);seen[key]+=1
            payload=f'{t} {w} {len(D)}\n'.encode()+data+b''.join(D)
            stream.update(payload)
            p.stdin.write(payload)
        p.stdin.close()
        res=p.stdout.read().split()
        assert p.wait()==0 and res==[b'PASS',str(seen.total()).encode(),str(num).encode()],res
    print('PASS', 'sample' if smoke else ('all keys '+family if ledger else 'all selected'),seen.total(),'inputs',num,
          'coordinates',sorted(seen.items()),'sha256',stream.hexdigest(),flush=True)

def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('families',nargs='+',choices=['4','p','5','nm','x'])
    p.add_argument('--snapshot',type=Path)
    p.add_argument('--smoke',action='store_true')
    p.add_argument('--exe',type=Path,default=Path('../Lean/.lake/build/bin/sourcecheck'))
    p.add_argument('--ledger',nargs='?',const=Path('../Lean/.lake/build/bin/ledgercheck'),type=Path,
                   help='require exact Lean key coverage in each complete family')
    a=p.parse_args()
    if a.ledger and (a.smoke or a.snapshot):p.error('full key coverage cannot use a partial selection')
    with TemporaryDirectory() as tmp:
        r=Path(tmp)
        if a.snapshot:
            print('incomplete results',a.snapshot,flush=True)
            with ZipFile(a.snapshot)as z:
                for key in z.namelist():
                    assert Path(key).name==key and key not in ('.','..')
                    with (r/key).open('xb')as h:h.write(z.read(key))
            spec=json.loads((r/'encoding.json').read_text())
        for k in a.families:
            if k in ('nm','5','x'):
                S=variable(k,a.exe)
            elif k=='4':
                f=archive(logs[k])
                if a.snapshot:
                    f=r/'four'
                    with contextlib.redirect_stdout(io.StringIO()):
                        export('4',[m+'='+str(r/(name+'.tsv'))for m,L in spec['4'].items()for name in L],f,True)
                S=four(f)
            else:
                f=archive('一色十六の排除.tsv')
                if a.snapshot:f=r/'contacts-partial.txt'
                else:
                    from contactAtlas import generate
                    (r/'contacts.dat').write_bytes(b''.join(generate()))
                S=contact(r/'contacts.dat',f)
            run(S,a.exe,a.smoke,a.ledger,k)
if __name__=='__main__':main()
