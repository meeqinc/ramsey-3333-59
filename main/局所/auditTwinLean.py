"""Compare the values exported by TwinExport.lean with the public interface
of the local enumeration programs. This does not check their search trees."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from auditTwinMaps import tables,verify
from auditContactLean import chart16,readY
import argparse,subprocess
from hashlib import sha256
base=Path(__file__).resolve().parent
records=base/'検査記録'
def check(path,other):
    cols=verify(tables(),records/'59二色を変える写像.txt')
    stored=(records/'14色名固定.txt').read_text().splitlines()
    assert len(stored)==651
    lines=path.read_text().splitlines()
    assert len(lines)==668
    known={}; rows=[]
    for i,(x,y)in enumerate(product('UT',repeat=2)):
        s,a,b=lines[i].split()
        assert s=='M'
        for name,number in ((x,int(a)),(y,int(b))):
            chart16(number,name)
            assert known.setdefault(number,name)==name
    assert len(known)==2
    for n in (15,16):
        Q=[]
        for y in 'UT':
            for line in (records/f'59共通色と{n}列{y}.txt').read_text().splitlines():
                p=line.split()
                if len(p)>=5 and p[2]=='NO':
                    assert p[1]==y and int(p[4])==0
                    Q.append((p[0],p[1]))
        assert sorted(Q)==sorted(product('UT',repeat=2))
        print('Mixed.pairs',n,'all four ordered chart pairs matched')
    for line in lines[4:]:
        s,y,k,x=line.split()
        assert s=='R' and int(y) in cols
        readY(int(k),stored[int(y)].split()[-1])
        rows.append((int(y),known[int(x)]))
    assert rows==list(product(cols,'UT'))
    print('Twin.rectangles',len(rows),'ordered pairs, 332 chosen columns, 91 entries verified per 14-point chart')
    for p in [records/'59共通色79と十五行.tsv',*other]:
        result=[]
        for line in p.read_text().splitlines():
            a,b,r,*_=line.split()
            assert r=='NO'
            result.append((int(a),b))
        assert sorted(result)==sorted(rows)
        print('matched',p.name,'all',len(rows))
    print('SHA256 export',sha256(path.read_bytes()).hexdigest())
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--export',type=Path)
    p.add_argument('--results',nargs='*',type=Path,default=[])
    a=p.parse_args()
    if a.export:check(a.export,a.results);return
    with TemporaryDirectory()as d:
        tmp=Path(d)/'dump'
        with tmp.open('wb')as f:subprocess.run(['lake','env','lean','--run','TwinExport.lean'],cwd=base.parent/'Lean',check=True,stdout=f)
        check(tmp,a.results)
if __name__=='__main__':
    assert __debug__
    main()
