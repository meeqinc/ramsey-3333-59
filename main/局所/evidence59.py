"""Review the local inputs for the 59-vertex bound.
--ten selects the ten premises after HeavyFork.weighted. Run in this directory.
A coverage audit is distinct from a replay of the individual refutations.
No missing file is silently accepted. --partial is for work in progress.
"""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import argparse,sys
from hashlib import sha256
from collections import Counter
from cut59record import validate
from auditTwinMaps import tables,verify
from auditWindows import row_counts,holes,dense

base=Path('検査記録')
def archive(stem):
    return base/('59'+stem)
logs={
    'S':'十六から十六と別の高色.tsv',
    'S+':'十六から高い三色に十六あり.tsv',
    'E':'十六から十六なし.tsv',
    'E+':'十六から高い三色に十六なし.tsv',
    'X':'十五から十六あり.tsv',
    '5':'平らな十五の五人ずつ.tsv',
    '4':'平らな十五の四人と五人.tsv',
}
def mixed(n):
    needed={(x,y)for x in 'UT'for y in 'UT'}
    total=0
    for y in 'UT':
        for line in archive('共通色と%d列%s.txt'%(n,y)).read_text().splitlines():
            fields=line.split()
            if len(fields)<3 or fields[1] not in ('U','T'): continue
            x,u,status,nodes,leaves,time,*levels=fields
            assert y==u and (x,y)in needed and status=='NO'
            needed.remove((x,y))
            a=list(map(int,levels))
            assert len(a)==16 and a[0]==1 and a[15]==int(leaves)==0
            assert sum(a)==int(nodes) and min(a)>=0 and float(time)>=0
            total+=sum(a)
    assert not needed
    print('PASS mixed',n,'pairs 4 nodes',total,flush=True)
def execute(*args,stdout=None):
    return run([sys.executable,'-B',*args],stdout=stdout,check=True)
def heavy(d):
    both=[]
    for args in [[],['extra']]:
        path=d/('part%d'%len(both))
        with path.open('xb')as out:execute('forkLayer.py','13',*args,stdout=out)
        both.append(path)
    report=archive('二種類の十三人.txt')
    assert len(report.read_text().splitlines())==14415
    execute('auditLayer.py','--input',*both,'--joined',report)
    execute('auditLayerLean.py','--input',*both)
def atlas(d,path):
    from contactAtlas import generate
    from contactRecord import Atlas
    q=d/'all'
    q.write_bytes(b''.join(generate()))
    A=Atlas(q,True)
    assert len(A.needs)==115905
    A.validate(path,audit=True,partial=False)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--partial',action='store_true')
    parser.add_argument('--ten',action='store_true',help='use Schur.fromTenInputs and omit only the derived 13-mark test')
    parser.add_argument('--digest',type=Path)
    a=parser.parse_args()
    cases={
        'm15':[f'共通色と15列{z}.txt'for z in 'UT'],
        'm16':[f'共通色と16列{z}.txt'for z in 'UT'],
        'nm':[logs[z]for z in ('S','S+','E','E+')],
        'p':['一色十六の排除.tsv'],
        'x':[logs['X']],
        'five':[logs['5']],
        'four':[logs['4']],
        'one':['共通色79と十五行.tsv'],
        'two':['共通色78と十四行.tsv'],
        'large':['二種類の十三人.txt','二種類の追加224.txt'],
        'weighted':['二種類の十六行.tsv','二種類の行の候補.tsv'],
    }
    print('Coverage review only. Proof replay is a separate operation.',flush=True)
    assert len(cases)==11
    if a.ten:
        del cases['large']
        print('Schur.fromTenInputs. The missing large case follows by HeavyFork.weighted.',flush=True)
    required=len(cases)
    shared=['二色を変える写像.txt','行と列の全照合.txt']
    rows=row_counts(archive(shared[1]),verify(tables(),archive(shared[0])))
    used=list(map(archive,shared));passed=[];skips=[]
    with TemporaryDirectory()as tmp:
        d=Path(tmp)
        for key,files in cases.items():
            names=list(map(archive,files))
            if a.partial and not all(p.is_file() for p in names):
                skips.append(key);continue
            assert all(p.is_file() for p in names),(key,names)
            if key in ('m15','m16'):mixed(int(key[1:]))
            elif key=='p':atlas(d,names[0])
            elif key in ('nm','x','five','four'):
                for path in names:
                    f,=[z for z,part in logs.items()if archive(part)==path]
                    validate(f,path)
            elif key in ('one','two'):holes(names[0],15 if key=='one'else 14,rows)
            elif key=='large':heavy(d)
            else:
                assert key=='weighted'
                dense(*names,rows)
            passed.append(key);used+=names
            print('checked',key,len(passed),'of',required,flush=True)
    if skips:
        assert a.partial and not a.digest
        print('INCOMPLETE. Missing',*skips)
    else:
        assert len(passed)==required
        print('PASS records for all',required,'inputs. Coverage only.')
        if a.digest:
            with a.digest.open('x')as out:
                for path in sorted(set(used)):
                    print(sha256(path.read_bytes()).hexdigest(),path,sep='  ',file=out)
if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions required')
    main()
