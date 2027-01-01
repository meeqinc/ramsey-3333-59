"""Cross-tabulate the receipts for the ten-premise argument.
This is a consistency check on reported counts, not proof replay.
Run evidence59, sourceAudit, compareFormula, paired59 and rerunWindows
as described in the README to reproduce the corresponding checks.
"""
from evidence59 import archive,logs
from rerunWindows import ALL,rows
from contextlib import redirect_stdout
from io import StringIO
import re

groups={'nm':('S','S+','E','E+'),'x':('X',),'5':('5',),'4':('4',),'p':('p',)}
prefixes=[
 ('人数が動く三群の全座標と入力を照合.txt','人数が動く三群の初期節の照合.txt'),
 ('一色十六の全配置と入力の照合.txt','一色十六の初期節全照合.txt'),
 ('四人と五人の全配置と入力の照合.txt','四人と五人の初期節全照合.txt')]
def stats(pairs):
    K={};F={}
    for a,b in pairs:
        for s in a.read_text().splitlines():
            if not s.startswith('PASS all keys '):continue
            m=re.fullmatch(r'PASS all keys (\S+) (\d+) inputs (\d+) coordinates .* sha256 [0-9a-f]{64}',s)
            assert m and m[1] not in K,s
            K[m[1]]=int(m[2]),int(m[3])
        for s in b.read_text().splitlines():
            if not s.startswith('PASS '):continue
            m=re.fullmatch(r'PASS (\S+) selected (\d+) inputs (\d+) clauses (\d+) literals .* sha256 [0-9a-f]{64}',s)
            assert m and m[1] not in F,s
            F[m[1]]=int(m[2]),int(m[3]),int(m[4])
    return K,F
def summaries(f):
    seen=set()
    for g in groups[f]:
        a=archive('一色十六の排除.tsv'if g=='p'else logs[g])
        for line in a.read_text().splitlines():
            if g=='p':
                k,w,i,c,b,r,e,n,h=line.split()
                key=g,k,w,i
                assert int(n)>0
            else:
                z,w,j,i,c,b,r,h=line.split()
                assert z==g
                key=g,j
            assert key not in seen and int(c)>=0
            assert re.fullmatch('[0-9a-f]{64}',h) and min(int(b),int(r))>0
            seen.add(key)
            yield int(b),int(r)

def report(pairs=None):
    K,F=stats(pairs or [(archive(a),archive(b))for a,b in prefixes])
    assert K.keys()==F.keys()==groups.keys()
    print('SAT formulas keys initial_clauses literals LRAT_bytes added_clauses')
    allrows=[]
    for f in groups:
        n,k=K[f];m,c,l=F[f];d=list(summaries(f))
        assert n==m==len(d)
        row=n,k,c,l,sum(a for a,b in d),sum(b for a,b in d)
        allrows.append(row)
        print(f,*row)
    totals=tuple(map(sum,zip(*allrows)))
    assert totals[:2]==(36013,177997)
    print('sum',*totals)
    print('rectangle pairs nodes')
    pairs=nodes=0
    for f in ALL:
        with redirect_stdout(StringIO()):
            record=list(rows(f))
        assert len(record)==len({tuple(r[:2])for r in record})==(4 if f.startswith('m') else 664)
        assert all(r[2]=='NO' for r in record)
        k=3 if f.startswith('m')else 4 if f=='weighted'else 7
        a=sum(int(r[k])for r in record)
        pairs+=len(record);nodes+=a
        print(f,len(record),a)
    assert pairs==2000
    print('sum',pairs,nodes)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    report()
