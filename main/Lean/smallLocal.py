"""Substitute a second proof of K(2,3)-exclusion in the one-file implication.
Run with 'python3 -B smallLocal.py --to FILE' for a fresh output or with no
arguments to compare the stored file. Then run Lean independently on it.
"""
from pathlib import Path
import argparse,re

src=Path(__file__).resolve().parent
def merged():
    s=(src/'Standalone'/'Local59.lean').read_text()
    left,rest=s.split('/- TriangleCases -/')
    old,right=rest.split('/- NoPairBox -/')
    names=['StarExchange','ExchangeCheck','ExchangeLabels','ExchangeCases']
    parts=[]
    for mod in names:
        raw=(src/(mod+'.lean')).read_text()
        line,body=raw.split('\n',1)
        assert line.startswith('import ')and not re.search('^import ',body,re.M)
        parts.append('/- '+mod+' -/\nsection\n'+body.rstrip()+'\nend\n\n')
    def statements(code):
        return sorted(re.findall(r'^theorem case(\d+) : Absent (\[.*?\])',code,re.M))
    assert len(statements(old))==12 and statements(old)==statements(parts[-1])
    first,tail=right.split('end Schur.TriangleTree',1)
    first,count=re.subn(r'\bexact case(\d+)\b',r'exact Exchange.case\1',first)
    assert count==12
    result=left+''.join(parts)+'/- NoPairBox -/'+first+'end Schur.TriangleTree'+tail
    assert not re.search(r'\b(axiom|sorry|admit|native_decide|implemented_by)\b',result)
    return result.encode()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--to',type=Path)
    a=ap.parse_args()
    data=merged()
    if a.to:
        with a.to.open('xb')as f:f.write(data)
        print('created',a.to.name,len(data))
    else:
        assert (src/'Standalone'/'Local59Short.lean').read_bytes()==data
        print('byte-for-byte match',len(data))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main()
