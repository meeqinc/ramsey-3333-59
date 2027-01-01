"""Positive and deliberately corrupted inputs for the streamed Lean reader.
Run in this directory after building sourcecheck, ledgercheck, livecheck,
and pairedcheck. Only one small, shared n59 formula is solved.
"""
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
from hashlib import sha256
from foldMarked import fold
from paired59 import programs, paired

def main(d):
    wanted=[('S','n59',71),('S+','n59',71)]
    [(data,D)]=[(v,L)for cases,v,L in fold() if cases==wanted]
    assert len(D)==7 and sorted(int(u.split()[3])for u in D)==list(range(10,17))
    coords=b'6 0 7\n'+b''.join(D)
    x=d/'formula';y=d/'rows'
    run(['clang++','-std=c++17','-O3','-I/opt/homebrew/include','certify.cpp',
         '/opt/homebrew/lib/libcadical.a','-o',d/'solve'],check=True)
    proof=run([d/'solve'],input=data,check=True,stdout=PIPE).stdout
    assert len(proof)>100
    def check(label,expected,P=proof,V=data,R=coords):
        x.write_bytes(V);y.write_bytes(R)
        p=run([paired,'0',x,y],input=P,stdout=PIPE,stderr=PIPE)
        if expected is None:
            assert p.returncode==0 and not p.stderr
            header,keys=p.stdout.split(b'\n',1)
            assert int(header.split()[3])==len(P)
            assert keys==b''.join(b'6 '+b' '.join(r.split()[:4])+b'\n' for r in D)
            a=run([programs/'livecheck','0',x],input=P,stdout=PIPE,check=True)
            assert header==a.stdout.strip()
            print(label,header.decode(),len(D),'keys',sha256(keys).hexdigest())
            return keys
        assert p.returncode!=0 and not p.stdout and expected in p.stderr,(label,p.returncode,p.stdout,p.stderr)
        print(label,'REJECT',p.stderr.decode().strip())
    keys=check('valid',None)
    check('empty',b'no complete refutation',P=b'')
    check('truncated',b'no complete refutation',P=proof[:-1])
    check('malformed',b'malformed trace',P=proof+b'!')
    check('false empty clause',b'failed near byte',P=b'a\x02\x00\x00')
    check('different graph',b'failed near byte',V=b'71 59 0\n0\n')
    check('extra input',b'wrong input',V=data+b'0\n')
    bad=D[0].split()
    bad[5]=bad[4]
    check('nonbijective',b'bad coordinate',R=coords.replace(D[0],b' '.join(bad)+b'\n'))
    check('short coordinates',b'wrong label count',R=coords.replace(D[0],b' '.join(bad[:-1])+b'\n'))
    check('extra coordinates',b'trailing coordinate',R=coords+D[0])
    p=run([paired,'compare','nm'],input=keys,stdout=PIPE,stderr=PIPE)
    assert p.returncode!=0 and not p.stdout and b'key mismatch' in p.stderr
    print('incomplete coverage REJECT',p.stderr.decode().strip())

if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    with TemporaryDirectory()as tmp:main(Path(tmp))
