"""Regenerate the short second proof from scratch; Lean checks the actual certificates.
No solver, external data or previous output is used by the C++ search.
"""
import subprocess as sp
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import sys
from no23pairs import profiles

def main():
    with TemporaryDirectory()as tmp:
        root=Path(tmp)
        exe=root/'generate'
        sp.run(['clang++','-O3','-std=c++17','-Wno-return-type','-Wno-unqualified-std-cast-call',
                'smaller23.cpp','-o',exe],check=True)
        tasks=''.join(''.join(map(str,t))+'\n'for t in profiles()).encode()
        for depth,mode in [(6,3),(7,1),(7,3)]:
            folder=root/f'treePairD{depth}{mode}';folder.mkdir()
            with (folder/'stats').open('xb')as out:
                sp.run([exe,str(mode),'5',str(depth),folder],check=True,input=tasks,stdout=out)
        file=root/'ExchangeCases.lean'
        sp.run([sys.executable,'-B','exchange23.py',root,file],check=True)
        assert file.read_bytes()==Path('../Lean/ExchangeCases.lean').read_bytes()
        print('PASS same certificates',sha256(file.read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main()
