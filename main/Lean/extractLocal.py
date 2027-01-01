"""Recreate one local implication using proof dependencies reported by Lean.
Run 'lake build LocalEndpoints', then 'python3 -B extractLocal.py 59' or
'python3 -B extractLocal.py 60' here. The extraction procedure is not trusted:
Lean accepts or rejects the resulting standard-library-only file separately.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from collections import defaultdict
import re,sys
if not __debug__:raise SystemExit("Assertions required")
if len(sys.argv)!=2 or sys.argv[1]not in ('59','60'):raise SystemExit('expected 59 or 60')
src=Path(__file__).resolve().parent
n=sys.argv[1]
walk="""import Lean
import LocalEndpoints

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let e ← getEnv
  let mut todo := [`Schur.upperOfThreeLocal,`Schur.schurOfThreeLocal]
  let mut done : NameSet := {}
  for _ in [:1000000] do
    let x::xs := todo | break
    todo := xs
    if done.contains x then continue
    done := done.insert x
    let some mid := e.getModuleIdxFor? x | continue
    let m := e.header.moduleNames[mid.toNat]!
    if [`Init,`Lean,`Std].contains m.getRoot then continue
    let some ci := e.find? x | continue
    let ds := ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]
    let yy := ds.filter fun y => (e.getModuleIdxFor? y).any fun a =>
      !([`Init,`Lean,`Std].contains e.header.moduleNames[a.toNat]!.getRoot)
    todo := yy.toList ++ todo
    let p := (←findDeclarationRanges? x).map (fun z =>
       s!"{z.range.pos.line} {z.range.pos.column} {z.range.endPos.line} {z.range.endPos.column}")
    IO.println s!"{m} {p.getD "0 0 0 0"} {x}"
  if todo != [] then throwError "traversal cut short"
"""
if n=='59':walk=walk.replace('ThreeLocal','TenLocal')
work=TemporaryDirectory()
q=Path(work.name)
probe=q/'Walk.lean'
probe.write_text(walk)
raw=run(['lake','env','lean',probe],cwd=src,capture_output=True,text=True)
if raw.returncode:raise SystemExit(raw.stdout+raw.stderr)
ranges=defaultdict(dict)
for l in raw.stdout.splitlines():
 m,b,k,e,a,nm=l.split(maxsplit=5)
 if int(b)>0:ranges[m][nm]=tuple(map(int,(b,k,e,a)))
order=[];used=set()
def visit(m):
 if m in used or m in ('Std','Init','Lean'):return
 used.add(m)
 lines=(src/(m+'.lean')).read_text().splitlines()
 for ln in lines:
  if ln.strip().startswith('import ') and re.fullmatch(r'import\s+\w+',ln.strip()):
   name=ln.strip().split()[1]
   if (src/(name+'.lean')).exists():visit(name)
 if m in ranges:order.append(m)
visit('LocalEndpoints')
assert len(order)==len(ranges),set(ranges)-set(order)


def declare(f,rs):
 idx=set()
 for nm,(b,k,e,z) in rs.items():
  if f[b-1].startswith(' '):continue
  if not f[b-1].startswith(('private ','def ','theorem ','inductive ','structure ','/--','@[simp]','abbrev ','instance ')):raise ValueError((nm,f[b-1][:80]))
  a=b-1
  while a and f[a-1].startswith(('include ','omit ','set_option '))and f[a-1].endswith(' in'):a-=1
  idx.update(range(a,e))
 return idx
label='Three' if n=='60'else 'Ten'
title=f"""import Std

/-! Four-colour Ramsey numbers and the seven-colour Schur consequence.

This file proves two IMPLICATIONS. The {label.lower()} local graph exclusions
are hypotheses, not axioms and not claimed to be proved in this file.
The two main statements are Schur.upperOf{label}Local and
Schur.schurOf{label}Local, at the end. Only the Lean standard library
is imported. Source sections are named after the larger development.
-/
"""
out=[title]
for m in order:
 f=(src/(m+'.lean')).read_text().splitlines()
 idx=declare(f,ranges[m])
 if m=='Pivot':idx.add(next(i for i,line in enumerate(f)if 'theorem total_nil 'in line))
 chapter=[]
 for j,ln in enumerate(f):
  keep=re.match(r'^(?:namespace|end|variable|section|open|set_option|include|omit|attribute)(?:\s|$)',ln)
  if j not in idx and (not keep or ln.endswith(' in')):continue
  if chapter and j in idx and j-1 not in idx:chapter.append('')
  if n=='59' and m=='DoubleHit' and ln in ('namespace Split','variable (s : Split E i V P H L)','include s','end Split'):continue
  if ln=='open Join Board Source Rect':continue
  if ln=='open Sixteen TriangleTree Fourteen':ln='open Sixteen TriangleTree'
  if ln.startswith('open ') and (n=='60' or m=='FiniteWindow'):
   a=[v for v in ln.split()[1:] if v in ('Reach','Price')]
   if not a:continue
   ln='open '+' '.join(a)
  chapter.append(ln)
 if idx:out.extend(['','/- '+m+' -/','section',*chapter,'end'])
out.extend(['',f'#check Schur.upperOf{label}Local',f'#print axioms Schur.upperOf{label}Local',
            f'#check Schur.schurOf{label}Local',f'#print axioms Schur.schurOf{label}Local',''])
text='\n'.join(out)
dest=q/('Local'+n+'.lean')
print(n,len(order),len(out),len(text))
assert not re.search(r'\b(axiom|admit|sorry|native_decide|implemented_by)\b',text)
dest.write_text(text)
with (src/'Standalone'/dest.name).open('rb')as f:
 assert dest.read_bytes()==f.read(), 'file differs'
print('Byte-for-byte match',dest.name)
work.cleanup()

