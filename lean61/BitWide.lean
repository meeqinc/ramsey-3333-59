import Lean
import BitProof

/-! This notation only builds applications of BitProof.start and
BitProof.step. The elaborator cannot provide truth values or assert
that a clause is empty. The final equality is checked by the kernel. -/
namespace Schur.BitProof
open Lean Elab Term

/-- Each chunk contains little-endian 64-bit instructions followed
by a sentinel bit. Even w denotes input w/2. Otherwise two prior indices
of 23 bits each occur after bit zero, followed by the pivot. -/
syntax "resolveWide% " term:max " via " "[" num,* "]" : term

elab_rules : term
  | `(resolveWide% $f:term via [$xs:num,*]) => do
    let cf ← elabTerm f (some (← mkArrow (mkConst ``Nat) (mkConst ``Nat)))
    let a := mkApp (mkConst ``Schur.BitProof.start) cf
    let b := mkApp (mkConst ``Schur.BitProof.step) cf
    let mut bank : Array Expr := #[]
    for part in xs.getElems do
      let mut n := part.getNat
      for _ in [:n.log2 / 64] do
        let r := n &&& 0xffffffffffffffff
        n := n >>> 64
        if r%2 == 0 then
          bank := bank.push (mkApp a (mkRawNatLit (r >>> 1)))
        else
          let some u := bank[(r >>> 1) &&& 0x7fffff]? | throwError "bad left index"
          let some v := bank[(r >>> 24) &&& 0x7fffff]? | throwError "bad right index"
          bank := bank.push (mkApp3 b u v (mkRawNatLit (r >>> 47)))
      if n != 1 then throwError "missing chunk sentinel"
    let some e := bank.back? | throwError "no instructions"
    pure e

end Schur.BitProof
