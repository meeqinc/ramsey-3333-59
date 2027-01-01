import FourteenData

/-! Cover the 115 templates with the literal colour-labelled catalogue.
The ordered permutation of the three colours is arbitrary. -/
namespace Schur.Fourteen
open Sixteen
variable {C : Edges}

def hue (j : Nat) := slot (hues j)

set_option maxRecDepth 4096 in
theorem six : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∃ j : Fin 6, hue j.val 0 = a.val ∧ hue j.val 1 = b.val ∧ hue j.val 2 = c.val :=
  by decide +kernel

theorem allHues {g : Nat → Nat} (m : Emb 3 g) :
    ∃ j, j < 6 ∧ ∀ x, x < 3 → hue j x = g x := by
  obtain ⟨j,u,v,w⟩ := six ⟨g 0,m.lt _ (by decide)⟩ ⟨g 1,m.lt _ (by decide)⟩
    ⟨g 2,m.lt _ (by decide)⟩
    (fun e => m.ne 0 1 (by decide) (by decide) (by decide) (congrArg Fin.val e))
    (fun e => m.ne 0 2 (by decide) (by decide) (by decide) (congrArg Fin.val e))
    (fun e => m.ne 1 2 (by decide) (by decide) (by decide) (congrArg Fin.val e))
  refine ⟨j.val,j.isLt,?_⟩
  intro x hx
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl|rfl|rfl
  · exact u
  · exact v
  · exact w

def Link (i j k p : Nat) : Prop :=
  k < 651 ∧ permTest 14 (slot p) = true ∧
    ∀ x y : Fin 14, x ≠ y →
      paint (named k) x.val y.val < 3 ∧
      paint (table i) (slot p x.val) (slot p y.val) = hue j (paint (named k) x.val y.val)
instance (i j k p : Nat) : Decidable (Link i j k p) := by unfold Link;infer_instance

def witness (i j : Nat) : Bool :=
  let w := lookup (6*i+j)
  decide (Link i j (w%1024) (w/1024))

def Names := ∀ i j, i < 115 → j < 6 → witness i j = true

def NamedFits (C : Edges) : Prop :=
  ∃ k f, k < 651 ∧ Emb 14 f ∧
    ∀ a b, a < 14 → b < 14 → a ≠ b → C (f a) (f b) = paint (named k) a b

theorem rename (n : Names) (v : Valid C) (z : Fits table C) : NamedFits C := by
  obtain ⟨i,hi,f,g,hf,hg,same⟩ := z
  obtain ⟨j,hj,col⟩ := allHues hg
  let w := lookup (6*i+j)
  let k := w%1024
  let p := w/1024
  have data : Link i j k p := of_decide_eq_true (n i j hi hj)
  have m := permTest_ok data.2.1
  have b := hf.comp m
  refine ⟨k,_,data.1,b,?_⟩
  intro x y hx hy ne
  have t := data.2.2 ⟨x,hx⟩ ⟨y,hy⟩ (fun e => ne (congrArg Fin.val e))
  have e := (same _ _ (m.lt x hx) (m.lt y hy) (m.ne x y hx hy ne)).symm.trans
    (t.2.trans (col _ t.1))
  have a := List.mem_range.mp (v.uses _ (List.mem_range.mpr (b.lt x hx))
    _ (List.mem_range.mpr (b.lt y hy)) (b.ne x y hx hy ne))
  exact Classical.byContradiction (fun h => hg.ne _ _ a t.1 h e)

def Block (i : Nat) :=
    ∀ x : Fin 5, ∀ y : Fin 6, witness (5*i+x.val) y.val = true
instance (i : Nat) : Decidable (Block i) := by unfold Block;infer_instance

theorem combine (b : ∀ i, i < 23 → Block i) : Names := by
  intro i j hi hj
  have t := b (i/5) (by omega) ⟨i%5,by omega⟩ ⟨j,hj⟩
  change witness (5*(i/5)+i%5) j = true at t
  rwa [show 5*(i/5)+i%5=i by omega] at t
end Schur.Fourteen
