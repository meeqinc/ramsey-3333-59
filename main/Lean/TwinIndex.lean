import ContactFrame

/-! The last two colours need not be ordered in any of the three local
tests on a 16 by 14 rectangle. Use the existing 115 by 6 table of
colour orders. We only need one order with each fixed first colour. -/
namespace Schur.Join.Twin
open Sixteen Fourteen

def kept (y : Nat) := Nat.testBit
    0x80000106001030060480180501b1004c18a07804c22604a348066368d025c1203021f5c818c17efecf4d316ca5dff8fea06f1f7ee6d9afbdefff8b0f3bdeed9b5bdffffbffff7f000fffffbffffff3fff y
def columns := (List.range 651).filter kept
def rectangles := columns.flatMap fun y => [(y,U),(y,T)]
def partner (j : Nat) := if j%2=0 then j+1 else j-1
def index (a j : Nat) := Fourteen.lookup (6*a+j)%1024
def rev (b : Bool) := if b then Contact.reverseT else id

theorem counts : columns.length = 332 ∧ rectangles.length = 664 := by
  simp only [rectangles,List.length_flatMap]
  decide +kernel

theorem swapped : ∀ j : Fin 6, partner j < 6 ∧
    ∀ a : Fin 3, hue (partner j) a = hue j (Contact.reverseT a) := by decide +kernel

theorem rev_lt (b : Bool) {a : Nat} (ha : a < 3) : rev b a < 3 := by
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> cases b <;> decide

theorem rev_twice (b : Bool) {a : Nat} (ha : a < 3) : rev b (rev b a) = a := by
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> cases b <;> decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
theorem firstOrSecond : ∀ a : Fin 115, ∀ j : Fin 6,
    kept (index a j) = true ∨ kept (index a (partner j)) = true := by decide +kernel

theorem choose {a : Nat} {g : Nat → Nat} (ha : a < 115) (hg : Emb 3 g) :
    ∃ j < 6, kept (index a j) ∧ ∃ b, ∀ x, x < 3 → hue j x = g (rev b x) := by
  obtain ⟨j,hj,col⟩ := allHues hg
  rcases firstOrSecond ⟨a,ha⟩ ⟨j,hj⟩ with u|v
  · exact ⟨j,hj,u,false,col⟩
  obtain ⟨small,eq⟩ := swapped ⟨j,hj⟩
  exact ⟨_,small,v,true,fun x hx => (eq ⟨x,hx⟩).trans (col _ (rev_lt true hx))⟩

theorem fits {C : Edges} (v : Fourteen.Valid C) (z : Fourteen.Fits table C) :
    ∃ y ∈ columns, ∃ b f, Emb 14 f ∧ ∀ a d, a < 14 → d < 14 → a ≠ d →
      rev b (C (f a) (f d)) = paint (named y) a d := by
  obtain ⟨i,hi,f,g,hf,hg,same⟩ := z
  obtain ⟨j,hj,keep,b,col⟩ := choose hi hg
  let p := Fourteen.lookup (6*i+j) / 1024
  have data : Link i j (index i j) p := of_decide_eq_true (Fourteen.names i j hi hj)
  have m := permTest_ok data.2.1
  have comp := hf.comp m
  refine ⟨index i j,List.mem_filter.mpr ⟨List.mem_range.mpr data.1,keep⟩,b,_,comp,?_⟩
  intro x y hx hy ne
  have t := data.2.2 ⟨x,hx⟩ ⟨y,hy⟩ (fun e => ne (congrArg Fin.val e))
  have e := (same _ _ (m.lt x hx) (m.lt y hy) (m.ne x y hx hy ne)).symm.trans
    (t.2.trans (col _ t.1))
  have a := List.mem_range.mp (v.uses _ (List.mem_range.mpr (comp.lt x hx))
    _ (List.mem_range.mpr (comp.lt y hy)) (comp.ne x y hx hy ne))
  have de : C ((f ∘ slot p) x) ((f ∘ slot p) y) = rev b (paint (named (index i j)) x y) :=
    Classical.byContradiction (fun h => hg.ne _ _ a (rev_lt b t.1) h e)
  rw [de,rev_twice b t.1]
end Schur.Join.Twin
