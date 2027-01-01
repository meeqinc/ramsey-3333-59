import JoinProposal

/-! The route of each of the 120 ordered choices of root is checked
without assuming vertex transitivity, or a fixed group size. -/
namespace Schur.Join.Orbit
open Sixteen Fourteen

def kind (k : Nat) := if k % 2 = 0 then U else T
def decode (i : Nat) : Tables :=
  ⟨15,15,15,kind (i/64),kind (i/32),kind (i/16),i%16⟩
def position (m : Tables) :=
  16*(4*typeBit m.X + 2*typeBit m.Y + typeBit m.T) + m.root
def word (m : Tables) := (proposal >>> (68*position m)) % 2^68
def whichRoot (m : Tables) := word m % 128
def swapped (m : Tables) := (word m).testBit 7
def permZ (m : Tables) := word m >>> 8

def checkMap (t p : Nat) (flip : Bool) :=
  permTest 15 (slot p) &&
  decide (∀ a b : Fin 15, a.val ≠ b.val →
    (if flip then exchange else id) (paint t (slot p a.val) (slot p b.val)) = paint t a.val b.val)

theorem checkMap_ok {t p : Nat} {flip : Bool} (h : checkMap t p flip) :
    Change 15 t 15 t (slot p) (if flip then exchange else id) := by
  simp only [checkMap,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨rfl,permTest_ok h.1,fun i j hi hj ne => h.2 ⟨i,hi⟩ ⟨j,hj⟩ ne⟩

def rootCheck (b : Nat) (m : Tables) : Bool :=
  let p := permZ m
  let i := whichRoot m
  let w := swapped m
  let d := decode i
  decide (i ∈ kept b) && d.T == m.T && slot p d.root == m.root &&
    d.X == (if w then m.Y else m.X) && d.Y == (if w then m.X else m.Y) &&
    checkMap m.T p w

deriving instance DecidableEq for Tables

def verify (b : Nat) :=
  (layouts b).all (rootCheck b) &&
  (kept b).all (fun i => decide (decode i ∈ layouts b))

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
theorem fiveOK : verify 5 := by decide +kernel
theorem fourOK : verify 4 := by decide +kernel

theorem certified {b : Nat} (bb : b = 4 ∨ b = 5) : verify b := by
  rcases bb with rfl|rfl
  · exact fourOK
  exact fiveOK

variable {G : F59} {s c r i j k b : Nat} {f g w : Nat → Nat} {m : Tables}

theorem kept_ok (bb : b = 4 ∨ b = 5) (ok : i ∈ kept b) : decode i ∈ layouts b := by
  have q := Bool.and_eq_true_iff.mp (certified bb)
  exact of_decide_eq_true (List.all_eq_true.mp q.2 i ok)

theorem shift (bb : b = 4 ∨ b = 5) (inL : m ∈ layouts b)
    (a : Present G s c r i j k m f g w) :
    ∃ h ∈ kept b, ∃ f' g' w', Present G s c r i j k (decode h) f' g' w' ∨
      Present G s c r j i k (decode h) f' g' w' := by
  have raw := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (certified bb)).1 _ inL
  simp only [rootCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at raw
  obtain ⟨⟨⟨⟨⟨ok,t⟩,root⟩,x⟩,y⟩,perm⟩ := raw
  have cp := checkMap_ok perm
  obtain ⟨l,rn,hx,hy,ht⟩ := which.mp (kept_ok bb ok)
  have e := (which.mp inL).1
  let d := decode (whichRoot m)
  have hs : Listed d.nx d.X ∧ Listed d.ny d.Y ∧ Listed d.nt d.T :=
    ⟨.inr ⟨.inl l.1,hx⟩,.inr ⟨.inl l.2.1,hy⟩,.inr ⟨.inl l.2.2.1,ht⟩⟩
  have rt : (w ∘ slot (permZ m)) d.root = r := (congrArg w root).trans a.atRoot
  have d0 := a.sizes.1.trans e.1
  have d1 := a.sizes.2.1.trans e.2.1
  have d2 := a.sizes.2.2.trans e.2.2.1
  have rx : Placed G.E (G.N r i) j c m.X 15 f := e.1 ▸ a.rows
  have cy : Placed G.E (G.N r j) i c m.Y 15 g := e.2.1 ▸ a.columns
  have tz : Placed G.E (G.N s c) i j m.T 15 w := e.2.2.1 ▸ a.mark
  cases h : swapped m with
  | false =>
    rw [h] at cp x y
    change d.X = m.X at x
    change d.Y = m.Y at y
    change d.T = m.T at t
    refine ⟨_,ok,f,g,w ∘ slot (permZ m),.inl ⟨a.colors,a.sv,a.rv,hs,⟨d0,d1,d2⟩,?_,?_,?_,rn,rt⟩⟩
    · exact (show Placed G.E (G.N r i) j c d.X 15 f from x.symm ▸ rx)
    · exact (show Placed G.E (G.N r j) i c d.Y 15 g from y.symm ▸ cy)
    · have q : Placed G.E (G.N s c) i j m.T 15 (w ∘ slot (permZ m)) := cp.ordinary tz
      exact (show Placed G.E (G.N s c) i j d.T 15 (w ∘ slot (permZ m)) from t.symm ▸ q)
  | true =>
    rw [h] at cp x y
    change d.X = m.Y at x
    change d.Y = m.X at y
    change d.T = m.T at t
    refine ⟨_,ok,g,f,w ∘ slot (permZ m),.inr ⟨a.colors.rotate.flipLast,a.sv,a.rv,hs,
      ⟨d1,d0,d2⟩,?_,?_,?_,rn,rt⟩⟩
    · exact (show Placed G.E (G.N r j) i c d.X 15 g from x.symm ▸ cy)
    · exact (show Placed G.E (G.N r i) j c d.Y 15 f from y.symm ▸ rx)
    · have q : Placed G.E (G.N s c) j i m.T 15 (w ∘ slot (permZ m)) :=
        cp.placed tz (exchangeNames a.colors.ij)
      exact (show Placed G.E (G.N s c) j i d.T 15 (w ∘ slot (permZ m)) from t.symm ▸ q)
end Schur.Join.Orbit
