import BoardGrid

/-! Semantic obligations in the candidate instance's numbering. Each
exclusion may use the numbering and anchor of its own verified input.
The conditions concern colourings only. Their eventual CNF refutations
are independent obligations; none is assumed as an axiom. -/
namespace Schur.Join.Board
open Fourteen
variable {E : Edges} {m : Tables} {f u v : Nat → Nat} {nz nw z n : Nat}

def Blocks (m : Tables) (u v : Nat → Nat) (nz nw : Nat) (f : Nat → Nat)
    (more : Edges → Prop) : Prop :=
  ∀ F, Encoding.OK 59 F →
    let E := pull F (complete f)
    View E m u v nz nw → more E → False

theorem contradict {more : Edges → Prop} (p : View E m u v nz nw) (q : more E)
    (perm : Emb 59 f) (b : Blocks m u v nz nw f more) : False := by
  obtain ⟨F,ok,eq⟩ := rename59 p.good perm
  have a := b F ok
  change View (pull F (complete f)) _ _ _ _ _ → more (pull F (complete f)) → False at a
  rw [eq] at a
  exact a p q

def Fixed (m : Tables) (u v : Nat → Nat) (f : Nat → Nat) (a : Nat) :=
  Blocks m u v 14 14 f (fun E => StarZ E m 14 ∧ StarW E m 14 14 a)
def Variable (m : Tables) (u v : Nat → Nat) (nz nw : Nat) :=
  Blocks m u v nz nw (interleave m nz) (fun E => Extra E m nz nw)

def MarkedInputs (n : Nat) :=
  ∀ h, Marked.belongs n h → ∀ nz nw, (n=15 → nz ≤ 14) →
    Variable (Marked.dest h) (markedX h) (markedY h) nz nw

def SoloInputs :=
  ∀ e y a, (e,y,a) ∈ Contact.placements →
    ∃ f, Emb 14 f ∧ ∃ z < 5, Fixed (contactSheet e y) (contactX e) (contactY y a)
      (shuffle 17 14 f) z

open Orbit in
def FourInputs :=
  ∀ e a d, (e,a,d) ∈ finalCases 4 →
    let m := decode e
    ∃ z < 5, ∃ f, (f=id ∨ f=interleave m 14) ∧ Fixed m (flatX m a) (flatY m d) f z

open Orbit in
def FiveInputs :=
  ∀ e a d, (e,a,d) ∈ finalCases 5 →
    ∀ nz nw, nz ≤ 14 →
      Variable (decode e) (flatX (decode e) a) (flatY (decode e) d) nz nw

theorem markCases (test : MarkedInputs n) : CutTest n := by
  intro h h0 nz nw low E p q
  exact contradict p q p.inter (test h h0 nz nw low)

theorem soloCases (test : SoloInputs) : SoloTest := by
  intro e y a h
  obtain ⟨f,w,z,hz,t⟩ := test _ _ _ h
  exact ⟨z,hz,fun _ p q r => contradict p ⟨q,r⟩ (shuffleOK (by decide) w) t⟩

theorem fourCases (test : FourInputs) : FourTest := by
  intro e a d h
  obtain ⟨z,hz,f,w,t⟩ := test _ _ _ h
  refine ⟨z,hz,?_⟩
  intro E p q r
  have perm : Emb 59 f := by
    rcases w with rfl|rfl
    · exact ⟨fun _ a => a,fun _ _ _ _ ne => ne⟩
    exact p.inter
  exact contradict p ⟨q,r⟩ perm t

theorem fiveCases (test : FiveInputs) : FiveTest := by
  intro e a d h nz nw low E p q
  exact contradict p q p.inter (test e a d h nz nw low)

end Schur.Join.Board
