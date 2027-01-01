import SourceChart
import SourcePerm

/-! Variable Z and W sizes. The same input can cover several size pairs
and either side of the cut at fourteen. Every pair admitted by the
arithmetic constraints is considered, even when a model is impossible
for other reasons. -/
namespace Schur.Join.Source
open Board Encoding Encoding.Augmented
variable {m : Tables} {u v f g : Nat → Nat} {nz nw a : Nat}
  {M : Mat} {B : List Choice} {F : Edges}

def zForms (K : Grid) (m : Tables) (f : Nat → Nat) (nz : Nat) :=
  if 15 ≤ nz then high K #[] f (firstZ m) nz 2 1 else zStar K m f nz

def wForms (K H : Grid) (m : Tables) (f : Nat → Nat) (nz nw : Nat) :=
  if 15 ≤ nw then high K H f (firstW m nz) nw 3 m.rest.length else [K]

def rangeOK (H : Grid) (m : Tables) (nz nw : Nat) :=
  decide (nw<15) || known H (firstW m nz) m.rest.length

def variableCheck (m : Tables) (u v : Nat → Nat) (nz nw : Nat) (f : Nat → Nat)
    (M : Mat) (B : List Choice) :=
  let K := base m u v nz f
  if B.isEmpty then eachDomain K M
  else
    let H := internal m u v nz
    rangeOK H m nz nw && checked K [zForms K m f nz,wForms K H m f nz nw] M B

theorem hasNormalZ (g : OK 59 F) (p : View (pull F (complete f)) m u v nz nw)
    (h : Extra (pull F (complete f)) m nz nw) :
    HasGrid F (zForms (base m u v nz f) m f nz) := by
  have z := h.1
  have lim := p.caps
  unfold NormalZ at z
  unfold zForms
  split <;> rename_i a
  · rw [ite_eq_left a] at z
    exact highSound g (fitsBase g p) (fun _ _ _ _ _ => by omega) (by omega) z
  rw [ite_eq_right a] at z
  exact hasZ g p z

theorem hasNormalW (g : OK 59 F) (p : View (pull F (complete f)) m u v nz nw)
    (h : Extra (pull F (complete f)) m nz nw)
    (bound : rangeOK (internal m u v nz) m nz nw = true) :
    HasGrid F (wForms (base m u v nz f) (internal m u v nz) m f nz nw) := by
  have lim := p.caps
  unfold wForms
  split <;> rename_i a
  · have q := (Bool.or_eq_true_iff.mp bound).resolve_left (by simp;omega)
    exact highSound g (fitsBase g p) (knownSound p.good (fitsInternal p) q)
      (by omega) (h.2 a)
  exact ⟨_,List.mem_singleton.mpr rfl,fitsBase g p⟩

theorem variableSound (pass : variableCheck m u v nz nw f M B = true)
    (pr : Refuted M B) : Blocks m u v nz nw f (fun E => Extra E m nz nw) := by
  intro F g E p extra
  unfold variableCheck at pass
  dsimp only at pass
  split at pass
  · rename_i h
    have nil := List.isEmpty_iff.mp h
    exact pr.noModel g (domainProof (fitsBase g p) pass) (by simp [nil,Augmented.Compatible])
  obtain ⟨k,t⟩ := Bool.and_eq_true_iff.mp pass
  refine impossible g (fitsBase g p) ?_ t pr
  intro L hl
  rcases List.mem_cons.mp hl with rfl|hl
  · exact hasNormalZ g p extra
  obtain rfl := List.mem_singleton.mp hl
  exact hasNormalW g p extra k

def checkVar (m : Tables) (u v : Nat → Nat) (nz nw : Nat) (f : Nat → Nat)
    (M : Mat) (B : List Choice) :=
  permOK f && variableCheck m u v nz nw f M B

def ValidSize (m : Tables) (nz nw : Nat) : Prop :=
  firstW m nz + nw = 59 ∧ nz ≤ 16 ∧ nw ≤ 16 ∧ 10 ≤ nz ∧ 10 ≤ nw

def CertifiedVariable (m : Tables) (u v : Nat → Nat) (nz nw : Nat) : Prop :=
  ValidSize m nz nw → ∃ f M B, checkVar m u v nz nw f M B = true ∧ Refuted M B

theorem CertifiedVariable.sound (p : CertifiedVariable m u v nz nw) :
    Variable m u v nz nw := by
  intro F g E z h
  obtain ⟨f,M,B,r,pr⟩ := p ⟨z.total,z.caps⟩
  obtain ⟨perm,test⟩ := Bool.and_eq_true_iff.mp r
  exact changeNames (g:=interleave m nz) (permProof perm) (variableSound test pr) F g z h

def CheckedMarked (n : Nat) : Prop :=
  ∀ h, Marked.belongs n h → ∀ nz nw, (n=15 → nz ≤ 14) →
    CertifiedVariable (Marked.dest h) (markedX h) (markedY h) nz nw

open Orbit in
def CheckedFive : Prop :=
  ∀ e a d, (e,a,d) ∈ finalCases 5 →
    ∀ nz nw, nz ≤ 14 →
    CertifiedVariable (decode e) (flatX (decode e) a) (flatY (decode e) d) nz nw

theorem markProof {n} (p : CheckedMarked n) : MarkedInputs n :=
  fun h k _ _ l => (p h k _ _ l).sound

theorem fiveProof (p : CheckedFive) : FiveInputs :=
  fun e a d h _ _ l => (p e a d h _ _ l).sound

end Schur.Join.Source
