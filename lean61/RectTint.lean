import BoardGrid
import MixedTables

/-! Use the same four numerical colours for all rectangular tests,
with no assumption on the number of vertices of the ambient graph. -/
namespace Schur.Join.Rect
open Sixteen
variable {P V : List Nat} {E : Edges} {c i j k x y r a b : Nat}

structure Palette (P : List Nat) (c i j : Nat) : Prop where
  nd : P.Nodup
  len : P.length=4
  cp : c ∈ P
  ip : i ∈ P
  jp : j ∈ P
  ci : c ≠ i
  cj : c ≠ j
  ij : i ≠ j

def tone (c i j : Nat) := Board.tint j c i
def colour (E : Edges) (c i j : Nat) : Edges := fun x y => tone c i j (E x y)

theorem Palette.labels (p : Palette P c i j) :
    tone c i j c = 0 ∧ tone c i j i = 1 ∧ tone c i j j = 2 := by
  simp [tone,Board.tint,Ne.symm p.ci,Ne.symm p.cj,Ne.symm p.ij]

theorem Palette.other (_p : Palette P c i j) {v} (vc : v ≠ c) (vi : v ≠ i) (vj : v ≠ j) :
    tone c i j v = 3 := by
  simp [tone,Board.tint,vc,vi,vj]

theorem Palette.fourth (p : Palette P c i j) :
    ∃ k ∈ P, k ≠ c ∧ k ≠ i ∧ k ≠ j ∧ ∀ x ∈ P, x=c ∨ x=i ∨ x=j ∨ x=k := by
  have v := (List.mem_erase_of_ne (Ne.symm p.ci)).mpr p.ip
  have w := (List.mem_erase_of_ne (Ne.symm p.ij)).mpr
    ((List.mem_erase_of_ne (Ne.symm p.cj)).mpr p.jp)
  have s : (((P.erase c).erase i).erase j).length = 1 := by
    rw [List.length_erase_of_mem w,List.length_erase_of_mem v,List.length_erase_of_mem p.cp,p.len]
  obtain ⟨k,e⟩ := List.length_eq_one_iff.mp s
  have t : k ∈ ((P.erase c).erase i).erase j := by rw [e];simp
  have l := List.mem_of_mem_erase t
  have a := List.mem_of_mem_erase l
  refine ⟨k,List.mem_of_mem_erase a,fun q => p.nd.not_mem_erase (q ▸ a),
    fun q => (p.nd.erase c).not_mem_erase (q ▸ l),fun q => ((p.nd.erase c).erase i).not_mem_erase
      (q ▸ t),?_⟩
  intro x hx
  by_cases h : x=c
  · exact .inl h
  by_cases u : x=i
  · exact .inr (.inl u)
  by_cases z : x=j
  · exact .inr (.inr (.inl z))
  have r := (List.mem_erase_of_ne z).mpr ((List.mem_erase_of_ne u).mpr
    ((List.mem_erase_of_ne h).mpr hx))
  rw [e] at r
  exact .inr (.inr (.inr (by simpa using r)))

theorem Palette.eq (p : Palette P c i j) (a : x ∈ P) (b : y ∈ P) :
    tone c i j x = tone c i j y ↔ x=y := by
  obtain ⟨k,_,kc,ki,kj,cover⟩ := p.fourth
  have e := p.other kc ki kj
  obtain ⟨e0,e1,e2⟩ := p.labels
  constructor
  · intro h
    rcases cover x a with rfl|rfl|rfl|rfl <;>
      rcases cover y b with rfl|rfl|rfl|rfl <;> first | rfl | omega
  exact congrArg _

theorem Palette.good (p : Palette P c i j) (q : Good E V P) :
    Good (colour E c i j) V (List.range 4) := by
  refine ⟨q.vertices,List.nodup_range,fun _ h _ l => congrArg _ (q.symm _ h _ l),
    fun _ _ _ _ _ => List.mem_range.mpr (Board.bounded _ _ _ _),?_⟩
  intro x hx y hy z hz xy xz yz t s
  exact q.triangle x hx y hy z hz xy xz yz
    ((p.eq (q.uses _ hx _ hy xy) (q.uses _ hx _ hz xz)).mp t)
    ((p.eq (q.uses _ hy _ hz yz) (q.uses _ hx _ hy xy)).mp s)

theorem Palette.bit (p : Palette P c i j) (q : Good E V P)
    (xv : x ∈ V) (yv : y ∈ V) (kp : k ∈ P) :
    Schur.bit (colour E c i j) (tone c i j k) x y = Schur.bit E k x y := by
  by_cases e : x=y
  · simp [Schur.bit,e]
  simp [Schur.bit,colour,e,p.eq (q.uses _ xv _ yv e) kp]

theorem Palette.deg (p : Palette P c i j) (q : Good E V P)
    (xv : x ∈ V) (kp : k ∈ P) :
    Schur.deg (colour E c i j) V (tone c i j k) x = Schur.deg E V k x :=
  total_eq fun _ h => p.bit q xv h kp

end Schur.Join.Rect
