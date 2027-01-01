import JoinOverlap
import GraphCNF

/-! Use the numbering in the graph inputs. At the receiver the
two displayed arms have colours 0 and 1, the sender has colour 2,
and the remaining arm has colour 3. No relation is assumed between
these names and the natural numbers in the original palette. -/
namespace Schur.Join.Board
open Sixteen TriangleTree F59
variable {G : F59} {c i j k x y r s : Nat} {f g w : Nat → Nat} {m : Tables}

def tint (c i j x : Nat) := if x=i then 0 else if x=j then 1 else if x=c then 2 else 3
def skip (d a : Nat) := if a<d then a else a+1
def rename (E : Edges) (c i j : Nat) (v : Nat → Nat) : Edges :=
  fun a b => tint c i j (E (v a) (v b))

theorem bounded (c i j a : Nat) : tint c i j a < 4 := by
  unfold tint
  repeat' split
  all_goals decide

theorem names (p : G.Triple c i j k) :
    tint c i j i = 0 ∧ tint c i j j = 1 ∧ tint c i j c = 2 ∧ tint c i j k = 3 := by
  simp [tint,p.ci,p.rotate.ci,Ne.symm p.ij,Ne.symm p.ik,Ne.symm p.jk,Ne.symm p.rotate.rotate.ci]

theorem inject (p : G.Triple c i j k) (xv : x ∈ G.P) (yv : y ∈ G.P)
    (e : tint c i j x = tint c i j y) : x = y := by
  obtain ⟨a,b,d,h⟩ := names p
  rcases p.covers x xv with rfl|rfl|rfl|rfl <;>
    rcases p.covers y yv with rfl|rfl|rfl|rfl <;> first | rfl | omega

theorem ordered (p : G.Triple c i j k) {v : Nat → Nat}
    (member : ∀ x, x < 59 → v x ∈ G.V)
    (inj : ∀ x y, x < 59 → y < 59 → x ≠ y → v x ≠ v y) :
    Encoding.OK 59 (rename G.E c i j v) := by
  refine ⟨List.nodup_range,List.nodup_range,?_,?_,?_⟩
  · intro x hx y hy
    unfold rename
    rw [G.good.symm _ (member x (List.mem_range.mp hx)) _ (member y (List.mem_range.mp hy))]
  · intro x hx y hy ne
    exact List.mem_range.mpr (bounded _ _ _ _)
  intro x hx y hy z hz xy xz yz u t
  have a := List.mem_range.mp hx
  have b := List.mem_range.mp hy
  have d := List.mem_range.mp hz
  have xv := member x a
  have yv := member y b
  have zv := member z d
  have ixy := inj x y a b xy
  have ixz := inj x z a d xz
  have iyz := inj y z b d yz
  have st := G.good.uses _ xv _ yv ixy
  exact G.good.triangle _ xv _ yv _ zv ixy ixz iyz
    (inject p st (G.good.uses _ xv _ zv ixz) u)
    (inject p (G.good.uses _ yv _ zv iyz) st t)

theorem onX (_p : G.Triple c i j k) (e : x ≠ i) :
    tint c i j x = skip 0 (relabel j c x) := by
  unfold tint relabel skip
  repeat' split
  all_goals omega

theorem onY (_p : G.Triple c i j k) (e : x ≠ j) :
    tint c i j x = skip 1 (relabel i c x) := by
  unfold tint relabel skip
  repeat' split
  all_goals omega

theorem onT (_p : G.Triple c i j k) (e : x ≠ c) :
    tint c i j x = skip 2 (relabel i j x) := by
  unfold tint relabel skip
  repeat' split
  all_goals omega

theorem other {x a b : Nat} (v : r ∈ G.V) (ha : a ∈ G.N r x) (hb : b ∈ G.N r x)
    (ne : a ≠ b) : G.E a b ≠ x := by
  obtain ⟨av,na,ra⟩ := (nbr_mem G.good).mp ha
  obtain ⟨bv,nb,rb⟩ := (nbr_mem G.good).mp hb
  exact fun t => G.good.triangle r v a av b bv (Ne.symm na) (Ne.symm nb) ne
    (ra.trans rb.symm) (t.trans ra.symm)

end Schur.Join.Board
