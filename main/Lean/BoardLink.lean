import BoardGroups

/-! Recover the exact list of positions for the neighbourhood of
the sender. In particular the clauses forbidding colour 2 at every
other position follow from surjectivity of the marked chart. -/
namespace Schur.Join.Board
open Sixteen F59
variable {G : F59} {s c r i j k nz nw x a : Nat} {m : Tables}
  {f g w z h u v : Nat → Nat}

def link (m : Tables) (u v : Nat → Nat) (nz a : Nat) :=
  if a=m.root then 0 else
  if paint m.T m.root a = 0 then 1+u a else
  if paint m.T m.root a = 1 then 1+m.nx+v a else
  firstW m nz + m.rest.idxOf a

variable (P : Layout G s c r i j k m u v nz nw f g w z h)
include P

theorem Layout.lengths : nz ≤ 16 ∧ nw ≤ 16 ∧ 10 ≤ nz ∧ 10 ≤ nw := by
  have up := G.cap P.view.rv P.view.colors.cp
  have vp := G.cap P.view.rv (List.mem_of_mem_erase P.view.colors.kp)
  have xp := G.cap P.view.rv (List.mem_of_mem_erase P.view.colors.ip)
  have yp := G.cap P.view.rv (List.mem_of_mem_erase P.view.colors.jp)
  have tot := P.total
  rw [P.zsize] at up
  rw [P.wsize] at vp
  rw [P.view.sizes.1] at xp
  rw [P.view.sizes.2.1] at yp
  unfold firstW firstZ at tot
  omega

theorem Layout.send : firstZ m < 59 ∧ place m nz r f g z h (firstZ m) = s := by
  have len := P.total
  unfold firstW at len
  have b := P.lengths.2.2.1
  exact ⟨by omega,(inZ (a:=0) (by omega : 0<nz)).1.trans P.origin⟩

theorem Layout.linked (ha : a < m.nt) :
    link m u v nz a < 59 ∧ place m nz r f g z h (link m u v nz a) = w a := by
  have len := P.total
  unfold firstW firstZ at len
  by_cases e : a=m.root
  · subst a
    simp [link,place,P.view.atRoot]
  have lt := P.view.mark.colour _ _ P.view.root ha (Ne.symm e)
  by_cases l : paint m.T m.root a = 0
  · have left : a ∈ m.left := memSection.mpr ⟨ha,Ne.symm e,l⟩
    have bound := P.compatible.left.1 _ left
    rw [link,ite_eq_right e,ite_eq_left l]
    exact ⟨by omega,(inX bound).1.trans (P.ex a left)⟩
  by_cases d : paint m.T m.root a = 1
  · have right : a ∈ m.right := memSection.mpr ⟨ha,Ne.symm e,d⟩
    have bound := P.compatible.right.1 _ right
    rw [link,ite_eq_right e,ite_eq_right l,ite_eq_left d]
    exact ⟨by omega,(inY bound).1.trans (P.ey a right)⟩
  have two : paint m.T m.root a = 2 := by
    unfold TriangleTree.relabel at lt
    split at lt
    · omega
    split at lt <;> omega
  have rest : a ∈ m.rest := memSection.mpr ⟨ha,Ne.symm e,two⟩
  obtain ⟨a1,a2⟩ := P.prefixW a rest
  rw [link,ite_eq_right e,ite_eq_right l,ite_eq_right d]
  exact ⟨by unfold firstW firstZ;omega,inW.1.trans a2⟩

theorem Layout.marked (hx : x < 59) (ne : x ≠ firstZ m) :
    rename G.E c i j (place m nz r f g z h) (firstZ m) x = 2 ↔
      ∃ a < m.nt, link m u v nz a = x := by
  unfold rename
  rw [P.send.2]
  constructor
  · intro e
    have eq := inject P.view.colors
      (G.good.uses _ P.view.sv _ (P.zone hx).1
        (by rw [←P.send.2];exact P.injective P.send.1 hx (Ne.symm ne)))
      P.view.colors.cp (e.trans (names P.view.colors).2.2.1.symm)
    have t : place m nz r f g z h x ∈ G.N s c := by
      exact (nbr_mem G.good).mpr ⟨(P.zone hx).1,
        by rw [←P.send.2];exact P.injective hx P.send.1 ne,eq⟩
    obtain ⟨a,ha,ea⟩ := P.view.mark.covers _ t
    obtain ⟨bound,h⟩ := P.linked ha
    refine ⟨a,ha,?_⟩
    exact Classical.byContradiction (fun miss => P.injective bound hx miss (h.trans ea))
  rintro ⟨a,ha,rfl⟩
  rw [(P.linked ha).2,((nbr_mem G.good).mp (P.view.mark.member _ ha)).2.2]
  exact (names P.view.colors).2.2.1

end Schur.Join.Board
