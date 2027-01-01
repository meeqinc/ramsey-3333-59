import FlatRows

/-! Projections used by the common high colour tests. At a solo centre,
a 16 by 14 rectangle with at least 79 occurrences of the common colour
has at least 15 long rows. At 78 both short rows have the degree bounds
of a long row in every other colour. -/
namespace Schur.F59
open Charge
variable {G : F59} {c i r x : Nat}

namespace RowCounts
variable {L : List Nat} {f : Nat → Nat}

theorem full (top : ∀ x ∈ L, f x ≤ 5) (amt : L.length * 5 ≤ total L f) :
    ∀ x ∈ L, f x = 5 := by
  intro x hx
  have cap := top x hx
  have z : total (L.erase x) f ≤ total (L.erase x) (fun _ => 5) :=
    total_le fun _ hu => top _ (List.mem_of_mem_erase hu)
  rw [total_const,List.length_erase_of_mem hx] at z
  rw [total_erase hx] at amt
  have p := List.length_pos_iff_exists_mem.mpr ⟨x,hx⟩
  omega

theorem short (ok : ∀ x ∈ L, f x = 4 ∨ f x = 5) (amt : total L f < L.length * 5) :
    ∃ x ∈ L, f x = 4 := by
  apply Classical.byContradiction
  intro h
  have all : total L f = total L (fun _ => 5) :=
    total_eq fun y hy => (ok y hy).resolve_left fun eq => h ⟨y,hy,eq⟩
  rw [all,total_const] at amt
  omega

theorem one (size : L.length = 16) (ok : ∀ x ∈ L, f x = 4 ∨ f x = 5)
    (amt : 79 ≤ total L f) : ∃ h ∈ L, ∀ x ∈ L.erase h, f x = 5 := by
  have top : ∀ x ∈ L, f x ≤ 5 := fun x hx => by have := ok x hx; omega
  by_cases a : L.length * 5 ≤ total L f
  · obtain ⟨h,hh⟩ := List.length_pos_iff_exists_mem.mp (show 0 < L.length by omega)
    exact ⟨h,hh,fun x hx => full top a x (List.mem_of_mem_erase hx)⟩
  obtain ⟨h,hh,e⟩ := short ok (Nat.lt_of_not_ge a)
  rw [total_erase hh] at amt
  refine ⟨h,hh,full (fun x hx => top x (List.mem_of_mem_erase hx)) ?_⟩
  rw [List.length_erase_of_mem hh]
  omega

theorem two (size : L.length = 16) (ok : ∀ x ∈ L, f x = 4 ∨ f x = 5)
    (amt : total L f = 78) : ∃ h ∈ L, ∃ k ∈ L.erase h,
    f h = 4 ∧ f k = 4 ∧ ∀ x ∈ (L.erase h).erase k, f x = 5 := by
  obtain ⟨h,hh,a⟩ := short ok (by omega)
  rw [total_erase hh] at amt
  have n := List.length_erase_of_mem hh
  have rest : ∀ x ∈ L.erase h, f x = 4 ∨ f x = 5 := fun _ hx => ok _ (List.mem_of_mem_erase hx)
  obtain ⟨k,hk,b⟩ := short rest (by omega)
  rw [total_erase hk] at amt
  refine ⟨h,hh,k,hk,a,b,full ?_ ?_⟩
  · intro x hx
    have := rest x (List.mem_of_mem_erase hx)
    omega
  rw [List.length_erase_of_mem hk]
  omega
end RowCounts

abbrev width (G : F59) (c i r x : Nat) := deg G.E (G.N r i) c x
def OtherFourteen (G : F59) (c x : Nat) : Prop :=
  ∀ j ∈ G.P.erase c, 14 ≤ G.d x j

theorem oppositeDegree (rv : r ∈ G.V) (cp : c ∈ G.P) (ip : i ∈ G.P.erase c)
    (hx : x ∈ G.N r c) :
    G.width c i r x ≤ 5 ∧ G.d x c ≤ 11 + G.width c i r x := by
  have xv := ((nbr_mem G.good).mp hx).1
  have a := threeDegree (G.good.neighbors xv c)
    (by rw [List.length_erase_of_mem cp,G.p]) ip (G.rev rv hx)
  unfold width d N
  rw [interchange G.good rv xv,degree_list G.good c x xv]
  exact a

structure HighBox (G : F59) (c i r : Nat) : Prop where
  cp : c ∈ G.P
  ip : i ∈ G.P.erase c
  rv : r ∈ G.V
  solo : G.Solo r c
  rows : ∀ x ∈ G.N r c, G.Meets x c ∧ (G.width c i r x = 4 ∨ G.width c i r x = 5)
  cols : ∀ y ∈ G.N r i, G.Meets y c ∧ 2 ≤ G.width i c r y ∧ G.width i c r y ≤ 5

theorem CommonPattern.box (hp : G.CommonPattern c) (rv : r ∈ G.V)
    (s : G.Solo r c) (ip : i ∈ G.P.erase c) : G.HighBox c i r := by
  refine ⟨hp.cp,ip,rv,s,?_,?_⟩
  · intro x hx
    have a := oppositeDegree rv hp.cp ip hx
    have b : 15 ≤ G.d x c := hp.hi x ((nbr_mem G.good).mp hx).1
    exact ⟨b,by omega⟩
  intro y hy
  have yv := ((nbr_mem G.good).mp hy).1
  have ne : c ≠ i := fun e => G.good.colors.not_mem_erase (e.symm ▸ ip)
  have a := oppositeDegree rv (List.mem_of_mem_erase ip) ((List.mem_erase_of_ne ne).mpr hp.cp) hy
  have b := (hp.lowDegrees yv ip).1
  exact ⟨hp.hi y yv,by omega,a.1⟩

def OneGap (G : F59) : Prop :=
  ∃ c i r, G.HighBox c i r ∧
    (∃ h ∈ G.N r c, ∀ x ∈ (G.N r c).erase h, G.width c i r x = 5) ∧
    ∃ e : Nat → Nat, total (G.N r c) e ≤ 7 ∧
      ∀ x ∈ G.N r c, e x = 0 → G.width c i r x = 5 ∧ G.OtherFourteen c x

def TwoGaps (G : F59) : Prop :=
  ∃ c i r, G.HighBox c i r ∧
    (∃ h ∈ G.N r c, ∃ k ∈ (G.N r c).erase h,
      G.width c i r h = 4 ∧ G.width c i r k = 4 ∧
      ∀ x ∈ ((G.N r c).erase h).erase k, G.width c i r x = 5) ∧
    ∃ e : Nat → Nat, total (G.N r c) e ≤ 1 ∧
      ∀ x ∈ G.N r c, e x = 0 ∨ G.width c i r x = 4 → G.OtherFourteen c x

theorem NarrowWindow.rows (w : G.NarrowWindow) : G.OneGap ∨ G.TwoGaps := by
  obtain ⟨c,hp,r,rv,s,few,i,ip,u⟩ := w
  have box := hp.box rv s ip
  have sz : (G.N r c).length = 16 := (degree_list G.good c r rv).symm.trans s.1
  have ok := fun x hx => (box.rows x hx).2
  rcases u with a|⟨a,b⟩
  · refine .inl ⟨c,i,r,box,RowCounts.one sz ok a,G.exc c,few,?_⟩
    intro x hx e
    have xv := ((nbr_mem G.good).mp hx).1
    have solo := G.zeroExc hp.cp xv e
    have eq := (oppositeDegree rv hp.cp ip hx).2
    have top := (oppositeDegree rv hp.cp ip hx).1
    refine ⟨by have := solo.1; omega,?_⟩
    intro j jp
    have ne : j ≠ c := fun a => G.good.colors.not_mem_erase (a ▸ jp)
    exact Nat.le_of_eq (solo.2 j (List.mem_of_mem_erase jp) ne).symm
  refine .inr ⟨c,i,r,box,RowCounts.two sz ok a,G.fullException c,b,?_⟩
  intro x hx h j jp
  apply (hp.lowDegrees ((nbr_mem G.good).mp hx).1 jp).2
  rcases h with eq|short
  · exact eq
  have q := (oppositeDegree rv hp.cp ip hx).2
  simp [fullException,show G.d x c ≠ 16 by omega]
end Schur.F59

namespace Schur
theorem fromNarrowRows (side : OneSideForbidden)
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (grid : ∀ G : F59, ¬G.LocalRows) (one : ∀ G : F59, ¬G.OneGap)
    (two : ∀ G : F59, ¬G.TwoGaps)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) : Bound 4 58 :=
  fromFlatRows side m15 m16 nm p x five four grid
    (fun G h => h.rows.elim (one G) (two G)) large weighted
end Schur
