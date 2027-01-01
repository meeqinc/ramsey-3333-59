import RectChart

/-! Abstract extraction of an induced, numbered part of a four-colour
graph and its necessary local neighbourhood tests. -/
namespace Schur.Join.Rect
open Sixteen Fourteen Board
variable {E : Edges} {f : Nat → Nat} {V S : List Nat} {m v c : Nat}

structure Piece (E : Edges) (V : List Nat) (m : Nat) (f : Nat → Nat) : Prop where
  good : Good E V (List.range 4)
  pts : Names V m f

theorem Fits.mono {n p t : Nat} (q : Fits E S c n t) (le : n ≤ p) : Fits E S c p t := by
  obtain ⟨g,l,r,e⟩ := q
  exact ⟨g,fun _ h => Nat.lt_of_lt_of_le (l _ h) le,r,e⟩

namespace Piece
variable (p : Piece E V m f)
include p

theorem ok : Encoding.OK m (pull E f) := by
  refine ⟨List.nodup_range,p.good.colors,?_,?_,?_⟩
  · intro a ha b hb
    exact p.good.symm _ (p.pts.member _ (List.mem_range.mp ha)) _
      (p.pts.member _ (List.mem_range.mp hb))
  · intro a ha b hb ne
    have u := List.mem_range.mp ha
    have w := List.mem_range.mp hb
    exact p.good.uses _ (p.pts.member _ u) _ (p.pts.member _ w) (p.pts.ne _ _ u w ne)
  intro a ha b hb d hd ab ad bd
  have u := List.mem_range.mp ha
  have w := List.mem_range.mp hb
  have l := List.mem_range.mp hd
  exact p.good.triangle _ (p.pts.member _ u) _ (p.pts.member _ w) _ (p.pts.member _ l)
    (p.pts.ne _ _ u w ab) (p.pts.ne _ _ u l ad) (p.pts.ne _ _ w l bd)

theorem maps (sub : S ⊆ nbr (pull E f) (List.range m) v c) (hv : v < m) :
    S.map f ⊆ nbr E V (f v) c ∧ (S.Nodup → (S.map f).Nodup) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a ≠ f b := by
  have u (a) (h : a ∈ S) := List.mem_range.mp ((nbr_mem p.ok).mp (sub h)).1
  have d (a) (h : a ∈ S) (b) (k : b ∈ S) := p.pts.ne a b (u a h) (u b k)
  refine ⟨?_,?_,d⟩
  · intro a h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have e := (nbr_mem p.ok).mp (sub ht)
    exact (nbr_mem p.good).mpr
      ⟨p.pts.member _ (u t ht),p.pts.ne _ _ (u t ht) hv e.2.1,e.2.2⟩
  intro nd
  unfold List.Nodup
  rw [List.pairwise_map,List.pairwise_iff_getElem]
  intro a b ha hb l
  exact d _ (List.getElem_mem ha) _ (List.getElem_mem hb) (fun e => (Nat.ne_of_lt l) (nd.getElem_inj.mp e))

theorem big (hv : v < m) (hc : c < 4) (hi : 15 ≤ deg E V c (f v)) :
    Big (pull E f) m v c := by
  have hv' := p.pts.member _ hv
  have t := p.good.neighbors hv' c
  have len := degree_list p.good c (f v) hv'
  rw [len] at hi
  obtain ⟨size,k,h,kh,_⟩ := ink hc
  obtain ⟨a,g,q,b⟩ := highChart t size hi k h kh
  have l := p.maps (c:=c) (List.Subset.refl _) hv
  exact ⟨a,q,(fits t hc b l.1 l.2.2).mono (three t size)⟩

theorem medium (hv : v < m) (hc : c < 4) (lo : 14 ≤ deg E V c (f v)) :
    Medium (pull E f) m v c := by
  intro A nd sub small
  have hv' := p.pts.member _ hv
  have t := p.good.neighbors hv' c
  rw [degree_list p.good c (f v) hv'] at lo
  obtain ⟨l,d,u⟩ := p.maps sub hv
  obtain ⟨W,maps,len,good⟩ := enlarge t (d nd) l (by simpa using small) lo
  obtain ⟨size,k,h,kh,_⟩ := ink hc
  obtain ⟨a,g,q,b⟩ := chart14 good size len k h kh
  exact ⟨a,q,fits good hc b maps u⟩

end Piece
end Schur.Join.Rect
