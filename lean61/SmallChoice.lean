import ForkMass

/-! A two-colour degree lemma on at most ten vertices.  The other
edge colours are unrestricted.  If both degrees cannot be capped at
four at one vertex, a five-versus-two alternative always suffices.
This uses neither the catalogue of colourings nor any solver. -/
namespace Schur.Dense
open Reach DoubleHit TwoAcross
variable {E : Edges} {V P A B L : List Nat} {x y z w i j : Nat}

theorem coverHit (nd : L.Nodup) (dis : ∀ v ∈ hit E i x L, v ∉ hit E j y L)
    (big : L.length ≤ deg E L i x + deg E L j y) (za : z ∈ L) :
    z ∈ hit E i x L ∨ z ∈ hit E j y L := by
  by_cases h : z ∈ hit E i x L
  · exact Or.inl h
  by_cases k : z ∈ hit E j y L
  · exact Or.inr k
  have c : z :: hit E i x L ⊆ L := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|a
    · exact za
    exact (mem_hit.mp a).1
  have l := lengthSum (List.nodup_cons.mpr ⟨h,List.filter_sublist.nodup nd⟩)
    (B:=hit E j y L) (List.filter_sublist.nodup nd) c List.filter_sublist.subset (by
      intro u hu v hv eq
      subst v
      rcases List.mem_cons.mp hu with rfl|a
      · exact k hv
      exact dis u a hv)
  rw [List.length_cons,hit_len,hit_len] at l
  omega

theorem twoBound (nd : L.Nodup) (ij : i ≠ j) (xl : x ∈ L) :
    deg E L i x + deg E L j x < L.length := by
  apply Nat.lt_of_not_ge
  intro h
  rcases coverHit nd (fun _ a b => ij ((mem_hit.mp a).2.2.symm.trans
    (mem_hit.mp b).2.2)) h xl with a|a <;> exact (mem_hit.mp a).2.1 rfl

theorem together (g : Good E V P) (sub : L ⊆ V) (xa : x ∈ L)
    (yhit : y ∈ hit E i x L) (za : z ∈ L) :
    z ∈ hit E i x L → z ∉ hit E i y L := by
  intro a b
  obtain ⟨ya,xy,e⟩ := mem_hit.mp yhit
  obtain ⟨_,xz,f⟩ := mem_hit.mp a
  obtain ⟨_,yz,h⟩ := mem_hit.mp b
  exact g.triangle x (sub xa) y (sub ya) z (sub za) xy xz yz
    (e.trans f.symm) (h.trans e.symm)

def FourOrTwo (E : Edges) (L : List Nat) (i j x : Nat) : Prop :=
  (deg E L i x ≤ 4 ∧ deg E L j x ≤ 4) ∨
  (deg E L i x = 5 ∧ deg E L j x ≤ 2) ∨
  (deg E L j x = 5 ∧ deg E L i x ≤ 2)

theorem FourOrTwo.flip (a : FourOrTwo E L i j x) : FourOrTwo E L j i x := by
  rcases a with h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  exact Or.inr (Or.inl h)

def BigEdge (E : Edges) (L : List Nat) (i : Nat) :=
  ∃ x ∈ L, ∃ y ∈ hit E i x L, 5 ≤ deg E L i x ∧ 5 ≤ deg E L i y

theorem bigDirected (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (n : L.length ≤ 10) (mark : ∀ v ∈ L, 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v)
    (hx : x ∈ L) (big : 5 ≤ deg E L i x) : BigEdge E L i ∨ BigEdge E L j := by
  by_cases a : BigEdge E L i
  · exact Or.inl a
  right
  apply Classical.byContradiction
  intro b
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (hit E i x L).length by rw [hit_len]; omega)
  have yl := (mem_hit.mp hy).1
  have marked (u) (hu : u ∈ hit E i x L) : 5 ≤ deg E L j u :=
    (mark u (mem_hit.mp hu).1).resolve_left (fun l => a ⟨x,hx,u,hu,big,l⟩)
  have ny := marked y hy
  have dis (u) (hu : u ∈ hit E i x L) (f : u ∈ hit E j y L) : False :=
    b ⟨y,yl,u,f,ny,marked u hu⟩
  rcases coverHit nd dis (by omega) hx with e|e
  · exact (mem_hit.mp e).2.1 rfl
  exact ij (((mem_hit.mp hy).2.2.symm.trans (g.symm x (sub hx) y (sub yl))).trans
    (mem_hit.mp e).2.2)

theorem bigEdge (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (pos : 0 < L.length) (n : L.length ≤ 10)
    (mark : ∀ v ∈ L, 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v) :
    BigEdge E L i ∨ BigEdge E L j := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  rcases mark x hx with h|h
  · exact bigDirected g nd sub ij n mark hx h
  exact (bigDirected g nd sub (Ne.symm ij) n (fun v hv => (mark v hv).symm) hx h).symm

theorem fourSmall (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (pos : 0 < L.length) (n : L.length ≤ 9) :
    ∃ x ∈ L, deg E L i x ≤ 4 ∧ deg E L j x ≤ 4 := by
  apply Classical.byContradiction
  intro h
  have m (v) (hv : v ∈ L) : 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v := by
    by_cases a : 5 ≤ deg E L i v
    · exact Or.inl a
    right;apply Nat.le_of_not_gt
    exact fun b => h ⟨v,hv,by omega,by omega⟩
  rcases bigEdge g nd sub ij pos (by omega) m with ⟨x,hx,y,hy,h1,h2⟩|⟨x,hx,y,hy,h1,h2⟩ <;>
    obtain ⟨yl,xy,e⟩ := mem_hit.mp hy <;>
    have := degreeApart g sub (sub hx) (sub yl) xy e <;> omega

/-- If x lies at one end of a large i-edge, a j-neighbour z cannot
itself have six j-neighbours: one of them must be in the opposite part
and must send i to the entire part containing z. -/
theorem thirdCap (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (n : L.length ≤ 10) (mark : ∀ v ∈ L, 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v)
    (hx : x ∈ L) (big : 5 ≤ deg E L i x) (zl : z ∈ L) (outside : z ∉ hit E i x L) :
    deg E L j z ≤ 5 := by
  apply Nat.le_of_not_gt
  intro h
  have cross : ∃ w ∈ hit E i x L, w ∈ hit E j z L := by
    apply Classical.byContradiction
    intro no
    have u := lengthSum (A:=hit E i x L) (B:=hit E j z L)
      (List.filter_sublist.nodup nd) (List.filter_sublist.nodup nd)
      (V:=L) List.filter_sublist.subset List.filter_sublist.subset
      (fun v hv w hw e => no ⟨v,hv,e.symm ▸ hw⟩)
    rw [hit_len,hit_len] at u
    omega
  obtain ⟨w,hw,f⟩ := cross
  obtain ⟨wl,zw,e⟩ := mem_hit.mp f
  have hi : 5 ≤ deg E L i w := (mark w wl).resolve_right (by
    have := degreeApart g sub (sub zl) (sub wl) zw e
    omega)
  have u := (coverHit nd (fun _ a => together g sub hx hw (mem_hit.mp a).1 a)
    (by omega) zl).resolve_left outside
  exact ij (((mem_hit.mp u).2.2.symm.trans (g.symm w (sub wl) z (sub zl))).trans e)

/-- A large i-edge yields a vertex of one of the three desired kinds. -/
theorem tenEdge (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (n : L.length ≤ 10) (mark : ∀ v ∈ L, 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v)
    (big : BigEdge E L i) : ∃ v ∈ L, FourOrTwo E L i j v := by
  obtain ⟨x,hx,y,hy,h1,h2⟩ := big
  obtain ⟨yl,xy,e⟩ := mem_hit.mp hy
  have cap := degreeApart g sub (sub hx) (sub yl) xy e
  by_cases small : deg E L j x ≤ 2
  · exact ⟨x,hx,Or.inr (Or.inl ⟨by omega,small⟩)⟩
  have part (u) (hu : u ∈ hit E j x L) : u ∈ hit E i y L := by
    have h := coverHit nd (fun _ a => together g sub hx hy (mem_hit.mp a).1 a)
      (by omega) (mem_hit.mp hu).1
    exact h.resolve_left (fun h' => ij ((mem_hit.mp h').2.2.symm.trans (mem_hit.mp hu).2.2))
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (hit E j x L).length by rw [hit_len];omega)
  have zl := (mem_hit.mp hz).1
  have yz := (mem_hit.mp (part _ hz)).2
  have z5i := degreeApart g sub (sub yl) (sub zl) yz.1 yz.2
  have z5 := thirdCap g nd sub ij n mark hx h1 zl (fun u =>
    ij ((mem_hit.mp u).2.2.symm.trans (mem_hit.mp hz).2.2))
  have u : (hit E i z L ++ hit E j z L).Nodup := List.nodup_append.mpr
    ⟨List.filter_sublist.nodup nd,List.filter_sublist.nodup nd,by
      intro v hv w hw eq
      subst w
      exact ij ((mem_hit.mp hv).2.2.symm.trans (mem_hit.mp hw).2.2)⟩
  have le := lengthSum (A:=hit E j x L) (List.filter_sublist.nodup nd) u
    (V:=L) List.filter_sublist.subset (by
      intro v hv
      rcases List.mem_append.mp hv with a|a <;> exact (mem_hit.mp a).1) (by
      intro v hv w hw eq
      subst w
      rcases List.mem_append.mp hw with a|a
      · exact together g sub yl (part _ hz) (mem_hit.mp hv).1 (part v hv) a
      exact together g sub hx hz (mem_hit.mp hv).1 hv a)
  rw [List.length_append,hit_len,hit_len,hit_len] at le
  have := mark z zl
  refine ⟨z,zl,?_⟩
  unfold FourOrTwo
  omega

theorem tenChoice (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (pos : 0 < L.length) (n : L.length ≤ 10) :
    ∃ x ∈ L, FourOrTwo E L i j x := by
  by_cases h : ∃ v ∈ L, deg E L i v ≤ 4 ∧ deg E L j v ≤ 4
  · obtain ⟨v,hv,p⟩ := h
    exact ⟨v,hv,Or.inl p⟩
  have m (v) (hv : v ∈ L) : 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v := by
    by_cases a : 5 ≤ deg E L i v
    · exact Or.inl a
    right;apply Nat.le_of_not_gt
    exact fun b => h ⟨v,hv,by omega,by omega⟩
  rcases bigEdge g nd sub ij pos n m with b|b
  · exact tenEdge g nd sub ij n m b
  obtain ⟨v,hv,f⟩ := tenEdge g nd sub (Ne.symm ij) n (fun z hz => (m z hz).symm) b
  exact ⟨v,hv,f.flip⟩
end Schur.Dense
