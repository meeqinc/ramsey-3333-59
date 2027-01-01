import RectWords

/-! When a row has four zeroes, their induced graph in the two
remaining colours must be two paths. In particular it is insufficient
just to forbid a triangle on these four points. -/
namespace Schur.Join.Rect.Slots
open Sixteen Board

def ends (E : Edges) (s : List Nat) := total s fun i => if deg E s 2 i = 1 then 1 else 0

def Path (E : Edges) (s : List Nat) :=
  (∀ i ∈ s, deg E s 2 i = 1 ∨ deg E s 2 i = 2) ∧ ends E s = 2

def pathTest (E : Edges) (s : List Nat) :=
  (s.all fun i => deg E s 2 i == 1 || deg E s 2 i == 2) && ends E s == 2

def ring (t i : Nat) := (List.range 16).filter fun b => i != b && xInk t i b == 1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem census :
    ([U,T].all fun t => (List.range 16).all fun i =>
      let s := ring t i
      s.length == 5 && s.all fun b => pathTest (xInk t) (s.erase b)) = true := by
  decide +kernel

variable {E F : Edges} {s A : List Nat} {f : Nat → Nat} {n m i a t u : Nat}

theorem delete (h : s.Nodup) (p : A.Nodup) (q : s ⊆ A) (l : s.length+1=A.length) :
    ∃ b ∈ A, s.Perm (A.erase b) := by
  have r := front_perm h p q
  let R := A.filter fun x => !s.contains x
  change (s ++ R).Perm A at r
  have w := r.length_eq
  rw [List.length_append] at w
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (show R.length=1 by omega)
  rw [hb] at r
  have z : (b::s).Perm A := (List.perm_append_comm (l₁:=[b]) (l₂:=s)).trans r
  have e := z.mem_iff.mp (List.mem_cons_self ..)
  exact ⟨b,e,(z.trans (List.perm_cons_erase e)).cons_inv⟩

theorem checkFour (l : t=U ∨ t=T) (c : i<16) (h : s.Nodup) (u : s ⊆ ring t i)
    (size : s.length=4) : ∃ B, s.Perm B ∧ Path (xInk t) B := by
  have k := List.all_eq_true.mp (List.all_eq_true.mp census t (by simp [l])) i (List.mem_range.mpr c)
  obtain ⟨len,pts⟩ := Bool.and_eq_true_iff.mp k
  have d : (ring t i).Nodup := List.filter_sublist.nodup List.nodup_range
  obtain ⟨b,hb,eq⟩ := delete h d u (by rw [size,beq_iff_eq.mp len])
  have P := List.all_eq_true.mp pts b hb
  refine ⟨_,eq,?_⟩
  simpa [pathTest,Path,List.all_eq_true] using P

theorem onMap (val : Nat → Nat) : total (s.map f) val = total s (val ∘ f) := by
  simp only [total,List.map_map]

theorem transfer (d : ∀ x ∈ s, ∀ y ∈ s, x≠y → f x ≠ f y)
    (eq : ∀ x ∈ s, ∀ y ∈ s, x≠y → E x y = F (f x) (f y))
    (p : (s.map f).Perm A) (k : Path F A) : Path E s := by
  have degEq (x) (hx : x ∈ s) : deg E s 2 x = deg F A 2 (f x) := by
    unfold deg
    rw [← permTotal p,onMap]
    change total s (bit E 2 x) = total s (bit F 2 (f x) ∘ f)
    apply total_eq
    intro y hy
    by_cases e : x=y
    · subst y; simp [bit]
    simp [bit,e,d _ hx _ hy e,eq _ hx _ hy e]
  constructor
  · intro x hx
    rw [degEq _ hx]
    exact k.1 _ (p.mem_iff.mp (List.mem_map_of_mem hx))
  rw [← k.2]
  unfold ends
  rw [← permTotal p,onMap]
  change total s _ = total s ((fun i => if deg F A 2 i = 1 then 1 else 0) ∘ f)
  exact total_eq (fun x hx => by simp [degEq x hx])

theorem imageFour (l : t=U ∨ t=T) (c : i<16) (h : s.Nodup) (size : s.length=4)
    (u : ∀ j ∈ s, f j ∈ ring t i)
    (d : ∀ x ∈ s, ∀ y ∈ s, x≠y → f x ≠ f y)
    (eq : ∀ x ∈ s, ∀ y ∈ s, x≠y → E x y = xInk t (f x) (f y)) :
    Path E s := by
  have nd : (s.map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro a b ha hb r
    exact d _ (List.getElem_mem ha) _ (List.getElem_mem hb)
      (fun e => (Nat.ne_of_lt r) (h.getElem_inj.mp e))
  have sub : s.map f ⊆ ring t i := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    exact u x hx
  obtain ⟨A,w,p⟩ := checkFour l c nd sub (by simpa)
  exact transfer d eq w p

theorem shapeFour (p : Base F n m t u) (ha : a<n)
    (big : Big F (size n m) (row a) 0) (short : acrossRow F n m a 0=4) :
    Path (yInk u) (support m (word F n a)) := by
  obtain ⟨r,hr,g,c,d,z⟩ := big
  let A := nbr F (List.range (size n m)) (row a) 0
  let s := support m (word F n a)
  have hi (j) (hj : j ∈ s) : j<m := List.mem_range.mp (List.mem_filter.mp hj).1
  have zv : 0 ∈ List.range (size n m) := List.mem_range.mpr (by unfold size;omega)
  have e : 0 ∈ A := (nbr_mem p.good).mpr ⟨zv,by unfold row;omega,
      (p.good.symm _ (List.mem_range.mpr (rowLt ha m)) _ zv).trans (p.toRows _ ha)⟩
  have h (j) (hj : j ∈ s) : col n j ∈ A :=
    (nbr_mem p.good).mpr ⟨List.mem_range.mpr (colLt (hi j hj) _),Ne.symm (outsideRow ha _),
      beq_iff_eq.mp (List.mem_filter.mp hj).2⟩
  refine imageFour (f:=g ∘ col n) hr (c _ e) (List.filter_sublist.nodup List.nodup_range)
    ((zeros ha).trans short) ?_ ?_ ?_
  · intro j hj
    have ne : 0 ≠ col n j := by unfold col;omega
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (c _ (h j hj)),
      Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (d _ e _ (h j hj) ne),?_⟩⟩
    exact beq_iff_eq.mpr ((z _ e _ (h j hj) ne).symm.trans (p.toCols j (hi j hj)))
  · intro j hj k hk ne
    exact d _ (h j hj) _ (h k hk) (by unfold col;omega)
  intro j hj k hk ne
  exact (p.cols j k (hi _ hj) (hi _ hk) ne).symm.trans
    (z _ (h _ hj) _ (h _ hk) (by unfold col;omega))

end Schur.Join.Rect.Slots
