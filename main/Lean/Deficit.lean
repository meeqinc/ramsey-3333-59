import Reach

/-!
Hall-type defect for one colour in a triangle-free three-colouring.
All bounds here are proved without any classification of Ramsey graphs.
-/
namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P L I T A : List Nat} {i j u x : Nat}

theorem regular_even (g : Good E V P) (sub : L ⊆ V) {d : Nat}
    (reg : ∀ x ∈ L, deg E L i x = d) : ∃ m, L.length*d = 2*m := by
  obtain ⟨m,h⟩ := handshake (X:=L) (a:=bit E i)
    (fun a ha b hb => bit_symm g i a (sub ha) b (sub hb)) (fun a _ => by simp [bit])
  have e : total L (deg E L i) = total L (fun _ => d) := total_eq reg
  rw [total_const] at e
  exact ⟨m,e.symm.trans h⟩

theorem plusOneClean (g : Good E V P) (xv : x ∈ V) (sub : L ⊆ V)
    (cl : Clean E L i) (miss : ∀ y ∈ L, E x y ≠ i) : Clean E (x::L) i := by
  intro a ha b hb ne
  rcases List.mem_cons.mp ha with rfl|h <;> rcases List.mem_cons.mp hb with rfl|t
  · exact (ne rfl).elim
  · exact miss b t
  · rw [g.symm a (sub h) _ xv]
    exact miss a h
  exact cl a h b t ne

/-- A triangle-free graph with independence number at most three has
at most eight vertices. At order nine it would have to be cubic. -/
theorem alphaThree (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V)
    (bound : ∀ B : List Nat, B.Nodup → B ⊆ L → Clean E B i → B.length ≤ 3) :
    L.length ≤ 8 := by
  have upper : L.length ≤ 9 := ramBound g nd sub bound
  apply Classical.byContradiction
  intro too
  have exactSize : L.length = 9 := by omega
  have all (a : Nat) (ha : a ∈ L) : deg E L i a = 3 := by
    let X := hit E i a L
    have xs : X ⊆ L := List.filter_sublist.subset
    have xl := bound X (List.filter_sublist.nodup nd) xs
      (inStar g (sub ha) (xs.trans sub) (fun _ h => (mem_hit.mp h).2))
    let Y := (L.erase a).filter (fun y => E a y != i)
    have ys : Y ⊆ L.erase a := List.filter_sublist.subset
    have yl := ys.trans (List.erase_subset (a:=a) (l:=L))
    have small : Y.length ≤ 5 := by
      apply ramBound (k:=2) (i:=i) g (List.filter_sublist.nodup (nd.erase a)) (yl.trans sub)
      intro B bd bys bc
      have bs := bys.trans yl
      have fresh : a ∉ B := fun h => nd.not_mem_erase (ys (bys h))
      have avoid : ∀ b ∈ B, E a b ≠ i := by
        intro b hb
        exact bne_iff_ne.mp (List.mem_filter.mp (bys hb)).2
      have both : a::B ⊆ L := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|h
        · exact ha
        exact bs h
      have q := bound (a::B) (List.nodup_cons.mpr ⟨fresh,bd⟩) both
        (plusOneClean g (sub ha) (bs.trans sub) bc avoid)
      simpa using q
    have cover : (L.erase a).length ≤ (X ++ Y).length := by
      apply card_subset (nd.erase a)
      intro b hb
      by_cases h : E a b = i
      · exact List.mem_append.mpr (Or.inl (mem_hit.mpr ⟨List.mem_of_mem_erase hb,
          fun e => nd.not_mem_erase (e.symm ▸ hb),h⟩))
      exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hb,bne_iff_ne.mpr h⟩))
    rw [List.length_append,List.length_erase_of_mem ha] at cover
    rw [← hit_len]
    change X.length = 3
    omega
  obtain ⟨m,h⟩ := regular_even g sub all
  omega

def remote (E : Edges) (i : Nat) (A I : List Nat) :=
  A.filter (fun x => decide (x ∉ I ∧ deg E I i x = 0))
@[simp] theorem mem_remote : x ∈ remote E i A I ↔ x ∈ A ∧ x ∉ I ∧ deg E I i x = 0 := by
  simp [remote]

theorem triIndependent (g : Good E A P) (p : P.length = 3) (ip : i ∈ P)
    (nd : I.Nodup) (sub : I ⊆ A) (cl : Clean E I i) : I.length ≤ 5 :=
  (show Bound 2 5 from step (step zero)) (trim g nd (fun _ h => sub h) cl)
    (by rw [List.length_erase_of_mem ip,p])

theorem remoteBound (g : Good E A P) (p : P.length = 3) (ip : i ∈ P)
    (nd : I.Nodup) (sub : I ⊆ A) (cl : Clean E I i)
    {B} (bd : B.Nodup) (bs : B ⊆ remote E i A I) (bc : Clean E B i) :
    I.length + B.length ≤ 5 := by
  have ba : B ⊆ A := fun _ h => (mem_remote.mp (bs h)).1
  have sep : ∀ a ∈ I, ∀ b ∈ B, a ≠ b := by
    intro a ha b hb e
    exact (mem_remote.mp (bs hb)).2.1 (e ▸ ha)
  have miss (b) (hb : b ∈ B) (a) (ha : a ∈ I) : E b a ≠ i := by
    intro e
    have hp := List.length_pos_iff_exists_mem.mpr
      ⟨a,mem_hit.mpr ⟨ha,Ne.symm (sep a ha b hb),e⟩⟩
    rw [hit_len,(mem_remote.mp (bs hb)).2.2] at hp
    omega
  rw [← List.length_append]
  refine triIndependent g p ip (List.nodup_append.mpr ⟨nd,bd,sep⟩) ?_ ?_
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => sub h) (fun h => ba h)
  intro x hx y hy ne
  rcases List.mem_append.mp hx with a|b <;> rcases List.mem_append.mp hy with c|d
  · exact cl x a y c ne
  · rw [g.symm x (sub a) y (ba d)]
    exact miss y d x a
  · exact miss x b y c
  exact bc x b y d ne

theorem independentDefect (g : Good E A P) (p : P.length = 3) (ip : i ∈ P)
    (nd : I.Nodup) (sub : I ⊆ A) (cl : Clean E I i) :
    I.length ≤ (around E i A I).length + (12 - A.length) := by
  have q := triIndependent g p ip nd sub cl
  by_cases small : I.length ≤ 1
  · by_cases z : I.length = 0
    · omega
    obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < I.length)
    have h := lower g (sub ha) ip (m:=2) p (step (step zero))
    have s : (hit E i a A).length ≤ (around E i A I).length := by
      apply card_subset (List.filter_sublist.nodup g.vertices)
      intro x hx
      obtain ⟨xa,ne,e⟩ := mem_hit.mp hx
      exact link g (sub ha) xa ne e ha xa
    rw [hit_len] at s
    omega
  let R := remote E i A I
  have rs : R ⊆ A := List.filter_sublist.subset
  have rd : R.Nodup := List.filter_sublist.nodup g.vertices
  have b : 2*I.length + R.length ≤ 12 := by
    have cap : ∀ B : List Nat, B.Nodup → B ⊆ R → Clean E B i → I.length + B.length ≤ 5 :=
      fun _ => remoteBound g p ip nd sub cl
    by_cases e : I.length = 2
    · have h := alphaThree (i:=i) g rd rs (fun B bd bs bc => by have := cap B bd bs bc;omega)
      omega
    by_cases f : I.length = 3
    · have h : R.length ≤ 5 := ramBound (i:=i) (k:=2) g rd rs
        (fun B bd bs bc => by have := cap B bd bs bc;omega)
      omega
    have h : R.length ≤ 2 := ramBound (i:=i) (k:=1) g rd rs
      (fun B bd bs bc => by have := cap B bd bs bc;omega)
    omega
  have cover : A.length ≤ (I ++ around E i A I ++ R).length := by
    apply card_subset g.vertices
    intro x hx
    by_cases h : x ∈ I
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
    by_cases k : deg E I i x = 0
    · exact List.mem_append.mpr (Or.inr (mem_remote.mpr ⟨hx,h,k⟩))
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (mem_around.mpr ⟨hx,Nat.pos_of_ne_zero k⟩))))
  simp only [List.length_append] at cover
  omega

/-- For an arbitrary set T the worst deficiency occurs on the subset
of T with no neighbours in T. -/
theorem defect (g : Good E A P) (p : P.length = 3) (ip : i ∈ P)
    (nd : T.Nodup) (sub : T ⊆ A) :
    T.length ≤ (around E i A T).length + (12 - A.length) := by
  let I := avoid E i T T
  let B := T.filter (fun x => !decide (deg E T i x = 0))
  have size : I.length+B.length=T.length := splitLen T (fun x => decide (deg E T i x = 0))
  have it : I ⊆ T := List.filter_sublist.subset
  have no (x) (hx : x ∈ I) (y) (hy : y ∈ T) (ne : x ≠ y) : E x y ≠ i := by
    intro e
    have h := List.length_pos_iff_exists_mem.mpr ⟨y,mem_hit.mpr ⟨hy,ne,e⟩⟩
    rw [hit_len,(mem_avoid.mp hx).2] at h
    omega
  have cl : Clean E I i := fun x hx y hy => no x hx y (it hy)
  have a := independentDefect g p ip (List.filter_sublist.nodup nd) (it.trans sub) cl
  change I.length ≤ (around E i A I).length + (12 - A.length) at a
  have s : (around E i A I).length + B.length ≤ (around E i A T).length := by
    refine lengthSum (List.filter_sublist.nodup g.vertices) (List.filter_sublist.nodup nd) ?_ ?_ ?_
    · intro x hx
      obtain ⟨xa,h⟩ := mem_around.mp hx
      obtain ⟨y,hy,ne,e⟩ := deg_pos h
      exact link g (sub (it hy)) xa (Ne.symm ne) ((g.symm y (sub (it hy)) x xa).trans e) (it hy) xa
    · intro x hx
      simp [B] at hx
      exact mem_around.mpr ⟨sub hx.1,Nat.pos_of_ne_zero hx.2⟩
    intro x hx y hy e
    subst y
    obtain ⟨xa,h⟩ := mem_around.mp hx
    obtain ⟨z,hz,ne,f⟩ := deg_pos h
    exact no z hz x (List.mem_filter.mp hy).1 (Ne.symm ne) ((g.symm z (sub (it hz)) x xa).trans f)
  omega
end Schur.Reach

namespace Schur.Reach
variable {E : Edges} {P A : List Nat} {j : Nat}

/-- Count one layer of a natural weight. -/
def level (A : List Nat) (f : Nat → Nat) (t : Nat) :=
  A.filter (fun x => decide (t < f x))

theorem layerSum (A : List Nat) (f : Nat → Nat) (m : Nat) :
    total (List.range m) (fun t => (level A f t).length) =
      total A (fun x => min m (f x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have last : total A (fun x => min (m+1) (f x)) =
        total A (fun x => min m (f x)) + (level A f m).length := by
      clear ih
      induction A with
      | nil => simp [level]
      | cons a A step =>
        unfold level at *
        by_cases h : m < f a <;> simp [h,step] <;> omega
    rw [List.range_succ,total,List.map_append,List.sum_append]
    change total (List.range m) _ + (_ + 0) = _
    rw [ih,Nat.add_zero,last]

theorem layerBound (g : Good E A P) (p : P.length = 3) (jp : j ∈ P)
    (w c : Nat → Nat) (adj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y = j → w x ≤ c y)
    (t : Nat) : (level A w t).length ≤ (level A c t).length + (12-A.length) := by
  let T := A.filter (fun x => !decide (t < c x))
  have sum : (level A c t).length + T.length = A.length :=
    DoubleHit.splitLen A (fun x => decide (t < c x))
  have d : T.length ≤ (around E j A T).length + (12-A.length) :=
    defect g p jp (List.filter_sublist.nodup g.vertices) List.filter_sublist.subset
  have s : (level A w t).length + (around E j A T).length ≤ A.length := by
    refine lengthSum (List.filter_sublist.nodup g.vertices) (List.filter_sublist.nodup g.vertices)
      List.filter_sublist.subset List.filter_sublist.subset ?_
    intro x hx y hy e
    subst y
    obtain ⟨xa,pos⟩ := mem_around.mp hy
    obtain ⟨z,hz,xz,col⟩ := deg_pos pos
    simp [T] at hz
    simp [level] at hx
    have b := adj x xa z hz.1 xz col
    omega
  omega

/-- In particular this compares the minimum cost of a j-neighbour to
the cost of the vertex itself, with a defect when |A| is below 12. -/
theorem weighted (g : Good E A P) (p : P.length = 3) (jp : j ∈ P)
    (w c : Nat → Nat) (cap : ∀ x ∈ A, w x ≤ 5)
    (adj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y = j → w x ≤ c y) :
    total A w ≤ total A c + 5*(12-A.length) := by
  have b := total_le (L:=List.range 5) (f:=fun t => (level A w t).length)
    (g:=fun t => (level A c t).length + (12-A.length)) (fun t _ => layerBound g p jp w c adj t)
  rw [total_add,total_const,List.length_range,layerSum,layerSum] at b
  have q : total A (fun x => min 5 (w x)) = total A w :=
    total_eq fun x hx => Nat.min_eq_right (cap x hx)
  have r : total A (fun x => min 5 (c x)) ≤ total A c := total_le fun _ _ => Nat.min_le_right _ _
  omega
end Schur.Reach
