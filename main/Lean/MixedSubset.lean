import MixedSignature

/-! Five columns and up to five already known rows fit in one of
the 14-vertex tables. No assumption about completion of a 15-chart
to a 16-chart is needed by this particular check. -/
namespace Schur.Join.Rect.Half
open Sixteen Fourteen Board Pentagon Slots
variable {F : Edges} {n t u a b v : Nat} {C D : List Nat} {g : Nat → Nat}

def block (C D : List Nat) := C.map (col 15) ++ D.map row

structure Selection (F : Edges) (t n a : Nat) (C D : List Nat) : Prop where
  columns : C ⊆ ones F n a
  rows : D ⊆ spoke t a
  cnd : C.Nodup
  rnd : D.Nodup
  size : C.length + D.length ≤ 14

theorem Selection.rowEdge (s : Selection F t n a C D) (j) (h : j∈D) :
    j<15 ∧ j≠a ∧ xInk t a j=1 := by
  simpa [spoke] using s.rows h

theorem Selection.nd (s : Selection F t n a C D) : (block C D).Nodup := by
  refine List.nodup_append.mpr ⟨s.cnd.map (col 15) ?_,s.rnd.map row (fun _ _ => different),?_⟩
  · intro i j ne;unfold col;omega
  intro i hi j hj e
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  exact outsideRow (s.rowEdge _ hy).1 x e.symm

theorem Selection.table (s : Selection F t n a C D) (p : Grid F n t u) (ha : a<15) :
    ∃ j < 651, Fits F (block C D) 1 14 (named j) := by
  apply (p.lines _ ha).2.2.2.1 _ s.nd
  · intro i hi
    rcases List.mem_append.mp hi with c|d
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp c
      exact (onColumns p ha j (s.columns hj)).2
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp d
    obtain ⟨l,e,v⟩ := s.rowEdge _ hj
    exact (nbr_mem p.chart.good).mpr ⟨List.mem_range.mpr (rowLt l n),different e,
      (p.chart.rows _ _ ha l (Ne.symm e)).trans v⟩
  simpa [block] using s.size

structure Image (F : Edges) (v : Nat) (C D : List Nat) (g : Nat → Nat) : Prop where
  small : ∀ x∈block C D, g x<14
  single : ∀ x∈block C D, ∀ y∈block C D, x≠y → g x≠g y
  edge : ∀ x∈block C D, ∀ y∈block C D, x≠y → F x y=yInk v (g x) (g y)

theorem rowIn (h : b∈D) : row b ∈ block C D :=
  List.mem_append_right _ (List.mem_map_of_mem h)

theorem colIn (h : b∈C) : col 15 b ∈ block C D :=
  List.mem_append_left _ (List.mem_map_of_mem h)

def signature (E : Edges) (C : List Nat) (b : Nat) := seen C (E b)

theorem Image.signatureAt (p : Image F v C D g) (r : b<15) (h : b∈D) :
    seen C (Slots.word F 15 b) =
      signature (yInk v) (C.map (g ∘ col 15)) (g (row b)) := by
  unfold signature seen
  rw [List.foldl_map]
  suffices ∀ S ⊆ C, ∀ x, S.foldl (fun z j => 3*z + Pentagon.lower 1 (Slots.word F 15 b j)) x =
      S.foldl (fun z j => 3*z + Pentagon.lower 1 (yInk v (g (row b)) (g (col 15 j)))) x from
    this _ (List.Subset.refl _) _
  intro S
  induction S with
  | nil => intros; rfl
  | cons i S ih =>
    intro sub x
    obtain ⟨w,d⟩ := List.cons_subset.mp sub
    rw [List.foldl_cons,List.foldl_cons,Slots.word,p.edge _ (rowIn h) _ (colIn w) (outsideRow r i)]
    exact ih d _

theorem Image.equal (q : Image F v C D g) (s : Selection F t n a C D)
    (p : Grid F n t u) {L : List Nat} (w : (D.map (g ∘ row)).Perm L) :
    shape (xInk t) (fun b => seen C (Slots.word F 15 b)) D =
      shape (yInk v) (signature (yInk v) (C.map (g ∘ col 15))) L := by
  refine shapeEq w ?_ (fun b hb => q.signatureAt (s.rowEdge b hb).1 hb)
  intro i hi j hj ne
  exact ⟨q.single _ (rowIn hi) _ (rowIn hj) (different ne),
    (p.chart.rows _ _ (s.rowEdge _ hi).1 (s.rowEdge _ hj).1 ne).symm.trans
      (q.edge _ (rowIn hi) _ (rowIn hj) (different ne))⟩

theorem Selection.someImage (s : Selection F t n a C D) (p : Grid F n t u) (ha : a<15) :
    ∃ j < 651, ∃ g, Image F (named j) C D g := by
  obtain ⟨j,r,g,l,d,e⟩ := s.table p ha
  exact ⟨j,r,g,l,d,e⟩

end Schur.Join.Rect.Half
