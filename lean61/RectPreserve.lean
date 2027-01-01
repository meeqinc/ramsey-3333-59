import RectTurn

/-! Local large and medium neighbourhoods survive a change of labels,
as do the individual row and column counts. -/
namespace Schur.Join.Rect.Reorder
open Board Sixteen Fourteen
variable {F : Edges} {a b c i j k n m t u : Nat} {f g : Nat → Nat}

theorem carries {A : List Nat} {V : List Nat}
    (xs : A.map f ⊆ V) (inj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → f a ≠ f b)
    (q : Rect.Fits F V c n t) : Rect.Fits (pull F f) A c n t := by
  obtain ⟨z,r,d,ink⟩ := q
  have h (v) (hv : v ∈ A) : f v ∈ V := xs (List.mem_map_of_mem hv)
  exact ⟨z ∘ f,fun _ hv => r _ (h _ hv),fun _ hv _ hw ne =>
    d _ (h _ hv) _ (h _ hw) (inj _ hv _ hw ne),fun _ hv _ hw ne =>
      ink _ (h _ hv) _ (h _ hw) (inj _ hv _ hw ne)⟩

theorem retainsBig (h : Encoding.OK n F) (p : Emb n f) (ha : a<n) (d : Big F n (f a) c) :
    Big (pull F f) n a c := by
  obtain ⟨x,l,b⟩ := d
  have s := (induced h p).maps (c:=c) (List.Subset.refl _) ha
  exact ⟨x,l,carries s.1 s.2.2 b⟩

theorem retainsMedium (h : Encoding.OK n F) (p : Emb n f) (ha : a<n)
    (d : Medium F n (f a) c) : Medium (pull F f) n a c := by
  intro A nd sub len
  have s := (induced h p).maps sub ha
  obtain ⟨k,hk,v⟩ := d (A.map f) (s.2.1 nd) s.1 (by simpa using len)
  exact ⟨k,hk,carries (List.Subset.refl _) s.2.2 v⟩

theorem line (ha : a<n) : moved F n f g (row a) (col n b) = F (row (f a)) (col n (g b)) := by
  rw [moved,pull,atRow ha,atCol]

theorem rowSum (p : Emb n f) (q : Emb m g) (ha : a<n) :
    acrossRow (moved F n f g) n m a c = acrossRow F n m (f a) c := by
  unfold acrossRow
  rw [← reSum q (fun b => bit F c (row (f a)) (col n b))]
  apply total_eq
  intro b _
  simp only [Function.comp_apply,bit,line ha]
  have h : row a ≠ col n b := by unfold row col;omega
  have := p.lt a ha
  have h' : row (f a) ≠ col n (g b) := by unfold row col;omega
  simp [h,h']

theorem colSum (p : Emb n f) :
    acrossCol (moved F n f g) n b c = acrossCol F n (g b) c := by
  unfold acrossCol
  rw [← reSum p (fun a => bit F c (col n (g b)) (row a))]
  apply total_eq
  intro a ha
  have d := List.mem_range.mp ha
  have := p.lt a d
  have h : col n b ≠ row a := by unfold row col;omega
  have h' : col n (g b) ≠ row (f a) := by unfold row col;omega
  simp [bit,h,h',moved,pull,atRow d,atCol]

theorem common (h : Base F 16 14 t u) (w : Common F) (p : Emb 16 f) (q : Emb 14 g) :
    Common (moved F 16 f g) := by
  have d := valid p q
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [rowCount,rowSum p q ha]
    exact w.counts _ (p.lt _ ha)
  · intro a ha
    apply retainsBig h.good d (rowLt ha _)
    rw [atRow ha]
    exact w.left _ (p.lt _ ha)
  intro b hb
  apply retainsBig h.good d (colLt hb _)
  rw [atCol]
  exact w.right _ (q.lt _ hb)

theorem other (h : Base F 16 14 t u) (p : Emb 16 f) (q : Emb 14 g)
    (ha : a<16) (z : Other F (f a)) : Other (moved F 16 f g) a := by
  have h' (c) (s : Medium F 31 (row (f a)) c) :
      Medium (moved F 16 f g) 31 (row a) c := by
    apply retainsMedium h.good (valid p q) (rowLt ha _)
    rw [atRow ha]
    exact s
  exact ⟨h' _ z.1,h' _ z.2.1,h' _ z.2.2⟩

theorem sameDegree (_h : Encoding.OK n F) (p : Emb n f) (ha : a<n) :
    deg (pull F f) (List.range n) c a = deg F (List.range n) c (f a) := by
  unfold deg
  rw [← reSum p (bit F c (f a))]
  apply total_eq
  intro y hy
  by_cases e : a=y
  · subst y;simp [bit]
  have d := p.ne _ _ ha (List.mem_range.mp hy) e
  simp [bit,pull,e,d]

theorem mixedLine (h : Base F 15 n t u) (p : Emb 15 f) (q : Emb n g) (ha : a<15)
    (d : MixedRow F n (f a)) : MixedRow (moved F 15 f g) n a := by
  unfold MixedRow at *
  dsimp only at d ⊢
  have z := valid p q
  have k := rowLt ha n
  rw [rowSum p q ha,moved,sameDegree h.good z k,atRow ha]
  obtain ⟨w,l,r,s,v⟩ := d
  refine ⟨w,retainsBig h.good z k ?_,fun e => retainsBig h.good z k ?_,
    retainsMedium h.good z k ?_,fun e => retainsBig h.good z k ?_⟩
  · rwa [atRow ha]
  · rw [atRow ha];exact r e
  · rwa [atRow ha]
  rw [atRow ha];exact v e

end Schur.Join.Rect.Reorder
