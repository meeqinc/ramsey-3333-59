import RectDegree

/-! Compute the restrictions imposed by a set of column vertices in a
single 0-neighbourhood. Enumerate its images first, then the remaining
sites. The colour names are those of the restricted rectangle. -/
namespace Schur.Join.Rect.Slots
open Sixteen Board
abbrev Map := List (Nat × Nat)
def xInk (t a b : Nat) := skip 0 (paint t a b)
def yInk (u a b : Nat) := skip 1 (paint u a b)

def reserve (t u : Nat) : List Nat → List Map
  | [] => [[]]
  | a::s => (reserve t u s).flatMap fun p =>
    ((List.range 16).filter fun i =>
      p.all fun e => i != e.2 && xInk t i e.2 == yInk u a e.1).map fun i => (a,i)::p

def free (p : Map) := (List.range 16).filter fun i => p.all fun e => i != e.2

def code (s : List Nat) (v : Nat → Nat) :=
  s.foldl (fun h b => 3*h+(v b-1)) 0

def label (t : Nat) (p : Map) (i : Nat) :=
  p.foldl (fun h e => 3*h+(xInk t i e.2-1)) 0

def singles (u : Nat) (s : List Nat) :=
  [U,T].flatMap fun t => (reserve t u s).flatMap fun p => (free p).map (label t p)

def doubles (u : Nat) (s : List Nat) :=
  [U,T].flatMap fun t => (reserve t u s).flatMap fun p =>
    let l := free p
    l.flatMap fun i => ((l.filter (· != i))).map fun j => (label t p i,label t p j,xInk t i j)

variable {F : Edges} {s : List Nat} {v w : Nat → Nat} {n m t u a b N x y : Nat}

def fill (s : List Nat) (w : Nat → Nat) := s.map fun b => (b,w b)
theorem correct (d : s.Nodup) (h : ∀ i ∈ s, w i < 16)
    (q : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i ≠ w j ∧ xInk t (w i) (w j) = yInk u i j) :
    fill s w ∈ reserve t u s := by
  induction s with
  | nil => simp [reserve,fill]
  | cons a s ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp d
    have hs (i : Nat) (hi : i ∈ s) : i ∈ a::s := List.mem_cons_of_mem _ hi
    refine List.mem_flatMap.mpr ⟨fill s w,ih nd (fun i hi => h i (hs _ hi))
      (fun i hi j hj => q i (hs _ hi) j (hs _ hj)),List.mem_map.mpr ⟨w a,?_,rfl⟩⟩
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (h a (by simp)),List.all_eq_true.mpr ?_⟩
    intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have z := q a (by simp) j (hs j hj) (fun e => ne (e ▸ hj))
    simp [z.1,z.2]

theorem unused (h : x < 16) (q : ∀ i ∈ s, x ≠ w i) : x ∈ free (fill s w) := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr h,List.all_eq_true.mpr ?_⟩
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  simp [q j hj]

theorem read (q : ∀ i ∈ s, xInk t x (w i) = v i) : label t (fill s w) x = code s v := by
  unfold label code fill
  rw [List.foldl_map]
  suffices ∀ (h : Nat), s.foldl (fun z i => 3*z+(xInk t x (w i)-1)) h =
      s.foldl (fun z i => 3*z+(v i-1)) h from this 0
  induction s with
  | nil => intro; rfl
  | cons i s ih =>
    intro h
    rw [List.foldl_cons,List.foldl_cons,q i (by simp)]
    exact ih (fun j hj => q _ (List.mem_cons_of_mem _ hj)) _

structure Scene (F : Edges) (A : List Nat) (n m u : Nat) (s : List Nat) : Prop where
  dist : s.Nodup
  bounds : ∀ i ∈ s, i < m
  members : ∀ i ∈ s, col n i ∈ A
  colors : Draws F m 1 u (col n)

variable {A : List Nat} {g : Nat → Nat}

structure Embedding (F : Edges) (A : List Nat) (t : Nat) (g : Nat → Nat) : Prop where
  range : ∀ i ∈ A, g i < 16
  inj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → g i ≠ g j
  ink : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → F i j = xInk t (g i) (g j)

theorem images (h : Scene F A n m u s) (p : Embedding F A t g) :
    fill s (g ∘ col n) ∈ reserve t u s := by
  refine correct h.dist (fun i hi => p.range _ (h.members _ hi)) ?_
  intro i hi j hj ne
  have d : col n i ≠ col n j := by unfold col; omega
  refine ⟨p.inj _ (h.members _ hi) _ (h.members _ hj) d,?_⟩
  exact (p.ink _ (h.members _ hi) _ (h.members _ hj) d).symm.trans
    (h.colors _ _ (h.bounds _ hi) (h.bounds _ hj) ne)

theorem outside (h : Scene F A n m u s) (p : Embedding F A t g) (e : x ∈ A)
    (q : ∀ i ∈ s, x ≠ col n i) :
    g x ∈ free (fill s (g ∘ col n)) ∧
    label t (fill s (g ∘ col n)) (g x) = code s (fun i => F x (col n i)) :=
  ⟨unused (p.range _ e) (fun i hi => p.inj _ e _ (h.members _ hi) (q i hi)),
   read (fun i hi => (p.ink _ e _ (h.members _ hi) (q i hi)).symm)⟩

theorem one (h : Scene F A n m u s) (p : ∃ t, (t=U ∨ t=T) ∧ Rect.Fits F A 0 16 t)
    (e : x ∈ A) (q : ∀ i ∈ s, x ≠ col n i) :
    code s (fun i => F x (col n i)) ∈ singles u s := by
  obtain ⟨t,ht,g,r,d,z⟩ := p
  have emb : Embedding F A t g := ⟨r,d,z⟩
  obtain ⟨k,l⟩ := outside h emb e q
  exact List.mem_flatMap.mpr ⟨t,by simp [ht],List.mem_flatMap.mpr
    ⟨_,images h emb,List.mem_map.mpr ⟨_,k,l⟩⟩⟩

theorem two (h : Scene F A n m u s) (p : ∃ t, (t=U ∨ t=T) ∧ Rect.Fits F A 0 16 t)
    (e : x ∈ A) (q : ∀ i ∈ s, x ≠ col n i)
    (f : y ∈ A) (r : ∀ i ∈ s, y ≠ col n i) (ne : x ≠ y) :
    (code s (fun i => F x (col n i)),code s (fun i => F y (col n i)),F x y) ∈ doubles u s := by
  obtain ⟨t,ht,g,c,d,z⟩ := p
  have emb : Embedding F A t g := ⟨c,d,z⟩
  obtain ⟨k,l⟩ := outside h emb e q
  obtain ⟨i,j⟩ := outside h emb f r
  have neq := Ne.symm (d _ e _ f ne)
  refine List.mem_flatMap.mpr ⟨t,by simp [ht],List.mem_flatMap.mpr
    ⟨_,images h emb,List.mem_flatMap.mpr ⟨_,k,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨i,by simp [neq]⟩,?_⟩⟩⟩⟩
  exact Prod.ext l (Prod.ext j (emb.ink _ e _ f ne).symm)

end Schur.Join.Rect.Slots
