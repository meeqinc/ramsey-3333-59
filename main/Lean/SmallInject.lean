import MixedProof

/-! Test an exposed induced subgraph by intersecting the available
positions of its unplaced vertices. Only the accepted implication is
needed: every actual placement survives, including one rooted at 0.
The value 3 of the compressed colouring marks a still unknown edge. -/
namespace Schur.Join.Rect.Patch
open Sixteen Fourteen Slots Pentagon Board
abbrev Bank := Array (Array Nat)
def field (n t i c : Nat) :=
  bits ((List.range n).filter fun j => i != j && (c == 3 || paint t i j == c))

def prepare (n t : Nat) : Bank :=
  ((List.range n).map fun i => ((List.range 4).map (field n t i)).toArray).toArray
def mask (D : Bank) (i c : Nat) := (D[i]?.getD #[])[c]?.getD 0

theorem allowed {n i j : Nat} (t : Nat) (a : i<n) (b : j<n) (ne : i≠j) :
    (mask (prepare n t) i (paint t i j)).testBit j = true := by
  have small : paint t i j < 4 := Nat.mod_lt _ (by decide)
  have eq : mask (prepare n t) i (paint t i j) = field n t i (paint t i j) := by
    simp [mask,prepare,a,small]
  rw [eq]
  exact marked (List.mem_filter.mpr ⟨List.mem_range.mpr b,by simp [ne]⟩)

theorem openSlot {n i j : Nat} (t : Nat) (a : i<n) (b : j<n) (ne : i≠j) :
    (mask (prepare n t) i 3).testBit j = true := by
  have eq : mask (prepare n t) i 3 = field n t i 3 := by simp [mask,prepare,a]
  rw [eq]
  exact marked (List.mem_filter.mpr ⟨List.mem_range.mpr b,by simp [ne]⟩)

def step (D : Bank) (C : Edges) (p : Nat → Nat) (x i y : Nat) :=
  p y &&& mask D i (C x y)

def run (n : Nat) (D : Bank) (C : Edges) : List Nat → (Nat → Nat) → Bool
  | [],_ => true
  | x::xs,p =>
    (List.range n).any fun i =>
      (p x).testBit i && (xs.all fun y => step D C p x i y != 0) &&
        run n D C xs (step D C p x i)

structure Layout (n t : Nat) (C : Edges) (g : Nat → Nat) (L : List Nat) : Prop where
  pos : ∀ x ∈ L, g x < n
  inj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → g x ≠ g y
  labels : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → C x y = 3 ∨ C x y = paint t (g x) (g y)

variable {F C : Edges} {g p : Nat → Nat} {n t c z : Nat} {L : List Nat}

theorem survive (l : Layout n t C g L) (nd : L.Nodup)
    (a : ∀ x∈L, (p x).testBit (g x) = true) :
    run n (prepare n t) C L p = true := by
  induction L generalizing p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have here : x∈x::xs := by simp
    have sub : xs ⊆ x::xs := List.subset_cons_of_subset _ (List.Subset.refl xs)
    have b (y) (hy : y ∈ xs) : (step (prepare n t) C p x (g x) y).testBit (g y) = true := by
      have d : x ≠ y := fun e => ne (e.symm ▸ hy)
      rw [step,Nat.testBit_and,a y (sub hy),Bool.true_and]
      have p0 := l.pos x here
      have p1 := l.pos y (sub hy)
      have ij := l.inj x here y (sub hy) d
      rcases l.labels x here y (sub hy) d with q|q
      · rw [q]
        exact openSlot t p0 p1 ij
      rw [q]
      exact allowed t p0 p1 ij
    rw [run]
    refine List.any_eq_true.mpr ⟨g x,List.mem_range.mpr (l.pos x here),?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a x here,?_⟩,?_⟩
    · refine List.all_eq_true.mpr fun y hy => bne_iff_ne.mpr ?_
      intro eq
      have h := b y hy
      simp [eq] at h
    exact ih ⟨fun _ h => l.pos _ (sub h),fun _ h _ k => l.inj _ (sub h) _ (sub k),
      fun _ h _ k => l.labels _ (sub h) _ (sub k)⟩ nd b

def test (n t : Nat) (C : Edges) (L : List Nat) :=
  run n (prepare n t) C L (fun _ => bits (List.range n))

def root (C : Edges) (L : List Nat) (z : Nat) :=
  [U,T].any fun t => run 16 (prepare 16 t) C L
    (fun x => if x = z then 1 else bits (List.range 16))

def Observed (C F : Edges) (L : List Nat) (c : Nat) :=
  ∀ x∈L, ∀ y∈L, x ≠ y → C x y = 3 ∨ C x y = localColors F c x y

theorem relaxed (h : Rect.Fits F L c n t) (nd : L.Nodup)
    (m : Observed C F L c) : test n t C L = true := by
  obtain ⟨f,a,b,e⟩ := h
  refine survive (g:=f) ⟨a,b,?_⟩ nd (fun x hx => marked (List.mem_range.mpr (a x hx)))
  intro x hx y hy d
  simpa only [localColors,e _ hx _ hy d,skipLower] using m x hx y hy d

theorem pinned (h : Half.RootFit F L c z) (nd : L.Nodup)
    (m : Observed C F L c) : root C L z = true := by
  obtain ⟨v,hv,f,o,a,b,e⟩ := h
  refine List.any_eq_true.mpr ⟨v,hv,survive (g:=f) ⟨a,b,?_⟩ nd ?_⟩
  · intro x hx y hy d
    simpa only [localColors,e _ hx _ hy d,skipLower] using m x hx y hy d
  intro x hx
  by_cases r : x=z
  · simp [r,o]
  simpa [r] using (marked (List.mem_range.mpr (a _ hx)))

theorem placement (h : Rect.Fits F L c n t) (nd : L.Nodup) :
    test n t (localColors F c) L = true := by
  exact relaxed h nd (fun _ _ _ _ _ => .inr rfl)

theorem fixed (h : Half.RootFit F L c z) (nd : L.Nodup) :
    root (localColors F c) L z = true := by
  exact pinned h nd (fun _ _ _ _ _ => .inr rfl)

def small (C : Edges) (L : List Nat) :=
  (List.range 651).any fun i => test 14 (named i) C L

theorem medium {m v : Nat} (h : Medium F m v c) (nd : L.Nodup)
    (s : L ⊆ nbr F (List.range m) v c) (k : L.length ≤ 14) :
    small (localColors F c) L = true := by
  obtain ⟨i,hi,p⟩ := h L nd s k
  exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,placement p nd⟩

end Schur.Join.Rect.Patch
