import BoardTurn
import JoinMove

/-! For the last two groups of order at least 15, the input builder
uses the least prefix over colour-preserving automorphisms. No
assumption about which automorphisms generate the full group is needed. -/
namespace Schur.Join.Board
open Sixteen Fourteen TriangleTree
variable {E F : Edges} {n d i j k t : Nat} {f g z : Nat → Nat}

theorem inverse (h : Emb n f) : ∃ g, Emb n g ∧
    (∀ a < n, f (g a) = a) ∧ ∀ b < n, g (f b) = b := by
  have e (i) : ∃ j, i < n → j < n ∧ f j = i := by
    by_cases l : i < n
    · obtain ⟨j,p⟩ := Sixteen.covers (V:=List.range n) List.length_range
        (fun j hj => List.mem_range.mpr (h.lt j hj)) h.ne i (List.mem_range.mpr l)
      exact ⟨j,fun _ => p⟩
    exact ⟨0,fun u => (l u).elim⟩
  let g := fun i => Classical.choose (e i)
  have p : ∀ i < n, g i < n ∧ f (g i) = i := fun i => Classical.choose_spec (e i)
  refine ⟨g,⟨fun i hi => (p i hi).1,?_⟩,fun i hi => (p i hi).2,?_⟩
  · intro i j u v ne e
    exact ne (((p i u).2.symm.trans (congrArg f e)).trans (p j v).2)
  intro b hb
  have r := p (f b) (h.lt _ hb)
  exact Classical.byContradiction fun ne => h.ne _ _ r.1 hb ne r.2

def rank : List Nat → Nat
  | [] => 0
  | a::A => a * 16^A.length + rank A

def initial (d : Nat) (f : Nat → Nat) := (List.range d).map f
def MinimalAt (n t : Nat) (A : List Nat) : Prop :=
  ∀ z, Change n t n t z id → rank A ≤ rank (A.map z)

structure Labelled (E : Edges) (n k t : Nat) (f : Nat → Nat) : Prop where
  emb : Emb n f
  edges : ∀ a b, a < n → b < n → a ≠ b → E a b = skip k (paint t (f a) (f b))

theorem startHigh (h : k=2 ∨ k=3) (len : 15 ≤ n)
    (q : Good E (List.range n) ((List.range 4).erase k)) :
    ∃ t f, (t=U ∨ t=T) ∧ Labelled E n k t f := by
  have a : 0 ∈ (List.range 4).erase k := by rcases h with rfl|rfl <;> decide
  have b : 1 ∈ (List.range 4).erase k := by rcases h with rfl|rfl <;> decide
  have s : ((List.range 4).erase k).length = 3 := by rcases h with rfl|rfl <;> decide
  have p := highChart q s (by simpa using len) a b (by decide)
  rw [List.length_range] at p
  obtain ⟨t,g,ty,v⟩ := p
  have u : Emb n g := ⟨fun i hi => List.mem_range.mp (v.member _ hi),v.distinct⟩
  obtain ⟨f,em,inv,_⟩ := inverse u
  refine ⟨_,f,ty,em,?_⟩
  intro x y hx hy e
  have c := v.colour _ _ (em.lt _ hx) (em.lt _ hy) (em.ne _ _ hx hy e)
  rw [inv _ hx,inv _ hy] at c
  rw [← c]
  have col := q.uses _ (List.mem_range.mpr hx) _ (List.mem_range.mpr hy) e
  generalize E x y = j at col ⊢
  rcases h with rfl|rfl
  · change j ∈ [0,1,3] at col
    simp at col
    rcases col with rfl|rfl|rfl <;> decide
  change j ∈ [0,1,2] at col
  simp at col
  rcases col with rfl|rfl|rfl <;> decide

theorem Labelled.move (p : Labelled E n k t f) (c : Change n t n t z id) :
    Labelled E n k t (z ∘ f) := by
  refine ⟨c.points.comp p.emb,?_⟩
  intro a b ha hb ne
  have e := c.colours _ _ (p.emb.lt _ ha) (p.emb.lt _ hb) (p.emb.ne _ _ ha hb ne)
  exact (p.edges a b ha hb ne).trans (congrArg (skip k) e.symm)

theorem Labelled.min (p : Labelled E n k t f) (d : Nat) :
    ∃ g, Labelled E n k t g ∧ MinimalAt n t (initial d g) := by
  generalize hr : rank (initial d f) = r
  induction r using Nat.strongRecOn generalizing f with
  | ind r ih =>
    by_cases q : MinimalAt n t (initial d f)
    · exact ⟨f,p,q⟩
    simp only [MinimalAt,Classical.not_forall,Nat.not_le] at q
    obtain ⟨z,c,l⟩ := q
    rw [hr] at l
    exact ih _ l (p.move c) (by simp [initial,List.map_map])

end Schur.Join.Board
