import RectPiece

/-! Charts on two arbitrary subsets of different neighbourhoods of
the same centre. The unshown vertices may be retained or deleted.
Their numbers play no role in the induced rectangle. -/
namespace Schur.Join.Rect
open Sixteen Board TriangleTree
variable {E : Edges} {V P X Y : List Nat} {c i j r n m t u a b : Nat} {f g : Nat → Nat}

def row (a : Nat) := 1+a
def col (n b : Nat) := 1+n+b
def size (n m : Nat) := 1+n+m

def attach (r n : Nat) (f g : Nat → Nat) (v : Nat) :=
  if v=0 then r else if v<1+n then f (v-1) else g (v-(1+n))

def localE (E : Edges) (c i j r n : Nat) (f g : Nat → Nat) :=
  pull (colour E c i j) (attach r n f g)

theorem center : attach r n f g 0 = r := rfl
theorem attachRow (ha : a < n) : attach r n f g (row a) = f a := by
  simp [attach,row,ha]
theorem attachCol : attach r n f g (col n b) = g b := by
  simp [attach,col,show ¬ (1+n+b < 1+n) by omega]

theorem ranges (ha : a < size n m) :
    a = 0 ∨ (∃ j < n, a=row j) ∨ (∃ j < m, a=col n j) := by
  unfold size at ha
  by_cases h : a=0
  · exact .inl h
  by_cases q : a<1+n
  · exact .inr (.inl ⟨a-1,by omega,by unfold row;omega⟩)
  exact .inr (.inr ⟨a-(1+n),by omega,by unfold col;omega⟩)

structure Frame (E : Edges) (V P : List Nat) (r c i j n m t u : Nat)
    (f g : Nat → Nat) : Prop where
  good : Good E V P
  pal : Palette P c i j
  rv : r ∈ V
  rows : Names (nbr E V r c) n f
  cols : Names (nbr E V r i) m g
  rowColors : Draws (colour E c i j) n 0 t f
  colColors : Draws (colour E c i j) m 1 u g

structure Base (F : Edges) (n m t u : Nat) : Prop where
  good : Encoding.OK (size n m) F
  toRows : ∀ a < n, F 0 (row a) = 0
  toCols : ∀ b < m, F 0 (col n b) = 1
  rows : Draws F n 0 t row
  cols : Draws F m 1 u (col n)

theorem source (h : Good E V P) (p : Palette P c i j) (rv : r ∈ V)
    (left : X ⊆ nbr E V r c) (right : Y ⊆ nbr E V r i)
    (A : Placed E X i j t n f) (B : Placed E Y c j u m g) : Frame E V P r c i j n m t u f g := by
  have different {d x y} (s : x ∈ nbr E V r d) (z : y ∈ nbr E V r d) (ne : x≠y) :
      E x y ≠ d := by
    have q := h.neighbors rv d
    intro e
    exact h.colors.not_mem_erase (e ▸ q.uses _ s _ z ne)
  refine ⟨h,p,rv,⟨fun _ l => left (A.member _ l),A.distinct⟩,
    ⟨fun _ l => right (B.member _ l),B.distinct⟩,?_,?_⟩
  · intro a b x y ne
    have d := different (left (A.member a x)) (left (A.member b y)) (A.distinct _ _ x y ne)
    rw [← A.colour a b x y ne]
    unfold colour tone tint skip relabel
    repeat' split
    all_goals omega
  intro a b x y ne
  have d := different (right (B.member a x)) (right (B.member b y)) (B.distinct _ _ x y ne)
  rw [← B.colour a b x y ne]
  unfold colour tone tint skip relabel
  repeat' split
  all_goals omega

namespace Frame
variable (p : Frame E V P r c i j n m t u f g)
include p

theorem rowMem (ha : a < n) : f a ∈ V ∧ f a ≠ r ∧ E r (f a) = c :=
  (nbr_mem p.good).mp (p.rows.member _ ha)
theorem colMem (hb : b < m) : g b ∈ V ∧ g b ≠ r ∧ E r (g b) = i :=
  (nbr_mem p.good).mp (p.cols.member _ hb)
theorem disjoint (ha : a < n) (hb : b < m) : f a ≠ g b := by
  intro e
  exact p.pal.ci (((p.rowMem ha).2.2.symm.trans (congrArg (E r) e)).trans (p.colMem hb).2.2)

theorem piece : Piece (colour E c i j) V (size n m) (attach r n f g) := by
  refine ⟨p.pal.good p.good,?_,?_⟩
  · intro a ha
    rcases ranges ha with rfl|⟨x,dx,rfl⟩|⟨y,dy,rfl⟩
    · exact p.rv
    · rw [attachRow dx]; exact (p.rowMem dx).1
    rw [attachCol]; exact (p.colMem dy).1
  intro a b ha hb ne
  rcases ranges ha with rfl|⟨x,dx,rfl⟩|⟨y,dy,rfl⟩ <;>
    rcases ranges hb with rfl|⟨x',dx',rfl⟩|⟨y',dy',rfl⟩
  · exact (ne rfl).elim
  · rw [center,attachRow dx']; exact Ne.symm (p.rowMem dx').2.1
  · rw [center,attachCol]; exact Ne.symm (p.colMem dy').2.1
  · rw [center,attachRow dx]; exact (p.rowMem dx).2.1
  · rw [attachRow dx,attachRow dx']; exact p.rows.ne _ _ dx dx' (fun h => ne (congrArg row h))
  · rw [attachRow dx,attachCol]; exact p.disjoint dx dy'
  · rw [center,attachCol]; exact (p.colMem dy).2.1
  · rw [attachCol,attachRow dx']; exact Ne.symm (p.disjoint dx' dy)
  rw [attachCol,attachCol]; exact p.cols.ne _ _ dy dy' (fun h => ne (congrArg (col n) h))

theorem base : Base (localE E c i j r n f g) n m t u := by
  refine ⟨p.piece.ok,?_,?_,?_,?_⟩
  · intro a ha
    unfold localE pull colour
    rw [center,attachRow ha,(p.rowMem ha).2.2,p.pal.labels.1]
  · intro b hb
    unfold localE pull colour
    rw [center,attachCol,(p.colMem hb).2.2,p.pal.labels.2.1]
  · intro a b ha hb ne
    unfold localE pull
    rw [attachRow ha,attachRow hb,p.rowColors a b ha hb ne]
  intro a b ha hb ne
  unfold localE pull
  rw [attachCol,attachCol,p.colColors a b ha hb ne]

end Frame
end Schur.Join.Rect
