import RectFrame

/-! Local consequences of a degree in the ambient four-colour graph.
The ambient degree is a number. The local tests only quantify over the
rectangle and its lists of neighbours. -/
namespace Schur.Join.Rect
open Sixteen Board
variable {E : Edges} {V P S X Y : List Nat} {c i j k r n m t u a b v d : Nat} {f g : Nat → Nat}

structure Window (F : Edges) (m v c d : Nat) : Prop where
  seen : deg F (List.range m) c v ≤ d
  cap : d ≤ 16
  mid : 14 ≤ d → Medium F m v c
  high : 15 ≤ d → Big F m v c

theorem Piece.window (p : Piece E V m f) (hv : v < m) (hc : c < 4) :
    Window (pull E f) m v c (deg E V c (f v)) := by
  have vv := p.pts.member _ hv
  refine ⟨?_,deg_le16 p.good rfl (List.mem_range.mpr hc) vv,p.medium hv hc,p.big hv hc⟩
  let S := nbr (pull E f) (List.range m) v c
  have nd : S.Nodup := (p.ok.neighbors (List.mem_range.mpr hv) c).vertices
  have s := p.maps (c:=c) (List.Subset.refl _) hv
  have bd := card_subset (s.2.1 nd) (fun _ h => s.1 h)
  rw [List.length_map] at bd
  rw [degree_list p.ok c v (List.mem_range.mpr hv),degree_list p.good c (f v) vv]
  exact bd

theorem rowLt (ha : a < n) (m : Nat) : row a < size n m := by unfold row size;omega
theorem colLt (hb : b < m) (n : Nat) : col n b < size n m := by unfold col size;omega

theorem namesPerm (p : Placed E V i j t n f) (nd : V.Nodup) :
    ((List.range n).map f).Perm V := by
  apply (List.perm_ext_iff_of_nodup
    (labelsNodup p List.nodup_range (fun _ h => List.mem_range.mp h)) nd).mpr
  intro v
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact p.member _ (List.mem_range.mp ha)
  intro h
  obtain ⟨a,ha,rfl⟩ := p.covers _ h
  exact List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩

def acrossRow (F : Edges) (n m a d : Nat) :=
  total (List.range m) fun b => bit F d (row a) (col n b)
def acrossCol (F : Edges) (n b d : Nat) :=
  total (List.range n) fun a => bit F d (col n b) (row a)

theorem sums {A B : List Nat} (p : A.Perm B) : A.sum = B.sum := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [h]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem permTotal {A B : List Nat} (p : A.Perm B) (f : Nat → Nat) : total A f = total B f :=
  sums (p.map f)

namespace Frame
variable (p : Frame E V P r c i j n m t u f g)
include p

theorem winRow (ha : a < n) (kp : k ∈ P) :
    Window (localE E c i j r n f g) (size n m) (row a) (tone c i j k) (deg E V k (f a)) := by
  have z := p.piece.window (rowLt ha m) (Board.bounded j c i k)
  rw [attachRow ha] at z
  rw [← p.pal.deg p.good (p.rowMem ha).1 kp]
  exact z

theorem winCol (hb : b < m) (kp : k ∈ P) :
    Window (localE E c i j r n f g) (size n m) (col n b) (tone c i j k) (deg E V k (g b)) := by
  have z := p.piece.window (colLt hb n) (Board.bounded j c i k)
  rw [attachCol] at z
  rw [← p.pal.deg p.good (p.colMem hb).1 kp]
  exact z

theorem across (ha : a < n) (hb : b < m) (kp : k ∈ P) :
    bit (localE E c i j r n f g) (tone c i j k) (row a) (col n b) = bit E k (f a) (g b) := by
  have d : row a ≠ col n b := by unfold row col;omega
  have z := p.pal.bit p.good (p.rowMem ha).1 (p.colMem hb).1 kp
  simpa only [bit,d,p.disjoint ha hb,ne_eq,not_false_eq_true,true_and,localE,pull,
    attachRow ha,attachCol] using z

theorem rowSum (ha : a < n) (kp : k ∈ P) (eq : ((List.range m).map g).Perm Y) :
    acrossRow (localE E c i j r n f g) n m a (tone c i j k) = deg E Y k (f a) := by
  have h : total (List.range m) (fun b => bit E k (f a) (g b)) = deg E Y k (f a) := by
    unfold deg total
    simpa only [List.map_map,Function.comp_def] using sums (eq.map (bit E k (f a)))
  exact (total_eq fun _ h => p.across ha (List.mem_range.mp h) kp).trans h

theorem colSum (hb : b < m) (kp : k ∈ P) (eq : ((List.range n).map f).Perm X) :
    acrossCol (localE E c i j r n f g) n b (tone c i j k) = deg E X k (g b) := by
  have h : total (List.range n) (fun a => bit E k (g b) (f a)) = deg E X k (g b) := by
    unfold deg total
    simpa only [List.map_map,Function.comp_def] using sums (eq.map (bit E k (g b)))
  apply Eq.trans _ h
  apply total_eq
  intro a l
  have ha := List.mem_range.mp l
  rw [bit_symm p.base.good _ _ (List.mem_range.mpr (colLt hb n)) _ (List.mem_range.mpr (rowLt ha m)),
    p.across ha hb kp,bit_symm p.good _ _ (p.rowMem ha).1 _ (p.colMem hb).1]

end Frame
end Schur.Join.Rect
