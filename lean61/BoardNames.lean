import BoardView

/-! Decode an ordered list of overlap coordinates. Its entries must
be in range: a chart is only required to be injective on its domain. -/
namespace Schur.Join.Board
open Sixteen F59
variable {G : F59} {s c r i j k n p q a t : Nat} {m : Tables}
  {f g w u v : Nat → Nat} {A B W V : List Nat} {E : Edges}

def decodeOn (A W : List Nat) (x : Nat) :=
  if x ∈ A then read W (A.idxOf x) else 0

def valid (n : Nat) (W : List Nat) := W.all fun y => decide (y<n)

theorem decode_eq (chart : Placed E V p q t n f) (proj : FixedOn B n u)
    (agree : ∀ y ∈ B, f (u y) = w y) (names : W.map f = A.map w)
    (cover : A.Perm B) (bounds : valid n W) : decodeOn A W = u := by
  funext x
  by_cases d : x ∈ A
  · have lt := List.idxOf_lt_length_of_mem d
    have sz := congrArg List.length names
    simp only [List.length_map] at sz
    have l : A.idxOf x < W.length := by omega
    have eq := congrArg (fun L : List Nat => L[A.idxOf x]?) names
    simp only [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem l,
      Option.map_some,Option.some.injEq,List.getElem_idxOf] at eq
    have hb := cover.mem_iff.mp d
    have h := of_decide_eq_true (List.all_eq_true.mp bounds _ (List.getElem_mem l))
    rw [decodeOn,ite_eq_left d,read_at l]
    exact Classical.byContradiction (fun ne =>
      chart.distinct _ _ h (proj.1 _ hb) ne (eq.trans (agree x hb).symm))
  have outside : x ∉ B := fun t => d (cover.mem_iff.mpr t)
  rw [decodeOn,ite_eq_right d,proj.2.2 _ outside]

theorem ofNames {L X R Y : List Nat} (h : Present G s c r i j k m f g w)
    (left : L.Perm m.left) (right : R.Perm m.right)
    (bx : valid m.nx X) (by' : valid m.ny Y)
    (x : X.map f = L.map w) (y : Y.map g = R.map w) :
    Realises G s c r i j k m (decodeOn L X) (decodeOn R Y) := by
  obtain ⟨u,v,hu,hv,eu,ev⟩ := h.projections
  rw [decode_eq h.rows hu eu x left bx,decode_eq h.columns hv ev y right by']
  exact ⟨h.overlap hu hv eu ev,f,g,w,h,eu,ev⟩

end Schur.Join.Board
