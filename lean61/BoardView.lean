import BoardLink

/-! The base edge constraints of the SAT instances, stated entirely
in terms of fixed indices. The two small groups do not yet have
additional star restrictions. -/
namespace Schur.Join.Board
open Sixteen F59
variable {G : F59} {s c r i j k nz nw x y a : Nat} {m : Tables}
  {f g w z h u v : Nat → Nat} {E : Edges}

def Draws (E : Edges) (n d M : Nat) (p : Nat → Nat) : Prop :=
  ∀ a b, a < n → b < n → a ≠ b → E (p a) (p b) = skip d (paint M a b)

structure View (E : Edges) (m : Tables) (u v : Nat → Nat) (nz nw : Nat) : Prop where
  good : Encoding.OK 59 E
  total : firstW m nz + nw = 59
  caps : nz ≤ 16 ∧ nw ≤ 16 ∧ 10 ≤ nz ∧ 10 ≤ nw
  first : ∀ a < 59, a ≠ 0 → E 0 a = side m nz a
  rows : Draws E m.nx 0 m.X (fun a => 1+a)
  columns : Draws E m.ny 1 m.Y (fun a => 1+m.nx+a)
  indices : ∀ a < m.nt, link m u v nz a < 59
  sender : Draws E m.nt 2 m.T (link m u v nz)
  exactT : ∀ a < 59, a ≠ firstZ m →
    (E (firstZ m) a = 2 ↔ ∃ b < m.nt, link m u v nz b = a)

theorem Layout.view59 (P : Layout G s c r i j k m u v nz nw f g w z h) :
    View (rename G.E c i j (place m nz r f g z h)) m u v nz nw := by
  refine ⟨ordered P.view.colors (fun _ h => (P.zone h).1) (fun _ _ => P.injective),
    P.total,P.lengths,?_,?_,?_,fun _ ha => (P.linked ha).1,?_,fun _ ha e => P.marked ha e⟩
  · intro a ha ne
    exact ((P.zone ha).2.resolve_left ne).2
  · intro a b ha hb ne
    have l := P.view.rows
    have t := other P.view.rv (l.member a ha) (l.member b hb) (l.distinct _ _ ha hb ne)
    unfold rename
    rw [(inX ha).1,(inX hb).1,onX P.view.colors t,l.colour _ _ ha hb ne]
  · intro a b ha hb ne
    have l := P.view.columns
    have t := other P.view.rv (l.member a ha) (l.member b hb) (l.distinct _ _ ha hb ne)
    unfold rename
    rw [(inY ha).1,(inY hb).1,onY P.view.colors t,l.colour _ _ ha hb ne]
  intro a b ha hb ne
  have l := P.view.mark
  have t := other P.view.sv (l.member a ha) (l.member b hb) (l.distinct _ _ ha hb ne)
  unfold rename
  rw [(P.linked ha).2,(P.linked hb).2,onT P.view.colors t,l.colour _ _ ha hb ne]

theorem numbered (P : Realises G s c r i j k m u v) :
    ∃ E, View E m u v (G.d r c) (G.d r k) := by
  obtain ⟨f,g,w,z,h,t⟩ := coordinates P
  exact ⟨_,t.view59⟩

end Schur.Join.Board
