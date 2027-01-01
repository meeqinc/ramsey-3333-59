import RectDegree

/-! The width of a row when the opposite neighbourhood is retained,
or after the loss of just one of its vertices. -/
namespace Schur.Join.Rect
open Sixteen Board Charge
variable {E : Edges} {P V Y L : List Nat} {c i j r n m t u a b d k x : Nat} {f g : Nat → Nat}

def Lost (L Y : List Nat) (k : Nat) := Y=L ∨ (1 ≤ k ∧ ∃ z ∈ L, Y=L.erase z)

def Width (d value loss : Nat) := value ≤ 5 ∧ d ≤ 11 + value + loss

theorem removed (h : Lost L Y k) (f : Nat → Nat) (bit : ∀ a, f a ≤ 1) :
    total Y f ≤ total L f ∧ total L f ≤ total Y f + k := by
  rcases h with rfl|⟨a,z,q,rfl⟩
  · omega
  have l := total_erase q f
  have zle := bit z
  omega

theorem width (q : Good E V P) (len : P.length = 4) (rv : r ∈ V)
    (cp : c ∈ P) (ip : i ∈ P) (ci : c ≠ i)
    (hx : x ∈ nbr E V r c) (l : Lost (nbr E V r i) Y k) :
    Width (deg E V c x) (deg E Y c x) k := by
  have h := (nbr_mem q).mp hx
  have e : r ∈ nbr E V x c :=
    (nbr_mem q).mpr ⟨rv,Ne.symm h.2.1,(q.symm x h.1 r rv).trans h.2.2⟩
  have upper := threeDegree (q.neighbors h.1 c)
    (by rw [List.length_erase_of_mem cp,len]) ((List.mem_erase_of_ne (Ne.symm ci)).mpr ip) e
  have bounds : Width (deg E V c x) (deg E (nbr E V r i) c x) 0 := by
    unfold Width
    rw [interchange q rv h.1,degree_list q c x h.1,Nat.add_zero]
    exact upper
  have cost := removed l (bit E c x) (by intro y;unfold bit;split <;> decide)
  unfold Width deg at *
  omega

namespace Frame
variable (p : Frame E V P r c i j n m t u f g)
include p

theorem rowWidth (ha : a < n) (eq : ((List.range m).map g).Perm Y)
    (l : Lost (nbr E V r i) Y k) :
    Width (deg E V c (f a)) (acrossRow (localE E c i j r n f g) n m a 0) k := by
  have y := p.rowSum ha p.pal.cp eq
  rw [p.pal.labels.1] at y
  rw [y]
  exact width p.good p.pal.len p.rv p.pal.cp p.pal.ip p.pal.ci (p.rows.member _ ha) l

theorem colWidth (hb : b < m) (eq : ((List.range n).map f).Perm Y)
    (l : Lost (nbr E V r c) Y k) :
    Width (deg E V i (g b)) (acrossCol (localE E c i j r n f g) n b 1) k := by
  have x := p.colSum hb p.pal.ip eq
  rw [p.pal.labels.2.1] at x
  rw [x]
  exact width p.good p.pal.len p.rv p.pal.ip p.pal.cp (Ne.symm p.pal.ci) (p.cols.member _ hb) l

theorem r0 (ha : a < n) :
    Window (localE E c i j r n f g) (size n m) (row a) 0 (deg E V c (f a)) := by
  have h := p.winRow ha p.pal.cp
  rwa [p.pal.labels.1] at h
theorem r1 (ha : a < n) :
    Window (localE E c i j r n f g) (size n m) (row a) 1 (deg E V i (f a)) := by
  have h := p.winRow ha p.pal.ip
  rwa [p.pal.labels.2.1] at h
theorem c0 (hb : b < m) :
    Window (localE E c i j r n f g) (size n m) (col n b) 0 (deg E V c (g b)) := by
  have h := p.winCol hb p.pal.cp
  rwa [p.pal.labels.1] at h
theorem c1 (hb : b < m) :
    Window (localE E c i j r n f g) (size n m) (col n b) 1 (deg E V i (g b)) := by
  have h := p.winCol hb p.pal.ip
  rwa [p.pal.labels.2.1] at h

end Frame

theorem Width.short (w : Width d x 0) (h : 15 ≤ d) : x=4 ∨ x=5 := by unfold Width at w;omega
theorem Width.full (w : Width d x 0) (h : 16 ≤ d) : x=5 := by unfold Width at w;omega
theorem Width.reduced (w : Width d x 1) (h : d=14 ∨ d=16) :
    (if d=14 then 2 else 4) ≤ x ∧ x ≤ 5 := by
  unfold Width at w
  split <;> omega

end Schur.Join.Rect
