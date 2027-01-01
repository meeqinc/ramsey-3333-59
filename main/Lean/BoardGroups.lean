import BoardSlots

/-! The 59 positions group the receiver, X, Y, Z and W in that order.
The length of Z is kept as a parameter. The sender comes first in Z.
The neighbours of the sender in W precede the other members of W. -/
namespace Schur.Join.Board
open Sixteen F59
variable {G : F59} {s c r i j k nz nw x y a b : Nat} {m : Tables}
  {f g w z h u v : Nat → Nat}

def firstZ (m : Tables) := 1+m.nx+m.ny
def firstW (m : Tables) (nz : Nat) := firstZ m + nz

def side (m : Tables) (nz x : Nat) :=
  if x = 0 then 4 else if x < 1+m.nx then 0 else if x < firstZ m then 1
  else if x < firstW m nz then 2 else 3

def place (m : Tables) (nz r : Nat) (f g z h : Nat → Nat) (x : Nat) :=
  if x = 0 then r else if x < 1+m.nx then f (x-1)
  else if x < firstZ m then g (x-(1+m.nx))
  else if x < firstW m nz then z (x-firstZ m) else h (x-firstW m nz)

structure Layout (G : F59) (s c r i j k : Nat) (m : Tables) (u v : Nat → Nat)
    (nz nw : Nat) (f g w z h : Nat → Nat) : Prop where
  view : Present G s c r i j k m f g w
  compatible : Compatible m u v
  ex : ∀ a ∈ m.left, f (u a) = w a
  ey : ∀ a ∈ m.right, g (v a) = w a
  ez : Names (G.N r c) nz z
  eh : Names (G.N r k) nw h
  origin : z 0 = s
  prefixW : ∀ a ∈ m.rest, m.rest.idxOf a < nw ∧ h (m.rest.idxOf a) = w a
  zsize : G.d r c = nz
  wsize : G.d r k = nw
  total : firstW m nz + nw = 59

theorem coordinates (p : Realises G s c r i j k m u v) :
    ∃ f g w z h, Layout G s c r i j k m u v (G.d r c) (G.d r k) f g w z h := by
  obtain ⟨f,g,w,q,eu,ev⟩ := p.placement
  obtain ⟨z,hz,zs⟩ := senderFirst q
  obtain ⟨h,hh,ph⟩ := restPresent q
  refine ⟨f,g,w,z,h,q,p.ok,eu,ev,hz,hh,zs,ph,rfl,rfl,?_⟩
  have d := G.sum q.rv
  rw [total_erase q.colors.cp,q.colors.eq,q.sizes.1,q.sizes.2.1] at d
  unfold firstW firstZ
  omega

theorem inX (ha : a < m.nx) :
    place m nz r f g z h (1+a) = f a ∧ side m nz (1+a) = 0 := by
  unfold place side firstW firstZ
  repeat' split
  all_goals first | omega | exact ⟨congrArg _ (by omega),rfl⟩

theorem inY (ha : a < m.ny) :
    place m nz r f g z h (1+m.nx+a) = g a ∧ side m nz (1+m.nx+a) = 1 := by
  unfold place side firstW firstZ
  repeat' split
  all_goals first | omega | exact ⟨congrArg _ (by omega),rfl⟩

theorem inZ (ha : a < nz) :
    place m nz r f g z h (firstZ m+a) = z a ∧ side m nz (firstZ m+a) = 2 := by
  unfold place side firstW firstZ
  repeat' split
  all_goals first | omega | exact ⟨congrArg _ (by omega),rfl⟩

theorem inW :
    place m nz r f g z h (firstW m nz+a) = h a ∧ side m nz (firstW m nz+a) = 3 := by
  unfold place side firstW firstZ
  repeat' split
  all_goals first | omega | exact ⟨congrArg _ (by omega),rfl⟩

theorem chunks (sum : firstW m nz + nw = 59) (hx : x < 59) :
    x=0 ∨ (∃ a < m.nx, x=1+a) ∨ (∃ a < m.ny, x=1+m.nx+a) ∨
      (∃ a < nz, x=firstZ m+a) ∨ (∃ a < nw, x=firstW m nz+a) := by
  unfold firstW firstZ at *
  by_cases d : x=0
  · exact Or.inl d
  by_cases l : x<1+m.nx
  · exact Or.inr (.inl ⟨x-1,by omega,by omega⟩)
  by_cases t : x<1+m.nx+m.ny
  · exact Or.inr (.inr (.inl ⟨x-(1+m.nx),by omega,by omega⟩))
  by_cases s : x<1+m.nx+m.ny+nz
  · exact Or.inr (.inr (.inr (.inl ⟨x-(1+m.nx+m.ny),by omega,by omega⟩)))
  exact Or.inr (.inr (.inr (.inr ⟨x-(1+m.nx+m.ny+nz),by omega,by omega⟩)))

variable (P : Layout G s c r i j k m u v nz nw f g w z h)
include P

theorem Layout.zone (hx : x < 59) :
    place m nz r f g z h x ∈ G.V ∧
    (x = 0 ∨ (place m nz r f g z h x ≠ r ∧
      tint c i j (G.E r (place m nz r f g z h x)) = side m nz x)) := by
  obtain ⟨ti,tj,tc,tk⟩ := names P.view.colors
  rcases chunks P.total hx with rfl|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
  · exact ⟨P.view.rv,.inl rfl⟩
  · obtain ⟨d,e,j⟩ := (nbr_mem G.good).mp (P.view.rows.member _ ha)
    rw [(inX ha).1,(inX (nz:=nz) (r:=r) (f:=f) (g:=g) (z:=z) (h:=h) ha).2,j]
    exact ⟨d,.inr ⟨e,ti⟩⟩
  · obtain ⟨d,e,j⟩ := (nbr_mem G.good).mp (P.view.columns.member _ ha)
    rw [(inY ha).1,(inY (nz:=nz) (r:=r) (f:=f) (g:=g) (z:=z) (h:=h) ha).2,j]
    exact ⟨d,.inr ⟨e,tj⟩⟩
  · obtain ⟨d,e,j⟩ := (nbr_mem G.good).mp (P.ez.member _ ha)
    rw [(inZ ha).1,(inZ (m:=m) (r:=r) (f:=f) (g:=g) (z:=z) (h:=h) ha).2,j]
    exact ⟨d,.inr ⟨e,tc⟩⟩
  obtain ⟨d,e,j⟩ := (nbr_mem G.good).mp (P.eh.member _ ha)
  rw [inW.1,(inW (m:=m) (nz:=nz) (r:=r) (f:=f) (g:=g) (z:=z) (h:=h) (a:=a)).2,j]
  exact ⟨d,.inr ⟨e,tk⟩⟩

theorem Layout.injective (hx : x < 59) (hy : y < 59) (ne : x ≠ y) :
    place m nz r f g z h x ≠ place m nz r f g z h y := by
  intro e
  rcases (P.zone hx).2 with rfl|⟨a,d⟩
  · have y0 := (P.zone hy).2.resolve_left (Ne.symm ne)
    exact y0.1 e.symm
  rcases (P.zone hy).2 with rfl|⟨b,t⟩
  · exact a e
  have same : side m nz x = side m nz y := by rw [←d,←t,e]
  unfold side firstW firstZ at same
  unfold place firstW firstZ at e
  have len := P.total
  unfold firstW firstZ at len
  split at e <;> rename_i eq
  · subst x; exact a rfl
  split at e
  · split at e <;> rename_i u
    · subst y; exact b rfl
    split at e
    · exact P.view.rows.distinct (x-1) (y-1) (by omega) (by omega) (by omega) e
    repeat' split at same
    all_goals omega
  split at e
  · split at e <;> rename_i u
    · subst y; exact b rfl
    split at e
    · repeat' split at same
      all_goals omega
    split at e
    · exact P.view.columns.distinct (x-(1+m.nx)) (y-(1+m.nx)) (by omega) (by omega) (by omega) e
    repeat' split at same
    all_goals omega
  split at e
  · have ly : y ≠ 0 := by rintro rfl;exact b rfl
    have bys : 1+m.nx+m.ny ≤ y ∧ y < 1+m.nx+m.ny+nz := by
      repeat' split at same
      all_goals omega
    rw [(ite_eq_right ly),(ite_eq_right (by omega : ¬ y < 1+m.nx)),(ite_eq_right (by omega : ¬ y < 1+m.nx+m.ny)),
      ite_eq_left bys.2] at e
    exact P.ez.ne _ _ (by omega) (by omega) (by omega) e
  have ly : y ≠ 0 := by rintro rfl;exact b rfl
  have bys : 1+m.nx+m.ny+nz ≤ y := by
    repeat' split at same
    all_goals omega
  rw [ite_eq_right ly,ite_eq_right (by omega : ¬ y < 1+m.nx),ite_eq_right (by omega : ¬ y < 1+m.nx+m.ny),
    ite_eq_right (Nat.not_lt_of_ge bys)] at e
  exact P.eh.ne _ _ (by omega) (by omega) (by omega) e

end Schur.Join.Board
