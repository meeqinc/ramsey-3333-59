import JoinFactorCheck

/-! Coordinates of a pair of positions, one in each receiver chart.
The two receiving charts may be changed independently before any
symmetry of the marking chart at its root is used. -/
namespace Schur.Join.Orbit
open Sixteen Walk
variable {G : F59} {s c r i j k b a d : Nat} {m : Tables} {f g w : Nat → Nat}

def xlen (m : Tables) := width m.X m.left.length
def ylen (m : Tables) := width m.Y m.right.length
def xword (m : Tables) (a : Nat) := stem m.X m.left.length a
def yword (m : Tables) (d : Nat) := stem m.Y m.right.length d

structure Pair (G : F59) (s c r i j k : Nat) (m : Tables) (a d : Nat) : Prop where
  x : a < xlen m
  y : d < ylen m
  charts : ∃ f g w, Present G s c r i j k m f g w ∧
    (xword m a).map f = (leftOrd m).map w ∧ (yword m d).map g = (rightOrd m).map w

theorem mapNames {u x : Nat → Nat} {L Q W : List Nat}
    (p : L.Perm Q) (e : W.map x = L.map u) (agree : ∀ a ∈ Q, f (u a) = w a) :
    W.map (f ∘ x) = L.map w := by
  rw [← List.map_map,e,List.map_map]
  exact List.map_inj_left.mpr fun _ a => agree _ (p.mem_iff.mp a)

theorem pairAt (bb : b = 4 ∨ b = 5) (l : m ∈ layouts b)
    (p : Present G s c r i j k m f g w) :
    ∃ a d, Pair G s c r i j k m a d := by
  obtain ⟨h,root,xx,yy,tt⟩ := which.mp l
  have len := h.2.2.2.1
  obtain ⟨u,v,hu,hv,eu,ev⟩ := p.projections
  have q := p.overlap hu hv eu ev
  obtain ⟨lft,rgt⟩ := q.both h
  obtain ⟨a,x,an,xp,xm⟩ := compress xx (by omega) lft
  obtain ⟨d,y,dn,yp,ym⟩ := compress yy (by omega) rgt
  have tx : Change m.nx m.X m.nx m.X x id := by rw [h.1];exact xp
  have ty : Change m.ny m.Y m.ny m.Y y id := by rw [h.2.1];exact yp
  have perm := orderOK tt (.inl h.2.2.1) ⟨m.root,root⟩
  exact ⟨a,d,an,dn,f ∘ x,g ∘ y,w,⟨p.colors,p.sv,p.rv,p.shapes,p.sizes,tx.ordinary p.rows,
    ty.ordinary p.columns,p.mark,root,p.atRoot⟩,
    mapNames (perm ⟨0,by decide⟩).1 xm eu,mapNames (perm ⟨1,by decide⟩).1 ym ev⟩

theorem reachPair {u v : Nat → Nat} (bb : b = 4 ∨ b = 5) (h : FlatKind b m)
    (q : Realises G s c r i j k m u v) :
    ∃ e ∈ kept b, ∃ a d, Pair G s c r i j k (decode e) a d ∨
      Pair G s c r j i k (decode e) a d := by
  obtain ⟨_,_,_,p,_⟩ := q.placement
  obtain ⟨e,he,_,_,_,a|a⟩ := shift bb (q.ok.inLayouts h) p
  · obtain ⟨i,j,w⟩ := pairAt bb (kept_ok bb he) a
    exact ⟨e,he,i,j,Or.inl w⟩
  obtain ⟨i,j,w⟩ := pairAt bb (kept_ok bb he) a
  exact ⟨e,he,i,j,Or.inr w⟩

def pairs (b : Nat) :=
  ((kept b).map fun i => xlen (decode i) * ylen (decode i)).sum

theorem pairCounts : (kept 5).length = 10 ∧ pairs 5 = 11858 ∧
    (kept 4).length = 16 ∧ pairs 4 = 22176 := by decide +kernel
end Schur.Join.Orbit
