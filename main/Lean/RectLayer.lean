import RectWidth
import LayerPairs

/-! A 15 by 15 test. Loss of a column is possible only if the
column tags have no second-kind mark; similarly for a deleted row. -/
namespace Schur.Join.Rect
open F59
variable {G : F59} {c i j r t u a b : Nat} {X Y : List Nat} {f g : Nat → Nat}

def slack (s : Layer.Tags) := if s.away=[] then 1 else 0

def Kind (s : Layer.Tags) (a d e : Nat) :=
  (a ∈ s.own ↔ e < 15) ∧ (a ∈ s.away ↔ d < 15) ∧
    ((d=16 ∧ e=14) ∨ (d=14 ∧ e=16) ∨ (15 ≤ d ∧ 15 ≤ e))

def Lane (F : Edges) (z q : Layer.Tags) (a v k h count : Nat) :=
  ∃ d e, Kind z a d e ∧ Window F 31 v k d ∧ Window F 31 v h e ∧
    Width d count (slack q)

def Between (s t : Layer.Tags) (a b v : Nat) :=
  ((a ∈ s.own ∧ b ∈ t.away) ∨ (a ∈ s.away ∧ b ∈ t.own) → v ≠ 2) ∧
  ((a ∈ s.own ∧ b ∈ t.own) ∨ (a ∈ s.away ∧ b ∈ t.away) → v ≠ 0 ∧ v ≠ 1)

def Layers (F : Edges) (s t : Layer.Tags) : Prop :=
  (∀ a < 15, Lane F s t a (row a) 0 1 (acrossRow F 15 15 a 0)) ∧
  (∀ b < 15, Lane F t s b (col 15 b) 1 0 (acrossCol F 15 b 1)) ∧
  ∀ a < 15, ∀ b < 15, Between s t a b (F (row a) (col 15 b))

def LayerTest : Prop :=
  ∀ t ∈ Layer.tests, ∀ F, Base F 15 15 t.1.1 t.2.1 → Layers F t.1.2 t.2.2 → False

namespace Stripes
variable (p : Layer.Frame G c i j r t X f)
include p

theorem lost : Lost (G.N r c) X (slack (Layer.tags G f c i 15)) := by
  rcases p.trim with q|⟨h,v,m,_,_,u⟩
  · exact .inl q
  exact .inr ⟨by simp [slack,h],v,m,u⟩

theorem kind (ha : a < 15) : Kind (Layer.tags G f c i 15) a (G.d (f a) c) (G.d (f a) i) := by
  have v := ((nbr_mem G.good).mp (p.sub (p.place.member _ ha))).1
  refine ⟨?_,?_,?_⟩
  · simp [Layer.tags,Layer.slots,ha]
    unfold Meets
    omega
  · simp [Layer.tags,Layer.slots,ha]
    unfold Meets
    omega
  rcases p.sides.either _ v with h|h|h
  · exact .inl ⟨h.1,h.2 i p.sides.jp (Ne.symm p.sides.ij)⟩
  · exact .inr (.inl ⟨h.2 c p.sides.ip p.sides.ij,h.1⟩)
  exact .inr (.inr h)

variable (q : Layer.Frame G i c j r u Y g)
include q

theorem base : Frame G.E G.V G.P r c i j 15 15 t u f g :=
  source G.good ⟨G.good.colors,G.p,p.sides.ip,p.sides.jp,p.kp,p.sides.ij,p.ck,p.ik⟩
    p.rv p.sub q.sub p.place q.place

theorem between (ha : a < 15) (hb : b < 15) :
    Between (Layer.tags G f c i 15) (Layer.tags G g i c 15) a b
      (localE G.E c i j r 15 f g (row a) (col 15 b)) := by
  have k := base p q
  have z := k.disjoint ha hb
  have e (x) (hp : x ∈ G.P) :
      localE G.E c i j r 15 f g (row a) (col 15 b) = tone c i j x ↔ G.E (f a) (g b) = x := by
    unfold localE Board.pull colour
    rw [attachRow ha,attachCol]
    exact k.pal.eq (G.good.uses _ (k.rowMem ha).1 _ (k.colMem hb).1 z) hp
  have e0 := e c k.pal.cp
  have e1 := e i k.pal.ip
  have e2 := e j k.pal.jp
  rw [k.pal.labels.1] at e0
  rw [k.pal.labels.2.1] at e1
  rw [k.pal.labels.2.2] at e2
  constructor
  · intro v h
    rcases v with ⟨l,m⟩|⟨l,m⟩
    · exact p.left _ (p.was (Nat.le_refl _) l).2 _ (q.was (Nat.le_refl _) m).2 z (e2.mp h)
    exact p.right _ (p.was (Nat.le_refl _) l).2 _ (q.was (Nat.le_refl _) m).2 z (e2.mp h)
  intro v
  rcases v with ⟨l,m⟩|⟨l,m⟩
  · have t := p.sides.external (p.was (Nat.le_refl _) l).2
    have s : g b ∈ G.lowSet c := (q.was (Nat.le_refl _) m).2
    unfold incidence at t
    exact ⟨fun d => zeroBit (by omega : deg G.E (G.lowSet c) c (f a) = 0) s z (e0.mp d),
      fun d => zeroBit (by omega : deg G.E (G.lowSet c) i (f a) = 0) s z (e1.mp d)⟩
  have t := p.sides.swap.external (p.was (Nat.le_refl _) l).2
  have s : g b ∈ G.lowSet i := (q.was (Nat.le_refl _) m).2
  unfold incidence at t
  exact ⟨fun d => zeroBit (by omega : deg G.E (G.lowSet i) c (f a) = 0) s z (e0.mp d),
    fun d => zeroBit (by omega : deg G.E (G.lowSet i) i (f a) = 0) s z (e1.mp d)⟩

theorem layers :
    Layers (localE G.E c i j r 15 f g) (Layer.tags G f c i 15) (Layer.tags G g i c 15) := by
  have h := base p q
  exact ⟨fun _ a => ⟨_,_,kind p a,h.r0 a,h.r1 a,h.rowWidth a q.perm (lost q)⟩,
    fun _ b => ⟨_,_,kind q b,h.c1 b,h.c0 b,h.colWidth b p.perm (lost p)⟩,fun _ a _ b => between p q a b⟩

end Stripes

theorem layer (h : LayerTest) : Layer.ExcludeTests := by
  intro t ht G c i j r X Y f g p x q y
  have w := Stripes.layers p q
  rw [x,y] at w
  exact h t ht _ (Stripes.base p q).base w

end Schur.Join.Rect
