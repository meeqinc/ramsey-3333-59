import RectSelect

/-! The optional stronger ordering singles out a long row of weight
four which can be high in 1. If this branch is used the lower bound
on the other rows is the beginning of its band, not the chosen row. -/
namespace Schur.Join.Rect.Reorder
open Board Fourteen Sixteen
variable {F : Edges} {w : Flag} {t u a b : Nat} {f g : Nat → Nat} {r : Ranking}

def Basic (F : Edges) (w : Flag) :=
  Weights F ∧ ∀ a < 16, w a ↔ 4 ≤ weight F a

theorem toWeights (z : Cost F w) : Weights F := by
  obtain ⟨⟨i,hi,d⟩,l,q,h,k,b,p⟩ := z
  exact ⟨l,q,h,k,b,i,hi,(p i hi).mp d⟩

theorem fromBasic (z : Weights F) : ∃ w, Basic F w :=
  ⟨fun a => 4 ≤ weight F a,z,fun _ _ => Iff.rfl⟩

theorem basic : Stable Basic := by
  constructor
  · rintro E s ⟨⟨l,q,_,_,_,i,hi,v⟩,p⟩
    exact ⟨i,hi,(p i hi).mpr (by omega)⟩
  rintro E s t u f g d ⟨h,p⟩ x y
  obtain ⟨z,m⟩ := fromCost h
  refine ⟨toWeights (cost.change d m x y),?_⟩
  intro a ha
  rw [weight,rowSum x y ha]
  exact p _ (x.lt _ ha)

def Tier (F : Edges) (a : Nat) :=
  5 ≤ weight F a ∨ (4 ≤ weight F a ∧ rowCount F a = 4)

theorem tierMarked (z : Cost F w) (ha : a<16) (s : Tier F a) : w a := by
  obtain ⟨_,l,q,h,_,_,p⟩ := z
  apply (p a ha).mpr
  unfold Tier at s
  rcases h a ha with ⟨e,_⟩|⟨e,b⟩ <;> omega

structure Ordered (r : Ranking) (F : Edges) (four : Nat) : Prop where
  block : ∀ a < 16, atSite r F a < four ↔ 4 ≤ weight F a

structure Strong (r : Ranking) (F : Edges) (four light : Nat) : Prop extends Ordered r F four where
  blockTop : ∀ a < 16, atSite r F a < light ↔ Tier F a

def Bottom (r : Ranking) (F : Edges) (lo : Nat) :=
  ∀ a < 16, lo ≤ atSite r F a

theorem basicBounds (h : Basic F w) (z : First r u F w) :
    4 ≤ weight F 0 ∧ ∀ four, Ordered r F four → Bottom r F (atSite r F 0) := by
  have k := (h.2 0 (by decide)).mp z.here
  refine ⟨k,?_⟩
  intro four ord a ha
  have root := (ord.block 0 (by decide)).mpr k
  by_cases p : atSite r F a < four
  · exact z.lower a ha ((h.2 a ha).mpr ((ord.block _ ha).mp p))
  omega

theorem strongBounds (c : Common F) (h : Cost F w) (z : First r u F w) :
    4 ≤ weight F 0 ∧ ∀ four light, Strong r F four light →
    ((atSite r F 0 < light ∧ Bottom r F (atSite r F 0)) ∨
     (light ≤ atSite r F 0 ∧ Bottom r F light ∧ rowCount F 0 = 5 ∧
       weight F 0 = 4 ∧ Big F 31 (row 0) 1)) := by
  have low (a) (ha : a<16) (top : Tier F a) := z.lower _ ha (tierMarked h ha top)
  obtain ⟨_,l,q,b,_,_,p⟩ := h
  have k := (p 0 (by decide)).mp z.here
  refine ⟨by omega,?_⟩
  intro four light ord
  have v (a) (ha : a<16) (d : atSite r F a < light) :=
    low a ha ((ord.blockTop a ha).mp d)
  by_cases e : atSite r F 0 < light
  · refine .inl ⟨e,?_⟩
    intro a ha
    by_cases d : atSite r F a < light
    · exact v a ha d
    omega
  have none := mt (ord.blockTop 0 (by decide)).mpr e
  unfold Tier at none
  have := c.counts 0 (by decide)
  refine .inr ⟨by omega,?_,by omega,by omega,?_⟩
  · intro a ha
    exact Nat.le_of_not_gt (fun d => e (Nat.lt_of_le_of_lt (v a ha d) d))
  rcases b 0 (by decide) with ⟨_,g⟩|⟨e,_⟩
  · exact g
  omega

end Schur.Join.Rect.Reorder
