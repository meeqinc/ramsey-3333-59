import RectPreserve

/-! Reindex the distinguished rows along with the rectangle.
For a weighted rectangle eligibility means that the number of ones
meets the cost of that particular row. Such a row need not be the
least word of the whole rectangle. -/
namespace Schur.Join.Rect.Reorder
open Board Fourteen
abbrev Flag := Nat → Prop
abbrev Family := Edges → Flag → Prop

structure Stable (R : Family) : Prop where
  first : ∀ {F w}, R F w → ∃ a < 16, w a
  change : ∀ {F w t u f g}, Base F 16 14 t u → R F w →
    Emb 16 f → Emb 14 g → R (moved F 16 f g) (w ∘ f)

def One (F : Edges) (w : Flag) :=
  (∃ h < 16, ∀ a < 16, w a ↔ a ≠ h) ∧
  (∀ a < 16, w a → rowCount F a = 5) ∧
  ∃ e : Nat → Nat, total (List.range 16) e ≤ 7 ∧
    ∀ a < 16, e a = 0 → rowCount F a = 5 ∧ Other F a

def Two (F : Edges) (w : Flag) :=
  (∃ h < 16, ∃ k < 16, h ≠ k ∧ ∀ a < 16, w a ↔ a ≠ h ∧ a ≠ k) ∧
  (∀ a < 16, (w a → rowCount F a = 5) ∧ (¬w a → rowCount F a = 4)) ∧
  (∀ b < 14, 2 ≤ colCount F b ∧ colCount F b ≤ 5) ∧
  ∀ a < 16, Other F a

def Cost (F : Edges) (w : Flag) :=
  (∃ a < 16, w a) ∧
  ∃ l q : Nat → Nat,
    (∀ a < 16, (l a = 0 ∧ Big F 31 (row a) 1) ∨ (l a = 1 ∧ rowCount F a = 5)) ∧
    (∀ b < 14, colCount F b ≤ 5 ∧
      ((q b = 0 ∧ 4 ≤ colCount F b) ∨ (q b = 1 ∧ 3 ≤ colCount F b))) ∧
    Budget (total (List.range 16) l) (total (List.range 14) q) ∧
    ∀ a < 16, w a ↔ 4+l a ≤ weight F a

theorem fromOne {F} : Fifteen F → ∃ w, One F w := by
  rintro ⟨⟨h,hh,L⟩,v⟩
  exact ⟨fun a => a ≠ h,⟨h,hh,fun _ _ => Iff.rfl⟩,L,v⟩

theorem fromTwo {F} : FourteenRows F → ∃ w, Two F w := by
  rintro ⟨⟨h,hh,k,hk,d,r,s,L⟩,v⟩
  refine ⟨fun a => a ≠ h ∧ a ≠ k,⟨h,hh,k,hk,d,fun _ _ => Iff.rfl⟩,?_,v⟩
  intro a ha
  exact ⟨fun e => L _ ha e.1 e.2,fun e => by
    rcases (show a=h ∨ a=k by omega) with rfl|rfl <;> assumption⟩

theorem fromCost {F} : Weights F → ∃ w, Cost F w := by
  rintro ⟨l,q,r,s,b,z⟩
  exact ⟨fun a => 4+l a ≤ weight F a,z,l,q,r,s,b,fun _ _ => Iff.rfl⟩

theorem one : Stable One := by
  constructor
  · rintro F w ⟨⟨h,_,p⟩,_⟩
    by_cases e : 0=h
    · exact ⟨1,by decide,(p 1 (by decide)).mpr (by omega)⟩
    exact ⟨0,by decide,(p 0 (by decide)).mpr e⟩
  rintro F w t u f g d ⟨⟨h,hh,p⟩,r,e,l,s⟩ x y
  obtain ⟨z,v,b,a⟩ := inverse x
  refine ⟨⟨z h,v.lt _ hh,?_⟩,?_,e ∘ f,by rwa [reSum x],?_⟩
  · intro i hi
    rw [Function.comp_apply,p _ (x.lt _ hi)]
    exact not_congr ⟨fun r => (a _ hi).symm.trans (congrArg z r),fun r => r ▸ b _ hh⟩
  · intro i hi
    rw [rowCount,rowSum x y hi]
    exact r _ (x.lt _ hi)
  intro i hi u
  have m := s _ (x.lt _ hi) u
  rw [rowCount,rowSum x y hi]
  exact ⟨m.1,other d x y hi m.2⟩

theorem two : Stable Two := by
  constructor
  · rintro F w ⟨⟨h,_,k,_,_,p⟩,_⟩
    by_cases e : 0≠h ∧ 0≠k
    · exact ⟨0,by decide,(p 0 (by decide)).mpr e⟩
    by_cases v : 1≠h ∧ 1≠k
    · exact ⟨1,by decide,(p 1 (by decide)).mpr v⟩
    exact ⟨2,by decide,(p 2 (by decide)).mpr (by omega)⟩
  rintro F w t u f g d ⟨⟨h,hh,k,hk,ne,p⟩,r,s,l⟩ x y
  obtain ⟨z,v,b,a⟩ := inverse x
  refine ⟨⟨z h,v.lt _ hh,z k,v.lt _ hk,v.ne _ _ hh hk ne,?_⟩,?_,?_,
    fun i hi => other d x y hi (l _ (x.lt _ hi))⟩
  · intro i hi
    have aux (j) (hj : j<16) : f i ≠ j ↔ i ≠ z j :=
      not_congr ⟨fun r => (a _ hi).symm.trans (congrArg z r),fun r => r ▸ b _ hj⟩
    rw [Function.comp_apply,p _ (x.lt _ hi),aux _ hh,aux _ hk]
  · intro i hi
    rw [rowCount,rowSum x y hi]
    exact r _ (x.lt _ hi)
  intro j hj
  rw [colCount,colSum x]
  exact s _ (y.lt _ hj)

theorem cost : Stable Cost := by
  constructor
  · exact fun h => h.1
  rintro F w t u f g d ⟨⟨i,hi,v⟩,l,q,r,s,b,p⟩ x y
  obtain ⟨z,e,h,_⟩ := inverse x
  refine ⟨⟨z i,e.lt _ hi,by rwa [Function.comp_apply,h _ hi]⟩,l ∘ f,q ∘ g,?_,?_,
    by rwa [reSum x,reSum y],?_⟩
  · intro a ha
    rw [rowCount,rowSum x y ha]
    rcases r _ (x.lt _ ha) with ⟨u,v⟩|v
    · refine .inl ⟨u,retainsBig d.good (valid x y) (rowLt ha 14) ?_⟩
      rwa [atRow ha]
    exact .inr v
  · intro a ha
    rw [colCount,colSum x]
    exact s _ (y.lt _ ha)
  intro a ha
  rw [weight,rowSum x y ha]
  exact p _ (x.lt _ ha)

end Schur.Join.Rect.Reorder
