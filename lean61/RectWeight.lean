import RectTwin

/-! The weighted fork uses two indicator lists. A short row cannot
be marked low, and a column with only three ones cannot be marked
high. The weight condition is on the number of ones, not zeroes. -/
namespace Schur.Join.Rect
open F59 Bridge Dense

def Budget (a b : Nat) :=
  (a ≤ 4 ∧ b ≤ 4) ∨ (a=5 ∧ b ≤ 2) ∨ (b=5 ∧ a ≤ 2)

def Weights (F : Edges) : Prop :=
  ∃ l q : Nat → Nat,
    (∀ a < 16, (l a = 0 ∧ Big F 31 (row a) 1) ∨ (l a = 1 ∧ rowCount F a = 5)) ∧
    (∀ b < 14, colCount F b ≤ 5 ∧
      ((q b = 0 ∧ 4 ≤ colCount F b) ∨ (q b = 1 ∧ 3 ≤ colCount F b))) ∧
    Budget (total (List.range 16) l) (total (List.range 14) q) ∧
    ∃ a < 16, 4+l a ≤ weight F a

theorem weighted (h : Tests Weights) : Twin.Exclude Twin.Weighted := by
  intro y x z G c i j k r f g s p
  obtain ⟨rows,cols,cost,v,hv,heavy⟩ := p
  have a := frame s
  have c0 := (fun u b => (rows u b).1)
  have c1 := (fun u b => (cols u b).1)
  have same := common s c0 c1
  apply h _ _ z (recoded G c i j r f g) a.base same
  refine ⟨G.lowTag i ∘ f,G.lowTag i ∘ g,?_,?_,?_,?_⟩
  · intro l hl
    have d := (rows _ (s.rows.member _ hl)).2
    by_cases hi : G.Meets (f l) i
    · exact .inl ⟨by simp [lowTag,hi],(a.r1 hl).high hi⟩
    have solo := d.resolve_right hi
    exact .inr ⟨by simp [lowTag,hi],
      (a.rowWidth (k:=0) hl (ylist s) (.inl rfl)).full (Nat.le_of_eq solo.1.symm)⟩
  · intro b hb
    have w : Width (G.d (g b) i) (colCount (recoded G c i j r f g) b) 0 :=
      a.colWidth hb (xlist s) (.inl rfl)
    refine ⟨w.1,?_⟩
    by_cases hi : G.Meets (g b) i
    · exact .inl ⟨by simp [lowTag,hi],by have q := w.short hi;omega⟩
    have d := (cols _ (s.cols.member _ hb)).2
    have solo := d.resolve_right (fun e => hi (Nat.le_of_eq e.symm))
    have e := solo.2 i a.pal.ip (Ne.symm a.pal.ci)
    have d' := w.2
    exact .inr ⟨by simp [lowTag,hi],by omega⟩
  · rw [totalLabels (xlist s),totalLabels (ylist s),countLow G s.center,countLow G s.center]
    exact cost
  obtain ⟨l,hl,e⟩ := s.rows.covers _ hv
  refine ⟨l,hl,?_⟩
  rw [weightEq s hl,Function.comp_apply,e]
  exact heavy

end Schur.Join.Rect
