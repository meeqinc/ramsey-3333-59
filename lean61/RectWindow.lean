import RectTwin

/-! In one test fifteen selected rows have length five and there are
at most seven exceptions to the certified row property. In the other
test two distinct rows have length four and no exception is needed. -/
namespace Schur.Join.Rect
open F59 Bridge

def Fifteen (F : Edges) :=
  (∃ h < 16, ∀ a < 16, a ≠ h → rowCount F a = 5) ∧
  ∃ e : Nat → Nat, total (List.range 16) e ≤ 7 ∧
    ∀ a < 16, e a = 0 → rowCount F a = 5 ∧ Other F a

def FourteenRows (F : Edges) :=
  (∃ h < 16, ∃ k < 16, h ≠ k ∧ rowCount F h = 4 ∧ rowCount F k = 4 ∧
    ∀ a < 16, a ≠ h → a ≠ k → rowCount F a = 5) ∧
  (∀ b < 14, 2 ≤ colCount F b ∧ colCount F b ≤ 5) ∧
  ∀ a < 16, Other F a

theorem wide (h : Tests Fifteen) : Twin.Exclude Twin.Wide := by
  intro y x l G c i j k r f g s p
  obtain ⟨rows,cols,⟨v,hv,w⟩,e,bnd,good⟩ := p
  obtain ⟨a,ha,rfl⟩ := s.rows.covers v hv
  apply h _ _ l (recoded G c i j r f g) (frame s).base (common s (fun _ t => (rows _ t).1) cols)
  refine ⟨⟨a,ha,?_⟩,e ∘ f,?_,?_⟩
  · intro b hb ne
    rw [rowEq s hb]
    exact w _ ((List.mem_erase_of_ne (s.rows.distinct _ _ hb ha ne)).mpr (s.rows.member _ hb))
  · rwa [totalLabels (xlist s)]
  intro b hb low
  have t := good _ (s.rows.member _ hb) low
  exact ⟨(rowEq s hb).trans t.1,others s hb t.2⟩

theorem short (h : Tests FourteenRows) : Twin.Exclude Twin.Exact := by
  intro y x l G c i j k r f g s p
  obtain ⟨box,⟨v,hv,z,hz,h4,k4,w⟩,good⟩ := p
  have nd := (G.good.neighbors s.center c).vertices
  have ne : v ≠ z := fun d => nd.not_mem_erase (d.symm ▸ hz)
  obtain ⟨a,ha,rfl⟩ := s.rows.covers v hv
  obtain ⟨b,hb,rfl⟩ := s.rows.covers z (List.mem_of_mem_erase hz)
  apply h _ _ l (recoded G c i j r f g) (frame s).base (common s (fun _ t => (box.rows _ t).1)
    (fun _ t => (box.cols _ t).1))
  refine ⟨⟨a,ha,b,hb,(fun e => ne (congrArg f e)),(rowEq s ha).trans h4,(rowEq s hb).trans k4,?_⟩,
    ?_,fun _ t => others s t (good _ (s.rows.member _ t))⟩
  · intro d hd left right
    rw [rowEq s hd]
    exact w _ ((List.mem_erase_of_ne (s.rows.distinct _ _ hd hb right)).mpr
      ((List.mem_erase_of_ne (s.rows.distinct _ _ hd ha left)).mpr (s.rows.member _ hd)))
  intro d hd
  rw [colEq s hd]
  exact (box.cols _ (s.cols.member _ hd)).2

end Schur.Join.Rect
