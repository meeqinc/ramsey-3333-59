import ContactAtlas

/-! The common five positions in Y are listed according to D.
The word refers to slots of the named Y chart, not to vertex names. -/
namespace Schur.Join.Contact
open Sixteen Fourteen Walk
variable {G : F59} {s c r i j k e y a t p : Nat} {f g w : Nat → Nat} {W : List Nat}

theorem orderD (ht : t=U ∨ t=T) :
    order t 16 1 0 = D ∧ D.Perm (sectionOf 16 t 0 1) := by
  rcases ht with rfl|rfl <;> decide +kernel

structure Situated (G : F59) (s c r i j k e y : Nat) (W : List Nat) : Prop where
  charts : ∃ f g w, Both G s c r i j k (fx e) (ft e) f w ∧
    Placed G.E (G.N r j) i c (named y) 14 g ∧ (origin e).map f = L.map w ∧ W.map g = D.map w

theorem Both.expand (h : Both G s c r i j k (fx e) (ft e) f w)
    (eq : (origin e).map f = L.map w) :
    ∃ y < 651, ∃ W ∈ raw y, Situated G s c r i j k e y W := by
  obtain ⟨y,g,hy,p⟩ := h.addY
  obtain ⟨u,v,hu,hv,eu,ev⟩ := p.projections
  have tr := transport (x:=named y) (n:=16) (j:=1) (r:=0) (u:=v) h.ut (.inr rfl)
    (by decide) (by decide) (p.overlap hu hv eu ev).agreeY
  obtain ⟨eqD,perm⟩ := orderD h.ut
  rw [eqD] at tr
  have bd : ∀ a ∈ D, v a < 14 := fun a ha => hv.1 a (perm.mem_iff.mp ha)
  refine ⟨y,hy,D.map v,?_,⟨f,g,w,h,p.columns,eq,?_⟩⟩
  · apply insideN (bd 6 (by decide))
    exact takeCycle (bd 8 (by decide)) (bd 10 (by decide))
      (bd 7 (by decide)) (bd 9 (by decide)) tr
  rw [List.map_map]
  exact List.map_congr_left fun b hb => ev b (perm.mem_iff.mp hb)

theorem autMove (ok : allAut y) (bound : p ≤ autCount y) :
    Change 14 (named y) 14 (named y) (shift y p) id := by
  cases p with
  | zero => exact ⟨rfl,⟨fun _ b => b,fun _ _ _ _ ne => ne⟩,fun _ _ _ _ _ => rfl⟩
  | succ d =>
    have z : autOK y (d+1) := List.all_eq_true.mp ok d (List.mem_range.mpr bound)
    simp only [autOK,Bool.and_eq_true,decide_eq_true_eq] at z
    exact ⟨rfl,permTest_ok z.1,fun i j hi hj ne => z.2 ⟨i,hi⟩ ⟨j,hj⟩ ne⟩

theorem intoBase {R : List (List Nat)} {q : Nat} (ok : pick y q R) (inside : W ∈ R) :
    ∃ b < baseCount y, ∃ p ≤ autCount y, (word y b).map (shift y p) = W := by
  induction R generalizing q with
  | nil => contradiction
  | cons v R ih =>
    simp only [pick,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp inside with rfl | rest
    · exact ⟨_,ok.1.1.1,_,ok.1.1.2,ok.1.2⟩
    exact ih ok.2 rest

theorem Situated.toBase (h : Situated G s c r i j k e y W) (passed : pass y)
    (inside : W ∈ raw y) :
    ∃ a < baseCount y, Situated G s c r i j k e y (word y a) := by
  obtain ⟨f,g,w,b,gm,eq,eq2⟩ := h.charts
  simp only [pass,Bool.and_eq_true] at passed
  obtain ⟨a,ha,u,hu,U⟩ := intoBase passed.1.2 inside
  refine ⟨a,ha,⟨f,g ∘ shift y u,w,b,(autMove passed.1.1 hu).ordinary gm,eq,?_⟩⟩
  rw [← List.map_map,U,eq2]
end Schur.Join.Contact
