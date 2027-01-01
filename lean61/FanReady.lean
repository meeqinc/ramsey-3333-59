import AxisMarks
import FanLaws
namespace Schur.Fan
open Span Wing Axis Sixteen
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop}
  {m : Nat} {R : Nat → Nat → Nat → Prop}

theorem extend (g : Board q m E H D) : Board q m E H (flags D R) := by
  refine ⟨g.symm,g.uses,?_,g.chart,?_,g.high,?_⟩
  · intro a b c ha hb hc ab bc ac live
    apply g.free _ _ _ ha hb hc ab bc ac (earlier live ?_)
    intro z h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  · intro a l h live
    exact g.zero _ l h (earlier live (fun z hz => (List.mem_singleton.mp hz).symm ▸ h))
  intro s a y i ha hy hi live
  exact g.forces _ _ _ _ ha hy hi (before ha hy live)

theorem expel (g : Board q m E H D) (closed : Fan.refuted q m)
    (sh : Shield m E H D)
    (mono : m=3 → ∀ a b c, a<16 → 16≤b → b<27 → c<4 → c≠1 →
      here m D [b] → ¬H a c → E a b=1 → H b 1)
    (hole : m=3 → ∀ a b, 16≤a → a<27 → 16≤b → b<27 → a≠b → D a → ¬D b)
    (all : ∀ s a i, a<16 → i<3 → ∃ R, Direction q m E H D s a i R) : False := by
  have sel : ∀ u i, ∃ R, i<3 → Direction q m E H D (rightSide u) (u%16) i R := by
    intro u i
    by_cases hi : i<3
    · obtain ⟨R,h⟩ := all (rightSide u) (u%16) i (Nat.mod_lt _ (by decide)) hi
      exact ⟨R,fun _ => h⟩
    exact ⟨fun _ => False,fun e => (hi e).elim⟩
  let R := fun u i => Classical.choose (sel u i)
  have c (u i) := Classical.choose_spec (sel u i)
  have ex : Extra q m E H (flags D R) := by
    constructor
    · intro u i b k _ hi hb hk ne
      rw [decode hi hb,decode hi hk]
      exact (c u i hi).unique _ _ hb hk ne
    · intro md a b k ha l hb hk ne live
      exact mono md a b k ha l hb hk ne (earlier live (fun _ h => (List.mem_singleton.mp h).symm ▸ hb))
    · intro md a b l ha t hb ne
      rw [flags,flags,ite_eq_left (by omega),ite_eq_left (by omega)]
      exact hole md _ _ l ha t hb ne
    intro u i b e k y
    dsimp only
    intro hi hb he hk be bk ek hy h1 h2 h3 live
    rw [decode hi hk]
    exact (c u i hi).test b e k y hb he hk be bk ek hy h1 h2 h3
      (before (Nat.mod_lt _ (by decide)) hy live)
  have pre : Shield m E H (flags D R) := by
    intro md a b v d e la ha lb hb ne lv hv ld hd le he vd ve de live
    apply sh md a b v d e la ha lb hb ne lv hv ld hd le he vd ve de
    apply earlier live
    intro z hz
    simp at hz
    omega
  exact Fan.reject (extend g) ex pre closed
end Schur.Fan
