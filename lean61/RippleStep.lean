import RippleLaws
import AxisTransport

namespace Schur.Ripple
open Wing Span Axis BitProof
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop}
   {m : Nat} {S : Nat → Nat} {V : List Nat} {z r : Nat} {w : Nat → Nat}

theorem expel (g : Board q E H) (p : Labels q m E H S) (closed : refuted q m)
    (all : ∀ s a i, a<16 → i<3 → ∃ R, Direction q 0 E H (fun _ => False) s a i R) : False := by
  have sel : ∀ u i, ∃ R, i<3 → Direction q 0 E H (fun _ => False) (rightSide u) (u%16) i R := by
    intro u i
    by_cases hi : i<3
    · obtain ⟨R,h⟩ := all (rightSide u) (u%16) i (Nat.mod_lt _ (by decide)) hi
      exact ⟨R,fun _ => h⟩
    exact ⟨fun _ => False,fun e => (hi e).elim⟩
  let R := fun u i => Classical.choose (sel u i)
  have c (u i) := Classical.choose_spec (sel u i)
  let D := fun x => S x=1
  have ex : Extra q 0 E H (flags D R) := by
    constructor
    · intro u i b k _ hi hb hk ne
      rw [decode hi hb,decode hi hk]
      exact (c u i hi).unique _ _ hb hk ne
    · intro;contradiction
    · intro;contradiction
    intro u i b e k y
    dsimp only
    intro hi hb he hk be bk ek hy h1 h2 h3 _
    rw [decode hi hk]
    exact (c u i hi).test b e k y hb he hk be bk ek hy h1 h2 h3
      (by intro x _ v; exact (by decide : (0:Nat)≠3) v.1)
  exact reject g p (by intro x hx;unfold flags;rw [ite_eq_left (by omega)]) ex closed

theorem layout (c : Canvas E V z r q w) : Board q (onBoard E w) (enough E V w) := by
  constructor
  · exact fun _ _ ha hb => c.good.symm _ (c.member ha) _ (c.member hb)
  · exact fun _ _ ha hb ne => List.mem_range.mp
      (c.good.uses _ (c.member ha) _ (c.member hb) (c.separate ha hb ne))
  · intro a b d ha hb hd ab bd ad
    exact c.good.triangle _ (c.member ha) _ (c.member hb) _ (c.member hd)
      (c.separate ha hb ab) (c.separate ha hd ad) (c.separate hb hd bd)
  · intro s a b ha hb ne
    obtain ⟨h,l⟩ := (c.line s).col a b ha hb ne
    exact ⟨h,useSmall s l⟩
  · intro a lo hi
    unfold onBoard
    rw [c.at0]
    exact ((nbr_mem c.good).mp (c.rightPart lo hi)).2.2
  · exact fun _ => c.outermost
  exact fun s _ _ _ => c.twoOrFive s

theorem ruleOut (c : Canvas E V z r q w)
    (p : Labels q m (onBoard E w) (enough E V w) S) (closed : refuted q m) : False :=
  expel (layout c) p closed (fun s _ _ ha hi => Axis.fullDirection c s ha hi)

end Schur.Ripple
