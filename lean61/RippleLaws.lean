import RippleLabels
import AxisMarks

/-! The resolution leaves are read from the mathematical definition.
Only the low 27 auxiliary variables are used for the counts. -/
namespace Schur.Ripple
open Wing Span Axis BitProof
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop}
  {D : Nat → Prop} {m : Nat} {S : Nat → Nat}
  (g : Board q E H) (p : Labels q m E H S)
  (flag : ∀ x, x<27 → (D x ↔ S x=1))
include g p flag

set_option maxHeartbeats 2400000 in
theorem localOK (k a b c d e f : Nat) :
    Holds (assigned E H D) (localClause q m k a b c d e f) := by
  have sel : ∀ x, x<27 → (assigned E H D (aux x) ↔ S x=1) :=
    fun x hx => (markVote E H D x).trans (flag x hx)
  unfold localClause
  split
  · split
    · rename_i h
      by_cases t : S a=1
      · have both := (p.tag a h.1).mp t
        have off : ¬H a b := by rcases h.2 with rfl|rfl;exact both.1;exact both.2
        exact right _ (no fun w => off ((highVote E H D h.1 (by omega : b<4)).mp w))
      exact left (no fun w => t ((sel a h.1).mp w)) _
    exact always _
  · split
    · rename_i h
      by_cases u : H a 2
      · exact right _ (left (topOK D E h (by decide) u) _)
      by_cases v : H a 3
      · exact right _ (right _ (topOK D E h (by decide) v))
      exact left (yes ((sel a h).mpr ((p.tag a h).mpr ⟨u,v⟩))) _
    exact always _
  · exact yes ((sel _ (by decide)).mpr p.starts)
  · split
    · rename_i h
      rcases p.receive a b h.1 h.2 with t|t
      · have small : omitColour (rightSide a)<4 := by unfold omitColour;split <;> decide
        exact left (topOK D E (spotLt q a) small t) _
      exact right _ (topOK D E (spotLt q a) h.1 t)
    exact always _
  · split
    · rename_i h
      by_cases tag : S (spot q a)=1
      · apply right
        apply Classical.byContradiction
        intro bad
        have r := patternRange (meet q a) aux S 1
          (fun x hx => sel x (memLt q a hx)) 0 b bad
        have := p.larger a tag
        omega
      exact left (no fun t => tag ((sel _ (spotLt q a)).mp t)) _
    exact always _
  · split
    · rename_i h
      obtain ⟨ha,hb,ab,hc,hd,he,hf,cd,ce,de,cf⟩ := h
      by_cases t : E a b=c
      · apply right
        by_cases u : H a d
        · exact left (topOK D E ha hd u) _
        apply right
        by_cases v : H a e
        · exact left (topOK D E ha he v) _
        apply right
        by_cases w : H b c
        · exact left (topOK D E hb hc w) _
        exact right _ (topOK D E hb hf (p.forward a b c d e f ha hb ab hc hd he hf cd ce de cf t u v w))
      exact left (g.excluded (by omega) (by omega) hc t) _
    exact always _
  · split
    · rename_i h
      apply Classical.byContradiction
      intro bad
      have r := patternRange (meet q 0) aux S 1
        (fun x hx => sel x (memLt q 0 hx)) a 0 bad
      have := p.smaller h.1
      omega
    exact always _
  · simp only [base];split
    · rename_i h
      have u := g.border a h.1 h.2
      have v := g.uses 27 a (by decide) (by omega) (by omega)
      have r := g.colour (D:=D) (by decide) (by omega) v rfl
      rcases (by omega : E 27 a=0 ∨ E 27 a=2 ∨ E 27 a=3) with l|l|l
      · rw [l] at r; exact left (left r _) _
      · rw [l] at r; exact left (right _ r) _
      rw [l] at r; exact right _ r
    exact always _
  · split
    · rename_i h
      obtain ⟨ha,hb,ne,hc⟩ := h
      by_cases u : E 27 a=c
      · apply right
        by_cases v : E 27 b=c
        · have w := g.free 27 a b (by decide) (by omega) (by omega)
            (by omega) ne (by omega) (u.trans v.symm)
          exact right _ (g.excluded (by omega) (by omega) hc (by omega))
        exact left (g.excluded (by decide) (by omega) hc v) _
      exact left (g.excluded (by decide) (by omega) hc u) _
    exact always _
  · exact broadOK g p a (b%4) (b/4) c d e f
  · split
    · rename_i h
      obtain ⟨l,ha,hb,ne,hc,cb⟩ := h
      exact sideOK g p a b c d e l ha hb ne hc cb
    exact always _
  exact always _

theorem reject (ax : Extra q 0 E H D) (h : refuted q m) : False := by
  apply h
  refine ⟨assigned E H D,?_⟩
  intro key
  unfold panel
  split
  · exact basicOK g ax _ _ _ _ _ _ _
  exact localOK g p flag _ _ _ _ _ _ _

end Schur.Ripple
