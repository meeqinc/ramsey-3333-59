import WingModel

/-! Every key used by the calculator represents a valid clause under
the hypotheses on the two charts. No stored CNF is imported. -/
namespace Schur.Wing.View
open BitProof
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop}
variable (g : View q E H)
include g

theorem insideOK (s : Bool) (a b : Nat) : Holds (vote E H) (q.inside s a b) := by
  unfold Window.inside
  split
  · rename_i h
    obtain ⟨ha,hb,ne⟩ := h
    obtain ⟨e,l⟩ := g.chart s a b ha hb ne
    exact g.colour (Nat.lt_succ_of_lt (q.lt s ha)) (Nat.lt_succ_of_lt (q.lt s hb)) l e
  exact always _

theorem fenceOK (s : Bool) (a y i u w : Nat) :
    Holds (vote E H) (q.fence s a y i u w) := by
  simp only [Window.fence]
  split
  · rename_i h
    obtain ⟨ha,hy,hi,d,e⟩ := h
    have h₁ := q.lt s ha
    have h₂ : y<28 := by unfold outer at hy; split at hy <;> omega
    have h₃ := useSmall s hi
    by_cases p : H (q.vertex s a) (useColour s i)
    · by_cases m : E (q.vertex s a) y = useColour s i
      · apply right
        apply Classical.byContradiction
        intro h
        have h₄ : omitColour s < 4 := by cases s <;> decide
        have r := patternRange (q.five s a i) (fun z => edge y z (omitColour s))
          (E y) (omitColour s) (by
            intro z hz
            obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hz
            have lt := List.mem_range.mp (List.mem_filter.mp hf).1
            exact g.isEdge h₂ (Nat.lt_succ_of_lt (q.lt s lt)) h₄) u w h
        have b := g.forces s a y i ha hy hi p m
        unfold fiber at b r
        omega
      exact left (right _ (g.excluded (Nat.lt_succ_of_lt h₁) h₂ h₃ m)) _
    exact left (left (no (fun t => p ((isStrong E H h₃).mp t))) _) _
  exact always _

theorem wideOK (x m a b c d : Nat) : Holds (vote E H) (wide x m a b c d) := by
  unfold wide
  split
  · rename_i h
    obtain ⟨lo,hi,m4,ne⟩ := h
    by_cases good : H x 1
    · exact left (left (yes ((isStrong E H (by decide : 1<4)).mpr good)) _) _
    by_cases col : E 27 x = m
    · apply right
      apply Classical.byContradiction
      intro bad
      have sub : fiber (E x) m (List.range 16) ⊆ [a,b,c,d] := by
        intro z hz
        obtain ⟨zv,ce⟩ := inFiber.mp hz
        have l := List.mem_range.mp zv
        apply Classical.byContradiction
        intro hn
        exact bad (someOn_mem (List.mem_filter.mpr ⟨zv,by simpa using hn⟩)
          (g.colour (by omega) (by omega) m4 ce))
      have bound := card_subset (List.filter_sublist.nodup List.nodup_range) sub
      change (fiber (E x) m (List.range 16)).length ≤ 4 at bound
      rw [g.width x m lo hi m4 ne good col] at bound
      contradiction
    exact left (right _ (g.excluded (by decide) (by omega) m4 col)) _
  exact always _

theorem baseOK (k a b c d e f : Nat) : Holds (vote E H) (base q k a b c d e f) := by
  unfold base
  split
  · split
    · rename_i h
      have u : a<28 := by omega
      have v : b<28 := by omega
      have t := g.uses a b u v h.2.2
      have r := g.colour u v t rfl
      rcases (by omega : E a b=0 ∨ E a b=1 ∨ E a b=2 ∨ E a b=3) with l|l|l|l
      · rw [l] at r; exact left (left (left r _) _) _
      · rw [l] at r; exact left (left (right _ r) _) _
      · rw [l] at r; exact left (right _ r) _
      rw [l] at r; exact right _ r
    exact always _
  · split
    · rename_i h
      by_cases hc : E a b = c
      · exact right _ (g.excluded (by omega) (by omega) (by omega) (by omega))
      exact left (g.excluded (by omega) (by omega) (by omega) hc) _
    exact always _
  · split
    · rename_i h
      obtain ⟨ha,hb,hc,ab,bc,ac,hd⟩ := h
      by_cases e₁ : E a b = d
      · by_cases e₂ : E a c = d
        · have e₃ := g.free a b c ha hb hc ab bc ac (e₁.trans e₂.symm)
          exact right _ (g.excluded (by omega) (by omega) hd (by omega))
        exact left (right _ (g.excluded (by omega) (by omega) hd e₂)) _
      exact left (left (g.excluded (by omega) (by omega) hd e₁) _) _
    exact always _
  · exact g.insideOK false a b
  · exact g.insideOK true a b
  · split
    · rename_i h
      exact g.colour (by decide) (by omega) (by decide) (g.zero a h.1 h.2)
    exact always _
  · split
    · rename_i h
      have u := g.outermost a h.1 h.2
      have v := g.uses 27 a (by decide) (by omega) (by omega)
      have r := g.colour (by decide) (by omega) v rfl
      rcases (by omega : E 27 a=0 ∨ E 27 a=2 ∨ E 27 a=3) with l|l|l
      · rw [l] at r; exact left (left r _) _
      · rw [l] at r; exact left (right _ r) _
      rw [l] at r;exact right _ r
    exact always _
  · split
    · rename_i h
      obtain ⟨ha,hb,hc,diff⟩ := h
      rcases g.high a b c ha hb hc diff with r|r
      · exact left (yes ((isStrong E H hb).mpr r)) _
      exact right _ (yes ((isStrong E H hc).mpr r))
    exact always _
  · obtain ⟨w,w6,w16,p⟩ := g.witness
    exact someOn_mem (List.mem_filter.mpr ⟨List.mem_range.mpr w16,by simpa using w6⟩)
      (yes ((isStrong E H (by decide : 0<4)).mpr p))
  · exact g.fenceOK false a b c d e
  · exact g.fenceOK true a b c d e
  · exact g.wideOK a b c d e f
  exact always _

theorem refute (h : Closed q) : False :=
  h ⟨vote E H,fun _ => g.baseOK _ _ _ _ _ _ _⟩

end Schur.Wing.View
