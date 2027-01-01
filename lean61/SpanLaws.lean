import SpanModel

/-! Every clause used in a panel is true on a strip satisfying its
selected extra conditions. -/
namespace Schur.Span.Strip
open Wing BitProof
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop}
  {m : Nat} (g : Strip q m E H D)
include g

theorem insideOK (s : Bool) (a b : Nat) : Holds (assigned E H D) (q.inside s a b) := by
  unfold Window.inside
  split
  · rename_i h
    obtain ⟨ha,hb,ne⟩ := h
    obtain ⟨e,l⟩ := g.chart s a b ha hb ne
    exact g.colour (q.lt s ha) (q.lt s hb) l e
  exact always _

theorem fenceOK (s : Bool) (a y i u w : Nat) (hr : here m D (relevant q s a y i)) :
    Holds (assigned E H D) (q.fence s a y i u w) := by
  simp only [Window.fence]
  split
  · rename_i h
    obtain ⟨ha,hy,hi,d,e⟩ := h
    have h₁ := q.lt s ha
    have h₂ : y<27 := by unfold outer at hy; split at hy <;> omega
    have h₃ := useSmall s hi
    by_cases p : H (q.vertex s a) (useColour s i)
    · by_cases m : E (q.vertex s a) y = useColour s i
      · apply right
        apply Classical.byContradiction
        intro h
        have h₄ : omitColour s < 4 := by cases s <;> decide
        have r := patternRange (q.five s a i) (fun z => Wing.edge y z (omitColour s))
          (E y) (omitColour s) (by
            intro z hz
            obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hz
            have lt := List.mem_range.mp (List.mem_filter.mp hf).1
            exact g.edgeVote h₂ (q.lt s lt) h₄) u w h
        have b := g.forces s a y i ha hy hi hr p m
        unfold fiber at b r
        omega
      exact left (right _ (g.excluded (h₁) h₂ h₃ m)) _
    exact left (left (no (fun t => p ((highVote E H D h₁ h₃).mp t))) _) _
  exact always _

theorem nearOK (p : Extras q m E H D) (mode : m=1) (a b c d : Nat) :
    Holds (assigned E H D) (near q a b c d) := by
  unfold near
  split
  · rename_i h
    obtain ⟨l,t⟩ := h
    by_cases high : H a 3
    · by_cases col : E 0 a = 3
      · apply right
        apply Classical.byContradiction
        intro bad
        let f := fun j => E a (q.vertex true j)
        have sub : fiber f 3 (List.range 16) ⊆ [b,c,d] := by
          intro z hz
          obtain ⟨zv,ce⟩ := inFiber.mp hz
          have zz := q.lt true (List.mem_range.mp zv)
          apply Classical.byContradiction
          intro hn
          exact bad (someOn_mem (List.mem_filter.mpr ⟨zv,by simpa using hn⟩)
            (g.colour (by omega) zz (by decide) ce))
        have bound := card_subset (List.filter_sublist.nodup List.nodup_range) sub
        change (fiber f 3 (List.range 16)).length ≤ 3 at bound
        exact Nat.not_le_of_gt (p.width mode _ l t high col) bound
      exact left (right _ (g.excluded (by decide) (by omega) (by decide) col)) _
    exact left (left (no (fun v => high
      ((highVote E H D (by omega : a<27) (by decide : 3<4)).mp v))) _) _
  exact always _

set_option maxHeartbeats 1500000 in
theorem ok (p : Extras q m E H D) (k a b c d e f : Nat) :
    Holds (assigned E H D) (premise q m k a b c d e f) := by
  unfold premise
  split
  · simp only [base];split
    · rename_i h
      have u : a<27 := by omega
      have v : b<27 := by omega
      have t := g.uses a b u v h.2.2
      have r := g.colour u v t rfl
      rcases (by omega : E a b=0 ∨ E a b=1 ∨ E a b=2 ∨ E a b=3) with l|l|l|l
      · rw [l] at r; exact left (left (left r _) _) _
      · rw [l] at r; exact left (left (right _ r) _) _
      · rw [l] at r; exact left (right _ r) _
      rw [l] at r; exact right _ r
    exact always _
  · simp only [base];split
    · rename_i h
      by_cases hc : E a b = c
      · exact right _ (g.excluded (by omega) (by omega) (by omega) (by omega))
      exact left (g.excluded (by omega) (by omega) (by omega) hc) _
    exact always _
  · exact g.insideOK false a b
  · exact g.insideOK true a b
  · simp only [base]
    split
    · rename_i h
      obtain ⟨ha,hb,hc,diff⟩ := h
      rcases g.high a b c ha hb hc diff with r|r
      · exact left (yes ((highVote E H D ha hb).mpr r)) _
      exact right _ (yes ((highVote E H D ha hc).mpr r))
    exact always _
  · apply checkGuard
    intro live
    simp only [base]
    split
    · rename_i h
      obtain ⟨ha,hb,hc,ab,bc,ac,hd⟩ := h
      by_cases e₁ : E a b = d
      · by_cases e₂ : E a c = d
        · have e₃ := g.free a b c ha hb hc ab bc ac live (e₁.trans e₂.symm)
          exact right _ (g.excluded (by omega) (by omega) hd (by omega))
        exact left (right _ (g.excluded (by omega) (by omega) hd e₂)) _
      exact left (left (g.excluded (by omega) (by omega) hd e₁) _) _
    exact always _
  · apply checkGuard
    intro live
    simp only [base]
    split
    · rename_i h
      exact g.colour (by decide) h.2 (by decide) (g.zero a h.1 h.2 live)
    exact always _
  · split
    · rename_i h
      obtain ⟨md,l,t,u,v,ne⟩ := h
      rcases p.dense md _ _ l t u v ne with r|r
      · exact left (yes ((highVote E H D t (by decide : 1<4)).mpr r)) _
      exact right _ (yes ((highVote E H D v (by decide : 1<4)).mpr r))
    split
    · rename_i h
      obtain ⟨md,l,t,hb⟩ := h
      by_cases da : D a
      · have r := p.selected md a l t da
        apply right
        exact yes ((highVote E H D (by omega : a<27) (by omega : b<4)).mpr (by
          rcases hb with rfl|rfl
          · exact r.1
          exact r.2))
      exact left (no fun e => da ((markVote E H D a).mp e)) _
    exact always _
  · split
    · rename_i md
      obtain ⟨w,l,t,hw⟩ := p.witness md
      simp only [base]
      exact someOn_mem (List.mem_filter.mpr ⟨List.mem_range.mpr t,by simpa using l⟩)
        (yes ((highVote E H D (by omega : w<27) (by decide : 0<4)).mpr hw))
    split
    · rename_i md
      split
      · obtain ⟨x,l,t,hx⟩ := p.inFive md
        exact someOn_mem (show x ∈ [1,2,3,4,5] by simp;omega)
          (yes ((highVote E H D (by omega : x<27) (by decide : 2<4)).mpr hx))
      obtain ⟨x,l,t,hx⟩ := p.inLast md
      exact someOn_mem (show x ∈ [11,12,13,14,15] by simp;omega)
        (yes ((markVote E H D x).mpr hx))
    exact always _
  · exact checkGuard (g.fenceOK false a b c d e)
  · exact checkGuard (g.fenceOK true a b c d e)
  · split
    · rename_i md
      exact g.nearOK p md a b c d
    exact always _
  · split
    · rename_i h
      exact yes ((highVote E H D h.2.1 h.2.2).mpr (p.allHigh h.1 a b h.2.1 h.2.2))
    exact always _
  · split
    · rename_i h
      obtain ⟨md,l,t,u,v,ne⟩ := h
      by_cases da : D a
      · exact right _ (no fun r => p.atMost md _ _ l t u v ne da ((markVote E H D b).mp r))
      exact left (no fun e => da ((markVote E H D a).mp e)) _
    exact always _
  exact always _

theorem reject (p : Extras q m E H D) (h : refuted q m) : False :=
  h ⟨assigned E H D,fun _ => g.ok p _ _ _ _ _ _ _⟩

end Schur.Span.Strip
