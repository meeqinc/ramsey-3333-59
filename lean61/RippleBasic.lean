import RippleModel

/-! Interpret the colour and five-point clauses in the full charts. -/
namespace Schur.Ripple
open BitProof Wing Span Axis
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop}
  (g : Board q E H) (p : Extra q 0 E H D)
include g p

set_option maxHeartbeats 1000000 in
theorem voteOK (u i b c d y col : Nat) (alt : Bool) :
    Holds (assigned E H D) (voteAxis q (rightSide u) 0 u i b c d y col alt) := by
  let s := rightSide u
  let a := u%16
  unfold voteAxis
  dsimp only
  split
  · rename_i h
    obtain ⟨hi,hb,hc,hd,bc,bd,cd,hy,hcol,ck,n1,n2,n3,neq,pol⟩ := h
    apply checkGuard
    intro live
    have la : q.vertex s a < 27 := q.lt s (Nat.mod_lt _ (by decide))
    have ly : y<28 := Nat.lt_succ_of_lt (outerSmall hy)
    have hm := useSmall s hi
    have kg : omitColour s<4 := by unfold omitColour;split <;> decide
    by_cases hit : H (q.vertex s a) (useColour s i)
    · by_cases xy : E (q.vertex s a) y=useColour s i
      · by_cases yb : E y (q.vertex s b)=omitColour s
        · by_cases yc : E y (q.vertex s c)=omitColour s
          · by_cases yd : E y (q.vertex s d)=col
            · have n : E (q.vertex s b) (q.vertex s d)≠E (q.vertex s c) (q.vertex s d) := by
                rw [(g.chart s b d hb hd bd).1,(g.chart s c d hc hd cd).1]
                exact neq
              have test := p.axis u i b c d y hi hb hc hd bc bd cd hy n1 n2 n3 live hit xy yb yc
                (fun e => ck (yd.symm.trans e)) n
              rw [yd,(g.chart s b c hb hc bc).1] at test
              apply right;apply right;apply right;apply right;apply right
              split
              · rename_i ok
                exact no fun t => (test.mp ((markVote E H D _).mp t)) (pol.mp ok)
              rename_i off
              exact yes ((markVote E H D _).mpr (test.mpr (fun eq => off (pol.mpr eq))))
            exact right _ (right _ (right _ (right _
              (left (g.excluded ly (Nat.lt_succ_of_lt (q.lt s hd)) hcol yd) _))))
          exact right _ (right _ (right _ (left (g.excluded ly (Nat.lt_succ_of_lt (q.lt s hc)) kg yc) _)))
        exact right _ (right _ (left (g.excluded ly (Nat.lt_succ_of_lt (q.lt s hb)) kg yb) _))
      exact right _ (left (g.excluded (Nat.lt_succ_of_lt la) ly hm xy) _)
    exact left (no fun e => hit ((highVote E H D la hm).mp e)) _
  exact always _

set_option maxHeartbeats 1800000 in
theorem basicOK (k a b c d e f : Nat) :
    Holds (assigned E H D) (basic q k a b c d e f) := by
  unfold basic
  split
  · simp only [base];split
    · rename_i h
      have u : a<28 := by omega
      have v : b<28 := by omega
      have t := g.uses a b u v h.2.2
      have r := g.colour (D:=D) u v t rfl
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
      obtain ⟨ha,hb,hc,ab,bc,ac,hd⟩ := h
      by_cases e₁ : E a b = d
      · by_cases e₂ : E a c = d
        · have e₃ := g.free a b c (by omega) (by omega) (by omega) ab bc ac (e₁.trans e₂.symm)
          exact right _ (g.excluded (by omega) (by omega) hd (by omega))
        exact left (right _ (g.excluded (by omega) (by omega) hd e₂)) _
      exact left (left (g.excluded (by omega) (by omega) hd e₁) _) _
    exact always _
  · simp only [base]
    split
    · rename_i h
      exact g.colour (by decide) (Nat.lt_succ_of_lt h.2) (by decide) (g.zero a h.1 h.2)
    exact always _
  · split
    · rename_i h
      obtain ⟨hu,hi,hb,hc,ne⟩ := h
      by_cases y : D (sign a b c)
      · exact right _ (no fun z => p.narrow _ _ _ _ hu hi hb hc ne y ((markVote E H D _).mp z))
      exact left (no fun z => y ((markVote E H D _).mp z)) _
    exact always _
  · exact g.fenceOK false a b c d e
  · exact g.fenceOK true a b c d e
  · exact voteOK g p a (b%4) c d e f (b/4) false
  · exact voteOK g p a (b%4) c d e f (b/4) true
  exact always _
end Schur.Ripple
