import AxisInput
import SpanLaws
import WingReject

/-! Verification of the new leaves in a resolution proof. -/
namespace Schur.Axis
open Wing Span BitProof

structure Extra (q : Window) (m : Nat) (E : Edges) (H : Nat → Nat → Prop)
    (D : Nat → Prop) : Prop where
  narrow : ∀ u i b c, u<32 → i<3 → b<16 → c<16 → b≠c →
    D (sign u i b) → ¬D (sign u i c)
  mono : m=3 → ∀ a b c, a<16 → 16≤b → b<27 → c<4 → c≠1 →
    here m D [b] → ¬H a c → E a b=1 → H b 1
  hole : m=3 → ∀ a b, 16≤a → a<27 → 16≤b → b<27 → a≠b → D a → ¬D b
  axis : ∀ u i b c d y, let s := rightSide u; let a := u%16
    i<3 → b<16 → c<16 → d<16 → b≠c → b≠d → c≠d → outer s y →
    q.vertex s b ∈ q.five s a i → q.vertex s c ∈ q.five s a i → q.vertex s d ∈ q.five s a i →
    here m D (relevant q s a y i) →
    H (q.vertex s a) (useColour s i) → E (q.vertex s a) y=useColour s i →
    E y (q.vertex s b)=omitColour s → E y (q.vertex s c)=omitColour s →
    E y (q.vertex s d)≠omitColour s → E (q.vertex s b) (q.vertex s d)≠E (q.vertex s c) (q.vertex s d) →
    (D (sign u i d) ↔ E y (q.vertex s d)≠E (q.vertex s b) (q.vertex s c))

variable {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop} {m : Nat}
  (g : Strip q m E H D) (p : Extra q m E H D)
include g p

set_option maxHeartbeats 1000000 in
theorem voteOK (u i b c d y col : Nat) (alt : Bool) :
    Holds (assigned E H D) (voteAxis q (rightSide u) m u i b c d y col alt) := by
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
    have ly : y<27 := outerSmall hy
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
              (left (g.excluded ly (q.lt s hd) hcol yd) _))))
          exact right _ (right _ (right _ (left (g.excluded ly (q.lt s hc) kg yc) _)))
        exact right _ (right _ (left (g.excluded ly (q.lt s hb) kg yb) _))
      exact right _ (left (g.excluded la ly hm xy) _)
    exact left (no fun e => hit ((highVote E H D la hm).mp e)) _
  exact always _

set_option maxHeartbeats 1600000 in
theorem ok (k a b c d e f : Nat) :
    Holds (assigned E H D) (clause q m k a b c d e f) := by
  unfold clause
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
      obtain ⟨hu,hi,hb,hc,ne⟩ := h
      by_cases y : D (sign a b c)
      · exact right _ (no fun z => p.narrow _ _ _ _ hu hi hb hc ne y ((markVote E H D _).mp z))
      exact left (no fun z => y ((markVote E H D _).mp z)) _
    exact always _
  · split
    · rename_i h
      obtain ⟨md,ha,lb,hb,hc,ne⟩ := h
      apply checkGuard
      intro live
      have hv := highVote E H D (show a<27 by omega) hc
      by_cases high : H a c
      · exact left (yes (hv.mpr high)) _
      by_cases one : E a b=1
      · exact right _ (right _ (yes ((highVote E H D hb (by decide : 1<4)).mpr
          (p.mono md a b c ha lb hb hc ne live high one))))
      exact right _ (left (g.excluded (by omega) hb (by decide) one) _)
    exact always _
  · exact checkGuard (g.fenceOK false a b c d e)
  · exact checkGuard (g.fenceOK true a b c d e)
  · exact voteOK g p a (b%4) c d e f (b/4) false
  · exact voteOK g p a (b%4) c d e f (b/4) true
  · split
    · rename_i h
      obtain ⟨md,l,t,u,v,ne⟩ := h
      by_cases da : D a
      · exact right _ (no fun r => p.hole md _ _ l t u v ne da ((markVote E H D b).mp r))
      exact left (no fun e => da ((markVote E H D a).mp e)) _
    exact always _
  exact always _

theorem reject (h : Axis.refuted q m) : False :=
  h ⟨assigned E H D,fun _ => ok g p _ _ _ _ _ _ _⟩

end Schur.Axis
