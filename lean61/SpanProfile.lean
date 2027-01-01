import SpanCover

/-! If a vertex is full in a visible colour at one full chart,
at least fifteen vertices are low in one common visible colour. -/
namespace Schur.Span.Labels
open Wing BitProof Sixteen
variable {t a b c d e f : Nat} {H F : Nat → Nat → Prop}

structure Profile (t : Nat) (H F : Nat → Nat → Prop) : Prop where
  root : F 0 0
  either : ∀ a i j, a<16 → i<3 → j<3 → i≠j → H a i ∨ H a j
  big : ∀ a i, a<16 → i<3 → F a i → H a i
  other : ∀ a i, a<16 → i<3 → ¬H a i → ∃ j, j<3 ∧ j≠i ∧ F a j
  localRule : ∀ a b c i k l, a<16 → b<16 → c<16 → a≠b → a≠c →
    i<3 → k<3 → l<3 → i≠k → i≠l → k≠l → paint t a b=i → paint t a c=k →
    F a i → H c i → H c k → ¬H b l

def readAt (H F : Nat → Nat → Prop) (n : Nat) : Prop :=
  if n<64 then H (n/4) (n%4) else F ((n-64)/4) ((n-64)%4)

theorem hval (H F : Nat → Nat → Prop) (ha : a<16) (hb : b<3) :
    readAt H F (hi a b) ↔ H a b := by
  unfold readAt hi
  rw [ite_eq_left (by omega),show (4*a+b)/4=a by omega,show (4*a+b)%4=b by omega]

theorem fval (H F : Nat → Nat → Prop) (a : Nat) (hb : b<3) :
    readAt H F (full a b) ↔ F a b := by
  unfold readAt full
  rw [ite_eq_right (by omega),show (64+4*a+b-64)/4=a by omega,show (64+4*a+b-64)%4=b by omega]

theorem concentrate (g : Profile t H F) (ht : t ∈ charts) :
    ∃ i, i<3 ∧ ∃ a, a<16 ∧ ∀ x, x<16 → x≠a → ¬H x i := by
  apply Classical.byContradiction
  intro negated
  have many (a b) (ha : a<16) (hb : b<3) : ∃ x, x<16 ∧ x≠a ∧ H x b := by
    apply Classical.byContradiction
    exact fun no => negated ⟨b,hb,a,ha,fun x hx ne h => no ⟨x,hx,ne,h⟩⟩
  apply labelsDone ht
  refine ⟨readAt H F,fun key => ?_⟩
  suffices h : ∀ k a b c d e f, Holds (readAt H F) (rule t k a b c d e f) from
    h _ _ _ _ _ _ _
  intro k a b c d e f
  unfold rule
  split
  · exact yes ((fval H F 0 (by decide : 0<3)).mpr g.root)
  · split
    · rename_i h
      obtain ⟨ha,hb,hc,ne⟩ := h
      rcases g.either _ _ _ ha hb hc ne with l|r
      · exact left (yes ((hval H F ha hb).mpr l)) _
      exact right _ (yes ((hval H F ha hc).mpr r))
    exact always _
  · split
    · rename_i h
      by_cases t : F a b
      · exact right _ (yes ((hval H F h.1 h.2).mpr (g.big _ _ h.1 h.2 t)))
      exact left (no fun e => t ((fval H F a h.2).mp e)) _
    exact always _
  · split
    · rename_i h
      by_cases t : H a b
      · exact left (yes ((hval H F h.1 h.2).mpr t)) _
      obtain ⟨j,l,diff,jf⟩ := g.other _ _ h.1 h.2 t
      exact right _ (someOn_mem (List.mem_filter.mpr ⟨List.mem_range.mpr l,by simpa using diff⟩)
        (yes ((fval H F a l).mpr jf)))
    exact always _
  · split
    · rename_i h
      obtain ⟨x,hx,ne,u⟩ := many _ _ h.1 h.2
      exact someOn_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hx,by simpa using ne⟩)
        (yes ((hval H F hx h.2).mpr u))
    exact always _
  · split
    · rename_i h
      obtain ⟨ha,hb,hc,ab,ac,hd,he,hf,de,df,ef,x,y⟩ := h
      by_cases u : F a d
      · by_cases v : H c d
        · by_cases r : H c e
          · exact right _ (no fun z => g.localRule a b c d e f ha hb hc ab ac hd he hf
              de df ef x y u v r ((hval H F hb hf).mp z))
          exact left (right _ (no fun z => r ((hval H F hc he).mp z))) _
        exact left (left (right _ (no fun z => v ((hval H F hc hd).mp z))) _) _
      exact left (left (left (no fun z => u ((fval H F a hd).mp z)) _) _) _
    exact always _
  exact always _

end Schur.Span.Labels
