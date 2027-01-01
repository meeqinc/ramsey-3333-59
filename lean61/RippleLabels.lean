import RippleBasic

/-! S records vertices with precisely 0 and 1 full and two low colours.
The lower bound applies to every such vertex in either chart, while the
upper bound is used at the original vertex only. -/
namespace Schur.Ripple
open BitProof Wing Span Axis
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop} {m : Nat}
  {S : Nat → Nat} {a i : Nat}

structure Labels (q : Window) (m : Nat) (E : Edges) (H : Nat → Nat → Prop)
    (S : Nat → Nat) : Prop where
  tag : ∀ x, x<27 → (S x=1 ↔ ¬H x 2 ∧ ¬H x 3)
  starts : S 0=1
  receive : ∀ u b, b<4 → b≠omitColour (rightSide u) →
    H (spot q u) (omitColour (rightSide u)) ∨ H (spot q u) b
  forward : ∀ a b c d e f, a<27 → b<27 → a≠b → c<4 → d<4 → e<4 → f<4 →
    c≠d → c≠e → d≠e → c≠f → E a b=c → ¬H a d → ¬H a e → ¬H b c → H b f
  larger : ∀ u, S (spot q u)=1 → m ≤ (fiber S 1 (meet q u)).length
  smaller : m<4 → (fiber S 1 (meet q 0)).length ≤ m
  wide : ∀ a c j, 16≤a → a<27 → (j=2 ∨ j=3) → (c=0 ∨ c=j) →
    ¬H a 1 → ¬H a (5-j) → E 27 a=c → (fiber (E a) c (List.range 16)).length = 5
  side : ∀ a b c, 1≤a → a<16 → b<4 → b≠0 → c<4 → c≠b → ¬H a c → E 0 a=b →
    3 ≤ (fiber (fun j => E a (q.vertex true j)) b (List.range 16)).length

theorem spotLt (q : Window) (u : Nat) : spot q u<27 :=
  q.lt _ (Nat.mod_lt _ (by decide))
theorem memLt (q : Window) (u : Nat) (h : a ∈ meet q u) : a<27 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact q.lt _ (List.mem_range.mp (List.mem_filter.mp hx).1)
theorem topOK (D : Nat → Prop) (E : Edges) (ha : a<27) (hi : i<4)
    (yesH : H a i) : Holds (assigned E H D) (top a i) :=
  yes ((highVote E H D ha hi).mpr yesH)

variable (g : Board q E H) (p : Labels q m E H S)
include g p

theorem broadOK (a c j d e f t : Nat) :
    Holds (assigned E H D) (broad a c j d e f t) := by
  unfold broad
  split
  · rename_i h
    obtain ⟨l,ha,hj,hc⟩ := h
    by_cases h : H a 1
    · exact left (topOK D E ha (by decide) h) _
    apply right
    by_cases k : H a (5-j)
    · exact left (topOK D E ha (by omega) k) _
    apply right
    by_cases col : E 27 a=c
    · apply right
      apply Classical.byContradiction
      intro bad
      have sub : fiber (E a) c (List.range 16) ⊆ [d,e,f,t] := by
        intro z hz
        obtain ⟨zv,ce⟩ := inFiber.mp hz
        have := List.mem_range.mp zv
        apply Classical.byContradiction
        intro hn
        exact bad (someOn_mem (List.mem_filter.mpr ⟨zv,by simpa using hn⟩)
          (g.colour (by omega) (by omega) (by omega) ce))
      have bound := card_subset (List.filter_sublist.nodup List.nodup_range) sub
      change (fiber (E a) c (List.range 16)).length ≤ 4 at bound
      rw [p.wide a c j l ha hj hc h k col] at bound
      contradiction
    exact left (g.excluded (by decide) (by omega) (by omega) col) _
  exact always _

theorem sideOK (a b c d e : Nat) (l : 1≤a) (ha : a<16)
    (hb : b<4) (ne : b≠0) (hc : c<4) (cb : c≠b) :
    Holds (assigned E H D) (top a c ||| (off 0 a b ||| someOn
      ((List.range 16).filter fun z => ![d,e].contains z)
      (fun z => has a (q.vertex true z) b))) := by
  by_cases h : H a c
  · exact left (topOK D E (by omega) hc h) _
  apply right
  by_cases col : E 0 a=b
  · apply right
    apply Classical.byContradiction
    intro bad
    have sub : fiber (fun j => E a (q.vertex true j)) b (List.range 16) ⊆ [d,e] := by
      intro z hz
      obtain ⟨zv,ce⟩ := inFiber.mp hz
      have lt := q.lt true (List.mem_range.mp zv)
      apply Classical.byContradiction
      intro hn
      exact bad (someOn_mem (List.mem_filter.mpr ⟨zv,by simpa using hn⟩)
        (g.colour (by omega) (by omega) hb ce))
    have bound := card_subset (List.filter_sublist.nodup List.nodup_range) sub
    change (fiber _ _ _).length ≤ 2 at bound
    have := p.side a b c l ha hb ne hc cb h col
    omega
  exact left (g.excluded (by decide) (by omega) hb col) _

end Schur.Ripple
