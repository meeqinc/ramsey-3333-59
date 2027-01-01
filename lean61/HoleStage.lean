import HoleOne

/-! Each recorded exception may have failed in a different colour at a
different depth. A projection on up to three observed columns suffices
for detection. We do not impose the long-row size cap on the two short
rows in the joint completion. -/
namespace Schur.Join.Rect.Finish
open Sixteen Fourteen Board Slots Pentagon
open Reorder (One Two Flag)
variable {F : Edges} {t u a c : Nat} {w : Flag}

def extensions (F : Edges) (t a c : Nat) :=
  ∀ J : List Nat, J.Nodup → J ⊆ outside F a c → J.length ≤ 3 →
    ∃ y < 651, ∃ s ∈ circles (named y), ∀ mask,
      ticket (localColors F c) (Pentagon.trim mask ((wheel t a c).map row)) (J.map (col 16))
        ∈ choices (named y) J.length mask s

def screens (F : Edges) (t a limit : Nat) :=
  ∀ c ∈ [1,2,3], (outside F a c).length ≤ limit ∧ extensions F t a c

theorem screen (p : Base F 16 14 t u) (x : t=U ∨ t=T) (ha : a<16)
    (h : Other F a) {k : Nat} (q : 14 ≤ rowCount F a + k) :
    screens F t a k := by
  intro c hc
  have := room (F:=F) ha hc
  refine ⟨by omega,?_⟩
  intro J nd sub size
  have mid : Medium F 31 (row a) c := by
    simp at hc
    rcases hc with rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine applied p x ha hc mid nd ?_ size
  intro j hj
  have d := List.mem_filter.mp (sub hj)
  exact ⟨List.mem_range.mp d.1,beq_iff_eq.mp d.2⟩

def fine (F : Edges) (t a : Nat) : Prop :=
  rowCount F a = 5 ∧ screens F t a 9 ∧ project F t a

/-- Failures may come from a recorded projection, shortness, or
the last check of all visible neighbours. All indices are distinct
as they are represented by their indicator. -/
theorem atMost (p : Base F 16 14 t u) (x : t=U ∨ t=T) (z : One F w)
    (bad : Nat → Nat) (mem : ∀ a<16, bad a=0 ∨ bad a=1 ∧ ¬ fine F t a) :
    total (List.range 16) bad ≤ 7 := by
  obtain ⟨_,_,e,k,r⟩ := z
  refine Nat.le_trans (total_le ?_) k
  intro a ha
  have b := List.mem_range.mp ha
  rcases mem a b with d|⟨d,v⟩
  · omega
  by_cases t0 : e a=0
  · obtain ⟨l,h⟩ := r a b t0
    exact (v ⟨l,screen p x b h (by omega),fun _ hc => covered p x b hc l h⟩).elim
  omega

theorem none (p : Base F 16 14 t u) (x : t=U ∨ t=T)
    (h : Common F) (z : Two F w) (ha : a<16) :
    screens F t a 10 ∧ screens F t a 11 := by
  have k := h.counts _ ha
  exact ⟨screen p x ha (z.2.2.2 _ ha) (by omega),screen p x ha (z.2.2.2 _ ha) (by omega)⟩

end Schur.Join.Rect.Finish
