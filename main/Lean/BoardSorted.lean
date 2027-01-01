import BoardHigh

/-! Place the old vertices at the beginning in the given order and
the unused positions of the 15- or 16-chart after them in increasing
order. This determines every edge in the displayed group. -/
namespace Schur.Join.Board
open Fourteen Sixteen
variable {n d t k : Nat} {E F : Edges} {f : Nat → Nat} {A : List Nat}

def slots (n : Nat) (A : List Nat) := read (front A (List.range n))

def SortedChart (F : Edges) (n d k : Nat) :=
  ∃ t A, (t=U ∨ t=T) ∧ A.length = d ∧ A.Nodup ∧ A ⊆ List.range n ∧
    MinimalAt n t A ∧ Labelled F n k t (slots n A)

theorem listedEmb (nd : A.Nodup) (sub : A ⊆ List.range n) : Emb n (slots n A) := by
  have h := read_names nd List.nodup_range sub List.length_range
  exact ⟨fun i hi => List.mem_range.mp (h.member i hi),h.ne⟩

theorem embInitial (em : Emb n f) (le : d ≤ n) :
    (initial d f).Nodup ∧ initial d f ⊆ List.range n := by
  constructor
  · unfold initial List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj ne
    rw [List.getElem_range,List.getElem_range]
    simp only [List.length_range] at hi hj
    exact em.ne i j (by omega) (by omega) (by omega)
  intro a h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact List.mem_range.mpr (em.lt _ (Nat.lt_of_lt_of_le (List.mem_range.mp hi) le))

theorem Labelled.arrange (p : Labelled E n k t f) (tt : t=U ∨ t=T) (le : d ≤ n)
    (mi : MinimalAt n t (initial d f)) :
    ∃ z, Emb n z ∧ Stays d z ∧ ∀ F, Pulls n F E z → SortedChart F n d k := by
  let A := initial d f
  have len : A.length = d := by simp [A,initial]
  obtain ⟨nd,sub⟩ := embInitial p.emb le
  have em := listedEmb nd sub
  obtain ⟨g,ge,fg,gf⟩ := inverse p.emb
  have h (i) (hi : i < d) : slots n A i = f i := by
    have lt : i < A.length := by omega
    rw [slots,read_front lt]
    simp [A,initial]
  refine ⟨g ∘ slots n A,ge.comp em,?_,fun F pulls => ⟨t,A,tt,len,nd,sub,mi,em,?_⟩⟩
  · intro j hj
    rw [Function.comp_apply,h j hj,gf j (by omega)]
  intro x y hx hy ne
  rw [pulls x y hx hy,p.edges _ _ ((ge.comp em).lt _ hx) ((ge.comp em).lt _ hy)
    ((ge.comp em).ne _ _ hx hy ne),Function.comp_apply,Function.comp_apply,
    fg _ (em.lt x hx),fg _ (em.lt y hy)]

theorem sortHigh (col : k=2 ∨ k=3) (len : 15 ≤ n) (le : d ≤ n)
    (q : Good E (List.range n) ((List.range 4).erase k)) :
    ∃ z, Emb n z ∧ Stays d z ∧ ∀ F, Pulls n F E z → SortedChart F n d k := by
  obtain ⟨t,f,ty,h⟩ := startHigh col len q
  obtain ⟨g,p,v⟩ := h.min d
  exact p.arrange ty le v

end Schur.Join.Board
