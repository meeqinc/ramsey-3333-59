import ThreePrices
/-! Partition of the exceptional vertices for a common high colour.
We count a low endpoint of an arrival only when it is not a solo vertex. -/
namespace Schur

theorem filteredTotal (L : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    total (L.filter p) f = total L (fun v => if p v then f v else 0) := by
  induction L with
  | nil => simp
  | cons x L ih => by_cases a : p x <;> simp [a,ih]

namespace F59
open Price Reach DoubleHit
structure Triple (G : F59) (c i j k : Nat) : Prop where
  cp : c ∈ G.P
  ip : i ∈ G.P.erase c
  jp : j ∈ G.P.erase c
  kp : k ∈ G.P.erase c
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  covers : ∀ a ∈ G.P, a=c ∨ a=i ∨ a=j ∨ a=k
  eq : ∀ f, total (G.P.erase c) f = f i + f j + f k

variable {G : F59} {c i j k u v : Nat}
theorem Triple.rotate (t : G.Triple c i j k) : G.Triple c j k i :=
  ⟨t.cp,t.jp,t.kp,t.ip,t.jk,Ne.symm t.ij,Ne.symm t.ik,
    fun a ap => by rcases t.covers a ap with h|h|h|h <;> simp [h],
    fun f => by rw [t.eq]; omega⟩

theorem Triple.ci (t : G.Triple c i j k) : c ≠ i :=
  fun e => G.good.colors.not_mem_erase (e.symm ▸ t.ip)

variable (G)
theorem takeThree (cp : c ∈ G.P) : ∃ i j k, G.Triple c i j k := by
  have n : (G.P.erase c).length = 3 := by rw [List.length_erase_of_mem cp,G.p]
  obtain ⟨i,j,k,e⟩ : ∃ i j k, G.P.erase c=[i,j,k] := by
    generalize G.P.erase c = L at *
    cases L with
    | nil => simp at n
    | cons i L =>
      cases L with
      | nil => simp at n
      | cons j L =>
        cases L with
        | nil => simp at n
        | cons k L =>
          cases L with
          | nil => exact ⟨i,j,k,rfl⟩
          | cons x L => simp at n
  have nd := G.good.colors.erase c
  rw [e] at nd
  simp at nd
  refine ⟨i,j,k,cp,by simp[e],by simp[e],by simp[e],nd.1.1,nd.1.2,nd.2,?_,?_⟩
  · intro a ap
    by_cases h : a=c
    · exact Or.inl h
    have ak := (List.mem_erase_of_ne h).mpr ap
    exact Or.inr (by simpa [e] using ak)
  intro f
  simp [e,Nat.add_assoc]

def exList (c : Nat) := G.V.filter fun v => decide (G.exc c v = 1)
def singleList (c i : Nat) := G.V.filter fun v =>
  decide (G.score (G.P.erase c) v = 1 ∧ G.flag v i = 1)
def moreList (c : Nat) := G.V.filter fun v => decide (2 ≤ G.score (G.P.erase c) v)

theorem flagCap (v i : Nat) : G.flag v i ≤ 1 := by unfold flag; split <;> decide
theorem inEx : v ∈ G.exList c ↔ v ∈ G.V ∧ G.exc c v = 1 := by simp [exList]
theorem inSingle : v ∈ G.singleList c i ↔
    v ∈ G.V ∧ G.score (G.P.erase c) v = 1 ∧ G.flag v i = 1 := by simp [singleList]
theorem inMore : v ∈ G.moreList c ↔
    v ∈ G.V ∧ 2 ≤ G.score (G.P.erase c) v := by simp [moreList]

theorem singleSub (c i) : G.singleList c i ⊆ G.exList c := by
  intro v s
  obtain ⟨vv,p,_⟩ := G.inSingle.mp s
  exact G.inEx.mpr ⟨vv,by simp [exc,p]⟩
theorem moreSub (c) : G.moreList c ⊆ G.exList c := by
  intro v s
  obtain ⟨vv,p⟩ := G.inMore.mp s
  exact G.inEx.mpr ⟨vv,by unfold exc; omega⟩

theorem exWeight (c : Nat) (f : Nat → Nat) :
    total (G.exList c) f = total G.V (fun v => f v * G.exc c v) := by
  rw [exList,filteredTotal]
  apply total_eq
  intro v _
  have a := G.excLe c v
  by_cases z : G.exc c v = 0
  · simp [z]
  simp [show G.exc c v = 1 by omega]

theorem exSize (c) : (G.exList c).length = G.exceptionCount c := by
  simpa [exceptionCount] using G.exWeight c (fun _ => 1)

variable {G}
theorem Triple.scores (t : G.Triple c i j k) (v : Nat) :
    G.score (G.P.erase c) v = G.flag v i + G.flag v j + G.flag v k := t.eq (G.flag v)

theorem Triple.splitSum (t : G.Triple c i j k) (f : Nat → Nat) :
    total (G.exList c) f =
    total (G.singleList c i) f + total (G.singleList c j) f +
    total (G.singleList c k) f + total (G.moreList c) f := by
  unfold exList singleList moreList
  simp only [filteredTotal, ← total_add]
  apply total_eq
  intro v _
  have f1 := G.flagCap v i
  have f2 := G.flagCap v j
  have f3 := G.flagCap v k
  simp only [exc,t.scores,decide_eq_true_eq]
  by_cases a : G.flag v i = 1 <;> by_cases b : G.flag v j = 1 <;>
    by_cases d : G.flag v k = 1
  all_goals
    first | rw [a] | rw [show G.flag v i=0 by omega]
    first | rw [b] | rw [show G.flag v j=0 by omega]
    first | rw [d] | rw [show G.flag v k=0 by omega]
    simp

theorem Triple.splitSize (t : G.Triple c i j k) :
    G.exceptionCount c = (G.singleList c i).length + (G.singleList c j).length +
    (G.singleList c k).length + (G.moreList c).length := by
  simpa [G.exSize] using t.splitSum (fun _ => 1)

theorem Triple.singleBounds (t : G.Triple c i j k)
    (small : ∀ a ∈ G.P.erase c, G.num a ≤ 7) :
    G.exceptionCount c ≤ (G.singleList c i).length + 14 ∧ (G.singleList c i).length ≤ 7 := by
  have ij := small j t.jp
  have ik := small k t.kp
  have ii := small i t.ip
  have a : G.exceptionCount c ≤ total (G.singleList c i) (fun _ => 1) + G.num j + G.num k := by
    unfold singleList num exceptionCount
    rw [filteredTotal,← total_add,← total_add]
    apply total_le
    intro v vv
    have := G.flagCap v i
    simp only [exc,t.scores,decide_eq_true_eq]
    split <;> omega
  have b : total (G.singleList c i) (fun _ => 1) ≤ G.num i := by
    unfold singleList num
    rw [filteredTotal]
    apply total_le
    intro v vv
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [total_const,Nat.mul_one] at a b
  omega

end F59
end Schur
