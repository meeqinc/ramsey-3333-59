import BLinks

/-! Bring the lower and upper bounds for edges internal to the exceptional
set together. In a total over a vertex set an internal edge is counted twice. -/
namespace Schur.F59
open Price Reach DoubleHit
variable {G : F59} {c i j k : Nat}

theorem Triple.expand (t : G.Triple c i j k) {L : List Nat} (lv : L ⊆ G.V) :
    total L (deg G.E (G.exList c) c) =
    total (G.singleList c i) (deg G.E L c) +
    total (G.singleList c j) (deg G.E L c) +
    total (G.singleList c k) (deg G.E L c) +
    total (G.moreList c) (deg G.E L c) := by
  rw [cross_sum G.good lv (show G.exList c ⊆ G.V from List.filter_sublist.subset),t.splitSum]

theorem Triple.internal (t : G.Triple c i j k) (buf : G.Buffered) (hi : G.Common c)
    (range : G.exceptionCount c=17 ∨ G.exceptionCount c=18)
    (small : ∀ a ∈ G.P.erase c, G.num a ≤ 7) :
    16*G.exceptionCount c < 6*(59-G.exceptionCount c) +
      total (G.exList c) (deg G.E (G.exList c) c) := by
  have av : G.singleList c i ⊆ G.V := List.filter_sublist.subset
  have bv : G.singleList c j ⊆ G.V := List.filter_sublist.subset
  have cv : G.singleList c k ⊆ G.V := List.filter_sublist.subset
  have dv : G.moreList c ⊆ G.V := List.filter_sublist.subset
  have nd (a : Nat) : (G.singleList c a).Nodup := List.filter_sublist.nodup G.good.vertices
  have sa := t.singleBounds small
  have sb := t.rotate.singleBounds small
  have sc := t.rotate.rotate.singleBounds small
  have three := threePrices G.good G.p t.cp (List.mem_of_mem_erase t.ip)
    (List.mem_of_mem_erase t.jp) (List.mem_of_mem_erase t.kp) t.ci t.rotate.ci t.rotate.rotate.ci
    t.ij t.ik t.jk (nd i) (nd j) (nd k) av bv cv
    (t.singleLinks buf hi) ((t.rotate.rotate.singleLinks buf hi).flip G.good cv av)
    (t.rotate.singleLinks buf hi) range sa sb sc
  have more := t.moreCost buf hi small
  have enough := priceEnough _ _ _ _ _ range sa sb sc t.splitSize
  rw [t.splitSum,t.expand av,t.expand bv,t.expand cv,t.expand dv]
  rw [cross_sum G.good bv av,cross_sum G.good cv av,cross_sum G.good cv bv,
      cross_sum G.good av dv,cross_sum G.good bv dv,cross_sum G.good cv dv]
  omega

variable (G)
theorem touchEx {v} (vv : v ∈ G.V) (c) :
    total (G.N v c) (G.exc c) = deg G.E (G.exList c) c v := by
  rw [Charge.weighted G.good vv,deg,G.exWeight]

theorem exUpper (cp : c ∈ G.P)
    (bad : ¬∃ r ∈ G.V, G.Solo r c ∧ total (G.N r c) (G.exc c) ≤ 5) :
    6*(59-G.exceptionCount c) + total (G.exList c) (deg G.E (G.exList c) c) ≤
      16*G.exceptionCount c := by
  have h : total G.V (fun v => 6+(deg G.E (G.exList c) c v)*G.exc c v) ≤
      total G.V (fun v => total (G.N v c) (G.exc c) + 6*G.exc c v) := by
    apply total_le
    intro v vv
    by_cases e : G.exc c v = 0
    · have nn : ¬ total (G.N v c) (G.exc c) ≤ 5 :=
        fun b => bad ⟨v,vv,G.zeroExc cp vv e,b⟩
      simp [e];omega
    have cap := G.excLe c v
    rw [G.touchEx vv,show G.exc c v=1 by omega,Nat.mul_one];omega
  rw [total_add,total_const,G.n,← G.exWeight,total_add,total_mul] at h
  have n := List.length_filter_le (fun v => decide (G.exc c v=1)) G.V
  change (G.exList c).length ≤ G.V.length at n
  rw [G.exSize,G.n] at n
  have m := G.exceptionSum c
  unfold exceptionCount at *
  omega

theorem fiveNear18 (pair : HighPairForbidden) (buf : G.Buffered) (few : ¬G.ThreeSolo)
    (cp : c ∈ G.P) (hi : G.Common c) :
    ∃ r ∈ G.V, G.Solo r c ∧ total (G.N r c) (G.exc c) ≤ 5 := by
  obtain ⟨upper,small⟩ := G.sizeLimits pair buf few cp hi
  apply Classical.byContradiction
  intro bad
  have up := G.exUpper cp bad
  have big : 17 ≤ G.exceptionCount c := by omega
  obtain ⟨i,j,k,t⟩ := G.takeThree cp
  exact Nat.not_le_of_lt (t.internal buf hi (by omega) (small big)) up
end Schur.F59
