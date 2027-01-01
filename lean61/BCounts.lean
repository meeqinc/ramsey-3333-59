import Shield
/-!
The case without an arrival at B and without three arrivals at P.
First bound all noncommon high populations and the exceptional population.
-/
namespace Schur.F59
open DoubleHit Reach
variable (G : F59) {i j v : Nat}
def ThreeSolo : Prop := ∃ i ∈ G.P, ∃ r ∈ G.lowSet i,
  G.One r ∧ 3 ≤ deg G.E (G.richSet i) i r

theorem noBHits (buf : G.Buffered) (jp : j ∈ G.P)
    (vl : v ∈ G.lowSet j) (b : ¬G.One v) : deg G.E (G.richSet j) j v = 0 := by
  obtain ⟨vv,low⟩ := G.inLowSet.mp vl
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx,ne,c⟩ := deg_pos (Nat.pos_of_ne_zero bad)
  obtain ⟨xv,hi⟩ := G.inRichSet.mp hx
  have e : v ∈ G.N x j := (nbr_mem G.good).mpr
    ⟨vv,ne,(G.good.symm x xv v vv).trans c⟩
  have := buf x xv j jp hi v e b
  unfold Meets at this
  omega

theorem atMostTwo (buf : G.Buffered) (few : ¬G.ThreeSolo) (jp : j ∈ G.P) :
    G.FewContacts j 2 := by
  intro v vl
  by_cases a : G.One v
  · have u : ¬ 3 ≤ deg G.E (G.richSet j) j v := fun h => few ⟨j,jp,v,vl,a,h⟩
    omega
  rw [G.noBHits buf jp vl a]
  decide

theorem fewNine (buf : G.Buffered) (few : ¬G.ThreeSolo)
    (jp : j ∈ G.P) (n : ¬G.Common j) : G.num j ≤ 9 := by
  rw [← G.numRich]
  have s := G.sizeSplit j
  have t := G.lowPos n
  apply Classical.byContradiction
  intro bad
  obtain ⟨v,vl,h⟩ := G.tripleTen jp (by omega) (by omega)
  have z := G.atMostTwo buf few jp v vl
  omega

theorem sharedOfFew (buf : G.Buffered) (few : ¬G.ThreeSolo) :
    ∃ i ∈ G.P, G.Common i := by
  by_cases b : ∃ j ∈ G.P, G.Common j
  · exact b
  have u := total_le (L:=G.P) (f:=G.num) (g:=fun _ => 9)
    (fun j jp => G.fewNine buf few jp (fun h => b ⟨j,jp,h⟩))
  have z : ∀ r ∈ G.V, 1 ≤ G.score G.P r := by
    intro r rv
    obtain ⟨j,jp,h⟩ := G.findHigh rv
    exact G.scoreHigh jp h
  have l := total_le (f:=fun _ => 1) z
  rw [total_const,G.p] at u
  rw [total_const,G.n,G.sumScore] at l
  omega

theorem populationCost (buf : G.Buffered) (few : ¬G.ThreeSolo) (ip : i ∈ G.P)
    (hi : G.Common i) (jk : j ∈ G.P.erase i) :
    total G.V (G.charges j) + 2*G.exceptionCount i ≤ 118 + 2*G.num j := by
  have jp := List.mem_of_mem_erase jk
  have upper : total G.V (fun v => G.charges j v + 2*G.exc i v) ≤
      total G.V (fun v => 2 + 2*G.flag v j) := by
    apply total_le
    intro v vv
    have cap := G.excLe i v
    unfold charges flag
    by_cases h : G.Meets v j
    · rw [ite_eq_left h,ite_eq_left (show 15 ≤ G.d v j from h)]
      omega
    rw [ite_eq_right h]
    have vl := G.inLowSet.mpr ⟨vv,show G.d v j ≤ 14 by unfold Meets at h;omega⟩
    by_cases one : G.One v
    · have lo := G.atMostTwo buf few jp v vl
      have e := (G.excCommon ip vv).mpr (G.soloCommon ip hi vv one)
      omega
    rw [G.noBHits buf jp vl one]
    omega
  rw [total_add,total_add,total_const,total_mul,total_mul,G.n] at upper
  unfold exceptionCount num
  exact upper

theorem sizeLimits (pair : HighPairForbidden) (buf : G.Buffered) (few : ¬G.ThreeSolo)
    (ip : i ∈ G.P) (hi : G.Common i) :
    G.exceptionCount i ≤ 18 ∧
    (17 ≤ G.exceptionCount i → ∀ j ∈ G.P.erase i, G.num j ≤ 7) := by
  have sz : (G.P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,G.p]
  obtain ⟨a,ak,big⟩ := peak (H:=G.P.erase i) G.num (by omega)
  have ap := List.mem_of_mem_erase ak
  have ai : a ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ ak)
  have nine : G.num a ≤ 9 := by
    apply G.fewNine buf few ap
    intro b
    have par := commonEven pair G.good G.p ip ap (Ne.symm ai) (fun v vv => ⟨hi v vv,b v vv⟩)
    rw [G.n] at par
    contradiction
  have bd : total (G.P.erase i) G.num ≤ total (G.P.erase i) (fun _ => G.num a) := total_le big
  rw [total_const,sz] at bd
  have e := G.excTotal i
  by_cases b : 17 ≤ G.exceptionCount i
  · have u := G.populationCost buf few ip hi ak
    obtain ⟨d,dh,m⟩ := G.chargeLower (by omega : 0 < G.num a)
    have costs : ∀ x y : Fin 10, y.val ≤ x.val →
        (7 ≤ x.val → 81+2*(x.val-y.val)*y.val ≤ x.val*15) ∧
        (8 ≤ x.val → 88+2*(x.val-y.val)*y.val ≤ x.val*15) := by decide
    have s : (7 ≤ G.num a → 81+2*(G.num a-d)*d ≤ G.num a*15) ∧
        (8 ≤ G.num a → 88+2*(G.num a-d)*d ≤ G.num a*15) :=
      costs ⟨G.num a,by omega⟩ ⟨d,by omega⟩ dh
    have seven : G.num a ≤ 7 := by
      apply Classical.byContradiction; intro h
      have := s.2 (by omega)
      omega
    refine ⟨?_,fun _ j jk => Nat.le_trans (big j jk) seven⟩
    by_cases t : 7 ≤ G.num a
    · have := s.1 t;omega
    omega
  exact ⟨by omega,fun h => (b h).elim⟩
end Schur.F59
