import NoBox

/-!
Three high neighbours of one low vertex, whenever the number of high
vertices of a specified colour is between 10 and 58 inclusive.
For the small low side, choose a largest low neighbourhood first.
Then a single sum of three inequalities suffices, including equality cases.
-/
namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P L : List Nat} {x i : Nat}

theorem restrictGood (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) :
    Good E L P :=
  ⟨nd,g.colors,fun a ha b hb => g.symm a (sub ha) b (sub hb),
    fun a ha b hb => g.uses a (sub ha) b (sub hb),
    fun a ha b hb c hc => g.triangle a (sub ha) b (sub hb) c (sub hc)⟩

theorem degBoundOther (nd : L.Nodup) (hx : x ∈ L) :
    deg E L i x ≤ L.length-1 := by
  rw [← hit_len,← List.length_erase_of_mem hx]
  apply card_subset (List.filter_sublist.nodup nd)
  intro y hy
  exact (List.mem_erase_of_ne (Ne.symm (mem_hit.mp hy).2.1)).mpr (mem_hit.mp hy).1

end Schur.Reach

namespace Schur.F59
open Reach DoubleHit TwoAcross
variable (G : F59) {i j x r : Nat} {A : List Nat}

theorem sliceMin (few : G.FewContacts i 2) (ip : i ∈ G.P) (jp : j ∈ G.P)
    (ij : i ≠ j) (rv : r ∈ G.V) (hx : x ∈ hit G.E j r (G.lowSet i)) :
    G.d r j ≤ deg G.E (hit G.E j r (G.lowSet i)) i x + 13 := by
  let W := G.N r j
  let T := hit G.E j r (G.lowSet i)
  obtain ⟨xl,rx,e⟩ := mem_hit.mp hx
  have xw : x ∈ W := (nbr_mem G.good).mpr ⟨G.lowSub i xl,Ne.symm rx,e⟩
  have a := starLower G.good G.p rv jp ip ij xw
  change G.d r j ≤ deg G.E W i x + 11 at a
  have b : (hit G.E i x W).length ≤
      (hit G.E i x (G.richSet i) ++ hit G.E i x T).length := by
    have wn : W.Nodup := (G.good.neighbors rv j).vertices
    apply card_subset (List.filter_sublist.nodup wn)
    intro y hy
    obtain ⟨yw,ne,c⟩ := mem_hit.mp hy
    obtain ⟨yv,yr,f⟩ := (nbr_mem G.good).mp yw
    by_cases h : G.Meets y i
    · exact List.mem_append.mpr (Or.inl (mem_hit.mpr ⟨G.inRichSet.mpr ⟨yv,h⟩,ne,c⟩))
    have yl := G.inLowSet.mpr ⟨yv,show G.d y i ≤ 14 by unfold Meets at h;omega⟩
    exact List.mem_append.mpr (Or.inr (mem_hit.mpr ⟨mem_hit.mpr ⟨yl,Ne.symm yr,f⟩,ne,c⟩))
  rw [List.length_append,hit_len,hit_len,hit_len] at b
  have t := few x xl
  change G.d r j ≤ deg G.E T i x + 13
  omega

/-- Each colour j other than i accounts for a gap of twice the excess
of d_j(r) over 14. When d_j(r) is 16, use noBox in its neighbourhood. -/
theorem sliceGap (few : G.FewContacts i 2) (ip : i ∈ G.P) (jp : j ∈ G.P)
    (ij : i ≠ j) (rv : r ∈ G.V) (nd : A.Nodup) (al : A ⊆ G.lowSet i)
    (cl : Clean G.E A i) (pos : 0 < deg G.E A j r) :
    deg G.E A j r + 2 * G.d r j ≤ deg G.E (G.lowSet i) j r + 28 := by
  by_cases small : G.d r j ≤ 14
  · have h := monoDegree G.E j r nd al
    omega
  let U := hit G.E j r A
  let T := hit G.E j r (G.lowSet i)
  have ud : U.Nodup := List.filter_sublist.nodup nd
  have td : T.Nodup := List.filter_sublist.nodup (G.lowNodup i)
  have ul : U.length = deg G.E A j r := hit_len
  have tl : T.length = deg G.E (G.lowSet i) j r := hit_len
  have ut : U ⊆ T := by
    intro y hy
    obtain ⟨ya,ne,e⟩ := mem_hit.mp hy
    exact mem_hit.mpr ⟨al ya,ne,e⟩
  have uc : Clean G.E U i :=
    fun u hu v hv => cl u (mem_hit.mp hu).1 v (mem_hit.mp hv).1
  have minD (x) (hx : x ∈ T) : G.d r j ≤ deg G.E T i x + 13 :=
    G.sliceMin few ip jp ij rv hx
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < U.length)
  have edge := minD x (ut hx)
  have gap := independentGap td ud ut uc hx
  have cap := G.cap rv jp
  by_cases h : G.d r j = 15
  · omega
  have g := G.good.neighbors rv j
  have p : (G.P.erase j).length = 3 := by rw [List.length_erase_of_mem jp,G.p]
  have n : (G.N r j).length = 16 := by
    have t : G.d r j = (G.N r j).length := degree_list G.good j r rv
    omega
  have ts : T ⊆ G.N r j := by
    intro y hy
    obtain ⟨yl,ne,e⟩ := mem_hit.mp hy
    exact (nbr_mem G.good).mpr ⟨G.lowSub i yl,Ne.symm ne,e⟩
  have high (x) (hx : x ∈ T) : 3 ≤ deg G.E T i x := by
    have := minD x hx
    omega
  have color := (List.mem_erase_of_ne ij).mpr ip
  by_cases big : 3 ≤ U.length
  · have v := strictGap g p n color td ts high ud big ut uc
    omega
  have v := minThree g p n color td ts (List.length_pos_iff_exists_mem.mpr ⟨x,ut hx⟩) high
  omega

/-- The low side has at least 28 vertices. No catalogue of three-colourings is used. -/
theorem lowTwentyEight (ip : i ∈ G.P) (few : G.FewContacts i 2)
    (pos : 0 < (G.lowSet i).length) : 28 ≤ (G.lowSet i).length := by
  let L := G.lowSet i
  obtain ⟨x,hx,maxD⟩ := peak (deg G.E L i) pos
  let A := hit G.E i x L
  have nd : A.Nodup := List.filter_sublist.nodup (G.lowNodup i)
  have al : A ⊆ L := List.filter_sublist.subset
  have av := al.trans (G.lowSub i)
  have m : A.length = deg G.E L i x := hit_len
  have cl : Clean G.E A i := inStar G.good (G.lowSub i hx) av (fun _ h => (mem_hit.mp h).2)
  have q : (G.P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,G.p]
  have big : 8 ≤ A.length := by
    have t : 10 ≤ deg G.E L i x + 2 := G.minLow few ip hx
    omega
  obtain ⟨r,ra,seen⟩ := allColours (trim G.good nd (fun _ h => av h) cl) q big
  have rl := al ra
  have rv := av ra
  have gap : total (G.P.erase i) (fun j => deg G.E A j r + 2*G.d r j) ≤
      total (G.P.erase i) (fun j => deg G.E L j r + 28) := by
    apply total_le
    intro j h
    obtain ⟨y,ya,ne,e⟩ := seen j h
    have ij : i ≠ j := fun f => G.good.colors.not_mem_erase (f.symm ▸ h)
    apply G.sliceGap few ip (List.mem_of_mem_erase h) ij rv nd al cl
    rw [← hit_len]
    exact List.length_pos_iff_exists_mem.mpr ⟨y,mem_hit.mpr ⟨ya,ne,e⟩⟩
  rw [total_add,total_mul,total_add,total_const,q] at gap
  have s := G.sum rv
  have a := sum_degrees (trim G.good nd (fun _ h => av h) cl) r ra
  have l := sum_degrees (restrictGood G.good (G.lowNodup i) (G.lowSub i)) r rl
  rw [total_erase ip] at s l
  have maxR : deg G.E L i r ≤ deg G.E L i x := maxD r rl
  have low : G.d r i ≤ deg G.E L i r + 2 := G.lowBound few rl
  change 28 ≤ L.length
  change deg G.E L i r + total (G.P.erase i) (fun j => deg G.E L j r) = L.length - 1 at l
  omega

theorem tripleTen (ip : i ∈ G.P) (lo : 10 ≤ (G.richSet i).length)
    (hi : (G.richSet i).length ≤ 58) :
    ∃ r ∈ G.lowSet i, 3 ≤ deg G.E (G.richSet i) i r := by
  apply Classical.byContradiction
  intro bad
  have few : G.FewContacts i 2 := by
    intro r hr
    have t : ¬3 ≤ deg G.E (G.richSet i) i r := fun h => bad ⟨r,hr,h⟩
    omega
  by_cases short : (G.richSet i).length ≤ 31
  · exact G.hitMiddle ip lo short few
  have sz := G.sizeSplit i
  have n := G.lowTwentyEight ip few (by omega)
  omega
end Schur.F59

namespace Schur.F59
open Reach DoubleHit
variable (G : F59)

/-- At least three high senders to a receiver with at least two high colours. -/
def ThreeCut : Prop := ∃ i ∈ G.P, ∃ r ∈ G.lowSet i,
  ¬G.One r ∧ 3 ≤ deg G.E (G.richSet i) i r

theorem noCrossFew (o : ¬G.OneCut) (t : ¬G.ThreeCut) {i : Nat} (ip : i ∈ G.P) :
    G.FewContacts i 2 := by
  intro r hr
  apply Classical.byContradiction
  intro big
  obtain ⟨rv,lo⟩ := G.inLowSet.mp hr
  by_cases h : G.One r
  · obtain ⟨x,xh,ne,e⟩ := deg_pos (by omega : 0 < deg G.E (G.richSet i) i r)
    obtain ⟨xv,m⟩ := G.inRichSet.mp xh
    exact o ⟨i,ip,r,rv,lo,h,x,(nbr_mem G.good).mpr ⟨xv,Ne.symm ne,e⟩,m⟩
  exact t ⟨i,ip,r,hr,h,by omega⟩

theorem numNine (o : ¬G.OneCut) (t : ¬G.ThreeCut) {i : Nat} (ip : i ∈ G.P)
    (nc : ¬G.Common i) : G.num i ≤ 9 := by
  rw [← G.numRich]
  have n := G.sizeSplit i
  have p := G.lowPos nc
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,hr,h⟩ := G.tripleTen ip (by omega) (by omega)
  have q := G.noCrossFew o t ip r hr
  omega

theorem commonTen (o : ¬G.OneCut) (t : ¬G.ThreeCut) : ∃ i ∈ G.P, G.Common i := by
  apply Classical.byContradiction
  intro bad
  have u := total_le (L:=G.P) (f:=G.num) (g:=fun _ => 9)
    (fun i ip => G.numNine o t ip (fun h => bad ⟨i,ip,h⟩))
  have z : ∀ v ∈ G.V, 1 ≤ G.score G.P v := by
    intro v vv
    obtain ⟨i,ip,h⟩ := G.findHigh vv
    exact G.scoreHigh ip h
  have b := total_le (f:=fun _ => 1) z
  rw [total_const,G.p] at u
  rw [total_const,G.n,G.sumScore] at b
  omega

theorem onlyTen (pair : HighPairForbidden) (o : ¬G.OneCut) (t : ¬G.ThreeCut) :
    G.AllSolo := by
  obtain ⟨i,ip,hi⟩ := G.commonTen o t
  let K := G.P.erase i
  have sz : K.length = 3 := by unfold K;rw [List.length_erase_of_mem ip,G.p]
  obtain ⟨j,jk,maxJ⟩ := peak (H:=K) G.num (by omega)
  have jp := List.mem_of_mem_erase jk
  have ji : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jk)
  have nine : G.num j ≤ 9 := by
    apply G.numNine o t jp
    intro b
    have parity := commonEven pair G.good G.p ip jp (Ne.symm ji)
      (fun v vv => ⟨hi v vv,b v vv⟩)
    rw [G.n] at parity
    contradiction
  let H := G.richSet j
  let L := G.lowSet j
  have hn : H.length = G.num j := G.numRich j
  have d : total H (fun _ => 7) ≤ total H (deg G.E L j) := by
    apply total_le
    intro x hx
    have bound : deg G.E H j x ≤ H.length - 1 := degBoundOther (G.richNodup j) hx
    have a : deg G.E H j x + deg G.E L j x = G.d x j := G.richSplit j x
    have e : 15 ≤ G.d x j := (G.inRichSet.mp hx).2
    omega
  have b : total L (deg G.E H j) ≤ total L (fun x => 2 * G.score K x) := by
    apply total_le
    intro x hx
    obtain ⟨xv,lo⟩ := G.inLowSet.mp hx
    by_cases p : 0 < deg G.E H j x
    · obtain ⟨s,sh,ne,e⟩ := deg_pos p
      obtain ⟨sv,m⟩ := G.inRichSet.mp sh
      have no : ¬G.One x := fun h => o ⟨j,jp,x,xv,lo,h,s,
        (nbr_mem G.good).mpr ⟨sv,Ne.symm ne,e⟩,m⟩
      obtain ⟨k,kp,ki,kh⟩ := G.someOther xv no ip
      have q : 1 ≤ G.score K x := G.scoreHigh ((List.mem_erase_of_ne ki).mpr kp) kh
      have f : deg G.E H j x ≤ 2 := G.noCrossFew o t jp x hx
      omega
    omega
  have s : total H (G.score K) + total L (G.score K) = total G.V (G.score K) :=
    splitSum G.V (fun v => decide (G.Meets v j)) (G.score K)
  have le : total K G.num ≤ total K (fun _ => G.num j) := total_le maxJ
  have e : total H (deg G.E L j) = total L (deg G.E H j) :=
    cross_sum G.good (G.richSub j) (G.lowSub j)
  rw [total_const] at d
  rw [total_mul] at b
  rw [G.sumScore] at s
  rw [total_const,sz] at le
  have empty : G.num j = 0 := by omega
  refine ⟨i,ip,?_⟩
  intro v vv
  apply G.oneHigh vv ip
  intro k kp ki m
  have q := maxJ k ((List.mem_erase_of_ne ki).mpr kp)
  have pos := List.length_pos_iff_exists_mem.mpr
    ⟨v,show v ∈ G.richSet k from G.inRichSet.mpr ⟨vv,m⟩⟩
  rw [G.numRich] at pos
  omega

theorem trichotomyTen (pair : HighPairForbidden) : G.AllSolo ∨ G.OneCut ∨ G.ThreeCut := by
  by_cases h : G.OneCut
  · exact Or.inr (Or.inl h)
  by_cases t : G.ThreeCut
  · exact Or.inr (Or.inr t)
  exact Or.inl (G.onlyTen pair h t)
end Schur.F59

namespace Schur
theorem fromThreeReach (pair : HighPairForbidden) (grid : Charge.Grid14)
    (o : ∀ G : F59, ¬G.OneCut) (m : ∀ G : F59, ¬G.ThreeCut) : Bound 4 58 :=
  Charge.crossingOnly grid pair (fun G _ => Charge.noAllSolo grid G (G.onlyTen pair (o G) (m G)))
end Schur
