import ThreeReach

/-!
A refinement suggested by the coordinator's second-contact observation.
Keep two arrivals at a solo receiver, three at a nonsolo receiver.
If no rich vertex receives an edge across the threshold, at most 12
vertices are exceptional for the resulting common colour.
-/
namespace Schur.F59
open Reach DoubleHit
variable (G : F59) {i j r v : Nat}

def TwoSolo : Prop := ∃ j ∈ G.P, ∃ r ∈ G.lowSet j,
  G.One r ∧ 2 ≤ deg G.E (G.richSet j) j r
def NoRichArrival : Prop := ∀ j ∈ G.P, ∀ v ∈ G.lowSet j,
  G.Rich v → deg G.E (G.richSet j) j v = 0

theorem noRichOfCuts (s : ¬G.CrossAt 16 G.Rich) (x : ¬G.CrossAt 15 G.Rich) :
    G.NoRichArrival := by
  intro j jp v vl rich
  obtain ⟨vv,lo⟩ := G.inLowSet.mp vl
  apply Classical.byContradiction
  intro e
  obtain ⟨u,uh,ne,c⟩ := deg_pos (Nat.pos_of_ne_zero e)
  obtain ⟨uv,hi⟩ := G.inRichSet.mp uh
  have vn : v ∈ G.N u j :=
    (nbr_mem G.good).mpr ⟨vv,ne,(G.good.symm u uv v vv).trans c⟩
  have cap := G.cap uv jp
  unfold Meets at hi
  by_cases eq : G.d u j = 16
  · exact s ⟨u,uv,j,jp,eq,v,vn,lo,rich⟩
  exact x ⟨u,uv,j,jp,by omega,v,vn,lo,rich⟩

theorem limits23 (two : ¬G.TwoSolo) (three : ¬G.ThreeCut) (jp : j ∈ G.P) :
    G.FewContacts j 2 := by
  intro x hx
  apply Classical.byContradiction
  intro too
  by_cases h : G.One x
  · exact two ⟨j,jp,x,hx,h,by omega⟩
  exact three ⟨j,jp,x,hx,h,by omega⟩

theorem small23 (two : ¬G.TwoSolo) (three : ¬G.ThreeCut)
    (jp : j ∈ G.P) (nc : ¬G.Common j) : G.num j ≤ 9 := by
  rw [← G.numRich]
  have n := G.sizeSplit j
  have p := G.lowPos nc
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,hr,h⟩ := G.tripleTen jp (by omega) (by omega)
  have q := G.limits23 two three jp r hr
  omega

theorem common23 (two : ¬G.TwoSolo) (three : ¬G.ThreeCut) :
    ∃ i ∈ G.P, G.Common i := by
  apply Classical.byContradiction
  intro bad
  have u := total_le (L:=G.P) (f:=G.num) (g:=fun _ => 9)
    (fun i ip => G.small23 two three ip (fun h => bad ⟨i,ip,h⟩))
  have z : ∀ v ∈ G.V, 1 ≤ G.score G.P v := by
    intro v vv
    obtain ⟨i,ip,h⟩ := G.findHigh vv
    exact G.scoreHigh ip h
  have b := total_le (f:=fun _ => 1) z
  rw [total_const,G.p] at u
  rw [total_const,G.n,G.sumScore] at b
  omega

def exc (i x : Nat) := min 1 (G.score (G.P.erase i) x)
def exceptionCount (i : Nat) := total G.V (G.exc i)
def charges (j x : Nat) := if G.Meets x j then 2 else deg G.E (G.richSet j) j x

theorem excLe (i x) : G.exc i x ≤ 1 := Nat.min_le_left _ _
theorem excScore (i x) : G.exc i x ≤ G.score (G.P.erase i) x := Nat.min_le_right _ _
theorem excTotal (i) : G.exceptionCount i ≤ total (G.P.erase i) G.num := by
  rw [← G.sumScore]
  exact total_le fun v _ => G.excScore i v

theorem zeroExc (ip : i ∈ G.P) (vv : v ∈ G.V) (e : G.exc i v = 0) : G.Solo v i := by
  apply G.oneHigh vv ip
  intro j jp ji m
  have h := G.scoreHigh ((List.mem_erase_of_ne ji).mpr jp) m
  unfold exc at e
  omega

theorem soloCommon (ip : i ∈ G.P) (hi : G.Common i) (vv : v ∈ G.V)
    (only : G.One v) : G.Solo v i := by
  obtain ⟨j,jp,h⟩ := only
  by_cases e : i = j
  · exact e.symm ▸ h
  have t := h.2 i ip e
  have b : 15 ≤ G.d v i := hi v vv
  omega

theorem oneExc (ip : i ∈ G.P) (vv : v ∈ G.V) (non : ¬G.One v) : G.exc i v = 1 := by
  obtain ⟨j,jp,ji,m⟩ := G.someOther vv non ip
  have h := G.scoreHigh ((List.mem_erase_of_ne ji).mpr jp) m
  exact Nat.min_eq_left h

theorem richExc (ip : i ∈ G.P) (vv : v ∈ G.V) (rich : G.Rich v) : G.exc i v = 1 := by
  apply G.oneExc ip vv
  rintro ⟨a,ap,_,l⟩
  obtain ⟨b,bp,db,c,cp,cb,m⟩ := rich
  by_cases e : b = a
  · subst a
    have t := l c cp cb
    unfold Meets at m
    omega
  have := l b bp e
  omega

theorem chargeCap (two : ¬G.TwoSolo) (three : ¬G.ThreeCut) (ip : i ∈ G.P)
    (jk : j ∈ G.P.erase i) (vv : v ∈ G.V) :
    G.charges j v ≤ 1 + G.exc i v := by
  have jp := List.mem_of_mem_erase jk
  unfold charges
  split
  · rename_i h
    have u := G.scoreHigh jk h
    unfold exc
    omega
  rename_i h
  have vl := G.inLowSet.mpr ⟨vv,show G.d v j ≤ 14 by unfold Meets at h;omega⟩
  by_cases only : G.One v
  · have small : ¬ 2 ≤ deg G.E (G.richSet j) j v :=
      fun m => two ⟨j,jp,v,vl,only,m⟩
    omega
  have f := G.limits23 two three jp v vl
  rw [G.oneExc ip vv only]
  exact f

theorem chargeSum (j) :
    total G.V (G.charges j) =
      G.num j * 2 + total (G.richSet j) (deg G.E (G.lowSet j) j) := by
  have e : total (G.richSet j) (G.charges j) + total (G.lowSet j) (G.charges j) =
      total G.V (G.charges j) :=
    splitSum G.V (fun v => decide (G.Meets v j)) (G.charges j)
  have h : total (G.richSet j) (G.charges j) = total (G.richSet j) (fun _ => 2) :=
    total_eq fun _ hx => ite_eq_left (G.inRichSet.mp hx).2
  have l : total (G.lowSet j) (G.charges j) =
      total (G.lowSet j) (deg G.E (G.richSet j) j) :=
    total_eq fun x hx => ite_eq_right (show ¬G.Meets x j by
      have := (G.inLowSet.mp hx).2;unfold Meets;omega)
  rw [← e,h,l,total_const,G.numRich,cross_sum G.good (G.richSub j) (G.lowSub j)]

theorem chargeUpper (two : ¬G.TwoSolo) (three : ¬G.ThreeCut) (ip : i ∈ G.P)
    (jk : j ∈ G.P.erase i) :
    total G.V (G.charges j) ≤ 59 + G.exceptionCount i := by
  have h : total G.V (G.charges j) ≤ total G.V (fun x => 1 + G.exc i x) :=
    total_le fun _ hx => G.chargeCap two three ip jk hx
  rwa [total_add,total_const,G.n,Nat.mul_one] at h

theorem chargeUpperRich (two : ¬G.TwoSolo) (three : ¬G.ThreeCut) (noRich : G.NoRichArrival)
    (ip : i ∈ G.P) (jk : j ∈ G.P.erase i) (vv : v ∈ G.V)
    (rich : G.Rich v) (low : ¬G.Meets v j) :
    total G.V (G.charges j) + 2 ≤ 59 + G.exceptionCount i := by
  have jp := List.mem_of_mem_erase jk
  have vl := G.inLowSet.mpr ⟨vv,show G.d v j ≤ 14 by unfold Meets at low;omega⟩
  have h : total (G.V.erase v) (G.charges j) ≤ total (G.V.erase v) (fun x => 1 + G.exc i x) :=
    total_le fun _ hx => G.chargeCap two three ip jk (List.mem_of_mem_erase hx)
  have e : G.charges j v = 0 := by
    unfold charges
    rw [ite_eq_right low,noRich j jp v vl rich]
  rw [total_add,total_const,List.length_erase_of_mem vv,G.n] at h
  unfold exceptionCount
  rw [total_erase vv,total_erase vv (G.exc i),G.richExc ip vv rich,e]
  omega

theorem chargeLower (pos : 0 < G.num j) :
    ∃ d ≤ G.num j, G.num j * 17 ≤ 2 * (G.num j - d) * d + total G.V (G.charges j) := by
  obtain ⟨d,dh,m⟩ := mantel G.good (G.richSub j) (G.richNodup j) (by rw [G.numRich];exact pos) j
  have sum : total (G.richSet j) (fun _ => 15) ≤ total (G.richSet j) (fun x =>
      deg G.E (G.richSet j) j x + deg G.E (G.lowSet j) j x) := by
    apply total_le
    intro x hx
    rw [G.richSplit j]
    exact (G.inRichSet.mp hx).2
  rw [total_const,total_add,G.numRich] at sum
  rw [G.numRich] at dh m
  refine ⟨d,dh,?_⟩
  rw [G.chargeSum]
  omega
end Schur.F59

namespace Schur.F59
open Reach DoubleHit
variable (G : F59) {i j x v : Nat}

theorem fiveCost (five : G.num j = 5) : 73 ≤ total G.V (G.charges j) := by
  obtain ⟨d,dh,h⟩ := G.chargeLower (show 0 < G.num j by omega)
  have small : ∀ a : Fin 6, 2*(5-a.val)*a.val ≤ 12 := by decide
  have e : 2*(5-d)*d ≤ 12 := small ⟨d,by omega⟩
  rw [five] at h
  omega

theorem fiveMax (pair : HighPairForbidden) (two : ¬G.TwoSolo) (three : ¬G.ThreeCut)
    (ip : i ∈ G.P) (hi : G.Common i) :
    ∀ j ∈ G.P.erase i, G.num j ≤ 5 := by
  have sz : (G.P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,G.p]
  obtain ⟨a,ak,big⟩ := peak (H:=G.P.erase i) G.num (by omega)
  have nine : G.num a ≤ 9 := by
    have ap := List.mem_of_mem_erase ak
    have ai : a ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ ak)
    apply G.small23 two three ap
    intro b
    have parity := commonEven pair G.good G.p ip ap (Ne.symm ai) (fun v vv => ⟨hi v vv,b v vv⟩)
    rw [G.n] at parity
    contradiction
  have h : G.num a ≤ 5 := by
    apply Classical.byContradiction
    intro bad
    have bound : total (G.P.erase i) G.num ≤ total (G.P.erase i) (fun _ => G.num a) := total_le big
    rw [total_const,sz] at bound
    have upper := G.chargeUpper two three ip ak
    have e := G.excTotal i
    obtain ⟨d,dh,u⟩ := G.chargeLower (by omega : 0 < G.num a)
    have num : ∀ m n : Fin 10, 6 ≤ m.val → n.val ≤ m.val →
        2*(m.val-n.val)*n.val + (59+3*m.val) < m.val*17 := by decide
    have t : 2*(G.num a-d)*d + (59+3*G.num a) < G.num a * 17 :=
      num ⟨G.num a,by omega⟩ ⟨d,by omega⟩ (by simp;omega) dh
    omega
  exact fun j jk => Nat.le_trans (big j jk) h

theorem capTotal (ip : i ∈ G.P) (small : ∀ j ∈ G.P.erase i, G.num j ≤ 5) :
    G.exceptionCount i ≤ 15 := by
  have b := total_le (g:=fun _ => 5) small
  rw [total_const,List.length_erase_of_mem ip,G.p] at b
  have e := G.excTotal i
  omega

/-- If there are at least fourteen exceptional vertices, any rich receiver
must be high in every colour with five high vertices. But then the number
of incidences at the other 58 vertices allows at most 12 other exceptions. -/
theorem noRichLarge (two : ¬G.TwoSolo) (three : ¬G.ThreeCut) (noRich : G.NoRichArrival)
    (ip : i ∈ G.P) (small : ∀ j ∈ G.P.erase i, G.num j ≤ 5)
    (big : 14 ≤ G.exceptionCount i) : ∀ v ∈ G.V, ¬G.Rich v := by
  intro v vv rich
  have u : total (G.P.erase i) G.num ≤ total (G.P.erase i) (fun j => 4 + G.flag v j) := by
    apply total_le
    intro j jk
    have q := small j jk
    by_cases high : G.Meets v j
    · have e : G.flag v j = 1 := ite_eq_left high
      omega
    by_cases five : G.num j = 5
    · have a := G.chargeUpperRich two three noRich ip jk vv rich high
      have h := G.fiveCost five
      have b := G.capTotal ip small
      omega
    omega
  rw [total_add,total_const,List.length_erase_of_mem ip,G.p,← G.sumScore] at u
  change total G.V (G.score (G.P.erase i)) ≤ 3*4 + G.score (G.P.erase i) v at u
  rw [total_erase vv] at u
  have more : total (G.V.erase v) (G.exc i) ≤ total (G.V.erase v) (G.score (G.P.erase i)) :=
    total_le fun x _ => G.excScore i x
  unfold exceptionCount at big
  rw [total_erase vv,G.richExc ip vv rich] at big
  omega

theorem evenCap (ip : i ∈ G.P) (hi : G.Common i) (jk : j ∈ G.P.erase i) (small : G.num j ≤ 5)
    (none : ∀ v ∈ G.V, ¬G.Rich v) : total G.V (fun v => G.d v j) ≤ 14*59 + 4 := by
  have jp := List.mem_of_mem_erase jk
  have ji : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jk)
  have cap : total G.V (fun v => G.d v j) ≤ total G.V (fun v => 14 + G.flag v j) := by
    apply total_le
    intro v vv
    have b := G.cap vv jp
    have ne : G.d v j ≠ 16 := fun e => none v vv ⟨j,jp,e,i,ip,Ne.symm ji,hi v vv⟩
    unfold flag
    split <;> omega
  rw [total_add,total_const,G.n] at cap
  change total G.V (fun v => G.d v j) ≤ 59*14 + G.num j at cap
  obtain ⟨m,h⟩ := handshake (X:=G.V) (a:=bit G.E j) (bit_symm G.good j) (fun _ _ => by simp [bit])
  change total G.V (fun v => G.d v j) = 2*m at h
  omega

theorem twelve (pair : HighPairForbidden) (two : ¬G.TwoSolo) (three : ¬G.ThreeCut)
    (noRich : G.NoRichArrival) (ip : i ∈ G.P) (hi : G.Common i) : G.exceptionCount i ≤ 12 := by
  have small := G.fiveMax pair two three ip hi
  by_cases b : 14 ≤ G.exceptionCount i
  · have none := G.noRichLarge two three noRich ip small b
    have u : total (G.P.erase i) (fun j => total G.V (fun v => G.d v j)) ≤
        total (G.P.erase i) (fun _ => 14*59+4) :=
      total_le fun j jk => G.evenCap ip hi jk (small j jk) none
    rw [total_const,List.length_erase_of_mem ip,G.p,swap_sum] at u
    have l : total G.V (fun v => 42 + G.exc i v) ≤
        total G.V (fun v => total (G.P.erase i) (G.d v)) := by
      apply total_le
      intro v vv
      have s := G.sum vv
      rw [total_erase ip] at s
      have cap := G.cap vv ip
      have le := G.excLe i v
      by_cases e : G.exc i v = 0
      · omega
      have extra : ∃ j ∈ G.P.erase i, G.Meets v j := by
        apply Classical.byContradiction
        intro no
        have a : G.score (G.P.erase i) v = total (G.P.erase i) (fun _ => 0) :=
          total_eq fun j jk => ite_eq_right (show ¬G.Meets v j from fun h => no ⟨j,jk,h⟩)
        simp at a
        exact e (by simp [exc,a])
      obtain ⟨j,jk,m⟩ := extra
      have ji : j ≠ i := fun w => G.good.colors.not_mem_erase (w ▸ jk)
      have ne : G.d v i ≠ 16 := fun h => none v vv ⟨i,ip,h,j,List.mem_of_mem_erase jk,ji,m⟩
      omega
    rw [total_add,total_const,G.n] at l
    change total G.V (fun v => total (G.P.erase i) (G.d v)) ≤ 3*(14*59+4) at u
    unfold exceptionCount at b
    omega
  by_cases existsFive : ∃ j ∈ G.P.erase i, G.num j = 5
  · obtain ⟨j,jk,five⟩ := existsFive
    have u := G.chargeUpper two three ip jk
    have l := G.fiveCost five
    omega
  have u : total (G.P.erase i) G.num ≤ total (G.P.erase i) (fun _ => 4) := by
    apply total_le
    intro j jk
    have n := small j jk
    have e : G.num j ≠ 5 := fun q => existsFive ⟨j,jk,q⟩
    omega
  rw [total_const,List.length_erase_of_mem ip,G.p] at u
  have l := G.excTotal i
  omega
end Schur.F59

namespace Schur.F59
open Reach DoubleHit
variable (G : F59) {i j r x : Nat}

theorem excCommon (ip : i ∈ G.P) (vv : x ∈ G.V) : G.exc i x = 0 ↔ G.Solo x i := by
  refine ⟨G.zeroExc ip vv,?_⟩
  intro h
  have low (c) (hc : c ∈ G.P.erase i) : G.flag x c = 0 := by
    have ne : c ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ hc)
    have u := h.2 c (List.mem_of_mem_erase hc) ne
    simp [flag,u]
  have e : G.score (G.P.erase i) x = total (G.P.erase i) (fun _ => 0) := total_eq low
  simp [exc,e]

theorem exceptionSum (i) :
    total G.V (fun v => total (G.N v i) (G.exc i)) ≤ 16 * G.exceptionCount i := by
  have h : total G.V (fun v => total (G.N v i) (G.exc i)) =
      total G.V (fun v => total G.V (fun x => bit G.E i v x * G.exc i x)) :=
    total_eq fun v vv => Charge.weighted G.good vv i (G.exc i)
  rw [h,swap_sum]
  unfold exceptionCount
  rw [← total_mul]
  apply total_le
  intro x xv
  have q : total G.V (fun v => bit G.E i v x * G.exc i x) =
      G.exc i x * G.d x i := by
    unfold d deg
    rw [← total_mul]
    exact total_eq fun v vv => by rw [bit_symm G.good i v vv x xv,Nat.mul_comm]
  rw [q,Nat.mul_comm]
  have cap : G.d x i ≤ 16 := by
    by_cases jp : i ∈ G.P
    · exact G.cap xv jp
    have e : G.d x i = total G.V (fun _ => 0) := by
      apply total_eq
      intro y yv
      unfold bit
      split
      · rename_i a; exact (jp (a.2 ▸ G.good.uses x xv y yv a.1)).elim
      rfl
    simp [e]
  exact Nat.mul_le_mul_right _ cap

theorem fourNear (ip : i ∈ G.P) (count : G.exceptionCount i ≤ 14) :
    ∃ r ∈ G.V, G.Solo r i ∧ total (G.N r i) (G.exc i) ≤ 4 := by
  apply Classical.byContradiction
  intro bad
  have h : total G.V (fun _ => 5) ≤ total G.V
      (fun v => total (G.N v i) (G.exc i) + 5 * G.exc i v) := by
    apply total_le
    intro v vv
    by_cases e : G.exc i v = 0
    · have b : ¬ total (G.N v i) (G.exc i) ≤ 4 := fun q => bad ⟨v,vv,G.zeroExc ip vv e,q⟩
      omega
    omega
  rw [total_const,G.n,total_add,total_mul] at h
  have b := G.exceptionSum i
  unfold exceptionCount at count b
  omega

def acrossI (i j r : Nat) := total (G.N r i) (fun x => deg G.E (G.N r j) i x)

theorem longRows (ip : i ∈ G.P) (hi : G.Common i) (rv : r ∈ G.V)
    (solo : G.Solo r i) (few : total (G.N r i) (G.exc i) ≤ 5) :
    ∃ j ∈ G.P.erase i, 79 ≤ G.acrossI i j r := by
  let X := G.N r i
  let K := G.P.erase i
  have xl : X.length = 16 := (degree_list G.good i r rv).symm.trans solo.1
  have p : K.length = 3 := by unfold K;rw [List.length_erase_of_mem ip,G.p]
  have one (x) (hx : x ∈ X) :
      15 ≤ total K (fun j => deg G.E (G.N r j) i x) + G.exc i x := by
    have xv := ((nbr_mem G.good).mp hx).1
    have n : (G.N x i).length = G.d x i := (degree_list G.good i x xv).symm
    have q : total K (fun j => deg G.E (G.N r j) i x) =
        total K (fun j => deg G.E (G.N x i) j r) :=
      total_eq fun j _ => Charge.interchange G.good rv xv j i
    have s : total K (fun j => deg G.E (G.N x i) j r) = (G.N x i).length - 1 :=
      sum_degrees (G.good.neighbors xv i) r (G.rev rv hx)
    rw [q,s,n]
    have low : 15 ≤ G.d x i := hi x xv
    by_cases e : G.exc i x = 0
    · rw [(G.zeroExc ip xv e).1];omega
    omega
  have a : total X (fun _ => 15) ≤
      total X (fun x => total K (fun j => deg G.E (G.N r j) i x) + G.exc i x) := total_le one
  rw [total_const,xl,total_add,swap_sum] at a
  apply Classical.byContradiction
  intro bad
  have u : total K (fun j => total X (fun x => deg G.E (G.N r j) i x)) ≤
      total K (fun _ => 78) := by
    apply total_le
    intro j jk
    have b : ¬79 ≤ total X (fun x => deg G.E (G.N r j) i x) := fun v => bad ⟨j,jk,v⟩
    omega
  rw [total_const,p] at u
  change total X (G.exc i) ≤ 5 at few
  omega

def NearCommon : Prop := ∃ i ∈ G.P, G.Common i ∧ G.exceptionCount i ≤ 12 ∧
    ∃ r ∈ G.V, G.Solo r i ∧ total (G.N r i) (G.exc i) ≤ 4 ∧
      ∃ j ∈ G.P.erase i, 79 ≤ G.acrossI i j r

theorem nearCommon23 (pair : HighPairForbidden) (two : ¬G.TwoSolo) (three : ¬G.ThreeCut)
    (noRich : G.NoRichArrival) : G.NearCommon := by
  obtain ⟨i,ip,h⟩ := G.common23 two three
  have t := G.twelve pair two three noRich ip h
  obtain ⟨r,rv,s,f⟩ := G.fourNear ip (by omega : G.exceptionCount i ≤ 14)
  exact ⟨i,ip,h,t,r,rv,s,f,G.longRows ip h rv s (Nat.le_trans f (by decide))⟩

theorem alternative23 (pair : HighPairForbidden)
    (s : ¬G.CrossAt 16 G.Rich) (x : ¬G.CrossAt 15 G.Rich) :
    G.NearCommon ∨ G.TwoSolo ∨ G.ThreeCut := by
  by_cases h : G.TwoSolo
  · exact Or.inr (Or.inl h)
  by_cases t : G.ThreeCut
  · exact Or.inr (Or.inr t)
  exact Or.inl (G.nearCommon23 pair h t (G.noRichOfCuts s x))
end Schur.F59

namespace Schur
theorem fromTwoThree (pair : HighPairForbidden)
    (s : ∀ G : F59, ¬G.CrossAt 16 G.Rich) (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (localGrid : ∀ G : F59, ¬G.NearCommon)
    (two : ∀ G : F59, ¬G.TwoSolo) (threeCut : ∀ G : F59, ¬G.ThreeCut) :
    Bound 4 58 := by
  have bad (G : F59) : False :=
    localGrid G (G.nearCommon23 pair (two G) (threeCut G) (G.noRichOfCuts (s G) (x G)))
  intro E V P g n
  exact fromThreshold59 pair (fun G _ => bad G) (fun G _ => bad G) g n
end Schur
