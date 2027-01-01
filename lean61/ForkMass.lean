import ForkClear
import EightFlow

/-! Two classes of at least eleven single-high vertices force a centre
whose two high neighbourhoods contain at least thirteen single-high
vertices. No classification of three-colourings is used for this step. -/
namespace Schur.F59
open TwoAcross Reach DoubleHit
variable {G : F59} {i j k l x : Nat} {A : List Nat}

def incidence (G : F59) (i j : Nat) (A : List Nat) (x : Nat) : Nat :=
  deg G.E A i x + deg G.E A j x

theorem Sides.internal (t : G.Sides i j) (kp : k ∈ G.P) (ik : i ≠ k) (jk : j ≠ k)
    (cl : Clean G.E (G.lowSet j) k) (xa : x ∈ G.lowSet j) :
    G.incidence i j (G.lowSet j) x ≤ 10 := by
  have a := Dense.smallAt G.good G.p t.ip kp ik (G.lowNodup j) (G.lowSub j) cl xa
  have b := Dense.smallAt G.good G.p t.jp kp jk (G.lowNodup j) (G.lowSub j) cl xa
  unfold incidence
  omega

theorem Sides.external (t : G.Sides i j) (xa : x ∈ G.lowSet j) :
    G.incidence i j (G.lowSet i) x = 0 := by
  have xv := G.lowSub j xa
  have s := G.lowFork t.either xa
  have low := (G.inLowSet.mp xa).2
  by_cases h : 0 < deg G.E (G.lowSet i) i x
  · obtain ⟨y,hy,xy,e⟩ := deg_pos h
    obtain ⟨yv,yi⟩ := G.inLowSet.mp hy
    have hi : 15 ≤ G.d y i := t.full x xv i t.ip s.1 y
      ((nbr_mem G.good).mpr ⟨yv,Ne.symm xy,e⟩)
    omega
  by_cases q : 0 < deg G.E (G.lowSet i) j x
  · obtain ⟨y,hy,xy,e⟩ := deg_pos q
    have yv := G.lowSub i hy
    have hi : 15 ≤ G.d x j := t.full y yv j t.jp (G.lowFork t.swap.either hy).1 x
      ((nbr_mem G.good).mpr ⟨xv,xy,(G.good.symm y yv x xv).trans e⟩)
    omega
  unfold incidence
  omega

theorem Sides.incidenceTotal (t : G.Sides i j) :
    total G.V (G.incidence i j (G.lowSet j)) = (G.lowSet j).length * 30 := by
  unfold incidence
  rw [total_add,cross_sum G.good (List.Subset.refl _) (G.lowSub j),
    cross_sum G.good (List.Subset.refl _) (G.lowSub j),← total_add,← total_const]
  apply total_eq
  intro x hx
  have a := G.lowFork t.either hx
  change G.d x i + G.d x j = 30
  rw [a.1,a.2 _ t.jp (Ne.symm t.ij)]

def reserve (G : F59) (i j : Nat) (x : Nat) :=
  12 - G.incidence i j (G.lowSet j) x

theorem Sides.reserveTwo (t : G.Sides i j) (kp : k ∈ G.P) (ik : i ≠ k) (jk : j ≠ k)
    (cl : Clean G.E (G.lowSet j) k) :
    (G.lowSet j).length * 2 ≤ total (G.lowSet j) (G.reserve i j) := by
  rw [← total_const]
  apply total_le
  intro x hx
  have := t.internal kp ik jk cl hx
  unfold reserve
  omega

theorem Sides.reserveEleven (t : G.Sides i j) (kp : k ∈ G.P) (lp : l ∈ G.P)
    (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (cl : Clean G.E (G.lowSet j) k) (n : (G.lowSet j).length = 11) :
    28 ≤ total (G.lowSet j) (G.reserve i j) := by
  let A := G.lowSet j
  let p := fun v => decide (deg G.E A l v = 0)
  let H := A.filter p
  let L := A.filter (fun v => !p v)
  have hs : H ⊆ A := List.filter_sublist.subset
  have ls : L ⊆ A := List.filter_sublist.subset
  have clean : Clean G.E H l := by
    intro u h v hv ne e
    have z : deg G.E A l u = 0 := (mem_avoid.mp h).2
    exact zeroBit z (hs hv) ne e
  have smallH : H.length ≤ 5 :=
    small G.good G.p kp lp kl (List.filter_sublist.nodup (G.lowNodup j))
      (fun _ h => G.lowSub j (hs h)) (fun _ a _ b => cl _ (hs a) _ (hs b)) clean
  have boundH : H.length * 2 ≤ total H (G.reserve i j) := by
    rw [← total_const]
    apply total_le
    intro v hv
    have := t.internal kp ik jk cl (hs hv)
    unfold reserve
    omega
  have boundL : L.length * 3 ≤ total L (G.reserve i j) := by
    rw [← total_const]
    apply total_le
    intro v hv
    have pos : 0 < deg G.E A l v := by
      have h := (List.mem_filter.mp hv).2
      simp [p] at h
      omega
    have all := sum_degrees (trim G.good (G.lowNodup j) (fun _ h => G.lowSub j h) cl)
      v (ls hv)
    have i' : i ∈ G.P.erase k := (List.mem_erase_of_ne ik).mpr t.ip
    have j' : j ∈ (G.P.erase k).erase i := (List.mem_erase_of_ne (Ne.symm t.ij)).mpr
      ((List.mem_erase_of_ne jk).mpr t.jp)
    have l' : l ∈ ((G.P.erase k).erase i).erase j :=
      (List.mem_erase_of_ne (Ne.symm jl)).mpr ((List.mem_erase_of_ne (Ne.symm il)).mpr
        ((List.mem_erase_of_ne (Ne.symm kl)).mpr lp))
    rw [total_erase i', total_erase j', total_erase l',n] at all
    unfold reserve incidence
    dsimp [A] at pos
    omega
  have len : H.length + L.length = 11 := (splitLen A p).trans n
  have eq : total H (G.reserve i j) + total L (G.reserve i j) =
      total (G.lowSet j) (G.reserve i j) := splitSum A p _
  omega

def loadBoth (G : F59) (i j : Nat) (x : Nat) :=
  G.incidence i j (G.lowSet j) x + G.incidence j i (G.lowSet i) x

theorem Sides.mass (t : G.Sides i j) (kp : k ∈ G.P) (lp : l ∈ G.P)
    (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ca : Clean G.E (G.lowSet j) k) (cb : Clean G.E (G.lowSet i) k)
    (na : 11 ≤ (G.lowSet j).length) (nb : 11 ≤ (G.lowSet i).length) :
    ∃ x ∈ G.V, G.Meets x i ∧ G.Meets x j ∧ 13 ≤ G.loadBoth i j x := by
  apply Classical.byContradiction
  intro denied
  let pay := fun i j x => if !decide (G.Meets x j) then G.reserve i j x else 0
  have correct (i j) : total G.V (pay i j) = total (G.lowSet j) (G.reserve i j) :=
    (filteredTotal G.V (fun v => !decide (G.Meets v j)) (G.reserve i j)).symm
  have bound : total G.V (fun x => G.loadBoth i j x + pay i j x + pay j i x) ≤
      total G.V (fun _ => 12) := by
    apply total_le
    intro x hx
    by_cases h : G.Meets x i
    · by_cases q : G.Meets x j
      · have a : G.loadBoth i j x < 13 := by
          apply Nat.lt_of_not_ge
          intro ge
          exact denied ⟨x,hx,h,q,ge⟩
        simpa [pay,q,h] using (Nat.le_of_lt_succ a)
      have ax : x ∈ G.lowSet j := List.mem_filter.mpr ⟨hx,by simp [q]⟩
      have z := t.external ax
      have a := t.internal kp ik jk ca ax
      have b : G.incidence j i (G.lowSet i) x = 0 := by
        unfold incidence at *
        omega
      simp [loadBoth,pay,h,q,b,reserve]
      omega
    have ax : x ∈ G.lowSet i := List.mem_filter.mpr ⟨hx,by simp [h]⟩
    have q : G.Meets x j := by
      change 15 ≤ G.d x j
      rw [(G.lowFork t.swap.either ax).1]
      decide
    have z := t.swap.external ax
    have a := t.swap.internal kp jk ik cb ax
    have b : G.incidence i j (G.lowSet j) x = 0 := by
      unfold incidence at *
      omega
    simp [loadBoth,pay,h,q,b,reserve]
    omega
  unfold loadBoth at bound
  rw [total_add,total_add,total_add,t.incidenceTotal,t.swap.incidenceTotal,
    correct,correct,total_const,G.n] at bound
  have r := t.reserveTwo kp ik jk ca
  have s := t.swap.reserveTwo kp jk ik cb
  have n : (G.lowSet j).length = 11 := by omega
  have := t.reserveEleven kp lp ik jk il jl kl ca n
  omega

theorem Sides.heavy (t : G.Sides i j)
    (na : 11 ≤ (G.lowSet j).length) (nb : 11 ≤ (G.lowSet i).length) :
    ∃ k ∈ G.P, i ≠ k ∧ j ≠ k ∧ Clean G.E (G.lowSet j) k ∧
      Clean G.E (G.lowSet i) k ∧
      ∃ x ∈ G.V, G.Meets x i ∧ G.Meets x j ∧ 13 ≤ G.loadBoth i j x := by
  obtain ⟨k,l,p⟩ := G.chosenTriple t.ip t.jp (Ne.symm t.ij)
  have kp := List.mem_of_mem_erase p.jp
  have lp := List.mem_of_mem_erase p.kp
  have cut : Cut G.E G.V G.P (G.lowSet j) (G.lowSet i) k l := by
    refine ⟨G.good,G.p,kp,lp,p.jk,fun _ h => G.lowSub j h,fun _ h => G.lowSub i h,
      G.lowNodup j,G.lowNodup i,na,nb,?_,?_⟩
    · intro a ha b hb eq
      subst b
      have := (G.inLowSet.mp hb).2
      have := (G.lowFork t.either ha).1
      omega
    intro a ha b hb
    have low := (G.inLowSet.mp hb).2
    have ai := (G.lowFork t.either ha).1
    have ab : a ≠ b := by intro eq;subst b;omega
    have z := t.external ha
    unfold incidence at z
    rcases p.covers _ (G.good.uses a (G.lowSub j ha) b (G.lowSub i hb) ab) with e|e|e|e
    · exact (zeroBit (by omega : deg G.E (G.lowSet i) i a = 0) hb ab e).elim
    · exact (zeroBit (by omega : deg G.E (G.lowSet i) j a = 0) hb ab e).elim
    · exact Or.inl e
    exact Or.inr e
  rcases omitted cut with h|h
  · exact ⟨k,kp,p.rotate.ci,p.ij,h.1,h.2,
      t.mass kp lp p.rotate.ci p.ij p.rotate.rotate.ci p.ik p.jk h.1 h.2 na nb⟩
  exact ⟨l,lp,p.rotate.rotate.ci,p.ik,h.1,h.2,
    t.mass lp kp p.rotate.rotate.ci p.ik p.rotate.ci p.ij (Ne.symm p.jk) h.1 h.2 na nb⟩

end Schur.F59
