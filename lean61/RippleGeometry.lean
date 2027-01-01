import RippleNames
import RippleStep

/-! Transport of the count between the actual common neighbours
and the five indices in the chart. Either direction is a candidate
pair because both of the initial centres are marked. -/
namespace Schur.Ripple
open Wing Span Fan PentStar Axis DoubleHit
variable {E : Edges} {V : List Nat} {z r a b i j k m : Nat}
  {q : Window} {w : Nat → Nat}

theorem roots (g : Good E V colours) (e : EdgePair E V colours z r 1 0) :
    Roots E V z r :=
  ⟨g,e.zv,e.ra,(degree_list g _ _ e.zv).symm.trans e.zd,
    (degree_list g _ _ (vertices g _ _ e.ra)).symm.trans e.rd⟩

variable (c : Canvas E V z r q w)
include c

theorem corresponding (s : Bool) (ha : a<16) :
    (fiber (tag E V colours 1 0 ∘ w) 1 (q.five s a 0)).length =
    tally E V colours (origin z r s) (w (q.vertex s a)) (omitColour s) (useColour s 0) := by
  let f := tag E V colours 1 0
  have t : f = tag E V colours (omitColour s) (useColour s 0) := by
    cases s
    · rfl
    exact swap E V colours 0 1
  unfold tally
  rw [←t]
  have v := ((c.fives s ha 0).filter (fun x => f x == 1)).length_eq
  rw [List.filter_map,List.length_map] at v
  exact v

theorem giveLower (e : EdgePair E V colours z r 1 0) (low : Lower E V colours m)
    (s : Bool) (ha : a<16) (same : tag E V colours 1 0 (w (q.vertex s a)) = 1) :
    m ≤ (fiber (tag E V colours 1 0 ∘ w) 1 (q.five s a 0)).length := by
  rw [corresponding c s ha]
  obtain ⟨mark,one,zero⟩ := tagged.mp same
  have v := (c.line s).member a ha
  apply low
  cases s
  · exact ⟨⟨c.centre,by decide,by decide,by decide,e.zd,v,zero⟩,e.atZ,mark,one,zero⟩
  exact ⟨⟨c.rowMem,by decide,by decide,by decide,e.rd,v,one⟩,e.atR.1,mark,zero,one⟩

theorem giveUpper (small : tally E V colours z r 1 0 ≤ m) :
    (fiber (tag E V colours 1 0 ∘ w) 1 (meet q 0)).length ≤ m := by
  change (fiber _ 1 (q.five false 0 0)).length ≤ m
  rw [corresponding c false (by decide : 0<16)]
  change tally E V colours z (w 0) 1 0 ≤ m
  rw [c.at0]
  exact small

theorem inbound (avoid : ¬Drop E V colours) (s : Bool) (ha : a<16)
    (hb : b<4) (ne : b≠omitColour s) :
    enough E V w (q.vertex s a) (omitColour s) ∨ enough E V w (q.vertex s a) b := by
  have h := c.centreOf s
  have full := (degree_list c.good (omitColour s) _ h).trans (c.groupSize s)
  exact receive avoid h (by cases s <;> decide) full ((c.line s).member _ ha)
    (List.mem_range.mpr hb) ne

theorem outward (n : V.length=61) (avoid : ¬Drop E V colours)
    (a b i d e f : Nat) (ha : a<27) (hb : b<27) (ne : a≠b)
    (hi : i<4) (hd : d<4) (he : e<4) (hf : f<4)
    (id' : i≠d) (ie : i≠e) (de : d≠e) (if' : i≠f) (eq : onBoard E w a b=i)
    (d' : ¬enough E V w a d) (e' : ¬enough E V w a e)
    (s : ¬enough E V w b i) : enough E V w b f := by
  have av := c.member (Nat.lt_succ_of_lt ha)
  have ip : i ∈ colours := List.mem_range.mpr hi
  have high := forced c.good (by decide) n av (List.mem_range.mpr hd) (List.mem_range.mpr he)
    de d' e' ip id' ie
  have nbrs : w b ∈ nbr E V (w a) i := (nbr_mem c.good).mpr
    ⟨c.member (Nat.lt_succ_of_lt hb),c.separate (by omega) (by omega) (Ne.symm ne),eq⟩
  exact (receive avoid av ip high nbrs (List.mem_range.mpr hf) (Ne.symm if')).resolve_left s

theorem fromBorder (n : V.length=61)
    (l : 16≤a) (ha : a<27) (hj : j=2 ∨ j=3) (hk : k=0 ∨ k=j)
    (low : ¬enough E V w a 1) (other : ¬enough E V w a (5-j))
    (col : onBoard E w 27 a=k) :
    (fiber (onBoard E w a) k (List.range 16)).length = 5 := by
  apply c.rowWidth l ha (by omega) (by omega) _ col
  exact forced c.good (by decide) n (c.member (Nat.lt_succ_of_lt ha))
    (by decide : 1 ∈ colours) (List.mem_range.mpr (by omega : 5-j<4)) (by omega)
    low other (List.mem_range.mpr (by omega)) (by omega) (by omega)

theorem sideWidth (n : V.length=61) (l : 1≤a) (ha : a<16)
    (hb : b<4) (ne : b≠0) (hi : i<4) (ib : i≠b) (small : ¬enough E V w a i)
    (col : onBoard E w 0 a=b) :
    3 ≤ (fiber (fun t => onBoard E w a (q.vertex true t)) b (List.range 16)).length := by
  have xv := c.member (by omega : a<28)
  have outside : w a ∉ rightArm E V r := by
    intro inside
    have t := ((nbr_mem c.good).mp inside).2.2
    rw [←c.at0] at t
    exact ne (col.symm.trans t)
  have e : ((List.range 16).map (q.vertex true) |>.map w).Perm (rightArm E V r) := by
    rw [List.map_map];exact c.names true
  have d := mapDeg (E:=E) (i:=b) e outside
  unfold fiber at d ⊢
  rw [List.filter_map,List.length_map] at d
  apply Nat.le_trans _ (Nat.le_of_eq d.symm)
  have rx : w a ∈ nbr E V r b := by
    rw [←c.at0]
    exact (nbr_mem c.good).mpr ⟨xv,c.separate (by omega) (by decide) (by omega),col⟩
  have bp : b ∈ colours := List.mem_range.mpr hb
  have d₁ := Charge.threeDegree (c.good.neighbors xv b)
    (by rw [List.length_erase_of_mem bp];decide)
    ((List.mem_erase_of_ne (Ne.symm ne)).mpr (by decide : 0 ∈ colours))
    (Charge.reverseNbr c.good c.rowMem rx)
  have db := pairLower c.good (by decide) xv (List.mem_range.mpr hi) bp ib
  unfold enough at small
  have t := degree_list c.good b _ xv
  unfold rightArm
  rw [Charge.interchange c.good c.rowMem xv]
  unfold nbr at *
  omega

end Schur.Ripple
