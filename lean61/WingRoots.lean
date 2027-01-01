import WingAlign
import MeetFive

/-! Geometry before using any degree hypothesis away from the two
centres. A is the 1-neighbourhood of z, B the 0-neighbourhood of
r ∈ A. Their intersection is a 0-star inside A and a 1-star in B. -/
namespace Schur.Wing
open DoubleHit PentStar
variable {E : Edges} {V : List Nat} {z r x t u d : Nat} {f g w : Nat → Nat}

abbrev leftArm (E : Edges) (V : List Nat) (z : Nat) := nbr E V z 1
abbrev rightArm (E : Edges) (V : List Nat) (r : Nat) := nbr E V r 0

structure Roots (E : Edges) (V : List Nat) (z r : Nat) : Prop where
  good : Good E V colours
  centre : z ∈ V
  row : r ∈ leftArm E V z
  leftLen : (leftArm E V z).length = 16
  rightLen : (rightArm E V r).length = 16

structure Canvas (E : Edges) (V : List Nat) (z r : Nat) (q : Window) (w : Nat → Nat)
    : Prop extends Roots E V z r where
  at0 : w 0 = r
  at27 : w 27 = z
  left : Tile E (leftArm E V z) false q.t w
  right : Tile E (rightArm E V r) true q.x (fun i => w (q.vertex true i))
  out : ∀ i, 16≤i → i<27 → w i ∉ leftArm E V z
  turn : q.turn ∈ rotations q.t q.x

def fill (f g : Nat → Nat) (z a : Nat) :=
  if a<16 then f a else if a=27 then z else if a=16 then g 0 else g (a-11)

theorem fillLeft (a : Nat) (h : a<16) : fill f g z a = f a := ite_eq_left h

def back (a : Nat) := if a=16 then 0 else a-11

theorem backInfo (q : Window) {a : Nat} (l : 16≤a) (h : a<27) :
    back a < 16 ∧ (back a = 0 ∨ 5 < back a) ∧ q.vertex true (back a) = a := by
  simp only [back,Window.vertex,ite_true]
  split
  · subst a;simp
  rw [ite_eq_right (by omega : a-11≠0),ite_eq_right (by omega : ¬a-11≤5)]
  omega

theorem fillRight (c : ∀ i, 1≤i → i≤5 → g i = f ((i-1+d)%5+1))
    (a : Nat) (h : a<16) :
    fill f g z ((Window.mk t u d).vertex true a) = g a := by
  by_cases s : a=0
  · subst a;rfl
  by_cases l : a≤5
  · simp only [Window.vertex,ite_true,ite_eq_right s,ite_eq_left l]
    rw [fillLeft _ (by omega),←c _ (by omega) l]
  simp only [Window.vertex,ite_true,ite_eq_right s,ite_eq_right l,fill]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]

namespace Roots
variable (p : Roots E V z r)
include p

theorem rowMem : r ∈ V := ((nbr_mem p.good).mp p.row).1

theorem leftGood : Good E (leftArm E V z) (colours.erase 1) :=
  p.good.neighbors p.centre 1

theorem rightGood : Good E (rightArm E V r) (colours.erase 0) :=
  p.good.neighbors p.rowMem 0

theorem centreOut : z ∉ rightArm E V r := by
  intro h
  have a := ((nbr_mem p.good).mp h).2.2
  have b := ((nbr_mem p.good).mp p.row).2.2
  have := p.good.symm z p.centre r p.rowMem
  omega

theorem common :
    ∃ h ∈ rightArm E V r, ∀ a ∈ rightArm E V r,
      a ∈ leftArm E V z ↔ a ≠ h ∧ E h a = 1 := by
  let A := leftArm E V z
  let B := rightArm E V r
  let S := hit E 0 r A
  have len : S.length = 5 := hit_len.trans (Clebsch.regular p.leftGood
    (by decide) p.leftLen p.row (by decide : 0 ∈ colours.erase 1))
  have sv : S ⊆ B := overlap p.good A (vertices p.good z 1) 0
  have clean : TwoAcross.Clean E S 1 := fun a ha b hb =>
    short p.good p.centre 1 a (mem_hit.mp ha).1 b (mem_hit.mp hb).1
  obtain ⟨h,hb,_,perm⟩ := occurs p.rightGood (by decide) p.rightLen
    (by decide : 1 ∈ colours.erase 0) (List.filter_sublist.nodup p.leftGood.vertices)
    sv clean len
  refine ⟨h,hb,?_⟩
  intro a ab
  have eq : a ∈ S ↔ a ∈ A := by
    obtain ⟨_,ne,c⟩ := (nbr_mem p.good).mp ab
    simp [S,Ne.symm ne,c]
  have pe : a ∈ S ↔ a ∈ nbr E B h 1 := perm.mem_iff
  rw [←eq,pe,nbr_mem p.rightGood]
  simp [ab]

theorem prepare :
    ∃ q w, Canvas E V z r q w := by
  obtain ⟨h,hb,common⟩ := p.common
  obtain ⟨t,f,a,root⟩ := draw (s:=false) p.leftGood p.leftLen p.row
  obtain ⟨u,g,b,star⟩ := draw (s:=true) p.rightGood p.rightLen hb
  have matchRim (i : Fin 5) : ∃ j : Fin 5, g (i.val+1) = f (j.val+1) := by
    have gb := b.member (i.val+1) (by omega)
    have ga : g (i.val+1) ∈ leftArm E V z := by
      apply (common _ gb).mpr
      rw [←star]
      exact ⟨b.inj _ _ (by omega) (by decide) (by omega),
        (b.atRoot (by omega) (by omega)).mpr (by omega)⟩
    obtain ⟨j,hj,e⟩ := a.covers p.leftLen ga
    obtain ⟨_,ne,col⟩ := (nbr_mem p.good).mp gb
    rw [←e,←root] at ne col
    have j0 : 1≤j := by
      by_cases z0 : j=0
      · exact False.elim (ne (congrArg f z0))
      omega
    have j5 := (a.atRoot j0 hj).mp col
    exact ⟨⟨j-1,by omega⟩,by simpa [show j-1+1=j by omega] using e.symm⟩
  obtain ⟨d,hd,f',g',a',b',rf,rg,align⟩ := joinRims a b matchRim
  let q : Window := ⟨t,u,d⟩
  let w := fill f' g' z
  have rightAt (i) (hi : i<16) : w (q.vertex true i) = g' i := fillRight align i hi
  refine ⟨q,w,p,(fillLeft 0 (by decide)).trans (rf.trans root),rfl,
    ⟨a'.chart,?_,?_,?_⟩,⟨b'.chart,?_,?_,?_⟩,?_,hd⟩
  · intro i hi
    rw [show w i = f' i from fillLeft i hi]
    exact a'.member i hi
  · intro i j hi hj ne
    rw [show w i = f' i from fillLeft i hi,show w j = f' j from fillLeft j hj]
    exact a'.inj i j hi hj ne
  · intro i j hi hj ne
    rw [show w i = f' i from fillLeft i hi,show w j = f' j from fillLeft j hj]
    exact a'.col i j hi hj ne
  · intro i hi
    rw [rightAt i hi]
    exact b'.member i hi
  · intro i j hi hj ne
    rw [rightAt i hi,rightAt j hj]
    exact b'.inj i j hi hj ne
  · intro i j hi hj ne
    rw [rightAt i hi,rightAt j hj]
    exact b'.col i j hi hj ne
  intro i il ih
  obtain ⟨small,far,atI⟩ := backInfo q il ih
  rw [←atI,rightAt _ small,common _ (b'.member _ small),←star,←rg]
  rintro ⟨ne,e⟩
  rcases far with eq|big
  · exact ne (congrArg g' eq)
  have := (b'.atRoot (by omega : 1≤back i) small).mp e
  omega

end Roots
end Schur.Wing
