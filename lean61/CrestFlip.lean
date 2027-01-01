import CrestInput
import WingRoots
import SpanNames

/-! The two full colours at the lower end may be interchanged before
choosing the coordinates on the first chart. -/
namespace Schur.Crest
open Wing Span
variable {E : Edges} {V P : List Nat} {z r i j k a b : Nat}

def turned (E : Edges) : Edges := fun x y => exchange (E x y)

@[simp] theorem twice (a) : exchange (exchange a)=a := by
  unfold exchange
  repeat' first | split | omega

@[simp] theorem restore (E) : turned (turned E) = E := by
  funext x y
  exact twice _

theorem back (p : exchange a=exchange b) : a=b := by
  simpa only [twice] using congrArg exchange p

theorem turnGood (g : Good E V colours) : Good (turned E) V colours := by
  refine ⟨g.vertices,g.colors,fun x hx y hy => congrArg exchange (g.symm x hx y hy),?_,?_⟩
  · intro x hx y hy ne
    have := List.mem_range.mp (g.uses _ hx _ hy ne)
    apply List.mem_range.mpr
    unfold turned exchange
    split <;> first | decide | split <;> omega
  intro x hx y hy w hw xy xw yw h eq
  exact g.triangle x hx y hy w hw xy xw yw (back h) (back eq)

theorem turnNbr (E V a i) : nbr (turned E) V a (exchange i) = nbr E V a i := by
  have e : (fun x => turned E a x == exchange i) = (fun x => E a x == i) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,turned]
    exact ⟨back,congrArg exchange⟩
  simp only [nbr,fiber,e]

theorem sameLeft (E V a) : leftArm (turned E) V a = leftArm E V a :=
  turnNbr E V a 1

theorem otherRight (E V a) : rightArm (turned E) V a = nbr E V a 2 :=
  turnNbr E V a 2

structure Base (E : Edges) (V : List Nat) (z r : Nat) : Prop where
  side : Roots E V z r
  other : Roots (turned E) V z r
  enough : 14 ≤ (leftArm E V r).length

theorem Base.turn (s : Base E V z r) : Base (turned E) V z r := by
  refine ⟨s.other,?_,?_⟩
  · rw [restore];exact s.side
  rw [sameLeft];exact s.enough

theorem chooseOrder (g : Good E V P) (p : P.length=4)
    (jp : j∈P) (ip : i∈P) (kp : k∈P) (ji : j≠i) (jk : j≠k) (ik : i≠k) :
    ∃ l, Order P j i l k := by
  have u := (List.mem_erase_of_ne (Ne.symm ji)).mpr ip
  have v := (List.mem_erase_of_ne (Ne.symm jk)).mpr kp
  have w := (List.mem_erase_of_ne (Ne.symm ik)).mpr v
  have n : (((P.erase j).erase i).erase k).length=1 := by
    rw [List.length_erase_of_mem w,List.length_erase_of_mem u,List.length_erase_of_mem jp,p]
  obtain ⟨l,h⟩ := List.length_pos_iff_exists_mem.mp
    (show 0<(((P.erase j).erase i).erase k).length by omega)
  have a := List.mem_of_mem_erase h
  exact ⟨l,u,List.mem_of_mem_erase a,v,fun eq =>
    (g.colors.erase j).not_mem_erase (eq.symm ▸ a),ik,
    fun eq => ((g.colors.erase j).erase i).not_mem_erase (eq ▸ h)⟩

theorem normalize (g : Good E V P) (p : P.length=4)
    (zv : z∈V) (jp : j∈P) (rz : r∈nbr E V z j)
    (hz : deg E V j z=16) (hr : 14 ≤ deg E V j r)
    (ip : i∈P) (kp : k∈P) (ji : j≠i) (jk : j≠k) (ik : i≠k)
    (hi : deg E V i r=16) (hk : deg E V k r=16) :
    ∃ F, Base F V z r := by
  obtain ⟨l,o⟩ := chooseOrder g p jp ip kp ji jk ik
  obtain ⟨di,dj,_,dk⟩ := o.dyes g.colors
  let F := changed E j i k
  have a : Good F V colours := o.good g p jp
  obtain ⟨rv,ne,e⟩ := (nbr_mem g).mp rz
  have row : r∈leftArm F V z :=
    (nbr_mem a).mpr ⟨rv,ne,(o.link g p jp jp dj zv rv (Ne.symm ne)).mpr e⟩
  have sz : (leftArm F V z).length=16 := by
    rw [leftArm,nbr,←degree_list a _ _ zv,sameDegree g a zv (fun y => o.link (b:=y) g p jp jp dj zv),hz]
  have sx : (rightArm F V r).length=16 := by
    rw [rightArm,nbr,←degree_list a _ _ rv,sameDegree g a rv (fun y => o.link (b:=y) g p jp ip di rv),hi]
  have sy : (rightArm (turned F) V r).length=16 := by
    rw [otherRight,nbr,←degree_list a _ _ rv,sameDegree g a rv (fun y => o.link (b:=y) g p jp kp dk rv),hk]
  refine ⟨F,⟨a,zv,row,sz,sx⟩,⟨turnGood a,zv,?_,?_,sy⟩,?_⟩
  · rw [sameLeft];exact row
  · rw [sameLeft];exact sz
  rw [leftArm,nbr,←degree_list a _ _ rv,sameDegree g a rv (fun y => o.link (b:=y) g p jp jp dj rv)]
  exact hr

end Schur.Crest
