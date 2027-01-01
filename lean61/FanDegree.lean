import SpanNames

/-! Degree logic at order 61. A marked vertex has two low colours
and therefore exactly two colours of degree 16. -/
namespace Schur.Fan
open Wing Span PentStar DoubleHit
variable {E F : Edges} {V P : List Nat} {z r a b x i j k l : Nat}

def Mark (E : Edges) (V P : List Nat) (x : Nat) :=
  ∃ d ∈ P, ∃ e ∈ P, d≠e ∧ ¬15 ≤ deg E V d x ∧ ¬15 ≤ deg E V e x

structure Mix (E : Edges) (V P : List Nat) (z r j i : Nat) : Prop where
  zv : z ∈ V
  jp : j ∈ P
  ip : i ∈ P
  ij : i≠j
  zd : deg E V j z=16
  ra : r ∈ nbr E V z j
  rd : deg E V i r=16

def SomeMix (E : Edges) (V P : List Nat) := ∃ z r j i, Mix E V P z r j i

def Hit (E : Edges) (V P : List Nat) (z r j i : Nat) :=
  (∃ x ∈ nbr E V z j, x ≠ r ∧ Mark E V P x ∧ deg E V j x=16 ∧ deg E V (E r x) x=16) ∨
  (∃ x ∈ nbr E V r i, Mark E V P x ∧ deg E V i x=16 ∧ ¬15≤deg E V j x)

def Pair (E : Edges) (V P : List Nat) :=
  ∃ z ∈ V, ∃ j ∈ P, ∃ r ∈ nbr E V z j, Mark E V P z ∧ Mark E V P r ∧
    deg E V j z=16 ∧ deg E V j r=16

theorem forced (g : Good E V P) (p : P.length=4) (n : V.length=61)
    (xv : x ∈ V) (ap : a ∈ P) (bp : b ∈ P) (ab : a≠b)
    (al : ¬15≤deg E V a x) (bl : ¬15≤deg E V b x)
    (ip : i ∈ P) (ia : i≠a) (ib : i≠b) : deg E V i x=16 := by
  have sb := (List.mem_erase_of_ne (Ne.symm ab)).mpr bp
  have si := (List.mem_erase_of_ne ib).mpr ((List.mem_erase_of_ne ia).mpr ip)
  have sum := sum_degrees g _ xv
  rw [total_erase ap,total_erase sb,total_erase si,n] at sum
  let L := ((P.erase a).erase b).erase i
  have cap : total L (fun k => deg E V k x) ≤ total L (fun _ => 16) :=
    total_le fun _ kp => deg_le16 g p
      (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase kp))) xv
  unfold L at cap
  rw [total_const,List.length_erase_of_mem si,List.length_erase_of_mem sb,
    List.length_erase_of_mem ap,p] at cap
  have := deg_le16 g p ip xv
  omega

theorem Mark.another (h : Mark E V P x) (g : Good E V P) (p : P.length=4)
    (n : V.length=61) (xv : x ∈ V) (j : Nat) :
    ∃ i ∈ P, i≠j ∧ deg E V i x=16 := by
  obtain ⟨a,ap,b,bp,ab,al,bl⟩ := h
  have sb := (List.mem_erase_of_ne (Ne.symm ab)).mpr bp
  obtain ⟨k,l,o⟩ := getOrder g p ap sb
  have ka : k≠a := fun e => g.colors.not_mem_erase (e ▸ o.kp)
  have la : l≠a := fun e => g.colors.not_mem_erase (e ▸ o.lp)
  by_cases ne : k≠j
  · have h := List.mem_of_mem_erase o.kp
    exact ⟨k,h,ne,forced g p n xv ap bp ab al bl h ka (Ne.symm o.ik)⟩
  have h := List.mem_of_mem_erase o.lp
  exact ⟨l,h,by have := o.kl;omega,forced g p n xv ap bp ab al bl h la (Ne.symm o.il)⟩

theorem alone (g : Good E V P) (p : P.length=4) (n : V.length=61)
    (none : ¬SomeMix E V P) (zv : z ∈ V) (jp : j ∈ P) (zd : deg E V j z=16)
    (ra : r ∈ nbr E V z j) :
    15≤deg E V j r ∧ ¬Mark E V P r ∧ (∀ i ∈ P.erase j, deg E V i r ≤15) ∧
      ∀ i ∈ P.erase j, ¬15≤deg E V i r → deg E V j r=16 := by
  have rv := vertices g z j ra
  have capped (i) (ip : i ∈ P.erase j) : deg E V i r≤15 := by
    have h := List.mem_of_mem_erase ip
    have cap := deg_le16 g p h rv
    have ij : i≠j := fun e => g.colors.not_mem_erase (e ▸ ip)
    have ne : deg E V i r≠16 := fun f => none ⟨z,r,j,i,zv,jp,h,ij,zd,ra,f⟩
    omega
  have cap := deg_le16 g p jp rv
  have sum := sum_degrees g _ rv
  rw [total_erase jp,n] at sum
  have ub : total (P.erase j) (fun k => deg E V k r) ≤ total (P.erase j) (fun _ => 15) :=
    total_le capped
  rw [total_const,List.length_erase_of_mem jp,p] at ub
  refine ⟨by omega,?_,capped,?_⟩
  · intro mr
    obtain ⟨i,ip,ij,d⟩ := mr.another g p n rv j
    exact none ⟨z,r,j,i,zv,jp,ip,ij,zd,ra,d⟩
  intro i ip low
  have b : total ((P.erase j).erase i) (fun k => deg E V k r) ≤
      total ((P.erase j).erase i) (fun _ => 15) :=
    total_le fun _ kp => capped _ (List.mem_of_mem_erase kp)
  rw [total_const,List.length_erase_of_mem ip,List.length_erase_of_mem jp,p] at b
  rw [total_erase ip] at sum
  omega

end Schur.Fan
