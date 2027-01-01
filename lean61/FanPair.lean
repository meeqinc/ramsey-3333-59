import FanSpoke

/-! Bootstrap the marked vertex to a marked edge. The first application
finds a full edge to a mark. A second, or at most a third one, places a
mark at both ends, with the edge colour full at each end. -/
namespace Schur.Fan
open Wing Span PentStar DoubleHit
variable {E : Edges} {V P : List Nat} {z r j i : Nat}

theorem fromMarks (g : Good E V P) (p : P.length=4) (n : V.length=61)
    (u : Mix E V P z r j i) (mz : Mark E V P z) (mr : Mark E V P r) : Pair E V P := by
  rcases u.hit g p n with ⟨y,hy,_,my,d,_⟩|⟨x,hx,mx,d,_⟩
  · exact ⟨z,u.zv,j,u.jp,y,hy,mz,my,u.zd,d⟩
  exact ⟨r,vertices g _ _ u.ra,i,u.ip,x,hx,mr,mx,u.rd,d⟩

theorem fromOne (g : Good E V P) (p : P.length=4) (n : V.length=61)
    (zv : z ∈ V) (jp : j ∈ P) (zd : deg E V j z=16) (ra : r ∈ nbr E V z j)
    (mr : Mark E V P r) : Pair E V P := by
  have rv := vertices g z j ra
  obtain ⟨i,ip,ne,d⟩ := mr.another g p n rv j
  have u : Mix E V P z r j i := ⟨zv,jp,ip,ne,zd,ra,d⟩
  rcases u.hit g p n with ⟨x,hx,xr,mx,_,xd⟩|⟨y,hy,my,yd,_⟩
  · have xv := vertices g z j hx
    have cp := g.uses r rv x xv (Ne.symm xr)
    obtain ⟨k,kp,kc,dk⟩ := mr.another g p n rv (E r x)
    have rx : r ∈ nbr E V x (E r x) := (nbr_mem g).mpr ⟨rv,Ne.symm xr,g.symm x xv r rv⟩
    exact fromMarks g p n (j:=E r x) (i:=k) ⟨xv,cp,kp,kc,xd,rx,dk⟩ mx mr
  exact ⟨r,rv,i,ip,y,hy,mr,my,d,yd⟩

theorem pair61 (g : Good E V P) (p : P.length=4) (n : V.length=61) : Pair E V P := by
  obtain ⟨z,r,j,i,u⟩ := mixed g p n
  rcases u.hit g p n with ⟨y,hy,_,my,_,_⟩|⟨x,hx,mx,_,_⟩
  · exact fromOne g p n u.zv u.jp u.zd hy my
  exact fromOne g p n (vertices g _ _ u.ra) u.ip u.rd hx mx

def Profile (E : Edges) (V P : List Nat) (x j i : Nat) : Prop :=
  i ∈ P ∧ i≠j ∧ deg E V j x=16 ∧ deg E V i x=16 ∧
    ∀ k ∈ P, k≠j → k≠i → deg E V k x=14

theorem Mark.profile (h : Mark E V P r) (g : Good E V P) (p : P.length=4)
    (n : V.length=61) (rv : r ∈ V) (jp : j ∈ P) (rd : deg E V j r=16) :
    ∃ i, Profile E V P r j i := by
  obtain ⟨i,ip,ij,d⟩ := h.another g p n rv j
  refine ⟨i,ip,ij,rd,d,?_⟩
  intro k kp kj ki
  obtain ⟨a,ap,b,bp,ab,al,bl⟩ := h
  have low := pairLower g p rv ap bp ab
  have aj : a≠j := fun eq => al (by rw [eq,rd];decide)
  have ai : a≠i := fun eq => al (by rw [eq,d];decide)
  have bj : b≠j := fun eq => bl (by rw [eq,rd];decide)
  have bi : b≠i := fun eq => bl (by rw [eq,d];decide)
  by_cases ka : k=a
  · rw [ka];omega
  by_cases kb : k=b
  · rw [kb];omega
  have pi := (List.mem_erase_of_ne ij).mpr ip
  have pa := (List.mem_erase_of_ne ai).mpr ((List.mem_erase_of_ne aj).mpr ap)
  have pb := (List.mem_erase_of_ne (Ne.symm ab)).mpr
    ((List.mem_erase_of_ne bi).mpr ((List.mem_erase_of_ne bj).mpr bp))
  have nil : ((((P.erase j).erase i).erase a).erase b) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_erase_of_mem pb,List.length_erase_of_mem pa,
      List.length_erase_of_mem pi,List.length_erase_of_mem jp,p]
  have mem := (List.mem_erase_of_ne kb).mpr ((List.mem_erase_of_ne ka).mpr
    ((List.mem_erase_of_ne ki).mpr ((List.mem_erase_of_ne kj).mpr kp)))
  rw [nil] at mem
  contradiction

theorem necessary61 (g : Good E V P) (p : P.length=4) (n : V.length=61) :
    ∃ z ∈ V, ∃ r ∈ V, z≠r ∧ ∃ j ∈ P, E z r=j ∧
      ∃ i k, Profile E V P z j i ∧ Profile E V P r j k := by
  obtain ⟨z,zv,j,jp,r,ra,mz,mr,zd,rd⟩ := pair61 g p n
  obtain ⟨rv,rz,col⟩ := (nbr_mem g).mp ra
  obtain ⟨i,hi⟩ := mz.profile g p n zv jp zd
  obtain ⟨k,hk⟩ := mr.profile g p n rv jp rd
  exact ⟨z,zv,r,rv,Ne.symm rz,j,jp,col,i,k,hi,hk⟩

end Schur.Fan
