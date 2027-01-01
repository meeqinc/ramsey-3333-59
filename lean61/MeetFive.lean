import PentStar

/-! A universal lower bound for the number of common i-neighbours.
For x--y in colour j we need x full in i, y full in j, and
only 15 in colour j along the five selected rows. -/
namespace Schur.PentStar
open DoubleHit TwoAcross
variable {E : Edges} {V P S C : List Nat} {a r x y i j : Nat}

theorem intoLarge (g : Good E V P) (p : P.length = 3) (n : 15 ≤ V.length)
    (fresh : a ∉ V) (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V)
    (cl : Clean E S i) (sz : S.length = 5) (xv : x ∈ V) (out : x ∉ S) :
    deg E S i x = 2 ∨ deg E S i x = 5 := by
  have bound := three g p
  by_cases eq : V.length = 16
  · exact into g p eq ip sn sv cl sz xv out
  have nv : V.length = 15 := by omega
  obtain ⟨F,⟨h,t⟩,_⟩ := Lift15.completion g p nv fresh
  have e : deg E S i x = deg F S i x := total_eq fun y hy => by
    simp only [bit,t x xv y (sv hy)]
  rw [e]
  apply into h p (by simp [nv]) ip sn _ _ sz (by simp [xv]) out
  · intro z hz; exact List.mem_cons_of_mem _ (sv hz)
  intro u hu v hv ne
  rw [t u (sv hu) v (sv hv)]
  exact cl u hu v hv ne

theorem parityGap {f : Nat → Nat} (both : ∀ x ∈ S, f x = 2 ∨ f x = 5) :
    ∃ k, total S f = 2 * S.length + 3 * k := by
  induction S with
  | nil => exact ⟨0,rfl⟩
  | cons x S ih =>
    obtain ⟨k,h⟩ := ih fun y hy => both y (List.mem_cons_of_mem _ hy)
    rw [total_cons,List.length_cons]
    rcases both x (by simp) with e|e
    · exact ⟨k,by omega⟩
    exact ⟨k+1,by omega⟩

theorem fiveFromFive (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) (sz : S.length = 5)
    (cn : C.Nodup) (cv : C ⊆ V) (dis : ∀ x ∈ C, x ∉ S)
    (d : ∀ x ∈ S, deg E C i x = 2 ∨ deg E C i x = 5) : 5 ≤ C.length := by
  obtain ⟨v,vv,_,star⟩ := occurs g p n ip sn sv cl sz
  obtain ⟨k,e⟩ := parityGap d
  rw [flip g sv cv i,sz] at e
  have off (x) (h : x ∈ C) (ne : v ≠ x) : deg E S i x = 2 := by
    have a : E v x ≠ i := fun q => dis x h (star.mem_iff.mpr ((nbr_mem g).mpr ⟨cv h,Ne.symm ne,q⟩))
    exact ((star.map (bit E i x)).sum_nat).trans (Clebsch.mu g p n vv (cv h) ne ip a)
  by_cases a : v ∈ C
  · have b : total (C.erase v) (deg E S i) = total (C.erase v) (fun _ => 2) :=
      total_eq fun _ h => off _ (List.mem_of_mem_erase h) (fun eq => cn.not_mem_erase (eq.symm ▸ h))
    have full : deg E S i v = 5 := by
      have w : total S (bit E i v) = total S (fun _ => 1) := by
        apply total_eq
        intro x hx
        obtain ⟨_,ne,u⟩ := (nbr_mem g).mp (star.mem_iff.mp hx)
        simp [bit,Ne.symm ne,u]
      simp [deg,w,sz]
    rw [total_erase a,full,b,total_const,List.length_erase_of_mem a] at e
    omega
  have b : total C (deg E S i) = total C (fun _ => 2) :=
    total_eq fun _ h => off _ h (fun eq => a (eq.symm ▸ h))
  rw [b,total_const] at e
  omega

theorem vertices (g : Good E V P) (r i) : nbr E V r i ⊆ V :=
  fun _ h => ((nbr_mem g).mp h).1

theorem short (g : Good E V P) (rv : r ∈ V) (i) : Clean E (nbr E V r i) i :=
  inStar g rv (vertices g r i) (fun _ h =>
    ⟨Ne.symm ((nbr_mem g).mp h).2.1,((nbr_mem g).mp h).2.2⟩)

theorem overlap (g : Good E V P) (A : List Nat) (av : A ⊆ V)
    (k : Nat) : hit E k y A ⊆ nbr E V y k := by
  intro z hz
  obtain ⟨m,ne,e⟩ := mem_hit.mp hz
  exact (nbr_mem g).mpr ⟨av m,Ne.symm ne,e⟩

theorem commonArm (g : Good E V P) (p : P.length = 4) (ip : i ∈ P) (jp : j ∈ P)
    (ij : i ≠ j) (rv : r ∈ V) (yN : y ∈ nbr E V r j)
    (ri : deg E V i r = 16) (arm : deg E (nbr E V r i) j y = 5)
    (h : ∀ x ∈ hit E j y (nbr E V r i), 15 ≤ deg E V j x) :
    5 ≤ deg E (nbr E V r i) i y := by
  let X := nbr E V r i
  let S := hit E j y X
  let C := hit E i y X
  have yv := ((nbr_mem g).mp yN).1
  have gx := g.neighbors rv i
  have xv := vertices g r i
  have ys : y ∉ X := fun xy =>
    ij (((nbr_mem g).mp xy).2.2.symm.trans ((nbr_mem g).mp yN).2.2)
  have nx : X.length = 16 := (degree_list g i r rv).symm.trans ri
  have px : (P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,p]
  have sj : j ∈ P.erase i := (List.mem_erase_of_ne (Ne.symm ij)).mpr jp
  have sl : S.length = 5 := hit_len.trans arm
  rw [← hit_len]
  apply fiveFromFive (S:=S) gx px nx sj (List.filter_sublist.nodup gx.vertices)
    List.filter_sublist.subset (Clan.starClean g yv xv j) sl
    (List.filter_sublist.nodup gx.vertices) List.filter_sublist.subset
  · intro z hz m
    exact ij ((mem_hit.mp hz).2.2.symm.trans (mem_hit.mp m).2.2)
  intro x hx
  obtain ⟨a,ne,e⟩ := mem_hit.mp hx
  have b := xv a
  let B := hit E j x X
  let T := nbr E V x j
  have gt := g.neighbors b j
  have yT : y ∈ T := (nbr_mem g).mpr ⟨yv,ne,(g.symm x b y yv).trans e⟩
  have clean : Clean E B i := fun u hu v hv =>
    short g rv i u (mem_hit.mp hu).1 v (mem_hit.mp hv).1
  have bz : B.length = 5 := hit_len.trans (Clebsch.regular gx px nx a sj)
  have bt : B ⊆ T := overlap g X xv j
  have fresh : x ∉ T := fun m => ((nbr_mem g).mp m).2.1 rfl
  have ny : y ∉ B := fun m => ys (mem_hit.mp m).1
  have nt : 15 ≤ T.length := by
    exact Nat.le_trans (h x hx) (Nat.le_of_eq (degree_list g j x b))
  have co : deg E C j x = deg E B i y := by
    unfold deg C B
    rw [Dense.hitTotal,Dense.hitTotal]
    exact total_eq fun _ _ => Nat.mul_comm _ _
  change deg E C j x = 2 ∨ deg E C j x = 5
  rw [co]
  exact intoLarge gt (by rw [List.length_erase_of_mem jp,p]) nt fresh
    ((List.mem_erase_of_ne ij).mpr ip) (List.filter_sublist.nodup gx.vertices) bt clean bz yT ny

theorem common (g : Good E V P) (p : P.length = 4) (ip : i ∈ P) (jp : j ∈ P)
    (ij : i ≠ j) (rv : r ∈ V) (yN : y ∈ nbr E V r j)
    (ri : deg E V i r = 16) (yj : deg E V j y = 16)
    (h : ∀ x ∈ hit E j y (nbr E V r i), 15 ≤ deg E V j x) :
    5 ≤ deg E (nbr E V r i) i y :=
  commonArm g p ip jp ij rv yN ri (Charge.row g p jp ip (Ne.symm ij) rv yN yj) h

end Schur.PentStar
