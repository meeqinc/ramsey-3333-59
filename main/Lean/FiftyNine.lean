import Preserve

/-!
A 59-vertex reduction. With no oriented edge receiving two other high colours,
a single-high vertex is exceptional. If there are none, exactly two common
high colours occur, and both attain degree 16.
-/
namespace Schur
structure F59 where
  E : Edges
  V : List Nat
  P : List Nat
  good : Good E V P
  n : V.length = 59
  p : P.length = 4

namespace F59
variable (G : F59)
abbrev d (v i : Nat) := deg G.E G.V i v
abbrev N (v i : Nat) := nbr G.E G.V v i
def Meets (v i : Nat) : Prop := 15 ≤ G.d v i
def On (i : Nat) : Prop := ∃ v ∈ G.V, G.Meets v i
def Common (i : Nat) : Prop := ∀ v ∈ G.V, G.Meets v i
def Two : Prop := ∀ v ∈ G.V, ∀ i ∈ G.P, ∃ j ∈ G.P, j ≠ i ∧ G.Meets v j
def Unmarked : Prop :=
  ∀ s ∈ G.V, ∀ i ∈ G.P, G.Meets s i → ∀ r ∈ G.N s i, ¬MarkAt G.E G.V G.P r i
def Solo (v i : Nat) : Prop :=
  G.d v i = 16 ∧ ∀ j ∈ G.P, j ≠ i → G.d v j = 14
def flag (v i : Nat) := if 15 ≤ G.d v i then 1 else 0
def num (i : Nat) := total G.V (fun v => G.flag v i)
instance (v i : Nat) : Decidable (G.Meets v i) := inferInstanceAs (Decidable (15 ≤ G.d v i))

theorem cap {v i} (vv : v ∈ G.V) (ip : i ∈ G.P) : G.d v i ≤ 16 :=
  deg_le16 G.good G.p ip vv

theorem sum {v} (vv : v ∈ G.V) : total G.P (G.d v) = 58 := by
  rw [show total G.P (G.d v) = _ from sum_degrees G.good v vv,G.n]

theorem rev {x v i} (vv : v ∈ G.V) (h : x ∈ G.N v i) : v ∈ G.N x i := by
  obtain ⟨xv,ne,e⟩ := (nbr_mem G.good).mp h
  exact (nbr_mem G.good).mpr ⟨vv,Ne.symm ne,(G.good.symm x xv v vv).trans e⟩

theorem pick {v i} (vv : v ∈ G.V) (d : 1 ≤ G.d v i) : ∃ z, z ∈ G.N v i := by
  have a := degree_list G.good i v vv
  exact List.length_pos_iff_exists_mem.mp (show 0 < (G.N v i).length from a ▸ d)

theorem getTwo (np : ∀ v ∈ G.V, ∀ i ∈ G.P, ¬G.Solo v i) : G.Two := by
  intro v vv i ip
  apply Classical.byContradiction
  intro miss
  have lo : ∀ j ∈ G.P.erase i, G.d v j ≤ 14 := by
    intro j jp
    have ne : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jp)
    have t : ¬15 ≤ G.d v j := fun h => miss ⟨j,List.mem_of_mem_erase jp,ne,h⟩
    omega
  have t := G.sum vv
  rw [total_erase ip] at t
  have a := total_le (f:=G.d v) (g:=fun _ => 14) lo
  rw [total_const,List.length_erase_of_mem ip,G.p] at a
  have cap := G.cap vv ip
  apply np v vv i ip
  refine ⟨by omega,?_⟩
  intro j jp ne
  have m := (List.mem_erase_of_ne ne).mpr jp
  have b := total_le (L:=(G.P.erase i).erase j) (f:=G.d v) (g:=fun _ => 14)
    (fun k hk => lo k (List.mem_of_mem_erase hk))
  rw [total_const,List.length_erase_of_mem m,List.length_erase_of_mem ip,G.p] at b
  rw [total_erase m] at t
  have := lo j m
  omega

theorem across (two : G.Two) (nm : G.Unmarked) {v i x}
    (vv : v ∈ G.V) (ip : i ∈ G.P) (mi : G.Meets v i) (h : x ∈ G.N v i) :
    G.Meets x i := by
  have xv := ((nbr_mem G.good).mp h).1
  obtain ⟨j,jp,ji,jh⟩ := two x xv i ip
  obtain ⟨k,kp,kj,kh⟩ := two x xv j jp
  by_cases e : k = i
  · exact e ▸ kh
  exact False.elim (nm v vv i ip mi x h
    ⟨j,jp,k,kp,Ne.symm ji,Ne.symm e,Ne.symm kj,jh,kh⟩)

theorem noThird (two : G.Two) (nm : G.Unmarked) {v i}
    (vv : v ∈ G.V) (ip : i ∈ G.P) (mi : G.Meets v i) : ¬MarkAt G.E G.V G.P v i := by
  obtain ⟨x,h⟩ := G.pick vv (i:=i) (Nat.le_trans (by decide : 1 ≤ 15) mi)
  exact nm x ((nbr_mem G.good).mp h).1 i ip (G.across two nm vv ip mi h) v (G.rev vv h)

theorem countTwo (two : G.Two) (nm : G.Unmarked) {v} (vv : v ∈ G.V) :
    total G.P (G.flag v) = 2 := by
  obtain ⟨a,ap⟩ := List.length_pos_iff_exists_mem.mp (show 0 < G.P.length by rw [G.p];decide)
  obtain ⟨i,ip,_,mi⟩ := two v vv a ap
  obtain ⟨j,jp,ji,mj⟩ := two v vv i ip
  have jp' := (List.mem_erase_of_ne ji).mpr jp
  have other : ∀ k ∈ (G.P.erase i).erase j, G.flag v k = 0 := by
    intro k hk
    have m := List.mem_of_mem_erase hk
    have ki : k ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ m)
    have kj : k ≠ j := fun e => (G.good.colors.erase i).not_mem_erase (e ▸ hk)
    have neg : ¬15 ≤ G.d v k := fun h => G.noThird two nm vv ip mi
      ⟨j,jp,k,List.mem_of_mem_erase m,Ne.symm ji,Ne.symm ki,Ne.symm kj,mj,h⟩
    simp [flag,neg]
  have rhs := total_eq (f:=G.flag v) (g:=fun _ => 0) other
  rw [total_erase ip,total_erase jp',rhs,total_const]
  unfold Meets at mi mj
  simp [flag,mi,mj]

theorem numAll (two : G.Two) (nm : G.Unmarked) : total G.P G.num = 118 := by
  unfold num
  rw [← swap_sum G.V G.P G.flag,total_eq (g:=fun _ => 2) (fun _ h => G.countTwo two nm h),
    total_const,G.n]

/-- The two neighbourhoods of an edge are disjoint. -/
theorem edgeBound {v w i} {f : Nat → Nat} (vv : v ∈ G.V) (hw : w ∈ G.N v i)
    (a : ∀ x ∈ G.N v i, f x = 1) (b : ∀ x ∈ G.N w i, f x = 1) :
    G.d v i + G.d w i ≤ total G.V f := by
  obtain ⟨wv,wv',e⟩ := (nbr_mem G.good).mp hw
  unfold d deg
  rw [← total_add]
  apply total_le
  intro x xv
  unfold bit
  split
  · next ax =>
    have one := a x ((nbr_mem G.good).mpr ⟨xv,Ne.symm ax.1,ax.2⟩)
    split
    · next bx =>
      have ban := G.good.triangle v vv w wv x xv (Ne.symm wv') ax.1 bx.1 (e.trans ax.2.symm)
      exact False.elim (ban (bx.2.trans e.symm))
    omega
  split
  · next bx =>
    have one := b x ((nbr_mem G.good).mpr ⟨xv,Ne.symm bx.1,bx.2⟩)
    omega
  omega

theorem highBig (two : G.Two) (nm : G.Unmarked) {i} (ip : i ∈ G.P)
    (on : G.On i) : 30 ≤ G.num i := by
  obtain ⟨v,vv,mi⟩ := on
  obtain ⟨w,hw⟩ := G.pick vv (i:=i) (Nat.le_trans (by decide : 1 ≤ 15) mi)
  have wv := ((nbr_mem G.good).mp hw).1
  have wi := G.across two nm vv ip mi hw
  have le := G.edgeBound (f:=fun x => G.flag x i) vv hw
    (fun x hx => by simp [flag,show 15 ≤ G.d x i from G.across two nm vv ip mi hx])
    (fun x hx => by simp [flag,show 15 ≤ G.d x i from G.across two nm wv ip wi hx])
  exact Nat.le_trans (Nat.add_le_add mi wi) le

theorem universal (two : G.Two) (nm : G.Unmarked) {v i}
    (vv : v ∈ G.V) (ip : i ∈ G.P) (full : G.d v i = 16) : G.Common i := by
  have mi : G.Meets v i := by unfold Meets; omega
  intro x xv
  by_cases inX : x ∈ G.N v i
  · exact G.across two nm vv ip mi inX
  obtain ⟨y,hy,e⟩ := saturation G.good G.p vv ip xv full inX
  have ne : x ≠ y := fun w => inX (w.symm ▸ hy)
  exact G.across two nm ((nbr_mem G.good).mp hy).1 ip (G.across two nm vv ip mi hy)
    ((nbr_mem G.good).mpr ⟨xv,ne,e⟩)

theorem fullSome {i} (ip : i ∈ G.P) (univ : G.Common i) : ∃ v ∈ G.V, G.d v i = 16 := by
  apply Classical.byContradiction
  intro no
  have each : ∀ v ∈ G.V, deg G.E G.V i v = 15 := by
    intro v vv
    have l := univ v vv
    have u := G.cap vv ip
    have n : G.d v i ≠ 16 := fun e => no ⟨v,vv,e⟩
    change G.d v i = 15
    unfold Meets at l
    omega
  have r := total_eq (L:=G.V) (f:=deg G.E G.V i) (g:=fun _ => 15) each
  obtain ⟨m,hm⟩ := handshake (X:=G.V) (a:=bit G.E i)
    (bit_symm G.good i) (fun x _ => by simp [bit])
  unfold deg at r
  rw [hm,total_const,G.n] at r
  omega

theorem existsFull (two : G.Two) (nm : G.Unmarked) :
    ∃ i ∈ G.P, ∃ v ∈ G.V, G.d v i = 16 := by
  apply Classical.byContradiction
  intro cf
  have lim : ∀ v ∈ G.V, ∀ i ∈ G.P, G.d v i ≤ 15 := by
    intro v vv i ip
    have hi := G.cap vv ip
    have ne : G.d v i ≠ 16 := fun e => cf ⟨i,ip,v,vv,e⟩
    omega
  have base : ∀ v ∈ G.V, ∀ i ∈ G.P, 13 ≤ G.d v i := by
    intro v vv i ip
    have t := G.sum vv
    rw [total_erase ip] at t
    have a := total_le (L:=G.P.erase i) (f:=G.d v) (g:=fun _ => 15)
      (fun j hj => lim v vv j (List.mem_of_mem_erase hj))
    rw [total_const,List.length_erase_of_mem ip,G.p] at a
    omega
  have neg : ∀ i ∈ G.P, ¬G.Common i := fun i ip u => cf ⟨i,ip,G.fullSome ip u⟩
  have low : ∀ i ∈ G.P, G.num i ≤ 33 := by
    intro i ip
    have mis : ∃ x ∈ G.V, ¬G.Meets x i := by
      apply Classical.byContradiction
      intro bad
      exact neg i ip (fun x xv => Classical.byContradiction (fun h => bad ⟨x,xv,h⟩))
    obtain ⟨x,xv,xi⟩ := mis
    have pass : ∀ v ∈ G.V, ¬G.Meets v i → ∀ z ∈ G.N v i, ¬G.Meets z i := by
      intro v vv vi z hz zi
      exact vi (G.across two nm ((nbr_mem G.good).mp hz).1 ip zi (G.rev vv hz))
    obtain ⟨y,hy⟩ := G.pick xv (i:=i) (Nat.le_trans (by decide : 1 ≤ 13) (base x xv i ip))
    have yv := ((nbr_mem G.good).mp hy).1
    have yi := pass x xv xi y hy
    let f := fun v => 1-G.flag v i
    have one : ∀ v, ¬G.Meets v i → f v = 1 := by
      intro v nv; unfold Meets at nv; simp [f,flag,nv]
    have lower := G.edgeBound (f:=f) xv hy (fun z hz => one z (pass x xv xi z hz))
      (fun z hz => one z (pass y yv yi z hz))
    have eq : total G.V f + G.num i = 59 := by
      unfold num
      rw [←total_add,total_eq (g:=fun _ => 1) (by
        intro z _; unfold f flag; split <;> decide),total_const,G.n]
    have := base x xv i ip
    have := base y yv i ip
    omega
  have totalH := G.numAll two nm
  have z : ∃ i ∈ G.P, ¬G.On i := by
    apply Classical.byContradiction
    intro bad
    have l := total_le (L:=G.P) (f:=fun _ => 30) (g:=G.num)
      (fun i ip => G.highBig two nm ip (Classical.byContradiction (fun h => bad ⟨i,ip,h⟩)))
    rw [total_const,G.p] at l
    omega
  obtain ⟨i,ip,no⟩ := z
  have count0 : G.num i = 0 := by
    have point : ∀ v ∈ G.V, G.flag v i = 0 := by
      intro v vv
      have t : ¬15 ≤ G.d v i := fun m => no ⟨v,vv,m⟩
      simp [flag,t]
    unfold num
    rw [total_eq (g:=fun _ => 0) point,total_const,Nat.mul_zero]
  have a := total_le (L:=G.P.erase i) (f:=G.num) (g:=fun _ => 33)
    (fun j hj => low j (List.mem_of_mem_erase hj))
  rw [total_const,List.length_erase_of_mem ip,G.p] at a
  rw [total_erase ip,count0] at totalH
  omega

def DoubleHigh : Prop :=
  ∃ i ∈ G.P, ∃ j ∈ G.P, i ≠ j ∧ G.Common i ∧ G.Common j ∧
    (∃ v ∈ G.V, G.d v i = 16) ∧ (∃ v ∈ G.V, G.d v j = 16)

theorem doubleHigh (two : G.Two) (nm : G.Unmarked) : G.DoubleHigh := by
  obtain ⟨i,ip,v,vv,full⟩ := G.existsFull two nm
  have all := G.universal two nm vv ip full
  obtain ⟨j,jp,ji,jh⟩ := two v vv i ip
  have cj : G.Common j := by
    intro x xv
    obtain ⟨k,kp,ki,kh⟩ := two x xv i ip
    by_cases e : j = k
    · exact e.symm ▸ kh
    have l := G.highBig two nm jp ⟨v,vv,jh⟩
    have r := G.highBig two nm kp ⟨x,xv,kh⟩
    have q : G.num j + G.num k ≤ 59 := by
      unfold num
      rw [←total_add]
      have p : ∀ y ∈ G.V, G.flag y j + G.flag y k ≤ 1 := by
        intro y yv
        unfold flag
        split <;> split
        · next a b =>
          exact False.elim (G.noThird two nm yv ip (all y yv)
            ⟨j,jp,k,kp,Ne.symm ji,Ne.symm ki,e,a,b⟩)
        all_goals decide
      have s := total_le (g:=fun _ => 1) p
      rw [total_const,G.n] at s
      exact s
    omega
  exact ⟨i,ip,j,jp,Ne.symm ji,all,cj,⟨v,vv,full⟩,G.fullSome jp cj⟩

theorem reduction59 : (∃ v ∈ G.V, ∃ i ∈ G.P, G.Solo v i) ∨ ¬G.Unmarked ∨ G.DoubleHigh := by
  by_cases a : ∃ v ∈ G.V, ∃ i ∈ G.P, G.Solo v i
  · exact Or.inl a
  by_cases b : G.Unmarked
  · exact Or.inr (Or.inr (G.doubleHigh (G.getTwo (fun v vv i ip e => a ⟨v,vv,i,ip,e⟩)) b))
  · exact Or.inr (Or.inl b)
end F59
end Schur
