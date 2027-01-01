import FanPair

/-! A candidate transition uses an edge with both endpoints marked.
A drop ends at a marked vertex and goes from 16 to at most 14 in
the colour of the edge. -/
namespace Schur.Ripple
open Wing Span Fan DoubleHit PentStar
variable {E F : Edges} {V P : List Nat} {z r x y i j k m : Nat}

def Drop (E : Edges) (V P : List Nat) :=
  ∃ z ∈ V, ∃ j ∈ P, ∃ r ∈ nbr E V z j,
    deg E V j z=16 ∧ Mark E V P r ∧ ¬15 ≤ deg E V j r

def Shared (E : Edges) (V P : List Nat) (j i x : Nat) :=
  Mark E V P x ∧ deg E V j x=16 ∧ deg E V i x=16

open scoped Classical in
noncomputable def tag (E : Edges) (V P : List Nat) (j i x : Nat) :=
  if Shared E V P j i x then 1 else 0

@[simp] theorem tagged : tag E V P j i x = 1 ↔ Shared E V P j i x := by
  classical
  simp [tag]

theorem swap (E : Edges) (V P : List Nat) (i j : Nat) :
    tag E V P j i = tag E V P i j := by
  funext x
  unfold tag
  have e : Shared E V P j i x = Shared E V P i j x := by
    apply propext
    unfold Shared
    rw [and_comm (a:=deg E V j x=16) (b:=deg E V i x=16)]
  by_cases t : Shared E V P j i x
  · have u : Shared E V P i j x := e ▸ t
    rw [ite_eq_left t,ite_eq_left u]
  have u : ¬Shared E V P i j x := e ▸ t
  rw [ite_eq_right t,ite_eq_right u]

structure EdgePair (E : Edges) (V P : List Nat) (z r j i : Nat) : Prop extends
    Mix E V P z r j i where
  atZ : Mark E V P z
  atR : Shared E V P j i r

theorem start (g : Good E V P) (p : P.length=4) (n : V.length=61) :
    ∃ z r j i, EdgePair E V P z r j i := by
  obtain ⟨u,uv,c,cp,v,vu,mu,mv,du,dv⟩ := pair61 g p n
  obtain ⟨d,dp,dc,dd⟩ := mv.another g p n (vertices g _ _ vu) c
  exact ⟨u,v,c,d,⟨uv,cp,dp,dc,du,vu,dd⟩,mu,mv,dv,dd⟩

noncomputable def tally (E : Edges) (V P : List Nat) (z r j i : Nat) :=
  (fiber (tag E V P j i) 1 (hit E i r (nbr E V z j))).length

def Lower (E : Edges) (V P : List Nat) (m : Nat) :=
  ∀ z r j i, EdgePair E V P z r j i → m ≤ tally E V P z r j i

theorem profile01 (g : Good E V colours) (n : V.length=61) (xv : x ∈ V) :
    tag E V colours 1 0 x=1 ↔ ¬15 ≤ deg E V 2 x ∧ ¬15 ≤ deg E V 3 x := by
  rw [tagged]
  constructor
  · rintro ⟨⟨a,ap,b,bp,ab,al,bl⟩,one,zero⟩
    have al' := List.mem_range.mp ap
    have bl' := List.mem_range.mp bp
    have ne : a≠0 ∧ a≠1 ∧ b≠0 ∧ b≠1 := by
      refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> subst_vars <;> omega
    rcases (by omega : (a=2 ∧ b=3) ∨ (a=3 ∧ b=2)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by omega,by omega⟩
  rintro ⟨a,b⟩
  have h := fun {l} (lp : l ∈ colours) => forced g (by decide) n xv (by decide : 2 ∈ colours)
    (by decide : 3 ∈ colours) (by decide) a b lp
  exact ⟨⟨2,by decide,3,by decide,by decide,a,b⟩,h (by decide) (by decide) (by decide),
    h (by decide) (by decide) (by decide)⟩

theorem receive (avoid : ¬Drop E V P)
    (zv : z ∈ V) (jp : j ∈ P) (zd : deg E V j z=16)
    (ra : r ∈ nbr E V z j) (ip : i ∈ P) (ij : i ≠ j) :
    15 ≤ deg E V j r ∨ 15 ≤ deg E V i r := by
  apply Classical.byContradiction
  intro bad
  have u : ¬15≤deg E V j r := fun a => bad (.inl a)
  have v : ¬15≤deg E V i r := fun a => bad (.inr a)
  exact avoid ⟨z,zv,j,jp,r,ra,zd,⟨i,ip,j,jp,ij,v,u⟩,u⟩

theorem posDegree (g : Good E V P) (p : P.length=4) (n : V.length=61)
    (xv : x ∈ V) (ip : i ∈ P) : ∃ y ∈ V, x≠y ∧ E x y=i := by
  have pos : 0<deg E V i x := by
    have all := sum_degrees g _ xv
    rw [total_erase ip,n] at all
    have cap : total (P.erase i) (fun k => deg E V k x) ≤
        total (P.erase i) (fun _ => 16) := total_le fun _ kp =>
      deg_le16 g p (List.mem_of_mem_erase kp) xv
    rw [total_const,List.length_erase_of_mem ip,p] at cap
    omega
  rw [degree_list g _ _ xv] at pos
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨yv,yx,col⟩ := (nbr_mem g).mp hy
  exact ⟨y,yv,Ne.symm yx,col⟩

end Schur.Ripple
