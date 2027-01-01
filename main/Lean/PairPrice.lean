import BCounts

/-! A local two-colour bound after omitting the common neighbours
of one point in each of two other classes. Counts within sets are directed. -/
namespace Schur.Price
open Reach DoubleHit TwoAcross
variable {E : Edges} {V P A B C L : List Nat} {c i j k x y z : Nat}

def wt (n a : Nat) := if n=17 ∨ a≤4 then 1 else if a=5 then 2 else 3
def cost (n a : Nat) :=
  if n=17 then a-2 else (3*a-11) + (if a≥6 then 1 else 0)

theorem pairFactor (n a b : Nat) (range : n = 17 ∨ n = 18)
    (ha : n ≤ a+14 ∧ a ≤ 7) (hb : n ≤ b+14 ∧ b ≤ 7) :
    a * wt n a + b * wt n b ≤ a*b := by
  have table : ∀ d : Fin 2, ∀ r s : Fin 8,
      d.val+17 ≤ r.val+14 → d.val+17 ≤ s.val+14 →
      r.val * wt (d.val+17) r.val + s.val * wt (d.val+17) s.val ≤ r.val*s.val := by decide
  have p : n-17+17=n := by omega
  have v := table ⟨n-17,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩
  simp only [p] at v
  exact v ha.1 hb.1

theorem chargePair (n a b t u q : Nat) (range : n = 17 ∨ n = 18)
    (ha : n ≤ a+14 ∧ a ≤ 7) (hb : n ≤ b+14 ∧ b ≤ 7)
    (hp : b*t ≤ q) (hq : a*u ≤ q) :
    wt n a*t + wt n b*u ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<a by omega) (show 0<b by omega))
  calc
    a*b*(wt n a*t + wt n b*u) = (a*wt n a)*(b*t) + (b*wt n b)*(a*u) := by
      simp only [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
    _ ≤ (a*wt n a)*q + (b*wt n b)*q :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)
    _ = (a*wt n a + b*wt n b)*q := (Nat.add_mul _ _ _).symm
    _ ≤ a*b*q := Nat.mul_le_mul_right _ (pairFactor n a b range ha hb)

theorem priceTag (n a m t e : Nat) (_range : n=17 ∨ n=18) (size : n ≤ a+14 ∧ a≤7)
    (rem : a ≤ m+t) (small : m≤5) (three : m=3 → 2≤e)
    (four : m=4 → 4≤e) (five : m=5 → 10≤e) :
    2*cost n a ≤ e+2*(wt n a*t) := by
  unfold cost wt
  by_cases z : n=17
  · simp only [z,ite_true,true_or];omega
  simp only [z,ite_false,false_or]
  split <;> split <;> try split
  all_goals omega

theorem twoLower (g : Good E L P) (p : P.length=2) (cp : c ∈ P) :
    L.length ≤ 5 ∧
    (L.length = 3 → 2 ≤ total L (deg E L c)) ∧
    (L.length = 4 → 4 ≤ total L (deg E L c)) ∧
    (L.length = 5 → 10 ≤ total L (deg E L c)) := by
  have upper := (show Bound 2 5 from step (step zero)) g p
  have minD : total L (fun _ => L.length-3) ≤ total L (deg E L c) := by
    apply total_le
    intro u hu
    have sum := sum_degrees g u hu
    rw [total_erase cp] at sum
    have b : total (P.erase c) (fun j => deg E L j u) ≤ total (P.erase c) (fun _ => 2) := by
      apply total_le
      intro j hj
      have jp := List.mem_of_mem_erase hj
      rw [degree_list g j u hu]
      exact (show Bound 1 2 from step zero) (g.neighbors hu j)
        (by rw [List.length_erase_of_mem jp,p])
    rw [total_const,List.length_erase_of_mem cp,p] at b
    omega
  rw [total_const] at minD
  refine ⟨upper,?_,fun e => ?_,fun e => ?_⟩
  · intro len
    obtain ⟨t,ht⟩ := handshake (X:=L) (a:=bit E c) (bit_symm g c) (fun _ _ => by simp [bit])
    change total L (deg E L c) = 2*t at ht
    apply Classical.byContradiction
    intro bad
    have clean : Clean E L c := by
      intro u hu v hv ne eq
      have z := total_erase hu (deg E L c)
      have edge := total_erase hv (bit E c u)
      change deg E L c u = _ at edge
      have b : bit E c u v = 1 := by simp [bit,ne,eq]
      omega
    have a := (show Bound 1 2 from step zero)
      (trim g g.vertices (fun _ h => h) clean) (by rw [List.length_erase_of_mem cp,p])
    omega
  · rw [e] at minD;omega
  rw [e] at minD;omega

theorem subsetSum (nd : L.Nodup) (sub : L ⊆ A) (f : Nat → Nat) :
    total L f ≤ total A f := by
  induction L generalizing A with
  | nil => simp
  | cons x L ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have hx : x ∈ A := sub (by simp)
    have small : L ⊆ A.erase x := by
      intro y hy
      have n : y ≠ x := fun e => ne (e ▸ hy)
      exact (List.mem_erase_of_ne n).mpr (sub (List.mem_cons_of_mem _ hy))
    rw [total_cons,total_erase hx]
    exact Nat.add_le_add_left (ih nd small) _

def avoidTwo (E : Edges) (c y z : Nat) (A : List Nat) :=
  A.filter fun x => decide (E y x ≠ c ∧ E z x ≠ c)

theorem leftSize (byy : y ∉ A) (bzz : z ∉ A) :
    A.length ≤ (avoidTwo E c y z A).length + (deg E A c y + deg E A c z) := by
  unfold avoidTwo deg
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.mem_cons,not_or] at byy bzz
    have := ih byy.2 bzz.2
    by_cases m : E y a = c <;> by_cases n : E z a = c <;>
      simp [bit,m,n,byy.1,bzz.1] at * <;> omega

theorem groupPrice (g : Good E V P) (p : P.length = 4)
    (cp : c ∈ P) (jp : j ∈ P) (kp : k ∈ P) (cj : c ≠ j) (ck : c ≠ k) (jk : j ≠ k)
    (ad : A.Nodup) (av : A ⊆ V) (yv : y ∈ V) (zv : z ∈ V)
    (ya : y ∉ A) (za : z ∉ A)
    (yb : ∀ u ∈ A, E y u = c ∨ E y u = k) (zb : ∀ u ∈ A, E z u = c ∨ E z u = j)
    {n : Nat} (range : n=17 ∨ n=18) (size : n ≤ A.length+14 ∧ A.length≤7) :
    2*cost n A.length ≤ total A (deg E A c) + 2*(wt n A.length*(deg E A c y + deg E A c z)) := by
  let R := avoidTwo E c y z A
  have rd : R.Nodup := List.filter_sublist.nodup ad
  have ra : R ⊆ A := List.filter_sublist.subset
  have rv : R ⊆ V := fun _ h => av (ra h)
  have lk : Clean E R k := by
    apply inStar g yv rv
    intro u hu
    have a := (List.mem_filter.mp hu).2
    have ne := (of_decide_eq_true a).1
    exact ⟨fun e => ya (e.symm ▸ ra hu),(yb u (ra hu)).resolve_left ne⟩
  have lj : Clean E R j := by
    apply inStar g zv rv
    intro u hu
    have a := (List.mem_filter.mp hu).2
    have ne := (of_decide_eq_true a).2
    exact ⟨fun e => za (e.symm ▸ ra hu),(zb u (ra hu)).resolve_left ne⟩
  have W := trim (trim g rd (fun _ h => rv h) lk) rd (fun _ h => h) lj
  have pp : ((P.erase k).erase j).length = 2 := by
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne jk).mpr jp),List.length_erase_of_mem kp,p]
  have cc : c ∈ (P.erase k).erase j :=
    (List.mem_erase_of_ne cj).mpr ((List.mem_erase_of_ne ck).mpr cp)
  obtain ⟨u,h3,h4,h5⟩ := twoLower W pp cc
  have t := priceTag n A.length R.length (deg E A c y + deg E A c z)
    (total R (deg E R c)) range size (leftSize ya za) u h3 h4 h5
  have b := total_le (L:=R) (f:=deg E R c) (g:=deg E A c)
    (fun x _ => monoDegree E c x rd ra)
  have a := subsetSum rd ra (deg E A c)
  omega
end Schur.Price
