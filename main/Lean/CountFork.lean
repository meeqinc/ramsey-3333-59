import TinyChoice
import ForkWeight

/-! Count ordered i-edges of A with a common j-neighbour. A set A
of ten vertices with internal i,j degrees four cannot have all these
common neighbourhoods of size at most four when another ten vertices
are inaccessible in colour j. -/
namespace Schur.Dense
open Reach DoubleHit TwoAcross
variable {E : Edges} {V P A : List Nat} {i j : Nat}

def massAt (E : Edges) (A : List Nat) (i j y : Nat) :=
  let Q := hit E j y A
  total Q (deg E Q i)

theorem hitTotal (E : Edges) (A : List Nat) (i x : Nat) (f : Nat → Nat) :
    total (hit E i x A) f = total A (fun u => bit E i x u * f u) := by
  unfold hit
  rw [filteredTotal]
  apply total_eq
  intro u _
  by_cases h : x ≠ u ∧ E x u = i <;> simp [h,bit]

theorem massSwap (g : Good E V P) (sub : A ⊆ V) (i j : Nat) :
    total V (massAt E A i j) =
      total A (fun x => total (hit E i x A) (deg E (nbr E V x j) j)) := by
  let f := fun (y x z : Nat) => bit E i x z * (bit E j x y * bit E j z y)
  have openAt (y) (yv : y ∈ V) :
      massAt E A i j y = total A (fun x => total A (f y x)) := by
    unfold massAt
    dsimp only
    rw [hitTotal]
    apply total_eq
    intro x xa
    unfold deg
    rw [hitTotal, ← total_mul]
    apply total_eq
    intro z za
    unfold f
    rw [bit_symm g j y yv x (sub xa),bit_symm g j y yv z (sub za)]
    ac_rfl
  rw [total_eq openAt,swap_sum V A (fun y x => total A (f y x))]
  apply total_eq
  intro x xa
  rw [hitTotal,swap_sum V A (fun y => f y x)]
  apply total_eq
  intro z _
  unfold deg f
  rw [Charge.weighted g (sub xa),← total_mul]

theorem massLower (g : Good E V P) (nd : A.Nodup) (sub : A ⊆ V) (ij : i ≠ j)
    (n : A.length = 10) (big : ∀ x ∈ A, deg E A i x = 4 ∧ deg E A j x = 4)
    {y} (yv : y ∈ V) :
    4 * deg E A j y ≤ massAt E A i j y + 8 := by
  let Q := hit E j y A
  have qn : Q.Nodup := List.filter_sublist.nodup nd
  have qs : Q ⊆ A := List.filter_sublist.subset
  have qv := qs.trans sub
  have q : Q.length = deg E A j y := hit_len
  have cl : Clean E Q j := inStar g yv qv (fun _ h => (mem_hit.mp h).2)
  have d (x) (hx : x ∈ Q) : Q.length ≤ deg E Q i x + 2 := by
    have a := gapBoth qn qs (Ne.symm ij) cl hx
    obtain ⟨b,c⟩ := big x (qs hx)
    omega
  have a := total_le (L:=Q) (f:=fun _ => Q.length) (g:=fun x => deg E Q i x + 2) d
  rw [total_const,total_add,total_const] at a
  obtain ⟨m,h⟩ := handshake (X:=Q) (a:=bit E i)
    (fun x hx z hz => bit_symm g i x (qv hx) z (qv hz)) (fun x _ => by simp [bit])
  change total Q (deg E Q i) = 2*m at h
  change 4 * deg E A j y ≤ total Q (deg E Q i) + 8
  rw [← q]
  by_cases z : Q.length ≤ 3
  · by_cases e : Q.length = 3
    · rw [e] at a ⊢
      omega
    omega
  have c := Nat.mul_le_mul_right (Q.length - 4) (by omega : 2 ≤ Q.length)
  rw [Nat.mul_sub, Nat.mul_sub] at c
  have h4 := Nat.mul_le_mul_left 4 (by omega : 4 ≤ Q.length)
  have h5 := Nat.mul_le_mul_left Q.length (by omega : 4 ≤ Q.length)
  rw [Nat.mul_comm Q.length 4] at c h5
  omega

end Schur.Dense

namespace Schur.F59
open Dense Reach DoubleHit
variable {G : F59} {i j : Nat}

theorem tagsTotal (G : F59) (i : Nat) : total G.V (G.lowTag i) = (G.lowSet i).length := by
  have step : total (G.lowSet i) (fun _ => 1) = (G.lowSet i).length := by simp
  rw [← step]
  unfold lowSet
  rw [filteredTotal]
  apply total_eq
  intro v _
  by_cases h : G.Meets v i <;> simp [h,lowTag]

theorem Sides.fourFive (t : G.Sides i j) (n : (G.lowSet j).length = 10)
    (m : 10 ≤ (G.lowSet i).length)
    (reg : ∀ x ∈ G.lowSet j, deg G.E (G.lowSet j) i x = 4 ∧ deg G.E (G.lowSet j) j x = 4) :
    ∃ r ∈ G.lowSet j, ∃ x ∈ hit G.E i r (G.lowSet j), 5 ≤ deg G.E (G.N r j) j x := by
  let A := G.lowSet j
  have nd := G.lowNodup j
  have av := G.lowSub j
  have sink : total G.V (deg G.E A j) = 140 := by
    rw [cross_sum G.good (List.Subset.refl _) av]
    have eq : total A (deg G.E G.V j) = total A (fun _ => 14) :=
      total_eq fun x hx => (G.lowFork t.either hx).2 j t.jp (Ne.symm t.ij)
    rw [eq,total_const]
    change A.length = 10 at n
    omega
  have lower : total G.V (fun y => 4 * deg G.E A j y + 8 * G.lowTag i y) ≤
      total G.V (fun y => massAt G.E A i j y + 8) := by
    apply total_le
    intro y yv
    by_cases c : G.Meets y i
    · have h := massLower G.good nd av t.ij n reg yv
      simpa [lowTag,c,A] using h
    have hy : y ∈ G.lowSet i := G.inLowSet.mpr ⟨yv,by unfold Meets at c;omega⟩
    have f := t.swap.external hy
    unfold incidence at f
    have z : deg G.E A j y = 0 := Nat.eq_zero_of_add_eq_zero_right f
    simp [z,lowTag,c]
  rw [total_add,total_mul,total_mul,sink,tagsTotal,total_add,total_const,G.n,massSwap G.good av] at lower
  apply Classical.byContradiction
  intro no
  have upper : total A (fun r => total (hit G.E i r A) (deg G.E (nbr G.E G.V r j) j))
      ≤ total A (fun _ => 16) := by
    apply total_le
    intro r hr
    have h : total (hit G.E i r A) (deg G.E (nbr G.E G.V r j) j)
        ≤ total (hit G.E i r A) (fun _ => 4) := by
      apply total_le
      intro x hx
      exact Nat.le_of_not_gt fun f => no ⟨r,hr,x,hx,f⟩
    rw [total_const,hit_len,(reg r hr).1] at h
    exact h
  rw [total_const,n] at upper
  unfold A at upper
  omega

theorem Sides.strongCentre (t : G.Sides i j) (pos : 0 < (G.lowSet j).length)
    (n : (G.lowSet j).length ≤ 10) (m : (G.lowSet j).length ≤ (G.lowSet i).length) :
    ∃ r ∈ G.lowSet j, FourOrTwo G.E (G.lowSet j) i j r ∧ G.StrongRow i j r := by
  rcases sevenOrFour G.good (G.lowNodup j) (G.lowSub j) t.ij pos n with ⟨r,hr,a⟩|⟨len,reg⟩
  · exact ⟨r,hr,a.choice,t.sevenRow (G.lowSub j hr) (G.lowFork t.either hr) a.2.2⟩
  obtain ⟨r,hr,x,hx,e⟩ := t.fourFive len (by omega) reg
  obtain ⟨u,v⟩ := reg r hr
  have xr : x ∈ G.N r i := by
    obtain ⟨ha,ne,f⟩ := mem_hit.mp hx
    exact (nbr_mem G.good).mpr ⟨G.lowSub j ha,Ne.symm ne,f⟩
  refine ⟨r,hr,Or.inl ⟨Nat.le_of_eq u,Nat.le_of_eq v⟩,x,xr,?_⟩
  unfold lowTag
  split <;> omega

end Schur.F59
