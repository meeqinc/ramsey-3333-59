import WeightedFork
import MixedTables

/-! Small pieces of degree arithmetic for the two solo classes.
No lookup tables are used here. -/
namespace Schur.Clan
open DoubleHit Dense TwoAcross Join
variable {E : Edges} {A B L P : List Nat} {x y i j l : Nat}

theorem restrictDeg (nd : B.Nodup) (sub : B ⊆ A) (i x : Nat) :
    deg E B i x ≤ deg E A i x := Price.subsetSum nd sub _

theorem joinDeg (E : Edges) (A B : List Nat) (i x : Nat) :
    deg E (A++B) i x = deg E A i x + deg E B i x := by simp [deg,total]

def rest (A B : List Nat) := A.filter fun v => !B.contains v

theorem diff (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A) : (B ++ rest A B).Perm A := by
  have d : ∀ u ∈ B, ∀ v ∈ rest A B, u ≠ v := by
    intro u h v k eq
    subst v
    simp [rest,h] at k
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
    ⟨nb,List.filter_sublist.nodup nd,d⟩) nd).mpr
  intro v
  by_cases h : v ∈ B
  · simp [h,sub h]
  simp [h]

theorem pieces (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A) (f : Nat → Nat) :
    total B f + total (rest A B) f = total A f := by
  simpa only [total,List.map_append,List.sum_append] using ((diff nd nb sub).map f).sum_nat

theorem restLen (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A) :
    B.length + (rest A B).length = A.length := by
  simpa only [List.length_append] using (diff nd nb sub).length_eq

theorem restDeg (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A) (i x : Nat) :
    deg E B i x + deg E (rest A B) i x = deg E A i x := pieces nd nb sub _

@[simp] theorem inRest : x ∈ rest A B ↔ x ∈ A ∧ x ∉ B := by simp [rest]

theorem bounded {f : Nat → Nat} {b} (h : ∀ x ∈ L, f x ≤ b) : total L f ≤ L.length * b := by
  rw [← total_const]
  exact total_le h

theorem fixed {f : Nat → Nat} {b} (h : ∀ x ∈ L, f x = b) : total L f = L.length * b := by
  rw [← total_const]
  exact total_eq h

theorem constant {f : Nat → Nat} {b} (h : ∀ x ∈ L, f x ≤ b) (m : L.length * b ≤ total L f)
    (hx : x ∈ L) : f x = b := by
  have l := bounded (L:=L.erase x) (fun y hy => h y (List.mem_of_mem_erase hy))
  rw [List.length_erase_of_mem hx] at l
  rw [total_erase hx] at m
  have e : L.length * b = (L.length-1)*b + b := by
    have z := List.length_pos_of_mem hx
    rw [← Nat.succ_mul,show (L.length-1).succ=L.length by omega]
  have := h x hx
  omega

theorem cleanZero (c : Clean E L i) (hx : x ∈ L) : deg E L i x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨y,hy,ne,e⟩ := Reach.deg_pos h
  exact c x hx y hy ne e

theorem crossed (g : Good E A [i,j,l]) (b : B ⊆ A) (hx : x ∈ A) (out : x ∉ B) :
    deg E B i x + deg E B j x + deg E B l x = B.length := by
  have nd := g.colors
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
    and_true,not_or,not_false_eq_true] at nd
  have e : total B (fun z => bit E i x z + bit E j x z + bit E l x z) = total B (fun _ => 1) := by
    apply total_eq
    intro z hz
    have ne : x≠z := by intro d;exact out (d.symm ▸ hz)
    have h := g.uses x hx _ (b hz) ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> simp [bit,ne,h,nd.1.1,nd.1.2,nd.2,Ne.symm nd.1.1,
      Ne.symm nd.1.2,Ne.symm nd.2]
  simpa only [total_add,total_const,Nat.mul_one,deg] using e

theorem twoDeg (g : Good E B [i,j]) (hx : x ∈ B) : deg E B i x ≤ 2 := by
  rw [degree_list g i x hx]
  exact (show Bound 1 2 from step zero) (g.neighbors hx i) (by simp)

theorem atTwo (g : Good E B [i,j]) (n : B.length = 5) (hx : x ∈ B) :
    deg E B j x = 2 := by
  have b := twoDeg g hx
  have t := Reach.lower g hx (show i ∈ [i,j] by simp) (m:=1) rfl (show Bound 1 2 from step zero)
  have s := sum_degrees g x hx
  simp only [total_cons,total_nil,n] at s
  omega

theorem starClean (g : Good E A P) (hx : x ∈ A) (b : B ⊆ A) (i : Nat) :
    Clean E (hit E i x B) i :=
  inStar g hx (List.Subset.trans List.filter_sublist.subset b) (fun _ h => (mem_hit.mp h).2)

theorem noFirst (g : Good E A [i,j,l]) (nb : B.Nodup) (sub : B ⊆ A)
    (cl : Clean E B i) : Good E B [j,l] := by
  simpa using trim g nb (fun _ h => sub h) cl

theorem atMostTwo (g : Good E B [i,j]) (xA : x ∈ A) (gA : Good E A P) (sub : B ⊆ A) :
    deg E B i x ≤ 2 := by
  rw [← hit_len]
  have s : hit E i x B ⊆ B := List.filter_sublist.subset
  have h := trim g (List.filter_sublist.nodup g.vertices) (fun _ e => s e) (starClean gA xA sub i)
  exact (show Bound 1 2 from step zero) h (by simp)

theorem forceTwo (g : Good E B [i,j]) (a : A ⊆ B) (nd : A.Nodup)
    (cl : Clean E A j) : A.length ≤ 2 := by
  have h := trim g nd (fun _ e => a e) cl
  exact (show Bound 1 2 from step zero) h (by rw [List.length_erase_of_mem (by simp : j∈[i,j])];rfl)

end Schur.Clan
