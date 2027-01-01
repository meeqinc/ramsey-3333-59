import Sixty

namespace Schur

/-- Restricting to a list that contains the whole given neighbourhood loses no edges in it. -/
theorem keepDegree {E : Edges} {L U P : List Nat} (g : Good E L P) (u : Good E U P)
    {v i : Nat} (vL : v ∈ L) (vU : v ∈ U) (sub : ∀ x ∈ U, x ∈ L)
    (keep : ∀ x ∈ nbr E L v i, x ∈ U) : deg E U i v = deg E L i v := by
  rw [degree_list u i v vU, degree_list g i v vL]
  apply Nat.le_antisymm
  · apply card_subset (u.neighbors vU i).vertices
    intro x h
    obtain ⟨m,a,b⟩ := (nbr_mem u).mp h
    exact (nbr_mem g).mpr ⟨sub x m,a,b⟩
  · apply card_subset (g.neighbors vL i).vertices
    intro x h
    obtain ⟨_,a,b⟩ := (nbr_mem g).mp h
    exact (nbr_mem u).mpr ⟨keep x h,a,b⟩

def NoActiveMark (n : Nat) : Prop :=
  ∀ {E : Edges} {L P : List Nat}, Good E L P → P.length = 4 → L.length = n →
  ∀ s ∈ L, ∀ i ∈ P, 15 ≤ deg E L i s → ∀ r ∈ nbr E L s i,
  ∀ j ∈ P, ∀ k ∈ P, i ≠ j → i ≠ k → j ≠ k → 15 ≤ deg E L j r → 15 ≤ deg E L k r →
  (deg E L i s = 16 ∨ deg E L j r = 16 ∨ deg E L k r = 16) → False

theorem liftMark {n : Nat} (big : 50 ≤ n) (none : NoActiveMark n) : NoActiveMark (n+1) := by
  intro E L P g hp hl s hs i hi ds r hr j hj k hk ij ik jk dj dk full
  have vr := ((nbr_mem g).mp hr).1
  let T := [s,r] ++ nbr E L s i ++ nbr E L r j ++ nbr E L r k
  have ls : (nbr E L s i).length ≤ 16 := by
    rw [show (nbr E L s i).length = _ from (degree_list g i s hs).symm]
    exact deg_le16 g hp hi hs
  have lj : (nbr E L r j).length ≤ 16 := by
    rw [show (nbr E L r j).length = _ from (degree_list g j r vr).symm]
    exact deg_le16 g hp hj vr
  have lk : (nbr E L r k).length ≤ 16 := by
    rw [show (nbr E L r k).length = _ from (degree_list g k r vr).symm]
    exact deg_le16 g hp hk vr
  have size : T.length ≤ 50 := by
    simp only [T,List.length_append,List.length_cons,List.length_nil]
    omega
  have outside : ∃ z ∈ L, z ∉ T := by
    apply Classical.byContradiction
    intro bad
    have all : ∀ z ∈ L, z ∈ T := by
      intro z hz
      exact Classical.byContradiction (fun e => bad ⟨z,hz,e⟩)
    have lim := card_subset g.vertices all
    omega
  obtain ⟨z,hz,free⟩ := outside
  let U := L.erase z
  have sub : ∀ x ∈ U, x ∈ L := fun _ h => List.mem_of_mem_erase h
  have keep : ∀ x ∈ L, x ∈ T → x ∈ U := by
    intro x xL xT
    have ne : x ≠ z := fun eq => free (eq ▸ xT)
    exact (List.mem_erase_of_ne ne).mpr xL
  have u : Good E U P := ⟨g.vertices.erase z,g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy w hw => g.triangle x (sub x hx) y (sub y hy) w (sub w hw)⟩
  have len : U.length = n := by unfold U; rw [List.length_erase_of_mem hz,hl]; omega
  have su := keep s hs (by simp [T])
  have ru := keep r vr (by simp [T])
  have si := keepDegree g u (i:=i) hs su sub (by
    intro x h; exact keep x ((nbr_mem g).mp h).1 (by simp [T,h]))
  have rj := keepDegree g u (i:=j) vr ru sub (by
    intro x h; exact keep x ((nbr_mem g).mp h).1 (by simp [T,h]))
  have rk := keepDegree g u (i:=k) vr ru sub (by
    intro x h; exact keep x ((nbr_mem g).mp h).1 (by simp [T,h]))
  have rem : r ∈ nbr E U s i := (nbr_mem u).mpr ⟨ru,((nbr_mem g).mp hr).2⟩
  apply none u hp len s su i hi (by omega) r rem j hj k hk ij ik jk (by omega) (by omega)
  rw [si,rj,rk]
  exact full

theorem transfer59 (h : NoActiveMark 59) (G : Four) : G.NoA :=
  liftMark (by decide : 50 ≤ 59) h G.good G.p G.n

theorem commonCheck (a : NoActiveMark 59) (b : ∀ G : Four, G.NoB)
    (d : ∀ G : Four, G.NoD) (f : ∀ G : Four, G.NoF)
    {c : Nat → Nat} {N : Nat} (h : Valid c 7 N) : N ≤ 12433 :=
  fromFourChecks (transfer59 a) b d f h
end Schur
