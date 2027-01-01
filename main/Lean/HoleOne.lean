import HoleLookup

/-! The last row of the fifteen-long-row test is an exception if it is
short. On a long row, a complete set of observed neighbours in each
other colour fits in 14 vertices; taking just a subset is unnecessary. -/
namespace Schur.Join.Rect.Finish
open Board Sixteen Fourteen Slots Pentagon
open Reorder (One Two Flag)
variable {F : Edges} {w : Flag} {t u a c : Nat} {A B : List Nat}

def outside (F : Edges) (a c : Nat) :=
  (List.range 14).filter fun j => word F 16 a j == c

def visible (F : Edges) (t a c : Nat) :=
  (wheel t a c).map row ++ (outside F a c).map (col 16)

theorem room (ha : a<16) (hc : c ∈ [1,2,3]) :
    (outside F a c).length + rowCount F a ≤ 14 := by
  have k := zeros (F:=F) (m:=14) ha
  change _ = rowCount F a at k
  have sub : outside F a c ⊆ (List.range 14).filter (fun j => !(word F 16 a j == 0)) := by
    intro j hj
    obtain ⟨r,l⟩ := List.mem_filter.mp hj
    refine List.mem_filter.mpr ⟨r,?_⟩
    have b : c ≠ 0 := by simp at hc;omega
    simp [beq_iff_eq.mp l,b]
  have v := card_subset (List.filter_sublist.nodup List.nodup_range) sub
  have z := DoubleHit.splitLen (List.range 14) (fun j => word F 16 a j == 0)
  rw [List.length_range] at z
  unfold support at k
  unfold outside
  omega

theorem longSize (ha : a<16) (e : rowCount F a=5) (hc : c ∈ [1,2,3]) :
    (outside F a c).length ≤ 9 := by
  have := room (F:=F) ha hc
  omega

theorem covered (p : Base F 16 14 t u) (x : t=U ∨ t=T) (ha : a<16)
    (hc : c ∈ [1,2,3]) (e : rowCount F a=5) (h : Other F a) :
    lowTest (tape (localColors F c) (visible F t a c)) = true := by
  have q : Medium F 31 (row a) c := by
    simp at hc
    rcases hc with rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  obtain ⟨nd,under,sub,r⟩ := rows p x ha hc
  apply lowAccept q
  · refine List.nodup_append.mpr ⟨nd,?_,?_⟩
    · have d : (outside F a c).Nodup := List.filter_sublist.nodup List.nodup_range
      exact d.map (col 16) (by intro i j ne;unfold col;omega)
    intro i hi j hj eq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    have z := under _ hi
    unfold col at eq
    omega
  · intro i hi
    rcases List.mem_append.mp hi with l|l
    · exact sub l
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp l
    obtain ⟨d,h'⟩ := List.mem_filter.mp hk
    exact (nbr_mem p.good).mpr ⟨List.mem_range.mpr (colLt (List.mem_range.mp d) _),
      Ne.symm (outsideRow ha k),beq_iff_eq.mp h'⟩
  obtain ⟨i,j,k,l,s,z,_⟩ := r
  have b := longSize ha e hc
  simp only [visible,List.length_append,z,List.length_cons,List.length_nil,List.length_map]
  omega

def project (F : Edges) (t a : Nat) :=
  ∀ c ∈ [1,2,3], lowTest (tape (localColors F c) (visible F t a c)) = true

def penalty (F : Edges) (t a : Nat) :=
  if rowCount F a == 4 || !([1,2,3].all fun c =>
    lowTest (tape (localColors F c) (visible F t a c))) then 1 else 0

theorem wide (p : Base F 16 14 t u) (x : t=U ∨ t=T) (z : One F w) :
    total (List.range 16) (penalty F t) ≤ 7 := by
  obtain ⟨_,_,e,k,r⟩ := z
  refine Nat.le_trans (total_le ?_) k
  intro a ha
  by_cases d : e a = 0
  · have b := List.mem_range.mp ha
    obtain ⟨l,h⟩ := r a b d
    have m := List.all_eq_true.mpr (fun c (hc : c ∈ [1,2,3]) => covered p x b hc l h)
    simp [penalty,l,m]
  unfold penalty
  split <;> omega

end Schur.Join.Rect.Finish
