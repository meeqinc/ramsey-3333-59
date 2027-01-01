import TriangleIndex

namespace Schur.TriangleTree
open DoubleHit TwoAcross

def ordered (a b c d e f g h : Nat) :=
  List.replicate a 1 ++ List.replicate b 2 ++ List.replicate c 3 ++ List.replicate d 4 ++
  List.replicate e 5 ++ List.replicate f 6 ++ List.replicate g 7 ++ List.replicate h 8

structure Fits (a b c d e f g h : Nat) : Prop where
  sum : a+b+c+d+e+f+g+h = 13
  off : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ e ≤ 2 ∧ f ≤ 2 ∧ g ≤ 2
  box : 3 ≤ d
  row : a+b ≤ 4 ∧ c+d+e ≤ 5 ∧ f+g+h ≤ 5
  col : c+f ≤ 4 ∧ a+d+g ≤ 5 ∧ b+e+h ≤ 5

variable {F : Graph} {x y i j : Nat} {L R : List Nat}

theorem order (range : ∀ u ∈ L, 0 < u ∧ u < 9) :
    L.Perm (ordered (L.count 1) (L.count 2) (L.count 3) (L.count 4)
      (L.count 5) (L.count 6) (L.count 7) (L.count 8)) := by
  apply List.perm_iff_count.mpr
  intro k
  by_cases cases : 0 < k ∧ k < 9
  · rcases (by omega : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8) with
      a|a|a|a|a|a|a|a <;> subst k <;>
      simp [ordered,List.count_append,List.count_replicate]
  have z := List.count_eq_zero_of_not_mem (show k ∉ L from fun t => cases (range k t))
  have ne : ∀ x, 0 < x → x < 9 → x ≠ k := by omega
  simp only [ordered,List.count_append,List.count_replicate,beq_iff_eq,z]
  simp [ne 1 (by decide) (by decide),ne 2 (by decide) (by decide),
    ne 3 (by decide) (by decide),ne 4 (by decide) (by decide),
    ne 5 (by decide) (by decide),ne 6 (by decide) (by decide),
    ne 7 (by decide) (by decide),ne 8 (by decide) (by decide)]

theorem countPair (i : Nat) :
    (R.map (pair F x y)).count i = (fiber (pair F x y) i R).length := by
  simp [List.count_eq_length_filter,List.filter_map,fiber,Function.comp_def]

theorem off (q : Good F (x::y::R) [0,1,2]) (ip : i ∈ [0,1,2])
    (jp : j ∈ [0,1,2]) (ne : i ≠ j) :
    (R.map (pair F x y)).count (3*i+j) ≤ 2 := by
  rw [countPair]
  let A := fiber (pair F x y) (3*i+j) R
  have nd := q.vertices
  simp at nd
  have ad : A.Nodup := List.filter_sublist.nodup nd.2.2
  have sub : A ⊆ x::y::R := fun {_} h => List.mem_cons_of_mem x
    (List.mem_cons_of_mem y (inFiber.mp h).1)
  have fact (a) (h : a ∈ A) : (x ≠ a ∧ F x a = i) ∧ (y ≠ a ∧ F y a = j) := by
    obtain ⟨ar,k⟩ := inFiber.mp h
    unfold pair at k
    have hn := label_lt q ar
    have hj : j < 3 := by simp at jp; omega
    exact ⟨⟨fun e => nd.1.2 (e.symm ▸ ar),by omega⟩,⟨fun e => nd.2.1 (e.symm ▸ ar),by omega⟩⟩
  have ci := inStar q (by simp : x ∈ x::y::R) sub (fun a h => (fact a h).1)
  have cj := inStar q (by simp : y ∈ x::y::R) sub (fun a h => (fact a h).2)
  have r := trim q ad (fun _ h => sub h) ci
  have t := trim r ad (fun _ h => h) cj
  have jj := (List.mem_erase_of_ne (Ne.symm ne)).mpr jp
  exact (show Bound 1 2 from step zero) t (by rw [List.length_erase_of_mem jj,List.length_erase_of_mem ip];rfl)

theorem countStar (q : Good F (x::R) [0,1,2]) (ip : i ∈ [0,1,2]) :
    (R.map (F x)).count i ≤ 5 := by
  have a := q.neighbors (by simp : x ∈ x::R) i
  rw [List.erase_cons_head] at a
  have b := (show Bound 2 5 from step (step zero)) a (by rw [List.length_erase_of_mem ip];rfl)
  simpa [List.count_eq_length_filter,List.filter_map,fiber,Function.comp_def] using b

def caps (t : List Nat) : Prop := t.count 0 ≤ 5 ∧ t.count 1 ≤ 5 ∧ t.count 2 ≤ 5

theorem asCaps (q : Good F (x::y::R) [0,1,2]) (eq : F x y = 0)
    {T : List Nat} (h : (R.map (F x)).Perm T) : caps (0::T) := by
  have p : ((y::R).map (F x)).Perm (0::T) := by rw [List.map_cons,eq];exact h.cons _
  unfold caps
  rw [← p.count_eq,← p.count_eq,← p.count_eq]
  exact ⟨countStar q (by simp),countStar q (by simp),countStar q (by simp)⟩

theorem rows (q : Good F (x::y::R) [0,1,2]) (eq : F x y = 0)
    {T : List Nat} (h : (R.map (pair F x y)).Perm T) :
    caps (0::T.map (· / 3)) ∧ caps (0::T.map (· % 3)) := by
  have e := q.symm y (by simp) x (by simp)
  have p : (x::y::R).Perm (y::x::R) := List.Perm.swap .. 
  have r := down q (p.nodup q.vertices) p.symm.subset
  constructor
  · apply asCaps q eq
    have v := h.map (· / 3)
    rw [List.map_map] at v
    have a : R.map (F x) = R.map ((· / 3) ∘ (pair F x y)) := by
      apply List.map_congr_left
      intro u hu
      have := label_lt q hu
      simp only [Function.comp_apply,pair]
      omega
    rw [a]
    exact v
  apply asCaps r (e.trans eq)
  have v := h.map (· % 3)
  rw [List.map_map] at v
  have a : R.map (F y) = R.map ((· % 3) ∘ (pair F x y)) := by
    apply List.map_congr_left
    intro u hu
    have := label_lt q hu
    simp only [Function.comp_apply,pair]
    omega
  rw [a]
  exact v

theorem rangePair (q : Good F (x::y::R) [0,1,2]) (eq : F x y = 0) :
    ∀ u ∈ R.map (pair F x y), 0 < u ∧ u < 9 := by
  intro u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  have k := label_lt q ha
  have nd := q.vertices
  simp at nd
  have c := q.triangle x (by simp) y (by simp) a (by simp [ha]) nd.1.1
    (fun e => nd.1.2 (e.symm ▸ ha)) (fun e => nd.2.1 (e.symm ▸ ha))
  unfold pair
  omega

theorem profile (q : Good F (x::y::R) [0,1,2]) (eq : F x y = 0) (len : R.length=13)
    (many : 3 ≤ (R.map (pair F x y)).count 4) :
    ∃ a b c d e f g h, Fits a b c d e f g h ∧
      (R.map (pair F x y)).Perm (ordered a b c d e f g h) := by
  have p := order (rangePair q eq)
  refine ⟨_,_,_,_,_,_,_,_,?_,p⟩
  have n := p.length_eq
  have le := rows q eq p
  constructor
  · simpa [ordered,len,Nat.add_assoc] using n.symm
  · exact ⟨off (i:=0) (j:=1) q (by simp) (by simp) (by decide),
      off (i:=0) (j:=2) q (by simp) (by simp) (by decide),
      off (i:=1) (j:=0) q (by simp) (by simp) (by decide),
      off (i:=1) (j:=2) q (by simp) (by simp) (by decide),
      off (i:=2) (j:=0) q (by simp) (by simp) (by decide),
      off (i:=2) (j:=1) q (by simp) (by simp) (by decide)⟩
  · exact many
  · have u := le.1
    simp [caps,ordered,List.count_append,List.count_replicate] at u
    omega
  have u := le.2
  simp [caps,ordered,List.count_append,List.count_replicate] at u
  omega

end Schur.TriangleTree
