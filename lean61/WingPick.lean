import WingNames

/-! At order 63 the degree deficit is two. In a full neighbourhood
each vertex can choose some other full colour. One of the three
classes thus obtained is too large to be a monochromatic clique. -/
namespace Schur.Wing
variable {E : Edges} {V P A : List Nat} {z x y i j : Nat}

theorem pairLower (g : Good E V P) (p : P.length = 4)
    (xv : x ∈ V) (ip : i ∈ P) (jp : j ∈ P) (ne : i ≠ j) :
    V.length ≤ 33 + deg E V i x + deg E V j x := by
  have j' := (List.mem_erase_of_ne (Ne.symm ne)).mpr jp
  have b : total ((P.erase i).erase j) (fun k => deg E V k x) ≤
      total ((P.erase i).erase j) (fun _ => 16) :=
    total_le fun k h => deg_le16 g p (List.mem_of_mem_erase (List.mem_of_mem_erase h)) xv
  rw [total_const,List.length_erase_of_mem j',List.length_erase_of_mem ip,p] at b
  have s := sum_degrees g x xv
  rw [total_erase ip,total_erase j'] at s
  omega

theorem fullOne (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (xv : x ∈ V) : ∃ j ∈ P, deg E V j x = 16 := by
  apply Classical.byContradiction
  intro none
  have b : total P (fun k => deg E V k x) ≤ total P (fun _ => 15) := by
    apply total_le
    intro k h
    have ne : deg E V k x ≠ 16 := fun e => none ⟨k,h,e⟩
    have := deg_le16 g p h xv
    omega
  rw [total_const,p,sum_degrees g x xv] at b
  omega

theorem anotherFull (g : Good E V P) (p : P.length=4) (n : 63≤V.length)
    (xv : x ∈ V) (jp : j ∈ P) :
    ∃ i ∈ P.erase j, deg E V i x = 16 := by
  apply Classical.byContradiction
  intro none
  have b : total (P.erase j) (fun k => deg E V k x) ≤
      total (P.erase j) (fun _ => 15) := by
    apply total_le
    intro k h
    have ne : deg E V k x ≠ 16 := fun e => none ⟨k,h,e⟩
    have := deg_le16 g p (List.mem_of_mem_erase h) xv
    omega
  rw [total_const,List.length_erase_of_mem jp,p] at b
  have s := sum_degrees g x xv
  rw [total_erase jp] at s
  have := deg_le16 g p jp xv
  omega

theorem smallClique (g : Good E V P) (nd : A.Nodup) (sub : A ⊆ V)
    (cl : ∀ x ∈ A, ∀ y ∈ A, x≠y → E x y = i) : A.length ≤ 2 := by
  have h : Good E A [i] := by
    refine ⟨nd,by simp,fun a ha b hb => g.symm _ (sub ha) _ (sub hb),?_,?_⟩
    · exact fun a ha b hb ne => List.mem_singleton.mpr (cl a ha b hb ne)
    exact fun a ha b hb c hc => g.triangle _ (sub ha) _ (sub hb) _ (sub hc)
  exact step zero h rfl

theorem pickPair (g : Good E V P) (p : P.length=4) (nd : A.Nodup) (av : A ⊆ V)
    (big : 6<A.length) (jp : j ∈ P)
    (other : ∀ x ∈ A, ∃ i ∈ P.erase j, deg E V i x=16) :
    ∃ i ∈ P.erase j, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ E x y ≠ i ∧
      deg E V i x=16 ∧ deg E V i y=16 := by
  classical
  let f := fun x => if h : x ∈ A then Classical.choose (other x h) else 0
  have spec (x) (h : x ∈ A) : f x ∈ P.erase j ∧ deg E V (f x) x=16 := by
    rw [show f x = Classical.choose (other x h) from dite_eq_left h]
    exact Classical.choose_spec (other x h)
  apply Classical.byContradiction
  intro bad
  have cap : A.length ≤ (P.erase j).length*2 := by
    apply countColors (f:=f) (fun x hx => (spec x hx).1)
    intro i hi
    apply smallClique (i:=i) g (List.filter_sublist.nodup nd)
      (fun _ h => av (inFiber.mp h).1)
    intro x h y k ne
    obtain ⟨hx,fx⟩ := inFiber.mp h
    obtain ⟨hy,fy⟩ := inFiber.mp k
    apply Classical.byContradiction
    intro diff
    exact bad ⟨i,hi,x,hx,y,hy,ne,diff,fx ▸ (spec x hx).2,fy ▸ (spec y hy).2⟩
  rw [List.length_erase_of_mem jp,p] at cap
  omega

end Schur.Wing
