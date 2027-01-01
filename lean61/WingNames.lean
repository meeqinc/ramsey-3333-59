import WingReject

/-! Permute the colours after selecting the two arms. -/
namespace Schur.Wing
variable {E F : Edges} {V P : List Nat} {z r u x y i j k : Nat}

structure Names (E F : Edges) (V P : List Nat) (i j : Nat) : Prop where
  good : Good F V colours
  first : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (F x y = 0 ↔ E x y = i)
  second : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (F x y = 1 ↔ E x y = j)

theorem rename (g : Good E V P) (p : P.length=4)
    (ip : i ∈ P) (jp : j ∈ P) (ne : i ≠ j) :
    ∃ F, Names E F V P i j := by
  let Q := i :: j :: (P.erase i).erase j
  have ji := (List.mem_erase_of_ne (Ne.symm ne)).mpr jp
  have len : Q.length=4 := by
    simp only [Q,List.length_cons,List.length_erase_of_mem ji,List.length_erase_of_mem ip,p]
  have inQ (a) (h : a ∈ P) : a ∈ Q := by
    by_cases ai : a=i
    · simp [Q,ai]
    by_cases aj : a=j
    · simp [Q,aj]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne aj).mpr
      ((List.mem_erase_of_ne ai).mpr h)))
  let name := fun a => Q.idxOf a
  have inv (a) (h : a ∈ P) : Q[name a]? = some a := by
    have l := List.idxOf_lt_length_of_mem (inQ a h)
    exact (List.getElem?_eq_getElem l).trans (congrArg some (List.getElem_idxOf l))
  have exactName {a b} (ha : a ∈ P) (hb : b ∈ P) :
      name a = name b ↔ a=b := by
    constructor
    · intro e
      have h := inv a ha
      rw [e,inv b hb] at h
      exact (Option.some.inj h).symm
    exact congrArg name
  let F := fun a b => name (E a b)
  refine ⟨F,⟨g.vertices,List.nodup_range,?_,?_,?_⟩,?_,?_⟩
  · exact fun a ha b hb => congrArg name (g.symm _ ha _ hb)
  · intro a ha b hb ab
    apply List.mem_range.mpr
    rw [←len]
    exact List.idxOf_lt_length_of_mem (inQ _ (g.uses _ ha _ hb ab))
  · intro a ha b hb c hc ab ac bc e t
    have h := g.uses _ ha _ hb ab
    exact g.triangle _ ha _ hb _ hc ab ac bc
      ((exactName h (g.uses _ ha _ hc ac)).mp e)
      ((exactName (g.uses _ hb _ hc bc) h).mp t)
  · intro a ha b hb ab
    have zero : name i=0 := by simp [name,Q,List.idxOf_cons]
    rw [←zero]
    exact exactName (g.uses _ ha _ hb ab) ip
  intro a ha b hb ab
  have one : name j=1 := by simp [name,Q,List.idxOf_cons,ne]
  rw [←one]
  exact exactName (g.uses _ ha _ hb ab) jp

theorem sameNbr (g : Good E V P) (h : Good F V colours) (xv : x ∈ V)
    (same : ∀ y ∈ V, x ≠ y → (F x y = k ↔ E x y = i)) :
    (nbr F V x k).Perm (nbr E V x i) := by
  apply (List.perm_ext_iff_of_nodup (h.neighbors xv k).vertices
    (g.neighbors xv i).vertices).mpr
  intro y
  change y ∈ nbr F V x k ↔ y ∈ nbr E V x i
  rw [nbr_mem h,nbr_mem g]
  exact ⟨fun ⟨v,d,e⟩ => ⟨v,d,(same _ v (Ne.symm d)).mp e⟩,
    fun ⟨v,d,e⟩ => ⟨v,d,(same _ v (Ne.symm d)).mpr e⟩⟩

theorem sameDegree (g : Good E V P) (h : Good F V colours) (xv : x ∈ V)
    (same : ∀ y ∈ V, x ≠ y → (F x y = k ↔ E x y = i)) :
    deg F V k x = deg E V i x := by
  rw [degree_list h _ _ xv,degree_list g _ _ xv]
  exact (sameNbr g h xv same).length_eq

end Schur.Wing
