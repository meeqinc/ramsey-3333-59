import PatchInvariant

/-! Share the first colour-degree sums across all vertices of a subset. A precomputed 14 by 14 chart has the same values on every subset of its index range. -/
namespace Schur.Join.Rect.Patch
open Sixteen Fourteen Board Slots Pentagon Half Reorder
variable {F C : Edges} {n t u c a b z : Nat} {D : List Nat}

@[noinline] def tableOf (F : Edges) :=
  ((List.range 14).map fun x => ((List.range 14).map (F x)).toArray).toArray

def atCell (m : Array (Array Nat)) : Edges :=
  fun x y => (m[x]?.getD #[])[y]?.getD 3

def cache (F : Edges) : Edges := atCell (tableOf F)

theorem cached {x y : Nat} (F : Edges) (h : x < 14) (k : y < 14) :
    cache F x y = F x y := by simp [cache,atCell,tableOf,h,k]

def quick (F : Edges) (L : List Nat) :=
  let p := L.map (fun x => (x,seed F L x))
  (p.foldr (fun x s => x.2 + s) 0,
   p.foldr (fun x s => blend (p.foldr (fun y w => tone F x.1 y.1 * y.2 + w) 0 + x.2 * 4096) + s) 0)

theorem exactKey (F : Edges) (L : List Nat) : quick F L = key F L := by
  simp only [quick,List.foldr_map,key,accumulate,atPoint]

theorem ready (F : Edges) (L : List Nat) (sub : L ⊆ List.range 14) :
    quick (cache F) L = key F L := by
  rw [exactKey]
  apply invariant (g:=id) (by simp)
  intro i hi j hj
  rw [tone,tone,cached F (List.mem_range.mp (sub hi)) (List.mem_range.mp (sub hj))]
  rfl

theorem inRange {L : List Nat} {A : List Nat} (h : A ∈ picks L) : A ⊆ L := by
  induction L generalizing A with
  | nil =>
    have e : A=[] := by simpa [picks] using h
    exact e ▸ List.Subset.refl _
  | cons a L ih =>
    rw [picks] at h
    rcases List.mem_append.mp h with u|u
    · exact List.subset_cons_of_subset _ (ih u)
    obtain ⟨q,v,rfl⟩ := List.mem_map.mp u
    intro x hx
    exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun t => ih v t))

theorem matchChart {m v : Nat} (p : Medium F m v c)
    (nd : D.Nodup) (s : D ⊆ nbr F (List.range m) v c) (b : D.length≤14) :
    ∃ j<651, ∃ A∈picks (List.range 14), A.length=D.length ∧
      quick (localColors F c) D = quick (cache (paint (named j))) A ∧
      test 14 (named j) (localColors F c) D = true := by
  obtain ⟨j,hj,L,hL,len,k,v⟩ := consistent p nd s b
  exact ⟨j,hj,L,hL,len,by rw [ready _ _ (inRange hL),exactKey,k],v⟩

end Schur.Join.Rect.Patch
