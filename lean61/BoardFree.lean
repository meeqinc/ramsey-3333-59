import BoardLift

/-! Reorder the suffix of a numbered chart, fixing all earlier labels.
Only the free vertices occur in the permutation under consideration. -/
namespace Schur.Join.Board
open Fourteen
variable {n d x a b c : Nat} {f : Nat → Nat} {E : Edges} {A W : List Nat}

def free (n d : Nat) := List.range' d (n-d)
def old (d x : Nat) := (List.range d).erase x
def Stays (d : Nat) (f : Nat → Nat) := ∀ i < d, f i = i

theorem splitRange (hd : d ≤ n) : List.range d ++ free n d = List.range n := by
  rw [List.range_eq_range',List.range_eq_range',free]
  have h := List.range'_append (s:=0) (m:=d) (n:=n-d) (step:=1)
  simpa [Nat.add_sub_of_le hd] using h

theorem freeOrder (hd : d ≤ n) (perm : W.Perm (free n d)) :
    ∃ f, Emb n f ∧ Stays d f ∧ (free n d).map f = W := by
  let V := List.range d ++ W
  have p : V.Perm (List.range n) := (perm.append_left _).trans (List.Perm.of_eq (splitRange hd))
  have nd := p.nodup_iff.mpr List.nodup_range
  have l : V.length = n := p.length_eq.trans List.length_range
  have h (i : Nat) (t : i < n) : i < V.length := by omega
  refine ⟨read V,⟨?_,?_⟩,?_,?_⟩
  · intro i t
    rw [read_at (h i t)]
    exact List.mem_range.mp (p.mem_iff.mp (List.getElem_mem _))
  · intro i j u v ne
    rw [read_at (h i u),read_at (h j v)]
    exact fun e => ne (nd.getElem_inj.mp e)
  · intro i hi
    rw [read_at (h i (by omega))]
    simp [V,List.getElem_append_left (by simpa using hi : i < (List.range d).length)]
  have size : W.length = n-d := by rw [perm.length_eq,free,List.length_range']
  apply List.ext_getElem
  · simp [free,size]
  intro i hi hj
  have il : d+i < n := by omega
  rw [List.getElem_map]
  simp only [free,List.getElem_range',Nat.one_mul]
  rw [read_at (h _ il)]
  simp [V,List.getElem_append_right (by simp : (List.range d).length ≤ d+i)]

def Straight (E : Edges) (n d x a b c : Nat) :=
  Star E x a b c (old d x) (free n d)

theorem organise (g : Good E (List.range n) [a,b,c]) (hx : x < d) (hd : d ≤ n)
    (short : ∀ i ∈ [a,b,c], (fiber (E x) i (old d x)).length ≤ 2) :
    ∃ f, Emb n f ∧ Stays d f ∧ ∀ F, Pulls n F E f → Straight F n d x a b c := by
  have q := (List.perm_cons_erase (List.mem_range.mpr hx)).symm
  have z : (x::(old d x ++ free n d)).Perm (List.range n) :=
    (q.append_right (free n d)).trans (List.Perm.of_eq (splitRange hd))
  obtain ⟨W,perm,h⟩ := makeStar (reorderGood g z .rfl) short
  obtain ⟨f,inj,fix,p⟩ := freeOrder hd perm
  refine ⟨f,inj,fix,fun F edges => starPull edges (Nat.lt_of_lt_of_le hx hd) ?_ ?_ ?_⟩
  · intro y hy
    exact Nat.lt_of_lt_of_le (List.mem_range.mp (List.mem_of_mem_erase hy)) hd
  · intro y hy
    have v := List.mem_range'_1.mp hy
    omega
  have k : (old d x).map f = old d x := by
    have e : (old d x).map f = (old d x).map id :=
      List.map_congr_left fun y hy => fix y (List.mem_range.mp (List.mem_of_mem_erase hy))
    simpa using e
  rwa [fix _ hx,k,p]

end Schur.Join.Board
