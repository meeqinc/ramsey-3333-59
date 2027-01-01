import BoardFree

/-! Three colours inside each of the last two groups. The front part
of the fourth group is also in the sender's neighbourhood, so even
the colours of its old edges require no assumptions. -/
namespace Schur.Join.Board
open Sixteen
variable {m : Tables} {E : Edges} {u v : Nat → Nat} {nz nw n s j d x i : Nat}
  {P V : List Nat}

def part (E : Edges) (s : Nat) : Edges := fun x y => E (s+x) (s+y)

theorem segment (g : Good E V P) (h : ∀ a < n, s+a ∈ V) :
    Good (part E s) (List.range n) P := by
  refine ⟨List.nodup_range,g.colors,?_,?_,?_⟩
  · intro a ha b hb
    exact g.symm _ (h _ (List.mem_range.mp ha)) _ (h _ (List.mem_range.mp hb))
  · intro a ha b hb ne
    exact g.uses _ (h _ (List.mem_range.mp ha)) _ (h _ (List.mem_range.mp hb)) (by omega)
  intro a ha b hb c hc ab ac bc
  exact g.triangle _ (h _ (List.mem_range.mp ha)) _ (h _ (List.mem_range.mp hb))
    _ (h _ (List.mem_range.mp hc)) (by omega) (by omega) (by omega)

variable (p : View E m u v nz nw)
include p

theorem View.zGraph : Good (part E (firstZ m)) (List.range nz) [0,1,3] := by
  have len := p.total
  unfold firstW at len
  have z := p.good.neighbors (v:=0) (by simp) 2
  change Good E (nbr E (List.range 59) 0 2) [0,1,3] at z
  apply segment z
  intro a ha
  have pos : firstZ m+a ≠ 0 := by unfold firstZ;omega
  exact (nbr_mem p.good).mpr ⟨List.mem_range.mpr (by omega),pos,
    (p.first _ (by omega) pos).trans (inZ (m:=m) (r:=0) (f:=id) (g:=id) (z:=id) (h:=id) ha).2⟩

theorem View.wGraph : Good (part E (firstW m nz)) (List.range nw) [0,1,2] := by
  have len := p.total
  have z := p.good.neighbors (v:=0) (by simp) 3
  change Good E (nbr E (List.range 59) 0 3) [0,1,2] at z
  apply segment z
  intro a ha
  have pos : firstW m nz+a ≠ 0 := by unfold firstW firstZ;omega
  exact (nbr_mem p.good).mpr ⟨List.mem_range.mpr (by omega),pos,
    (p.first _ (by omega) pos).trans
      (inW (m:=m) (nz:=nz) (a:=a) (r:=0) (f:=id) (g:=id) (z:=id) (h:=id)).2⟩

theorem View.wMarked (ha : j < m.rest.length) :
    firstW m nz+j < 59 ∧ E (firstZ m) (firstW m nz+j) = 2 := by
  have nd : m.rest.Nodup := List.filter_sublist.nodup List.nodup_range
  have hit := memSection.mp (show m.rest[j] ∈ m.rest from List.getElem_mem ha)
  have t : link m u v nz m.rest[j] = firstW m nz+j := by
    simp [link,Ne.symm hit.2.1,hit.2.2,nd.idxOf_getElem j ha]
  have lt := p.indices _ hit.1
  rw [t] at lt
  have z := p.caps.2.2.1
  exact ⟨lt,(p.exactT _ lt (by unfold firstW;omega)).mpr ⟨_,hit.1,t⟩⟩

theorem View.wFront (hd : d ≤ m.rest.length) :
    Good (part E (firstW m nz)) (List.range d) [0,1] := by
  have len := p.total
  have nzpos := p.caps.2.2.1
  have sv : firstZ m ∈ List.range 59 := List.mem_range.mpr (by unfold firstW at len;omega)
  have z := p.good.neighbors sv 2
  have h : Good (part E (firstW m nz)) (List.range d) [0,1,3] := by
    apply segment z
    intro a ha
    have a' := p.wMarked (Nat.lt_of_lt_of_le ha hd)
    exact (nbr_mem p.good).mpr ⟨List.mem_range.mpr a'.1,by unfold firstW;omega,a'.2⟩
  refine ⟨h.vertices,by decide,h.symm,?_,h.triangle⟩
  intro a ha b hb ne
  have sub (y) (hy : y ∈ List.range d) : y ∈ List.range nw := by
    have r := (p.wMarked (Nat.lt_of_lt_of_le (List.mem_range.mp hy) hd)).1
    exact List.mem_range.mpr (by omega)
  have l := h.uses a ha b hb ne
  have r := p.wGraph.uses a (sub a ha) b (sub b hb) ne
  simp at l r ⊢
  omega

theorem View.short (hd : d ≤ m.rest.length) (hx : x < d) (hi : i ∈ [0,1,2]) :
    (fiber (part E (firstW m nz) x) i (old d x)).length ≤ 2 := by
  have g := p.wFront hd
  have h := g.neighbors (List.mem_range.mpr hx) i
  simp at hi
  rcases hi with rfl|rfl|rfl
  · exact step zero h rfl
  · exact step zero h rfl
  have emp : fiber (part E (firstW m nz) x) 2 (old d x) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    have e := (nbr_mem g).mp hy
    have f := g.uses _ (List.mem_range.mpr hx) _ e.1 (Ne.symm e.2.1)
    simp [e.2.2] at f
  rw [emp]
  decide

end Schur.Join.Board
