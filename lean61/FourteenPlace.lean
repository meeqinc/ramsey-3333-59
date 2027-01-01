import FourteenNames
import SixteenPlace

/-! Fixed-colour fourteen-vertex representatives on an arbitrary ordered
palette. The placement covers every vertex, not only the chosen centre. -/
namespace Schur.Fourteen
open TriangleTree Sixteen
variable {E : Edges} {L R : List Nat} {k h : Nat}

theorem enumerate (g : Good E L R) (size : L.length = 14) :
    ∃ f : Nat → Nat, (∀ a, a < 14 → f a ∈ L) ∧
      (∀ a b, a < 14 → b < 14 → a ≠ b → f a ≠ f b) := by
  refine ⟨name L,?_,?_⟩
  · intro a ha
    rw [name_eq (show a < L.length by omega)]
    exact List.getElem_mem _
  intro a b ha hb ab e
  have u : a < L.length := by omega
  have w : b < L.length := by omega
  apply ab
  apply (List.Nodup.getElem?_inj u g.vertices).mp
  rw [List.getElem?_eq_getElem u,List.getElem?_eq_getElem w,←name_eq u,←name_eq w,e]

theorem place14 (cases14 : ExtendsToTable table 0) (n : Names)
    (g : Good E L R) (p : R.length = 3) (size : L.length = 14)
    (kp : k ∈ R) (hp : h ∈ R) (kh : k ≠ h) :
    ∃ i f, i < 651 ∧ Placed E L k h (named i) 14 f := by
  obtain ⟨a,mem,ne⟩ := enumerate g size
  have t := recolor g p kp hp kh
  let W : Edges := fun x y => relabel k h (E (a x) (a y))
  have em : ∀ x ∈ V, a x ∈ L := fun x hx => mem x (List.mem_range.mp hx)
  have eq : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → a x ≠ a y := fun x hx y hy =>
    ne _ _ (List.mem_range.mp hx) (List.mem_range.mp hy)
  have well : Valid W := by
    refine ⟨List.nodup_range,List.nodup_range,?_,?_,?_⟩
    · exact fun x hx y hy => t.symm _ (em x hx) _ (em y hy)
    · exact fun x hx y hy e => t.uses _ (em x hx) _ (em y hy) (eq x hx y hy e)
    · exact fun x hx y hy z hz r s u =>
        t.triangle _ (em x hx) _ (em y hy) _ (em z hz) (eq x hx y hy r)
          (eq x hx z hz s) (eq y hy z hz u)
  obtain ⟨i,f,hi,m,entries⟩ := rename n well (cases14 W well (empty W))
  have aa : ∀ x, x < 14 → (a ∘ f) x ∈ L := fun x hx => mem _ (m.lt _ hx)
  have bb : ∀ x y, x < 14 → y < 14 → x ≠ y → (a ∘ f) x ≠ (a ∘ f) y :=
    fun x y hx hy d => ne _ _ (m.lt _ hx) (m.lt _ hy) (m.ne _ _ hx hy d)
  exact ⟨i,a ∘ f,hi,⟨aa,bb,covers size aa bb,entries⟩⟩

end Schur.Fourteen
