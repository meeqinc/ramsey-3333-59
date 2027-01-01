import LaceInside
import PearDirect
import Charge

/-! Compare two choices at a single position using a second position
as a fixed reference. The ambient order is unrestricted. -/
namespace Schur.Lace
variable {E : Edges} {V P A : List Nat} {i j z r : Nat}

def Available (E : Edges) (V P A : List Nat) (j : Nat) :=
  ∀ x∈A, ∃ c∈P.erase j, 15≤deg E V c x

def Selected (E : Edges) (V P A : List Nat) (j i : Nat) :=
  ∀ x∈A, 15≤deg E V i x ∧ ∀ c∈P, c≠j → 15≤deg E V c x → c=i

theorem select (q : Checks) (g : Good E V P) (four : P.length=4) (jp : j∈P)
    (s : A⊆V) (sub : Good E A (P.erase j)) (n : A.length=16)
    (a : Available E V P A j) :
    ∃ i∈P.erase j, Selected E V P A j i := by
  have pick (x : Nat) : ∃ c, x∈A → c∈P.erase j ∧ 15≤deg E V c x := by
    by_cases w : x∈A
    · obtain ⟨c,cp,mc⟩ := a x w
      exact ⟨c,fun _ => ⟨cp,mc⟩⟩
    exact ⟨0,fun e => (w e).elim⟩
  let h := fun x => Classical.choose (pick x)
  have ok (x) (hx : x∈A) : h x∈P.erase j ∧ 15≤deg E V (h x) x :=
    Classical.choose_spec (pick x) hx
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (show 0<A.length by omega)
  refine ⟨h u,(ok u hu).1,?_⟩
  intro x hx
  have same : ∀ y∈A, h y=h u := fun y hy => equal q g four jp s sub n h ok hy hu
  refine ⟨same x hx ▸ (ok x hx).2,?_⟩
  intro c cp cj high
  obtain ⟨y,ey⟩ := List.length_pos_iff_exists_mem.mp (show 0<(A.erase x).length by
    rw [List.length_erase_of_mem hx]; omega)
  have hy := List.mem_of_mem_erase ey
  have ne : y≠x := fun e => sub.vertices.not_mem_erase (e ▸ ey)
  let f := fun v => if v=x then c else h v
  have test (v) (hv : v∈A) : f v∈P.erase j ∧ 15≤deg E V (f v) v := by
    by_cases e : v=x
    · subst v; simpa [f] using And.intro ((List.mem_erase_of_ne cj).mpr cp) high
    simpa [f,e] using ok v hv
  simpa [f,ne,same y hy] using equal q g four jp s sub n f test hx hy

theorem atFull (q : Checks) (g : Good E V P) (four : P.length=4) (jp : j∈P)
    (zv : z∈V) (n : deg E V j z=16) (a : Available E V P (nbr E V z j) j) :
    ∃ i∈P.erase j, Selected E V P (nbr E V z j) j i :=
  select q g four jp (fun _ h => ((nbr_mem g).mp h).1) (g.neighbors zv j)
    ((degree_list g j z zv).symm.trans n) a

theorem commonFive (g : Good E V P) (four : P.length=4) (jp : j∈P) (ip : i∈P.erase j)
    (zv : z∈V) (n : deg E V j z=16) (hr : r∈nbr E V z j) :
    (nbr E (nbr E V z j) r i).length=5 := by
  have u := g.neighbors zv j
  have a : (P.erase j).length=3 := by rw [List.length_erase_of_mem jp,four]
  have e : (nbr E V z j).length=16 := (degree_list g j z zv).symm.trans n
  have t := Charge.threeDegree u a ip hr
  have h := degree_list u i r hr
  unfold nbr at *
  omega

/-- A full neighbourhood with a second colour at every vertex forces
a low vertex in each of the overlapping neighbourhoods. -/
theorem eachExit (q : Checks) (g : Good E V P) (four : P.length=4) (jp : j∈P)
    (zv : z∈V) (n : deg E V j z=16) (a : Available E V P (nbr E V z j) j) :
    ∃ i∈P.erase j, Selected E V P (nbr E V z j) j i ∧
      ∀ r∈nbr E V z j, ∃ y∈nbr E V r i, deg E V j y≤14 := by
  obtain ⟨i,ip,h⟩ := atFull q g four jp zv n a
  have ji : j≠i := fun e => g.colors.not_mem_erase (e.symm ▸ ip)
  exact ⟨i,ip,h,fun _ e => Pear.exit g four zv jp (List.mem_of_mem_erase ip) ji n
    (fun _ w => (h _ w).1) e⟩

end Schur.Lace
