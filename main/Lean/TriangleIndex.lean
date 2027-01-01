import TriangleTree
import ThreeClasses

/-! Reductions from arbitrary natural vertex labels to the fixed index set
of the certificate checker. Only the two specified stars are ordered. -/
namespace Schur.TriangleTree
variable {F : Graph} {x y i j : Nat} {L R P U W : List Nat}

theorem down (g : Good F L P) (nd : R.Nodup) (sub : R ⊆ L) : Good F R P :=
  ⟨nd,g.colors,fun a ha b hb => g.symm a (sub ha) b (sub hb),
    fun a ha b hb => g.uses a (sub ha) b (sub hb),
    fun a ha b hb d hd => g.triangle a (sub ha) b (sub hb) d (sub hd)⟩

theorem reorder {f : Nat → Nat} {t : List Nat} (e : (R.map f).Perm t) :
    ∃ S, R.Perm S ∧ S.map f = t := by
  induction t generalizing R with
  | nil =>
    have h := e.length_eq
    simp at h
    subst R
    exact ⟨[],List.Perm.nil,rfl⟩
  | cons a t ih =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (e.mem_iff.mpr (List.mem_cons_self ..))
    have pm := List.perm_cons_erase hu
    have ee := (pm.map f).symm.trans e
    obtain ⟨S,hS,tS⟩ := ih ee.cons_inv
    exact ⟨u::S,pm.trans (hS.cons u),by simp [tS]⟩

def name (L : List Nat) (i : Nat) := L.getD i 0
def matrix (F : Graph) (L : List Nat) : Graph := fun i j => F (name L i) (name L j)

theorem name_eq (h : i < L.length) : name L i = L[i] := by
  simp [name,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

theorem name_mem (n : L.length=15) (h : i < 15) : name L i ∈ L := by
  rw [name_eq (n ▸ h : i < L.length)]
  exact List.getElem_mem _

theorem name_ne (nd : L.Nodup) (n : L.length=15) (a : i < 15) (b : j < 15)
    (ab : i ≠ j) : name L i ≠ name L j := by
  have hi : i < L.length := by omega
  have hj : j < L.length := by omega
  intro e
  apply ab
  apply (List.Nodup.getElem?_inj hi nd).mp
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,←name_eq hi,←name_eq hj,e]

theorem valid (g : Good F L [0,1,2]) (n : L.length = 15) : Valid (matrix F L) := by
  have neq := fun {a b} (ha : a < 15) (hb : b < 15) => name_ne g.vertices n ha hb
  refine ⟨fun _ _ a b => g.symm _ (name_mem n a) _ (name_mem n b),?_,?_⟩
  · intro a b ha hb ab
    have e := g.uses _ (name_mem n ha) _ (name_mem n hb) (neq ha hb ab)
    simp at e
    unfold matrix
    omega
  intro a b d ha hb hd ab ad bd r t
  exact g.triangle _ (name_mem n ha) _ (name_mem n hb) _ (name_mem n hd)
    (neq ha hb ab) (neq ha hd ad) (neq hb hd bd) r t.symm

def pair (F : Graph) (x y u : Nat) := 3 * F x u + F y u

theorem label_lt (g : Good F (x::y::R) [0,1,2]) (hu : i ∈ R) :
    F x i < 3 ∧ F y i < 3 := by
  have nd := g.vertices
  simp at nd
  have xi : x ≠ i := fun e => nd.1.2 (e.symm ▸ hu)
  have yi : y ≠ i := fun e => nd.2.1 (e.symm ▸ hu)
  have a := g.uses x (by simp) i (by simp [hu]) xi
  have b := g.uses y (by simp) i (by simp [hu]) yi
  simp at a b
  omega

theorem starFacts {C : Graph} (g : Valid C) {s z : Nat} (h : Known C s)
    (z2 : 2 ≤ z) (z15 : z + R.length ≤ 15)
    (inc : ∀ j, j < R.length → C 0 (z+j) = F x (name R j) ∧ C 1 (z+j) = F y (name R j)) :
    Known C (stars (R.map (pair F x y)) s z) := by
  induction R generalizing z s with
  | nil => exact h
  | cons a R ih =>
    rw [List.length_cons] at z15
    have az : z < 15 := by omega
    have b := inc 0 (by simp)
    have ea : C 0 z = F x a := b.1
    have eb : C 1 z = F y a := b.2
    have bnd := g.col 1 z (by decide) az (by omega)
    have ca : C 0 z = pair F x y a / 3 := by unfold pair; omega
    have cb : C 1 z = pair F x y a % 3 := by unfold pair; omega
    have p := h.more g (by decide) az (by omega) ca
    have q := p.more g (by decide) az (by omega) cb
    simp only [List.map_cons,stars]
    apply ih q (by omega) (by omega)
    intro j hj
    have d := inc (j+1) (by simp [hj])
    simpa only [name,List.getD_cons_succ,show z + (j+1) = z+1+j by omega] using d

theorem byProfile {t : List Nat} (g : Good F (x::y::R) [0,1,2]) (n : R.length=13)
    (uv : F x y = 0) (p : (R.map (pair F x y)).Perm t) (bad : Absent t) : False := by
  obtain ⟨S,pm,rfl⟩ := reorder p
  have ps := (pm.cons y).cons x
  have g' := down g (ps.nodup g.vertices) ps.symm.subset
  have sn := pm.length_eq.symm.trans n
  have v := valid g' (by simp [sn])
  apply bad _ v
  have e : matrix F (x::y::S) 0 1 = 0 := uv
  have h := (empty _).more v (by decide) (by decide) (by decide) e
  apply starFacts v h (by decide) (by omega)
  intro j _
  rw [Nat.add_comm 2 j]
  exact ⟨rfl,rfl⟩

end Schur.TriangleTree
