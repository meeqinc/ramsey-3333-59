import Pivot

/-!
A sufficient pair of local exclusions. Only these two small-graph statements
are left as explicit inputs. No Ramsey theorem is imported.
-/
namespace Schur
def nbr (E : Edges) (L : List Nat) (x i : Nat) :=
  fiber (E x) i (L.erase x)

def Linked (E : Edges) (L : List Nat) (x i j : Nat) :=
  ∀ y ∈ nbr E L x i, deg E L i y = 16 ∧ deg E L j y = 16

def NoDouble : Prop :=
  ∀ {E : Edges} {L P : List Nat}, Good E L P → P.length = 4 →
  ∀ x ∈ L, ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
  deg E L i x = 16 → deg E L j x = 16 →
  Linked E L x i j → Linked E L x j i → False

def MarkAt (E : Edges) (L P : List Nat) (r i : Nat) :=
  ∃ j ∈ P, ∃ k ∈ P, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 15 ≤ deg E L j r ∧ 15 ≤ deg E L k r

def NoMark (n : Nat) (d : Nat) : Prop :=
  ∀ {E : Edges} {L P : List Nat}, Good E L P → P.length = 4 → L.length = n →
  ∀ s ∈ L, ∀ i ∈ P, d ≤ deg E L i s → ∀ r ∈ nbr E L s i, ¬ MarkAt E L P r i

theorem nbr_mem {E : Edges} {L P : List Nat} (g : Good E L P) {x i y : Nat} :
    y ∈ nbr E L x i ↔ y ∈ L ∧ y ≠ x ∧ E x y = i := by
  unfold nbr
  rw [inFiber]
  constructor
  · rintro ⟨hy,e⟩
    refine ⟨List.mem_of_mem_erase hy,?_,e⟩
    intro h
    subst y
    exact g.vertices.not_mem_erase hy
  · rintro ⟨hy,ne,e⟩
    exact ⟨(List.mem_erase_of_ne ne).mpr hy,e⟩

theorem saturation {E : Edges} {L P : List Nat} (g : Good E L P)
    (hp : P.length = 4) {x i z : Nat} (hx : x ∈ L) (hi : i ∈ P) (hz : z ∈ L)
    (size : deg E L i x = 16) (miss : z ∉ nbr E L x i) :
    ∃ y ∈ nbr E L x i, E y z = i := by
  apply Classical.byContradiction
  intro no
  let Y := nbr E L x i
  have old := g.neighbors hx i
  have sub : ∀ y ∈ Y, y ∈ L := fun y hy => ((nbr_mem g).mp hy).1
  have ext : ∀ y ∈ z::Y, y ∈ L := by
    intro y hy
    rcases List.mem_cons.mp hy with e|h
    · exact e.symm ▸ hz
    · exact sub y h
  have yz : ∀ y ∈ Y, E y z ∈ P.erase i := by
    intro y hy
    have ne : y ≠ z := fun e => miss (e ▸ hy)
    exact (List.mem_erase_of_ne (fun e => no ⟨y,hy,e⟩)).mpr (g.uses y (sub y hy) z hz ne)
  have augmented : Good E (z::Y) (P.erase i) := by
    refine ⟨List.nodup_cons.mpr ⟨miss,old.vertices⟩,old.colors,
       fun u hu v hv => g.symm u (ext u hu) v (ext v hv), ?_,
       fun u hu v hv w hw => g.triangle u (ext u hu) v (ext v hv) w (ext w hw)⟩
    intro u hu v hv hne
    rcases List.mem_cons.mp hu with rfl|a <;> rcases List.mem_cons.mp hv with rfl|b
    · exact False.elim (hne rfl)
    · rw [g.symm _ hz _ (sub v b)]
      exact yz v b
    · exact yz u a
    · exact old.uses u a v b hne
  have q := three augmented (by rw [List.length_erase_of_mem hi,hp])
  have eq : Y.length = 16 := (degree_list g i x hx).symm.trans size
  rw [List.length_cons,eq] at q
  omega

theorem total_erase {P : List Nat} {i : Nat} (hi : i ∈ P) (f : Nat → Nat) :
    total P f = f i + total (P.erase i) f := by
  induction P with
  | nil => simp at hi
  | cons a P ih =>
    by_cases e : a=i
    · subst a; simp
    · have m : i ∈ P := by simpa [Ne.symm e] using hi
      rw [List.erase_cons_tail (by simpa using e),total_cons,total_cons,ih m]
      omega

theorem received {E : Edges} {L P : List Nat} (g : Good E L P)
    (hp : P.length = 4) (hl : L.length = 61) {i r : Nat} (hi : i ∈ P) (hr : r ∈ L)
    (no : ¬ MarkAt E L P r i) :
    deg E L i r = 16 ∧ ∃ j ∈ P, j ≠ i ∧ deg E L j r = 16 := by
  let d := fun c => deg E L c r
  have bound : ∀ c ∈ P, d c ≤ 16 := fun c hc => deg_le16 g hp hc hr
  have t : total P d = 60 := by rw [show total P d = _ from sum_degrees g r hr,hl]
  have lef : (P.erase i).length = 3 := by rw [List.length_erase_of_mem hi,hp]
  rw [total_erase hi] at t
  have bi := bound i hi
  have h1 : ∃ j ∈ P.erase i, 15 ≤ d j := by
    apply Classical.byContradiction
    intro h
    have up : ∀ j ∈ P.erase i, d j ≤ 14 := by
      intro j hj
      have bad : ¬15 ≤ d j := fun w => h ⟨j,hj,w⟩
      omega
    have q := total_le (f:=d) (g:=fun _ => 14) up
    rw [total_const,lef] at q
    omega
  obtain ⟨j,hj,q⟩ := h1
  have hjp := List.mem_of_mem_erase hj
  have bj := bound j hjp
  have ji : j ≠ i := fun e => g.colors.not_mem_erase (e ▸ hj)
  have up : ∀ k ∈ (P.erase i).erase j, d k ≤ 14 := by
    intro k hk
    have e : k ∈ P.erase i := List.mem_of_mem_erase hk
    have ki : k ≠ i := fun a => g.colors.not_mem_erase (a ▸ e)
    have kj : k ≠ j := fun a => (g.colors.erase i).not_mem_erase (a ▸ hk)
    have bad : ¬15 ≤ d k :=
      fun w => no ⟨j,hjp,k,List.mem_of_mem_erase e,Ne.symm ji,Ne.symm ki,Ne.symm kj,q,w⟩
    omega
  have l := total_le (f:=d) (g:=fun _ => 14) up
  rw [total_const,List.length_erase_of_mem hj,lef] at l
  rw [total_erase hj] at t
  exact ⟨show d i = 16 by omega,j,hjp,ji,show d j = 16 by omega⟩

theorem forcedLink (nm : NoMark 61 16)
    {E : Edges} {L P : List Nat} (g : Good E L P) (hp : P.length = 4) (hl : L.length = 61)
    {v i j : Nat} (hv : v ∈ L) (hi : i ∈ P) (hj : j ∈ P) (ij : i ≠ j)
    (di : deg E L i v = 16) (dj : deg E L j v = 16) : Linked E L v i j := by
  intro x hx
  have a := (nbr_mem g).mp hx
  have full := (received g hp hl hi a.1 (nm g hp hl v hv i hi (by omega) x hx)).1
  have out : x ∉ nbr E L v j := by
    intro e
    exact ij (a.2.2.symm.trans ((nbr_mem g).mp e).2.2)
  obtain ⟨y,hy,e⟩ := saturation g hp hv hj a.1 dj out
  have b := (nbr_mem g).mp hy
  have dy := (received g hp hl hj b.1 (nm g hp hl v hv j hj (by omega) y hy)).1
  have ne : x ≠ y := fun eq => out (eq.symm ▸ hy)
  have hxy : x ∈ nbr E L y j := (nbr_mem g).mpr ⟨a.1,ne,e⟩
  exact ⟨full,(received g hp hl hj a.1 (nm g hp hl y b.1 j hj (by omega) x hxy)).1⟩

theorem local61 (nd : NoDouble) (nm : NoMark 61 16) : NoPivot := by
  intro E L P g hp hl i hi _ s hs ds
  have len : (nbr E L s i).length = 16 := (degree_list g i s hs).symm.trans ds
  have nonempty : ∃ r, r ∈ nbr E L s i := by
    revert len
    cases nbr E L s i with
    | nil => simp
    | cons x xs => exact fun _ => ⟨x,by simp⟩
  obtain ⟨r,h⟩ := nonempty
  have hr := ((nbr_mem g).mp h).1
  obtain ⟨di,j,hj,ji,dj⟩ := received g hp hl hi hr (nm g hp hl s hs i hi (by omega) r h)
  exact False.elim (nd g hp r hr i hi j hj (Ne.symm ji) di dj
    (forcedLink nm g hp hl hr hi hj (Ne.symm ji) di dj)
    (forcedLink nm g hp hl hr hj hi ji dj di))

theorem fromTwoChecks (nd : NoDouble) (nm : NoMark 61 16)
    {c : Nat → Nat} {N : Nat} (h : Valid c 7 N) : N ≤ 12643 :=
  ifNoPivot (local61 nd nm) h

end Schur
