import FiftyNine

/-!
One local obstruction for every order: a 16-set and another high
neighbourhood whose members are high in both colours.
The finite obstruction is an input, not an added axiom.
-/
namespace Schur

def HighPairForbidden : Prop :=
  ∀ {E : Edges} {L P : List Nat}, Good E L P → P.length = 4 →
  ∀ r ∈ L, ∀ i ∈ P, ∀ j ∈ P, i ≠ j → deg E L i r = 16 → 15 ≤ deg E L j r →
  (∀ x ∈ nbr E L r i, 15 ≤ deg E L i x ∧ 15 ≤ deg E L j x) →
  (∀ y ∈ nbr E L r j, 15 ≤ deg E L i y ∧ 15 ≤ deg E L j y) → False

theorem commonLim (h : HighPairForbidden)
    {E : Edges} {L P : List Nat} (g : Good E L P) (hp : P.length = 4)
    {i j : Nat} (ip : i ∈ P) (jp : j ∈ P) (ij : i ≠ j)
    (common : ∀ x ∈ L, 15 ≤ deg E L i x ∧ 15 ≤ deg E L j x)
    {v : Nat} (vv : v ∈ L) : deg E L i v = 15 := by
  have low := (common v vv).1
  have cap := deg_le16 g hp ip vv
  have miss : deg E L i v ≠ 16 := by
    intro full
    exact h g hp v vv i ip j jp ij full (common v vv).2
      (fun x hx => common x ((nbr_mem g).mp hx).1)
      (fun y hy => common y ((nbr_mem g).mp hy).1)
  omega

theorem commonEven (h : HighPairForbidden)
    {E : Edges} {L P : List Nat} (g : Good E L P) (hp : P.length = 4)
    {i j : Nat} (ip : i ∈ P) (jp : j ∈ P) (ij : i ≠ j)
    (common : ∀ x ∈ L, 15 ≤ deg E L i x ∧ 15 ≤ deg E L j x) : L.length % 2 = 0 := by
  have each : ∀ v ∈ L, deg E L i v = 15 := fun _ vv => commonLim h g hp ip jp ij common vv
  have r := total_eq (L:=L) (f:=deg E L i) (g:=fun _ => 15) each
  obtain ⟨m,hm⟩ := handshake (X:=L) (a:=bit E i)
    (bit_symm g i) (fun x _ => by simp [bit])
  unfold deg at r
  rw [hm,total_const] at r
  omega

theorem highPair60 (h : HighPairForbidden) (G : Four) : G.NoB := by
  intro i ip j jp ij joint
  obtain ⟨v,vv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < G.V.length by rw [G.n]; decide)
  have a := commonLim h G.good G.p ip jp ij
    (fun x hx => ⟨(joint x hx).1,(joint x hx).2.1⟩) vv
  have b := commonLim h G.good G.p jp ip (Ne.symm ij)
    (fun x hx => ⟨(joint x hx).2.1,(joint x hx).1⟩) vv
  rcases (joint v vv).2.2 with e|e
  · exact (show (15:Nat) ≠ 16 by decide) (a.symm.trans e)
  · exact (show (15:Nat) ≠ 16 by decide) (b.symm.trans e)

theorem highPair59 (h : HighPairForbidden) (G : F59) (un : G.Unmarked) :
    ∃ v ∈ G.V, ∃ i ∈ G.P, G.Solo v i := by
  rcases G.reduction59 with a|b|c
  · exact a
  · exact False.elim (b un)
  obtain ⟨i,ip,j,jp,ij,hi,hj,_⟩ := c
  have e := commonEven h G.good G.p ip jp ij (fun x hx => ⟨hi x hx,hj x hx⟩)
  rw [G.n] at e
  contradiction

theorem atMost58 (h : HighPairForbidden) (un : ∀ G : F59, G.Unmarked)
    (p : ∀ G : F59, ∀ v ∈ G.V, ∀ i ∈ G.P, ¬G.Solo v i) : Bound 4 58 := by
  intro E L P g hp
  by_cases ok : L.length ≤ 58
  · exact ok
  let V := L.take 59
  have size : V.length = 59 := by simp only [V,List.length_take]; omega
  have sub : ∀ z ∈ V, z ∈ L := fun _ hz => List.mem_of_mem_take hz
  have gg : Good E V P :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  let G : F59 := ⟨E,V,P,gg,size,hp⟩
  obtain ⟨v,vv,i,ip,solo⟩ := highPair59 h G (un G)
  exact False.elim (p G v vv i ip solo)

theorem fromThreeChecks59 (h : HighPairForbidden) (un : ∀ G : F59, G.Unmarked)
    (p : ∀ G : F59, ∀ v ∈ G.V, ∀ i ∈ G.P, ¬G.Solo v i)
    {c : Nat → Nat} {N : Nat} (hc : Valid c 7 N) : N ≤ 12223 :=
  middle hc (step (step (atMost58 h un p)))

end Schur
