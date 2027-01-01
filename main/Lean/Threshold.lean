import HighPair

/-! Only edges crossing the degree threshold 15 need to be considered.
If no edge of a colour crosses, two nonempty sides would supply a large
complete graph on the other three colours. -/
namespace Schur
def ClosedHigh (E : Edges) (V : List Nat) (i : Nat) : Prop :=
  ∀ v ∈ V, 15 ≤ deg E V i v → ∀ w ∈ nbr E V v i, 15 ≤ deg E V i w

theorem lowerDeg {E V P} (g : Good E V P) (hp : P.length = 4)
    {v i} (vv : v ∈ V) (ip : i ∈ P) :
    V.length ≤ 1 + deg E V i v + 48 := by
  have a := sum_degrees g v vv
  rw [total_erase ip] at a
  have b := total_le (L:=P.erase i) (f:=fun j => deg E V j v) (g:=fun _ => 16)
    (fun _ h => deg_le16 g hp (List.mem_of_mem_erase h) vv)
  rw [total_const,List.length_erase_of_mem ip,hp] at b
  omega

theorem closedUniform {E V P} (g : Good E V P) (hp : P.length = 4)
    (big : 51 ≤ V.length) {i} (ip : i ∈ P) (closed : ClosedHigh E V i)
    {v} (vv : v ∈ V) (hi : 15 ≤ deg E V i v) (w) (wv : w ∈ V) :
    15 ≤ deg E V i w := by
  apply Classical.byContradiction
  intro lo
  let A := nbr E V v i
  let B := nbr E V w i
  have high : ∀ x ∈ A, 15 ≤ deg E V i x := closed v vv hi
  have low : ∀ x ∈ B, ¬15 ≤ deg E V i x := by
    intro x hx h
    obtain ⟨xv,ne,e⟩ := (nbr_mem g).mp hx
    exact lo (closed x xv h w ((nbr_mem g).mpr ⟨wv,Ne.symm ne,(g.symm x xv w wv).trans e⟩))
  have sub : ∀ x ∈ A ++ B, x ∈ V := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact ((nbr_mem g).mp h).1
    · exact ((nbr_mem g).mp h).1
  have ga : Good E A (P.erase i) := g.neighbors vv i
  have gb : Good E B (P.erase i) := g.neighbors wv i
  have nodes : (A ++ B).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨ga.vertices,gb.vertices,fun x hx y hy e => low y hy (e ▸ high x hx)⟩
  have cross : ∀ x ∈ A, ∀ y ∈ B, E x y ≠ i := by
    intro x hx y hy e
    have ne : y ≠ x := fun f => low y hy (f.symm ▸ high x hx)
    exact low y hy (closed x ((nbr_mem g).mp hx).1 (high x hx) y
      ((nbr_mem g).mpr ⟨((nbr_mem g).mp hy).1,ne,e⟩))
  have cols : ∀ x ∈ A ++ B, ∀ y ∈ A ++ B, x ≠ y → E x y ∈ P.erase i := by
    intro x hx y hy ne
    have xv := sub x hx
    have yv := sub y hy
    have ok := g.uses x xv y yv ne
    rcases List.mem_append.mp hx with xa|xb <;> rcases List.mem_append.mp hy with ya|yb
    · exact ga.uses x xa y ya ne
    · exact (List.mem_erase_of_ne (cross x xa y yb)).mpr ok
    · have c : E x y ≠ i := fun e => cross y ya x xb ((g.symm y yv x xv).trans e)
      exact (List.mem_erase_of_ne c).mpr ok
    · exact gb.uses x xb y yb ne
  have comb : Good E (A ++ B) (P.erase i) :=
    ⟨nodes,ga.colors,fun x hx y hy => g.symm x (sub x hx) y (sub y hy),cols,
      fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  have cap := three comb (by rw [List.length_erase_of_mem ip,hp])
  rw [List.length_append] at cap
  have u : A.length = deg E V i v := (degree_list g i v vv).symm
  have t : B.length = deg E V i w := (degree_list g i w wv).symm
  have := lowerDeg g hp wv ip
  omega

namespace Four
variable (G : Four)

def NoCross : Prop := ∀ i ∈ G.P, ClosedHigh G.E G.V i

theorem crossOnly (pair : HighPairForbidden) (keep : G.NoCross) (nf : G.NoF) : False := by
  have big : 51 ≤ G.V.length := by rw [G.n]; decide
  have none : ∀ v ∈ G.V, ¬G.Full v := by
    rintro v vv ⟨i,ip,full⟩
    obtain ⟨j,jp,ji,hj⟩ := G.second vv ip
    unfold d at full
    have eq := commonLim pair G.good G.p ip jp (Ne.symm ji)
      (fun x hx => ⟨closedUniform G.good G.p big ip (keep i ip) vv (by omega) x hx,
        closedUniform G.good G.p big jp (keep j jp) vv hj x hx⟩) vv
    exact (show (15:Nat) ≠ 16 by decide) (eq.symm.trans full)
  have nd : G.NoD := by
    intro _ s sv i ip hi r hr low
    have pos := keep i ip s sv hi r hr
    unfold d at low
    omega
  exact G.absentFull nd none nf

def NoCrossFull : Prop :=
  ∀ s ∈ G.V, ∀ i ∈ G.P, 15 ≤ G.d s i → ∀ r ∈ G.N s i, G.d r i ≤ 14 → G.Full r → False

def NoCrossFlat : Prop :=
  ∀ s ∈ G.V, ∀ i ∈ G.P, 15 ≤ G.d s i → ∀ r ∈ G.N s i, G.d r i ≤ 14 → ¬G.Full r → False

theorem keepThreshold (a : G.NoCrossFull) (b : G.NoCrossFlat) : G.NoCross := by
  intro i ip s sv hi r hr
  apply Classical.byContradiction
  intro low
  by_cases f : G.Full r
  · exact a s sv i ip hi r hr (show deg G.E G.V i r ≤ 14 by omega) f
  · exact b s sv i ip hi r hr (show deg G.E G.V i r ≤ 14 by omega) f

theorem crossHasPair (s i r : Nat) (_ip : i ∈ G.P) (hr : r ∈ G.N s i)
    (low : G.d r i ≤ 14) (full : G.Full r) :
    ∃ j ∈ G.P, ∃ k ∈ G.P, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ G.d r j = 16 ∧ 15 ≤ G.d r k := by
  obtain ⟨j,jp,fj⟩ := full
  obtain ⟨k,kp,kj,hk⟩ := G.second (G.m hr).1 jp
  have ij : i ≠ j := fun e => by subst j; omega
  have ik : i ≠ k := fun e => by subst k; omega
  exact ⟨j,jp,k,kp,ij,ik,Ne.symm kj,fj,hk⟩

theorem crossFlatDegrees {s i r} (ip : i ∈ G.P) (hr : r ∈ G.N s i)
    (low : G.d r i ≤ 14) (flat : ¬G.Full r) :
    G.d r i = 14 ∧ ∀ j ∈ G.P, j ≠ i → G.d r j = 15 := by
  obtain ⟨cap,bot⟩ := G.nofull (G.m hr).1 flat
  obtain ⟨j,jp,ji⟩ := G.other ip
  have := cap j jp
  have := bot j jp i ip ji
  refine ⟨by omega,?_⟩
  intro k kp ki
  have := cap k kp
  have := bot k kp i ip ki
  omega
end Four

theorem threshold60 (pair : HighPairForbidden) (a : ∀ G : Four, G.NoCrossFull)
    (b : ∀ G : Four, G.NoCrossFlat) (f : ∀ G : Four, G.NoF) : Bound 4 59 := by
  intro E L P g hp
  by_cases ok : L.length ≤ 59
  · exact ok
  let V := L.take 60
  have size : V.length = 60 := by simp only [V,List.length_take]; omega
  have sub : ∀ z ∈ V, z ∈ L := fun _ hz => List.mem_of_mem_take hz
  have gg : Good E V P :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  let G : Four := ⟨E,V,P,gg,size,hp⟩
  exact False.elim (G.crossOnly pair (G.keepThreshold (a G) (b G)) (f G))

theorem schurThreshold (pair : HighPairForbidden) (a : ∀ G : Four, G.NoCrossFull)
    (b : ∀ G : Four, G.NoCrossFlat) (f : ∀ G : Four, G.NoF)
    {c : Nat → Nat} {N : Nat} (hc : Valid c 7 N) : N ≤ 12433 :=
  conditionalBase (threshold60 pair a b f) hc
end Schur
