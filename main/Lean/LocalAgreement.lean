import Windows
/-! Each colour of an arbitrary triangle-free tricolouring of at least
15 vertices is connected. Hence a high neighbourhood that avoids all
single-high vertices has a constant set of high colours. -/
namespace Schur
namespace Agreement
variable {E : Edges} {V P : List Nat} {i : Nat}

theorem side (g : Good E V P) (hp : P.length = 3) (big : 15 ≤ V.length)
    (ip : i ∈ P) (f : Nat → Nat)
    (agree : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → E u v = i → f u = f v)
    {u : Nat} (hu : u ∈ V) (one : f u = 1) :
    2 * V.length ≤ 22 + total V f := by
  have a := (Charge.threeDegree g hp ip hu).2
  obtain ⟨v,hv,uv,e⟩ := Reach.deg_pos (show 0 < deg E V i u by omega)
  have b := (Charge.threeDegree g hp ip hv).2
  have y : f v = 1 := (agree u hu v hv uv e).symm.trans one
  have upper : deg E V i u + deg E V i v ≤ total V f := by
    unfold deg
    rw [← total_add]
    apply total_le
    intro z hz
    unfold bit
    split
    · next x =>
      have o : f z = 1 := (agree u hu z hz x.1 x.2).symm.trans one
      split
      · next w =>
        exact (g.triangle u hu v hv z hz uv x.1 w.1 (e.trans x.2.symm) (w.2.trans e.symm)).elim
      omega
    split
    · next w =>
      have o : f z = 1 := (agree v hv z hz w.1 w.2).symm.trans y
      omega
    omega
  omega

theorem connected (g : Good E V P) (hp : P.length = 3) (big : 15 ≤ V.length)
    (ip : i ∈ P) (p : Nat → Prop)
    (agree : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → E u v = i → (p u ↔ p v)) :
    ∀ u ∈ V, ∀ v ∈ V, p u → p v := by
  classical
  intro u hu v hv a
  apply Classical.byContradiction
  intro b
  have s := side g hp big ip (fun x => if p x then 1 else 0)
    (fun r hr t ht ne e => by simp [agree r hr t ht ne e]) hu (by simp[a])
  have t := side g hp big ip (fun x => if p x then 0 else 1)
    (fun r hr t ht ne e => by simp [agree r hr t ht ne e]) hv (by simp[b])
  have z : total V (fun x => if p x then 1 else 0) +
      total V (fun x => if p x then 0 else 1) = V.length := by
    rw [← total_add]
    have h := total_eq (L:=V) (f:=fun x => (if p x then 1 else 0) + (if p x then 0 else 1))
      (g:=fun _ => 1) (fun x _ => by split <;> rfl)
    simpa using h
  omega
end Agreement

namespace F59
variable (G : F59) {i c v : Nat}
def AllB (v c : Nat) := ∀ x ∈ G.N v c, ¬G.One x

theorem agreement (buf : G.Buffered) (cp : c ∈ G.P)
    (vv : v ∈ G.V) (hi : G.Meets v c) (only : G.AllB v c)
    (ip : i ∈ G.P) :
    ∀ x ∈ G.N v c, ∀ y ∈ G.N v c, G.Meets x i → G.Meets y i := by
  by_cases e : i = c
  · subst i
    exact fun _ _ y hy _ => buf v vv c cp hi y hy (only y hy)
  have h : (G.N v c).length = G.d v c := (degree_list G.good c v vv).symm
  apply Agreement.connected (G.good.neighbors vv c) (by rw [List.length_erase_of_mem cp,G.p])
    (Nat.le_trans hi (Nat.le_of_eq h.symm)) ((List.mem_erase_of_ne e).mpr ip)
  intro u hu w hw ne a
  have uv := ((nbr_mem G.good).mp hu).1
  have wv := ((nbr_mem G.good).mp hw).1
  have t : w ∈ G.N u i := (nbr_mem G.good).mpr ⟨wv,Ne.symm ne,a⟩
  exact ⟨fun h => buf u uv i ip h w t (only w hw),
    fun h => buf w wv i ip h u (G.rev uv t) (only u hu)⟩

theorem uniformOther (buf : G.Buffered) (cp : c ∈ G.P)
    (vv : v ∈ G.V) (hi : G.Meets v c) (only : G.AllB v c) :
    ∃ j ∈ G.P, j ≠ c ∧ ∀ x ∈ G.N v c, G.Meets x j := by
  obtain ⟨x,hx⟩ := G.pick vv (i:=c) (Nat.le_trans (by decide : 1 ≤ 15) hi)
  obtain ⟨j,jp,ne,t⟩ := G.someOther ((nbr_mem G.good).mp hx).1 (only x hx) cp
  exact ⟨j,jp,ne,fun y hy => G.agreement buf cp vv hi only jp x hx y hy t⟩

theorem arrayBig (buf : G.Buffered) (cp : c ∈ G.P)
    (vv : v ∈ G.V) (hi : G.Meets v c) (only : G.AllB v c) :
    ∃ j ∈ G.P, j ≠ c ∧ 15 ≤ G.num j := by
  obtain ⟨j,jp,ne,h⟩ := G.uniformOther buf cp vv hi only
  have sub : G.N v c ⊆ G.richSet j :=
    fun x hx => G.inRichSet.mpr ⟨((nbr_mem G.good).mp hx).1,h x hx⟩
  have nd : (G.N v c).Nodup := (G.good.neighbors vv c).vertices
  have le := nd.length_le_of_subset sub
  rw [G.numRich] at le
  exact ⟨j,jp,ne,Nat.le_trans hi
    (Nat.le_trans (Nat.le_of_eq (degree_list G.good c v vv)) le)⟩

theorem markAvoidsSolo (nm : NoMark 59 16) (cp : c ∈ G.P)
    (common : G.Common c) (vv : v ∈ G.V) (mv : MarkAt G.E G.V G.P v c) :
    G.AllB v c := by
  intro x hx a
  have xv := ((nbr_mem G.good).mp hx).1
  have f := (G.soloCommon cp common xv a).1
  exact nm G.good G.p G.n x xv c cp (Nat.le_of_eq f.symm) v (G.rev vv hx) mv

theorem markSeparated (nm : NoMark 59 16) (buf : G.Buffered) (cp : c ∈ G.P)
    (common : G.Common c) (vv : v ∈ G.V) (mv : MarkAt G.E G.V G.P v c) :
    ∀ x ∈ G.N v c, ¬MarkAt G.E G.V G.P x c := by
  obtain ⟨r,rv,fr⟩ := G.fullSome cp common
  have miss : v ∉ G.N r c := fun h =>
    nm G.good G.p G.n r rv c cp (Nat.le_of_eq fr.symm) v h mv
  obtain ⟨y,yr,a⟩ := saturation G.good G.p rv cp vv fr miss
  have yv := ((nbr_mem G.good).mp yr).1
  have yn : y ∈ G.N v c :=
    (nbr_mem G.good).mpr ⟨yv,fun e => miss (e ▸ yr),(G.good.symm v vv y yv).trans a⟩
  have only := G.markAvoidsSolo nm cp common vv mv
  intro x hx
  rintro ⟨i,ip,j,jp,ci,cj,ij,hi,hj⟩
  exact nm G.good G.p G.n r rv c cp (Nat.le_of_eq fr.symm) y yr
    ⟨i,ip,j,jp,ci,cj,ij,G.agreement buf cp vv (common v vv) only ip x hx y yn hi,
      G.agreement buf cp vv (common v vv) only jp x hx y yn hj⟩

theorem noMarkSmall (nm : NoMark 59 16) (buf : G.Buffered) (cp : c ∈ G.P)
    (common : G.Common c) (small : ∀ j ∈ G.P, j ≠ c → G.num j ≤ 14) :
    ∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c := by
  intro v vv mv
  obtain ⟨j,jp,ne,h⟩ := G.arrayBig buf cp vv (common v vv) (G.markAvoidsSolo nm cp common vv mv)
  have := small j jp ne
  omega
end Schur.F59
