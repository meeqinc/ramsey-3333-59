import BClasses

/-! With no arrival at a nonsolo vertex, both endpoints of any edge
within the exceptions have the same high/low status for its colour. -/
namespace Schur.F59
open Price Reach DoubleHit
variable (G : F59) {c i j k u v a : Nat}
theorem notSoloEx (cp : c ∈ G.P) (hi : G.Common c)
    (e : u ∈ G.exList c) : ¬G.One u := by
  obtain ⟨uv,exp⟩ := G.inEx.mp e
  intro one
  have h := (G.excCommon cp uv).mpr (G.soloCommon cp hi uv one)
  omega

theorem matchFlag (buf : G.Buffered) (cp : c ∈ G.P) (hi : G.Common c)
    (eu : u ∈ G.exList c) (ev : v ∈ G.exList c) (ne : u ≠ v) (e : G.E u v = a) :
    G.flag u a = G.flag v a := by
  have uv := (G.inEx.mp eu).1
  have vv := (G.inEx.mp ev).1
  have ap := e ▸ G.good.uses u uv v vv ne
  have n : v ∈ G.N u a := (nbr_mem G.good).mpr ⟨vv,Ne.symm ne,e⟩
  have t : G.Meets u a ↔ G.Meets v a :=
    ⟨fun h => buf u uv a ap h v n (G.notSoloEx cp hi ev),
     fun h => buf v vv a ap h u (G.rev uv n) (G.notSoloEx cp hi eu)⟩
  unfold Meets at t
  simp [flag,t]

variable {G}
theorem Triple.singleStatus (t : G.Triple c i j k) (su : u ∈ G.singleList c i) :
    G.flag u i = 1 ∧ G.flag u j = 0 ∧ G.flag u k = 0 := by
  obtain ⟨_,p,a⟩ := G.inSingle.mp su
  rw [t.scores] at p
  omega

theorem Triple.singleLinks (t : G.Triple c i j k) (buf : G.Buffered) (hi : G.Common c) :
    Links G.E c k (G.singleList c i) (G.singleList c j) := by
  intro u su v sv
  obtain ⟨a,b,_⟩ := t.singleStatus su
  obtain ⟨d,_,h⟩ := t.rotate.singleStatus sv
  have ne : u ≠ v := by intro e; subst u;omega
  have l {a} (e : G.E u v = a) := G.matchFlag buf t.cp hi (G.singleSub c i su) (G.singleSub c j sv) ne e
  refine ⟨ne,?_⟩
  have used := G.good.uses u (G.inSingle.mp su).1 v (G.inSingle.mp sv).1 ne
  rcases t.covers _ used with e|e|e|e
  · exact Or.inl e
  · have := l e;omega
  · have := l e;omega
  exact Or.inr e

theorem Triple.fourImpossible (t : G.Triple c i j k)
    (hi : G.Common c) (uv : u ∈ G.V) :
    G.flag u i = 0 ∨ G.flag u j = 0 ∨ G.flag u k = 0 := by
  have h := hi u uv
  have s := G.sum uv
  rw [total_erase t.cp,t.eq] at s
  unfold Meets at h
  unfold flag
  split <;> split <;> split <;> omega

theorem Triple.moreHit (t : G.Triple c i j k) (buf : G.Buffered) (hi : G.Common c)
    (mu : u ∈ G.moreList c) (miss : G.flag u i = 0) :
    deg G.E (G.singleList c i) c u = (G.singleList c i).length := by
  obtain ⟨uv,big⟩ := G.inMore.mp mu
  rw [t.scores] at big
  have bj := G.flagCap u j
  have bk := G.flagCap u k
  have q : deg G.E (G.singleList c i) c u = total (G.singleList c i) (fun _ => 1) := by
    apply total_eq
    intro v sv
    obtain ⟨a,d,h⟩ := t.singleStatus sv
    have ne : u ≠ v := by intro e;subst u;omega
    have l {a} (e : G.E u v = a) := G.matchFlag buf t.cp hi (G.moreSub c mu) (G.singleSub c i sv) ne e
    have used := G.good.uses u uv v (G.inSingle.mp sv).1 ne
    have ec : G.E u v = c := by
      rcases t.covers _ used with e|e|e|e
      · exact e
      · have := l e; omega
      · have := l e; omega
      have := l e; omega
    simp [bit,ne,ec]
  simpa using q

theorem Triple.moreCost (t : G.Triple c i j k) (buf : G.Buffered) (hi : G.Common c)
    (small : ∀ a ∈ G.P.erase c, G.num a ≤ 7) :
    (G.moreList c).length * (G.exceptionCount c - 14) ≤
    total (G.moreList c) (deg G.E (G.singleList c i) c) +
    total (G.moreList c) (deg G.E (G.singleList c j) c) +
    total (G.moreList c) (deg G.E (G.singleList c k) c) := by
  rw [← total_const,← total_add,← total_add]
  apply total_le
  intro u mu
  rcases t.fourImpossible hi (G.inMore.mp mu).1 with h|h|h
  · rw [t.moreHit buf hi mu h]
    have := t.singleBounds small;omega
  · rw [t.rotate.moreHit buf hi mu h]
    have := t.rotate.singleBounds small;omega
  rw [t.rotate.rotate.moreHit buf hi mu h]
  have := t.rotate.rotate.singleBounds small;omega

end Schur.F59
