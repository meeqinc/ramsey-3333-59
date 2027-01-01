import RectWidth

/-! Mixed rows, n=15 or n=16. This is a statement solely about
the central vertex, fifteen row vertices and n column vertices. -/
namespace Schur.Join.Rect

def MixedRow (F : Edges) (n a : Nat) :=
  let w := acrossRow F 15 n a 0
  let N := size 15 n
  let x := row a
  (w=4 ∨ w=5) ∧ Big F N x 0 ∧
    (w=4 → Big F N x 1) ∧ Medium F N x 1 ∧
    (15 ≤ deg F (List.range N) 1 x → Big F N x 1)

def MixedTest (n : Nat) :=
  ∀ t u, (t,u) ∈ Mixed.pairs → ∀ F, Base F 15 n t u →
    (∀ a < 15, MixedRow F n a) →
    (∀ b < n, Big F (size 15 n) (col 15 b) 0) → False

theorem mixed {n : Nat} (test : MixedTest n) : Mixed.Excluded n := by
  intro t u q E V P X c i j r f g z rows cols
  have p : Palette P c i j :=
    ⟨z.good.colors,z.hp,z.cp,z.ip,z.jp,z.ci,z.cj,z.ij⟩
  have a := source z.good p z.rv z.sub (List.Subset.refl _) z.rowChart z.colChart
  have e := namesPerm z.colChart (z.good.neighbors z.rv i).vertices
  apply test _ _ q _ a.base
  · intro x hx
    have h := rows (f x) (z.rowChart.member _ hx)
    unfold PairAt at h
    have l := a.rowWidth (k:=0) hx e (.inl rfl)
    have j := a.r1 hx
    refine ⟨l.short (by omega),(a.r0 hx).high (by omega),?_,j.mid (by omega),
      fun t => j.high (Nat.le_trans t j.seen)⟩
    intro small
    apply j.high
    rcases h with y|y
    · exact y.2
    have k := l.full (Nat.le_of_eq y.1.symm)
    omega
  intro b hb
  exact (a.c0 hb).high (cols (g b) (z.colChart.member _ hb))

theorem mixedCases {n : Nat} (hn : 15 ≤ n) (test : MixedTest n) : MixedSideForbidden n :=
  Mixed.mixed hn (mixed test)

end Schur.Join.Rect
