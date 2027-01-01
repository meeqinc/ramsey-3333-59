import RippleCover

/-! A 61-vertex example forces an edge leading to a marked endpoint
in one of its low colours. The five counts are not independent:
each marked vertex in either chart can take the place of the original
end, with the common edge colour switched on the second side. -/
namespace Schur.Ripple
open Wing Span Fan PentStar DoubleHit
variable {E : Edges} {V P : List Nat} {z r j i m : Nat}

theorem normalized (g : Good E V colours) (n : V.length=61) (avoid : ¬Drop E V colours)
    (e : EdgePair E V colours z r 1 0) (h : m≤4) (low : Lower E V colours m)
    (small : m<4 → tally E V colours z r 1 0 ≤ m) : False := by
  obtain ⟨q,w,c⟩ := (roots g e).prepare
  have closed : refuted q m := complete c.left.chart c.right.chart c.turn m h
  apply ruleOut c (S:=tag E V colours 1 0 ∘ w) _ closed
  constructor
  · intro x hx
    exact profile01 g n (c.member (Nat.lt_succ_of_lt hx))
  · rw [Function.comp_apply,c.at0]
    exact tagged.mpr e.atR
  · intro u b hb ne
    exact inbound c avoid (Axis.rightSide u) (Nat.mod_lt _ (by decide)) hb ne
  · exact outward c n avoid
  · intro u s
    exact giveLower c e low (Axis.rightSide u) (Nat.mod_lt _ (by decide)) s
  · exact fun h => giveUpper c (small h)
  · exact fun _ _ _ => fromBorder c n
  exact fun _ _ _ => sideWidth c n

theorem obstruct (g : Good E V P) (p : P.length=4) (n : V.length=61)
    (avoid : ¬Drop E V P) (e : EdgePair E V P z r j i)
    (h : m≤4) (low : Lower E V P m) (small : m<4 → tally E V P z r j i ≤ m) :
    False := by
  obtain ⟨F,d⟩ := normal g p e.ip e.jp e.ij
  apply normalized d.good n (fun u => avoid (renameDrop d p n u))
    (renamePair d p n e) h (renameLower d p n low)
  intro t
  rw [renameCountOf d p n d.first d.second e.zv (vertices g _ _ e.ra)]
  exact small t

theorem drop61 (g : Good E V P) (p : P.length=4) (n : V.length=61) :
    Drop E V P := by
  apply Classical.byContradiction
  intro avoid
  have raise : ∀ m, m<4 → Lower E V P m → Lower E V P (m+1) := by
    intro a ha low z r j i e
    apply Nat.lt_of_not_ge
    intro small
    exact obstruct g p n avoid e (by omega) low (fun _ => small)
  have zero : Lower E V P 0 := fun _ _ _ _ _ => Nat.zero_le _
  have four := raise 3 (by decide) (raise 2 (by decide) (raise 1 (by decide)
    (raise 0 (by decide) zero)))
  obtain ⟨z,r,j,i,e⟩ := start g p n
  exact obstruct g p n avoid e (by decide : 4≤4) four (by intro;omega)

/-- The final projected configuration. At r two colours different from
the incoming colour are full, and the incoming colour has degree 14. -/
theorem necessary61 (g : Good E V P) (p : P.length=4) (n : V.length=61) :
    ∃ z ∈ V, ∃ j ∈ P, ∃ r ∈ nbr E V z j,
      deg E V j z=16 ∧ deg E V j r=14 ∧
      ∃ i ∈ P, ∃ k ∈ P, j≠i ∧ j≠k ∧ i≠k ∧ deg E V i r=16 ∧ deg E V k r=16 := by
  obtain ⟨z,zv,j,jp,r,ra,zd,mr,lo⟩ := drop61 g p n
  have rv := vertices g _ _ ra
  obtain ⟨i,ip,ij,di⟩ := mr.another g p n rv j
  obtain ⟨k,kp,ki,_,dk,rest⟩ := mr.profile g p n rv ip di
  have jk : j≠k := fun eq => lo (by rw [eq,dk];decide)
  exact ⟨z,zv,j,jp,r,ra,zd,rest j jp (Ne.symm ij) jk,i,ip,k,kp,
    Ne.symm ij,jk,Ne.symm ki,di,dk⟩
end Schur.Ripple
