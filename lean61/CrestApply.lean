import CrestSlots

/-! Transport the actual colours of all 45 vertices to the formula. -/
namespace Schur.Crest
open Wing
variable {E : Edges} {V : List Nat} {z r : Nat} {u : Triple} {w : Nat → Nat}

theorem Plotted.board (a : Plotted E V z r u w) :
    Board u (fun i j => E (w i) (w j)) := by
  have g := a.base.side.good
  constructor
  · intro i j hi hj
    exact g.symm _ (a.member hi) _ (a.member hj)
  · intro i j hi hj
    exact List.mem_range.mp (g.uses _ (a.member hi) _ (a.member (by omega)) (Ne.symm (a.distinct hj hi)))
  · intro i j k hi hj hk
    exact g.triangle _ (a.member hi) _ (a.member (Nat.lt_trans hj hi)) _
      (a.member (Nat.lt_trans hk (Nat.lt_trans hj hi)))
      (Ne.symm (a.distinct hj hi)) (Ne.symm (a.distinct (Nat.lt_trans hk hj) hi))
      (Ne.symm (a.distinct hk (Nat.lt_trans hj hi)))
  · intro x y h n
    exact ⟨by omega,by omega,Nat.ne_of_lt h,(a.main.col x y (by omega) n (Nat.ne_of_lt h)).1⟩
  · intro x y h n
    have p := linkInfo false u.p (by omega : x<16)
    have q := linkInfo false u.p n
    refine ⟨by omega,by omega,?_,(a.first.tile.col x y (by omega) n (Nat.ne_of_lt h)).1⟩
    exact fun e => a.first.tile.inj x y (by omega) n (Nat.ne_of_lt h) (congrArg w e)
  · intro x y h n
    have p := linkInfo true u.q (by omega : x<16)
    have q := linkInfo true u.q n
    refine ⟨by omega,by omega,?_,?_⟩
    · exact fun e => a.second.tile.inj x y (by omega) n (Nat.ne_of_lt h) (congrArg w e)
    have e := congrArg exchange (a.second.tile.col x y (by omega) n (Nat.ne_of_lt h)).1
    simpa only [turned,twice] using e
  · intro x l h
    rw [a.root]
    exact a.atRow l h
  · intro x h
    rw [a.tail.at38]
    exact ((nbr_mem g).mp (a.main.member x h)).2.2
  · intro x l h
    rw [a.root]
    exact a.tailRow (by omega) h
  intro x l h
  rw [a.tail.at38]
  exact a.tail.colour x l h

theorem conclude (d : Base E V z r)
    (stop : ∀ v, Admitted v → closed v) : False := by
  obtain ⟨F,u,f,g,h,m⟩ := place d
  obtain ⟨w,a⟩ := combine m
  exact a.board.contradict (stop u a.adm)

end Schur.Crest
