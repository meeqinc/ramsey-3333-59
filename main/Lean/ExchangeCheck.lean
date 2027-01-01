import StarExchange

/-! The split (u,v) covers (v,u) only after rechecking that the
two endpoints can be exchanged at *this* state of the search. -/
namespace Schur.TriangleTree.Exchange
variable {C : Graph} {s a b z u v : Nat}

inductive Plan where
  | basic (p : Tree)
  | pair (w z u v : Nat) (p q r : Plan)

def extend (test : Nat → Bool) (s a b z u v : Nat) : Bool :=
  let t := put s a z u
  hit t b z v || test (put t b z v)

def check : Plan → Nat → Bool
  | .basic p, s => TriangleTree.check p s
  | .pair w z u v p q r, s =>
    follow (fun t i j =>
      (z < 15 && z != i && z != j) && twins t i j &&
      binary t i z u v && binary t j z u v &&
      extend (check p) t i j z u u &&
      extend (check q) t i j z u v &&
      extend (check r) t i j z v v) s (w / 128) (w % 128)

def Correct (test : Nat → Bool) :=
  ∀ {D : Graph} {s : Nat}, Valid D → Known D s → test s → False

theorem extend_sound {test : Nat → Bool} (ih : Correct test) (g : Valid C) (h : Known C s)
    (ha : a<15) (hb : b<15) (hz : z<15) (az : a≠z) (bz : b≠z)
    (first : C a z=u) (second : C b z=v) (e : extend test s a b z u v) : False := by
  have t := h.more g ha hz az first
  exact ih g (t.more g hb hz bz second) (by simpa [extend,t.free g hb hz bz second] using e)

theorem sound (p : Plan) : Correct (check p) := by
  induction p with
  | basic cert =>
    intro C s g h ok
    exact check_sound g cert h ok
  | pair w z u v p q r ip iq ir =>
    intro C s g h good
    simp only [check] at good
    refine follow_sound g ?_ _ _ h good
    intro t a b H eq e
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at eq e
    obtain ⟨ab,hb⟩ := eq
    have ha := Nat.lt_trans ab hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,za⟩,zb⟩,sym⟩,left⟩,right⟩,ll⟩,lr⟩,rr⟩ := e
    have az := Ne.symm za
    have bz := Ne.symm zb
    rcases options g H ha hz az left with U|U <;> rcases options g H hb hz bz right with V|V
    · exact extend_sound ip g H ha hb hz az bz U V ll
    · exact extend_sound iq g H ha hb hz az bz U V lr
    · have Y := known g H sym ha hb (Nat.ne_of_lt ab)
      apply extend_sound iq (valid g ha hb) Y ha hb hz az bz _ _ lr
      · simpa [swap,change,za,zb] using V
      · simpa [swap,change,za,zb,Ne.symm (Nat.ne_of_lt ab)] using U
    exact extend_sound ir g H ha hb hz az bz U V rr

theorem proved (t : List Nat) (p : Plan) (pass : check p (start t)) : Absent t :=
  fun _ g h => sound p g h pass

end Schur.TriangleTree.Exchange
