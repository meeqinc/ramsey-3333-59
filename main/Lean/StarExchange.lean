import TriangleTree

/-! A smaller search for the 15-vertex obstruction. Two vertices may
be exchanged exactly when the current partial table permits it. For
two edges with two possible colours, only three children are needed. -/
namespace Schur.TriangleTree
namespace Exchange
variable {C : Graph} {s a b x y z u v k : Nat}

def change (a b x : Nat) := if x=a then b else if x=b then a else x

theorem within (ha : a<15) (hb : b<15) (hx : x<15) : change a b x < 15 := by
  unfold change
  split
  · exact hb
  split
  · exact ha
  exact hx

theorem twice (a b x : Nat) : change a b (change a b x) = x := by
  by_cases p : x=a
  · subst x
    by_cases q : a=b
    · simp [change,q]
    simp [change,Ne.symm q]
  by_cases q : x=b
  · simp [change,q,show b≠a by omega]
  simp [change,p,q]

theorem distinct {a b : Nat} (h : x≠y) : change a b x ≠ change a b y := by
  intro e
  exact h ((twice a b x).symm.trans ((congrArg (change a b) e).trans (twice a b y)))

def swap (C : Graph) (a b : Nat) : Graph :=
  fun x y => C (change a b x) (change a b y)

theorem valid (g : Valid C) (ha : a<15) (hb : b<15) : Valid (swap C a b) :=
  ⟨fun _ _ hx hy => g.symm _ _ (within ha hb hx) (within ha hb hy),
   fun _ _ hx hy e => g.col _ _ (within ha hb hx) (within ha hb hy) (distinct e),
   fun _ _ _ hx hy hz e f h => g.tri _ _ _ (within ha hb hx) (within ha hb hy)
     (within ha hb hz) (distinct e) (distinct f) (distinct h)⟩

def twins (s a b : Nat) :=
  (List.range 15).all fun z => z==a || z==b || (List.range 3).all fun k =>
    (s.testBit (pos a k + z) == s.testBit (pos b k + z)) &&
    (s.testBit (pos z k + a) == s.testBit (pos z k + b))

theorem sides (t : twins s a b) (hz : z<15) (hk : k<3) (za : z≠a) (zb : z≠b) :
    s.testBit (pos a k + z) = s.testBit (pos b k + z) ∧
    s.testBit (pos z k + a) = s.testBit (pos z k + b) := by
  have h := List.all_eq_true.mp t z (List.mem_range.mpr hz)
  simp only [beq_eq_false_iff_ne.mpr za,beq_eq_false_iff_ne.mpr zb,Bool.false_or] at h
  simpa using List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem known (g : Valid C) (h : Known C s) (t : twins s a b)
    (ha : a<15) (hb : b<15) (ab : a≠b) : Known (swap C a b) s := by
  intro x y k hx hy hk q
  obtain ⟨ne,old⟩ := h x y k hx hy hk q
  refine ⟨ne,?_⟩
  by_cases p : x=a
  · subst x
    by_cases w : y=b
    · subst y
      simpa [swap,change,Ne.symm ab] using (g.symm b a hb ha).trans old
    have e := (sides t hy hk (Ne.symm ne) w).1
    rw [e] at q
    simpa [swap,change,Ne.symm ne,w] using (h b y k hb hy hk q).2
  by_cases p' : x=b
  · subst x
    by_cases w : y=a
    · subst y
      simpa [swap,change,p] using (g.symm a b ha hb).trans old
    have e := (sides t hy hk w (Ne.symm ne)).1
    rw [←e] at q
    simpa [swap,change,p,w,Ne.symm ne] using (h a y k ha hy hk q).2
  have e := (sides t hx hk p p').2
  by_cases w : y=a
  · subst y
    rw [e] at q
    simpa [swap,change,p,p'] using (h x b k hx hb hk q).2
  by_cases w' : y=b
  · subst y
    rw [←e] at q
    simpa [swap,change,p,p',w] using (h x a k hx ha hk q).2
  simpa [swap,change,p,p',w,w'] using old

def binary (s a z u v : Nat) :=
  (u==0 || v==0 || hit s a z 0) && (u==1 || v==1 || hit s a z 1) &&
  (u==2 || v==2 || hit s a z 2)

theorem options (g : Valid C) (h : Known C s) (ha : a<15) (hz : z<15)
    (az : a≠z) (e : binary s a z u v) : C a z=u ∨ C a z=v := by
  have b := g.col _ _ ha hz az
  have l := h.free g ha hz az rfl
  rcases (by omega : C a z=0 ∨ C a z=1 ∨ C a z=2) with c|c|c <;>
    rw [c] at l ⊢ <;> simp [binary,l] at e <;> grind

end Exchange
end Schur.TriangleTree
