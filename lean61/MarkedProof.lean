import MarkedPair

/-! Every checked destination can be realised on the original vertices.
The transfer uses no further equation about the two unchosen degrees.
The root stays fixed as a vertex, even if its slot changes. -/
namespace Schur.Join.Marked
open Sixteen Orbit
variable {G : F59} {s c r i j k n n' t t' a b d h v : Nat}
variable {m : Tables} {f g w z : Nat → Nat}
variable {A B R S : List Nat}

theorem validCheck {q : Bool} (hi : High n t) (test : check n t n' t' a) :
    Change n t n' t' (act n t q a) (flip q) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  obtain ⟨⟨rfl,rfl⟩,x⟩ := test
  exact move hi x

theorem validArm (hi : High n t) (names : B.map f = A.map w)
    (valid : arm A B R S z n t n' t' a) :
    ∃ x, Change n t n' t' x id ∧ S.map (f ∘ x) = R.map (w ∘ z) := by
  obtain ⟨test,emb⟩ := Bool.and_eq_true_iff.mp valid
  exact ⟨_,validCheck (q:=false) hi test,Orbit.project names emb⟩

def At (G : F59) (s c r i j k h : Nat) : Prop :=
  ∃ f g w, Present G s c r i j k (dest h) f g w ∧ (dx h).map f = (dest h).left.map w ∧
    (dy h).map g = (dest h).right.map w

theorem transportShape {q : Tables} (highX : High q.nx q.X) (highY : High q.ny q.Y)
    (highT : High q.nt q.T) : Fourteen.Listed q.nx q.X ∧ Fourteen.Listed q.ny q.Y ∧
    Fourteen.Listed q.nt q.T := ⟨.inr highX,.inr highY,.inr highT⟩

theorem checkTarget (hi : High n t) (test : check n t n' t' a) : High n' t' := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  rwa [← test.1.1,← test.1.2]

theorem through (fam : Family n m) (p : Pair G s c r i j k m a b) (ok : route m a b v) :
    belongs n (label v) ∧ (At G s c r i j k (label v) ∨ At G s c r j i k (label v)) := by
  obtain ⟨f,g,w,u,ex,ey⟩ := p.charts
  obtain ⟨hx,hy,ht⟩ := bothSizes fam u
  obtain ⟨q,side⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨q,root⟩ := Bool.and_eq_true_iff.mp q
  obtain ⟨q,cs⟩ := Bool.and_eq_true_iff.mp q
  obtain ⟨tag,inRange⟩ := Bool.and_eq_true_iff.mp q
  have eq : act m.nt m.T (turn v) (mt v) (dest (label v)).root = m.root := beq_iff_eq.mp root
  have mark := validCheck (q:=turn v) ht cs
  have size := checkTarget ht cs
  have atRoot := (congrArg w eq).trans u.atRoot
  have sl : (dest (label v)).root < (dest (label v)).nt := of_decide_eq_true inRange
  refine ⟨fam.2.2.1 ▸ tag,?_⟩
  cases e : turn v
  · simp only [e,Bool.false_eq_true,ite_false] at side
    rw [e] at mark atRoot
    obtain ⟨a1,a2⟩ := Bool.and_eq_true_iff.mp side
    obtain ⟨x,cx,px⟩ := validArm hx ex a1
    obtain ⟨y,cy,py⟩ := validArm hy ey a2
    have tx := checkTarget hx (Bool.and_eq_true_iff.mp a1).1
    have ty := checkTarget hy (Bool.and_eq_true_iff.mp a2).1
    exact .inl ⟨f ∘ x,g ∘ y,_,⟨u.colors,u.sv,u.rv,transportShape tx ty size,
      ⟨u.sizes.1.trans cx.size,u.sizes.2.1.trans cy.size,u.sizes.2.2.trans mark.size⟩,
      cx.ordinary u.rows,cy.ordinary u.columns,mark.ordinary u.mark,sl,atRoot⟩,px,py⟩
  simp only [e,ite_true] at side
  rw [e] at mark atRoot
  obtain ⟨a1,a2⟩ := Bool.and_eq_true_iff.mp side
  obtain ⟨x,cx,px⟩ := validArm hy ey a1
  obtain ⟨y,cy,py⟩ := validArm hx ex a2
  have tx := checkTarget hy (Bool.and_eq_true_iff.mp a1).1
  have ty := checkTarget hx (Bool.and_eq_true_iff.mp a2).1
  exact .inr ⟨g ∘ x,f ∘ y,_,⟨u.colors.rotate.flipLast,u.sv,u.rv,transportShape tx ty size,
    ⟨u.sizes.2.1.trans cx.size,u.sizes.1.trans cy.size,u.sizes.2.2.trans mark.size⟩,
    cx.ordinary u.columns,cy.ordinary u.rows,mark.placed u.mark (exchangeNames u.colors.ij),
    sl,atRoot⟩,px,py⟩
end Schur.Join.Marked
