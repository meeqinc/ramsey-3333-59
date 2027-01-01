import CrestInput

/-! Meaning of the packed formula. Only existence of a colour for
each pair and negative triangles are needed beyond the given edges. -/
namespace Schur.Crest
open Wing BitProof Sixteen

def vote (E : Edges) (n : Nat) :=
  ∃ a b, b<a ∧ a<45 ∧ index a b (E a b) = n

theorem before {a b : Nat} (h : a<b) : beginAt a + a ≤ beginAt b := by
  have h₁ : (a+1)*a ≤ b*(b-1) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : (a+1)*a = a*(a-1)+a+a := by
    cases a with
    | zero => rfl
    | succ a => rw [Nat.succ_mul,Nat.succ_sub_one,Nat.mul_succ]
  unfold beginAt
  omega

def known (E : Edges) (a b c : Nat) : Prop := a<45 ∧ b<45 ∧ a≠b ∧ E a b=c

structure Board (u : Triple) (E : Edges) : Prop where
  symm : ∀ x y, x<45 → y<45 → E x y=E y x
  uses : ∀ x y, x<45 → y<x → E x y<4
  triangle : ∀ x y z, x<45 → y<x → z<y → E x y=E x z → E y z≠E x y
  main : ∀ x y, x<y → y<16 → known E x y (useColour false (paint u.t x y))
  first : ∀ x y, x<y → y<16 →
    known E (link false u.p x) (link false u.p y) (useColour true (paint u.x x y))
  second : ∀ x y, x<y → y<16 →
    known E (link true u.q x) (link true u.q y) (exchange (useColour true (paint u.y x y)))
  row : ∀ x, 16≤x → x<38 → E 0 x=block x
  outerCentre : ∀ x, x<16 → E 38 x=1
  atRoot : ∀ x, 39≤x → x<45 → E 0 x=1
  atCentre : ∀ x, 39≤x → x<45 → E 38 x=anchor x

namespace Board
variable {u : Triple} {E : Edges} {x y c : Nat} (g : Board u E)
include g

theorem value (h : x<45) (l : y<x) (hc : c<4) (p : vote E (index x y c)) :
    E x y = c := by
  obtain ⟨a,b,ba,ha,eq⟩ := p
  have ea := g.uses a b ha ba
  rw [index,index,Nat.max_eq_left (Nat.le_of_lt ba),Nat.max_eq_left (Nat.le_of_lt l),
    Nat.min_eq_right (Nat.le_of_lt ba),Nat.min_eq_right (Nat.le_of_lt l)] at eq
  have ax : a=x := by
    rcases Nat.lt_trichotomy a x with t|t|t
    · have := before t;omega
    · exact t
    · have := before t;omega
  subst a
  have byx : b=y := by omega
  subst b
  omega

theorem affirm (p : known E x y c) : Holds (vote E) (onEdge x y c) := by
  apply yes
  obtain ⟨hx,hy,ne,eq⟩ := p
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · refine ⟨y,x,lt,hy,?_⟩
    rw [g.symm y x hy hx,eq,index,index,Nat.max_comm y x,Nat.min_comm y x]
  exact ⟨x,y,gt,hx,by rw [eq]⟩

theorem forbid (h : x<45) (l : y<x) (hc : c<4) (p : E x y≠c) :
    Holds (vote E) (noEdge x y c) :=
  no (fun q => p (g.value h l hc q))

theorem answer (k x y z c : Nat) : Holds (vote E) (entry u k x y z c) := by
  unfold entry
  split
  · split
    · rename_i h
      have e := g.uses x y h.1 h.2
      have t : E x y=0 ∨ E x y=1 ∨ E x y=2 ∨ E x y=3 := by omega
      rcases t with t|t|t|t
      · exact left (left (left (g.affirm ⟨h.1,by omega,by omega,t⟩) _) _) _
      · exact left (left (right _ (g.affirm ⟨h.1,by omega,by omega,t⟩)) _) _
      · exact left (right _ (g.affirm ⟨h.1,by omega,by omega,t⟩)) _
      exact right _ (g.affirm ⟨h.1,by omega,by omega,t⟩)
    exact always _
  · split
    · rename_i h
      obtain ⟨hx,hy,hz,hc⟩ := h
      by_cases a : E x y=c
      · by_cases b : E x z=c
        · exact right _ (g.forbid (by omega) hz hc
            (by rw [←a]; exact g.triangle x y z hx hy hz (a.trans b.symm)))
        exact left (right _ (g.forbid hx (by omega) hc b)) _
      exact left (left (g.forbid hx hy hc a) _) _
    exact always _
  · split
    · rename_i h;exact g.affirm (g.main _ _ h.1 h.2)
    exact always _
  · split
    · rename_i h;exact g.affirm (g.first _ _ h.1 h.2)
    exact always _
  · split
    · rename_i h;exact g.affirm (g.second _ _ h.1 h.2)
    exact always _
  · split
    · rename_i h;exact g.affirm ⟨by decide,by omega,by omega,g.row x h.1 h.2⟩
    exact always _
  · split
    · rename_i h;exact g.affirm ⟨by decide,by omega,by omega,g.outerCentre x h⟩
    exact always _
  · split
    · rename_i h;exact g.affirm ⟨by decide,by omega,by omega,g.atRoot x h.1 h.2⟩
    exact always _
  · split
    · rename_i h;exact g.affirm ⟨by decide,by omega,by omega,g.atCentre x h.1 h.2⟩
    exact always _
  exact always _

theorem contradict (r : closed u) : False := r ⟨vote E,fun _ => g.answer _ _ _ _ _⟩

end Board
end Schur.Crest
