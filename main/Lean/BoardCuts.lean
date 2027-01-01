import BoardSorted
import BoardMarked
import BoardFlat

/-! Both extra disjunctions in the variable-size formulas. A high
colour gets its full chart. A small third group gets the star form.
No restriction on a small fourth group is required. -/
namespace Schur.Join.Board
open Fourteen
variable {G : F59} {s c r i j k nz nw n d : Nat} {m : Tables}
  {f g w z h u v : Nat → Nat} {E F : Edges}

def NormalZ (F : Edges) (n : Nat) : Prop :=
  if 15 ≤ n then SortedChart F n 1 2 else Straight F n 1 0 0 1 3

def Extra (E : Edges) (m : Tables) (nz nw : Nat) :=
  NormalZ (part E (firstZ m)) nz ∧
    (15 ≤ nw → SortedChart (part E (firstW m nz)) nw m.rest.length 3)

theorem View.extendZ (p : View E m u v nz nw) :
    ∃ σ, Emb nz σ ∧ Stays 1 σ ∧
      ∀ F, Pulls nz F (part E (firstZ m)) σ → NormalZ F nz := by
  unfold NormalZ
  by_cases a : 15 ≤ nz
  · simp only [ite_eq_left a]
    exact sortHigh (.inl rfl) a (by omega) p.zGraph
  simp only [ite_eq_right a]
  exact p.sortZ

theorem View.extendW (p : View E m u v nz nw) :
    ∃ τ, Emb nw τ ∧ Stays m.rest.length τ ∧ ∀ F, Pulls nw F (part E (firstW m nz)) τ →
      15 ≤ nw → SortedChart F nw m.rest.length 3 := by
  by_cases a : 15 ≤ nw
  · have le : m.rest.length ≤ nw := by
      by_cases q : 0 < m.rest.length
      · have r := (p.wMarked (j:=m.rest.length-1) (by omega)).1
        have total := p.total
        omega
      omega
    obtain ⟨τ,em,fix,ok⟩ := sortHigh (.inr rfl) a le p.wGraph
    exact ⟨τ,em,fix,fun F t _ => ok F t⟩
  exact ⟨id,⟨fun _ e => e,fun _ _ _ _ e => e⟩,fun _ _ => rfl,fun _ _ e => (a e).elim⟩

theorem extended (p : Realises G s c r i j k m u v) :
    ∃ E, View E m u v (G.d r c) (G.d r k) ∧ Extra E m (G.d r c) (G.d r k) := by
  obtain ⟨f,g,w,z,h,l⟩ := coordinates p
  obtain ⟨σ,e,o,ez⟩ := l.view59.extendZ
  obtain ⟨τ,b,mv,ew⟩ := l.view59.extendW
  have t := l.turn e o b mv
  exact ⟨_,t.view59,ez _ (turnZ G c i j m _ r f g z h e τ),
    ew _ (turnW G c i j m _ _ r f g z h σ τ)⟩

def CutTest (n : Nat) : Prop :=
  ∀ h, Marked.belongs n h → ∀ nz nw, (n=15 → nz ≤ 14) →
    ∀ E, View E (Marked.dest h) (markedX h) (markedY h) nz nw →
      Extra E (Marked.dest h) nz nw → False

theorem cuts (test : CutTest n) (h : Nat) (inside : Marked.belongs n h)
    (G : F59) (s c r i j k : Nat) (low : n=15 → G.d r c ≤ 14) :
    ¬Marked.At G s c r i j k h := by
  intro sat
  obtain ⟨E,q,k⟩ := extended (markedChart inside sat)
  exact test h inside _ _ low E q k

open Orbit in
def FiveTest : Prop :=
  ∀ e a d, (e,a,d) ∈ finalCases 5 →
    ∀ nz nw, nz ≤ 14 →
    ∀ E, View E (decode e) (flatX (decode e) a) (flatY (decode e) d) nz nw →
      Extra E (decode e) nz nw → False

theorem fives (test : FiveTest) : Orbit.Excluded 5 := by
  intro e a d h G s c r i j k low _ pair
  obtain ⟨E,p,q⟩ := extended (flatChart (.inr rfl) (flatLayout (.inr rfl) h) pair)
  exact test e a d h _ _ low E p q

end Schur.Join.Board
