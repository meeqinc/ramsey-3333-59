import SpanForceUU0
import SpanThickUU0
import SpanShortUU0
import SpanCoreUT0
import SpanShortUT0
import SpanCoreTU0
import SpanShortTU0
import SpanForceTT0
import SpanThickTT0
import SpanShortTT0
import SpanCoreTT1
import SpanShortTT1
import SpanCoreTT2
import SpanShortTT2
import SpanLabelsU
import SpanLabelsT
import SpanLaws
import WingWheel

namespace Schur.Span
open Sixteen Wing
variable {t x d m : Nat} {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop}

theorem cover (ht : t ∈ charts) (hx : x ∈ charts) (hd : d ∈ rotations t x) :
    (refuted ⟨t,x,d⟩ 0 ∨ (refuted ⟨t,x,d⟩ 1 ∧ refuted ⟨t,x,d⟩ 2)) ∧
    refuted ⟨t,x,d⟩ 3 := by
  simp [charts] at ht hx
  have diff : U ≠ T := by decide
  rcases ht with rfl|rfl <;> rcases hx with rfl|rfl <;> simp [rotations,diff] at hd
  · subst d
    exact ⟨.inr ⟨doneForceUU0,doneThickUU0⟩,doneShortUU0⟩
  · subst d
    exact ⟨.inl doneCoreUT0,doneShortUT0⟩
  · subst d
    exact ⟨.inl doneCoreTU0,doneShortTU0⟩
  rcases hd with rfl|rfl|rfl
  · exact ⟨.inr ⟨doneForceTT0,doneThickTT0⟩,doneShortTT0⟩
  · exact ⟨.inl doneCoreTT1,doneShortTT1⟩
  exact ⟨.inl doneCoreTT2,doneShortTT2⟩

theorem present (ne : m≠3) (D : Nat → Prop) (L : List Nat) : here m D L :=
  fun _ _ h => ne h.1

theorem Strip.impossible (g : Strip q m E H D) (p : Extras q m E H D)
    (ht : q.t ∈ charts) (hx : q.x ∈ charts) (hd : q.turn ∈ rotations q.t q.x)
    (mm : m=1 ∨ m=2 ∨ m=3) : False := by
  have r := cover ht hx hd
  by_cases e : m=3
  · subst m
    exact g.reject p r.2
  rcases r.1 with core|both
  · have main : Strip q 0 E H D :=
      ⟨g.symm,g.uses,fun a b c ha hb hc ab bc ac _ =>
        g.free a b c ha hb hc ab bc ac (present e D _),g.chart,
       fun a l h _ => g.zero a l h (present e D _),g.high,
       fun s a y i ha hy hi _ => g.forces s a y i ha hy hi (present e D _)⟩
    have ext : Extras q 0 E H D := by constructor <;> intro v <;> contradiction
    exact main.reject ext core
  rcases mm with rfl|rfl|rfl
  · exact g.reject p both.1
  · exact g.reject p both.2
  contradiction

theorem labelsDone (ht : t ∈ charts) : Labels.closed t := by
  simp [charts] at ht
  rcases ht with rfl|rfl
  · exact doneLabelsU
  exact doneLabelsT

end Schur.Span
