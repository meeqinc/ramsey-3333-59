import AxisLaws
import SpanCover
import AxisFullUU0
import AxisShortUU0
import AxisShortUT0
import AxisShortTU0
import AxisFullTT0
import AxisShortTT0
import AxisShortTT1
import AxisShortTT2

/-! Pick the exceptional column independently for every direction.
The low indices still designate the possible missing vertex. -/
namespace Schur.Axis
open Wing Span Sixteen

variable {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop}
  {m t x d a b i z : Nat} {L : List Nat}

structure Direction (q : Window) (m : Nat) (E : Edges) (H : Nat → Nat → Prop)
    (D : Nat → Prop) (s : Bool) (a i : Nat) (R : Nat → Prop) : Prop where
  unique : ∀ b c, b<16 → c<16 → b≠c → R b → ¬R c
  test : ∀ b c d y, b<16 → c<16 → d<16 → b≠c → b≠d → c≠d → outer s y →
    q.vertex s b ∈ q.five s a i → q.vertex s c ∈ q.five s a i → q.vertex s d ∈ q.five s a i →
    here m D (relevant q s a y i) →
    H (q.vertex s a) (useColour s i) → E (q.vertex s a) y=useColour s i →
    E y (q.vertex s b)=omitColour s → E y (q.vertex s c)=omitColour s →
    E y (q.vertex s d)≠omitColour s → E (q.vertex s b) (q.vertex s d)≠E (q.vertex s c) (q.vertex s d) →
    (R d ↔ E y (q.vertex s d)≠E (q.vertex s b) (q.vertex s c))

def flags (D : Nat → Prop) (R : Nat → Nat → Nat → Prop) (n : Nat) : Prop :=
  if n<28 then D n else R ((n-28)/48) ((n-28)%48/16) ((n-28)%16)
variable {R : Nat → Nat → Nat → Prop}
theorem decode (h : i<3) (l : b<16) :
    flags D R (sign a i b) ↔ R a i b := by
  unfold flags sign
  rw [ite_eq_right (by omega)]
  let n := 28+a*48+i*16+b-28
  change R (n/48) (n%48/16) (n%16) ↔ R a i b
  have e : n%48=i*16+b := by unfold n;omega
  rw [show n/48=a by unfold n;omega,e,show (i*16+b)/16=i by omega,
      show n%16=b by unfold n;omega]

theorem earlier (live : here m (flags D R) L) (bound : ∀ z ∈ L, z<27) : here m D L := by
  intro z h v
  exact live z h ⟨v.1,v.2.1,by rw [flags,ite_eq_left (by have := bound z h;omega)];exact v.2.2⟩

theorem before {s : Bool} {y : Nat} (ha : a<16) (hy : outer s y)
    (live : here m (flags D R) (relevant q s a y i)) :
    here m D (relevant q s a y i) := by
  apply earlier live
  intro z hz
  cases s
  · have l : z=y := by simpa [relevant] using hz
    exact l.symm ▸ outerSmall hy
  change z ∈ q.vertex true a :: q.five true a i at hz
  rcases List.mem_cons.mp hz with eq|rest
  · rw [eq];exact q.lt true ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rest
  exact q.lt true (List.mem_range.mp (List.mem_filter.mp hj).1)

theorem extend (g : Strip q m E H D) : Strip q m E H (flags D R) := by
  refine ⟨g.symm,g.uses,?_,g.chart,?_,g.high,?_⟩
  · intro a b c ha hb hc ab bc ac live
    apply g.free _ _ _ ha hb hc ab bc ac (earlier live ?_)
    intro z h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  · intro a l h live
    exact g.zero _ l h (earlier live (fun z hz => (List.mem_singleton.mp hz).symm ▸ h))
  intro s a y i ha hy hi live
  exact g.forces _ _ _ _ ha hy hi (before ha hy live)

theorem complete (ht : t ∈ charts) (hx : x ∈ charts) (hd : d ∈ rotations t x) :
    (Axis.refuted ⟨t,x,d⟩ 0 ∨ Span.refuted ⟨t,x,d⟩ 0) ∧ Axis.refuted ⟨t,x,d⟩ 3 := by
  simp [charts] at ht hx
  have diff : U ≠ T := by decide
  rcases ht with rfl|rfl <;> rcases hx with rfl|rfl <;> simp [rotations,diff] at hd
  · subst d;exact ⟨.inl doneFullUU0,Axis.doneShortUU0⟩
  · subst d;exact ⟨.inr Span.doneCoreUT0,Axis.doneShortUT0⟩
  · subst d;exact ⟨.inr Span.doneCoreTU0,Axis.doneShortTU0⟩
  rcases hd with rfl|rfl|rfl
  · exact ⟨.inl doneFullTT0,Axis.doneShortTT0⟩
  · exact ⟨.inr Span.doneCoreTT1,Axis.doneShortTT1⟩
  exact ⟨.inr Span.doneCoreTT2,Axis.doneShortTT2⟩

theorem exclude (g : Strip q m E H D) (ht : q.t ∈ charts) (hx : q.x ∈ charts)
    (hd : q.turn ∈ rotations q.t q.x) (mm : m=0 ∨ m=3)
    (mono : m=3 → ∀ a b c, a<16 → 16≤b → b<27 → c<4 → c≠1 →
      here m D [b] → ¬H a c → E a b=1 → H b 1)
    (hole : m=3 → ∀ a b, 16≤a → a<27 → 16≤b → b<27 → a≠b → D a → ¬D b)
    (all : ∀ s a i, a<16 → i<3 → ∃ R, Direction q m E H D s a i R) : False := by
  have sel : ∀ u i, ∃ R, i<3 → Direction q m E H D (rightSide u) (u%16) i R := by
    intro u i
    by_cases hi : i<3
    · obtain ⟨R,h⟩ := all (rightSide u) (u%16) i (Nat.mod_lt _ (by decide)) hi
      exact ⟨R,fun _ => h⟩
    exact ⟨fun _ => False,fun e => (hi e).elim⟩
  let R := fun u i => Classical.choose (sel u i)
  have c (u i) := Classical.choose_spec (sel u i)
  have ex : Extra q m E H (flags D R) := by
    constructor
    · intro u i b k _ hi hb hk ne
      rw [decode hi hb,decode hi hk]
      exact (c u i hi).unique _ _ hb hk ne
    · intro md a b k ha l hb hk ne live
      exact mono md a b k ha l hb hk ne (earlier live (fun _ h => (List.mem_singleton.mp h).symm ▸ hb))
    · intro md a b l ha t hb ne
      rw [flags,flags,ite_eq_left (by omega),ite_eq_left (by omega)]
      exact hole md _ _ l ha t hb ne
    intro u i b e k y
    dsimp only
    intro hi hb he hk be bk ek hy h1 h2 h3 live
    rw [decode hi hk]
    exact (c u i hi).test b e k y hb he hk be bk ek hy h1 h2 h3
      (before (Nat.mod_lt _ (by decide)) hy live)
  have h := complete ht hx hd
  rcases mm with rfl|rfl
  · rcases h.1 with u|v
    · exact reject (extend g) ex u
    have z : Extras q 0 E H D := by constructor <;> intro x <;> contradiction
    exact g.reject z v
  exact reject (extend g) ex h.2

end Schur.Axis
