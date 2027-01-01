import LayerFrame

/-! Generate both marked sets on a side, in order. Same-type pairs
must avoid the shared missing colour, and opposite types must avoid
the other high colour. A site can also be left unmarked. -/
namespace Schur.Join.Layer
open Sixteen TriangleTree F59
variable {G : F59} {c i k r a u b n : Nat} {L : List Nat} {f : Nat → Nat}

structure Tags where
  own : List Nat
  away : List Nat
  deriving DecidableEq, Repr

def Tags.size (w : Tags) := w.own.length + w.away.length
def Tags.flip (w : Tags) : Tags := ⟨w.away,w.own⟩
def Tags.more (w : Tags) (n : Nat) : Tags := ⟨w.own ++ [n],w.away⟩
def Tags.room (w : Tags) (a n : Nat) :=
  (w.own.all fun b => paint a n b != 1) && (w.away.all fun b => paint a n b != 0)
def extend (a n : Nat) (w : Tags) : List Tags :=
  w :: (if w.room a n then [w.more n] else []) ++
    (if w.flip.room a n then [(w.flip.more n).flip] else [])
def words (a : Nat) : Nat → List Tags
  | 0 => [⟨[],[]⟩]
  | n+1 => (words a n).flatMap (extend a n)

def slots (G : F59) (f : Nat → Nat) (i n : Nat) : List Nat :=
  (List.range n).filter fun b => !decide (G.Meets (f b) i)
def tags (G : F59) (f : Nat → Nat) (c i n : Nat) : Tags :=
  ⟨slots G f i n,slots G f c n⟩

theorem slots_next (G : F59) (f : Nat → Nat) (i n : Nat) :
    slots G f i (n+1) = if G.Meets (f n) i then slots G f i n else slots G f i n ++ [n] := by
  by_cases h : G.Meets (f n) i <;> simp [slots,List.range_succ,List.filter_append,h]

theorem slots_total (G : F59) (f : Nat → Nat) (i n : Nat) :
    (slots G f i n).length = total (List.range n) (fun x => G.lowTag i (f x)) := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    rw [slots_next]
    by_cases h : G.Meets (f n) i <;>
      simp [h,List.range_succ,ih,total,lowTag]

theorem Frame.low (p : Frame G c i k r a L f) {j : Nat}
    (hn : n < 15) (h : ¬ G.Meets (f n) j) : f n ∈ G.lowSet j := by
  exact G.inLowSet.mpr ⟨((nbr_mem G.good).mp (p.sub (p.place.member _ hn))).1,
    by unfold Meets at h;omega⟩

theorem Frame.was (p : Frame G c i k r a L f) {j : Nat}
    (hn : n ≤ 15) (h : b ∈ slots G f j n) : b < n ∧ f b ∈ G.lowSet j := by
  simp [slots] at h
  exact ⟨h.1,p.low (by omega) h.2⟩

theorem Frame.same (p : Frame G c i k r a L f) {j : Nat} (hn : n < 15)
    (clean : TwoAcross.Clean G.E (G.lowSet j) k) (v : f n ∈ G.lowSet j)
    (past : b ∈ slots G f j n) : paint a n b ≠ 1 := by
  obtain ⟨lt,q⟩ := p.was (by omega) past
  have hb : b < 15 := by omega
  have ne := Nat.ne_of_gt lt
  have miss := clean _ v _ q (p.place.distinct _ _ hn hb ne)
  rw [← p.place.colour _ _ hn hb ne]
  simp [relabel,miss]
  split <;> decide

theorem Frame.other (p : Frame G c i k r a L f) (hn : n < 15) (lt : b < n)
    (v : (f n ∈ G.lowSet i ∧ f b ∈ G.lowSet c) ∨
      (f n ∈ G.lowSet c ∧ f b ∈ G.lowSet i)) : paint a n b ≠ 0 := by
  have hb : b < 15 := by omega
  have ne := Nat.ne_of_gt lt
  have d := p.place.distinct _ _ hn hb ne
  have miss : G.E (f n) (f b) ≠ i := by
    intro e
    rcases v with ⟨x,y⟩|⟨x,y⟩
    · have z := p.sides.external x
      unfold incidence at z
      exact zeroBit (by omega : deg G.E (G.lowSet c) i (f n) = 0) y d e
    have z := p.sides.swap.external x
    unfold incidence at z
    exact zeroBit (by omega : deg G.E (G.lowSet i) i (f n) = 0) y d e
  rw [← p.place.colour _ _ hn hb ne]
  simp [relabel,miss]
  split <;> decide

theorem Frame.ordered (p : Frame G c i k r a L f) (hn : n ≤ 15) :
    tags G f c i n ∈ words a n := by
  induction n with
  | zero => simp [tags,slots,words]
  | succ n ih =>
    have h : n < 15 := hn
    rw [words]
    apply List.mem_flatMap.mpr
    refine ⟨_,ih (by omega),?_⟩
    by_cases v : G.Meets (f n) i
    · by_cases w : G.Meets (f n) c
      · simp [tags,slots_next,v,w,extend]
      have q := p.low h w
      have fits : (tags G f c i n).flip.room a n = true := by
        apply Bool.and_eq_true_iff.mpr
        constructor
        · apply List.all_eq_true.mpr
          intro b hb
          simpa using p.same h p.right q hb
        apply List.all_eq_true.mpr
        intro b hb
        obtain ⟨lt,y⟩ := p.was (j:=i) (Nat.le_of_lt h) hb
        simpa using p.other h lt (Or.inr ⟨q,y⟩)
      simp only [extend,fits,ite_true]
      simp [tags,slots_next,v,w,Tags.flip,Tags.more]
    have q := p.low h v
    have w : G.Meets (f n) c := Nat.le_trans (by decide : 15 ≤ 16)
      (Nat.le_of_eq (G.lowFork p.sides.either q).1.symm)
    have fits : (tags G f c i n).room a n = true := by
      apply Bool.and_eq_true_iff.mpr
      constructor
      · apply List.all_eq_true.mpr
        intro b hb
        simpa using p.same h p.left q hb
      apply List.all_eq_true.mpr
      intro b hb
      obtain ⟨lt,y⟩ := p.was (j:=c) (Nat.le_of_lt h) hb
      simpa using p.other h lt (Or.inl ⟨q,y⟩)
    simp only [extend,fits,ite_true]
    simp [tags,slots_next,v,w,Tags.more]

theorem Frame.count (p : Frame G c i k r a L f) :
    (tags G f c i 15).size = deg G.E (G.lowSet i) c r + deg G.E (G.lowSet c) c r := by
  simp only [tags,Tags.size,slots_total,←total_add]
  exact p.volume

end Schur.Join.Layer
