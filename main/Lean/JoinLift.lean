import JoinRoutes

/-! Verify the part of a simultaneous change which concerns one
receiver chart. The comparison is made on every matched vertex. -/
namespace Schur.Join.Orbit
open Sixteen
variable {L W A B : List Nat} {f g w z x : Nat → Nat}

def embeds (L W A B : List Nat) : Bool :=
  A.length == B.length && (A.zip B).all (fun q => (L.zip W).contains q)

theorem onZip (e : W.map f = L.map w) :
    ∀ q ∈ L.zip W, f q.2 = w q.1 := by
  induction L generalizing W with
  | nil => simp
  | cons v L ih =>
    cases W with
    | nil => simp
    | cons u W =>
      simp only [List.map_cons,List.cons.injEq] at e
      intro q h
      rw [List.zip_cons_cons] at h
      rcases List.mem_cons.mp h with rfl|s
      · exact e.1
      exact ih e.2 _ s

theorem ofZip (le : A.length = B.length)
    (h : ∀ q ∈ A.zip B, f q.2 = w q.1) : B.map f = A.map w := by
  induction A generalizing B with
  | nil =>
    have : B = [] := List.eq_nil_of_length_eq_zero le.symm
    simp [this]
  | cons v A ih =>
    cases B with
    | nil => simp at le
    | cons u B =>
      rw [List.zip_cons_cons] at h
      rw [List.map_cons,List.map_cons]
      rw [List.cons.injEq]
      exact ⟨h (v,u) (List.mem_cons_self ..),
        ih (Nat.succ.inj le) (fun _ q => h _ (List.mem_cons_of_mem _ q))⟩

theorem project (e : W.map f = L.map w) (test : embeds L W (A.map z) (B.map x)) :
    B.map (f ∘ x) = A.map (w ∘ z) := by
  simp only [embeds,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at test
  rw [← List.map_map,← List.map_map]
  exact ofZip test.1 (fun q h => onZip e q (test.2 q h))

structure Side where
  t : Nat
  n : Nat
  L : List Nat

def sx (m : Tables) : Side := ⟨m.X,m.left.length,leftOrd m⟩
def sy (m : Tables) : Side := ⟨m.Y,m.right.length,rightOrd m⟩
abbrev Side.count (s : Side) := width s.t s.n
abbrev Side.atSlot (s : Side) := stem s.t s.n

def nextIndex (pool a : Nat) := ((pool >>> (11*a)) % 2048) / 16
def mapNo (pool a : Nat) := (pool >>> (11*a)) % 16

def across (s d : Side) (z : Nat → Nat) (pool : Nat) : Bool :=
  s.t == d.t && (List.range s.count).all fun a =>
    let j := nextIndex pool a
    let i := mapNo pool a
    j < d.count && i < mult s.t &&
    embeds s.L (s.atSlot a) (d.L.map z) ((d.atSlot j).map (action s.t i))

variable {s d : Side} {a pool : Nat}
theorem across_ok (typ : s.t = U ∨ s.t = T) (lt : a < s.count)
    (eq : (s.atSlot a).map f = s.L.map w) (ch : across s d z pool) :
    nextIndex pool a < d.count ∧ ∃ x, Change 15 s.t 15 d.t x id ∧
    (d.atSlot (nextIndex pool a)).map (f ∘ x) = d.L.map (w ∘ z) := by
  simp only [across,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ch
  obtain ⟨⟨l,q⟩,e⟩ := ch.2 a (List.mem_range.mpr lt)
  exact ⟨l,_,ch.1 ▸ validAction typ q,project eq e⟩
end Schur.Join.Orbit
