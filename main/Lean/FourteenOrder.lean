import FourteenPerm

/-! A lexicographic pruning certificate. The score uses a fixed list of
edges. Nothing is assumed about an unrecorded edge. A nonempty seed
is rechecked after the proposed change of coordinates. -/
namespace Schur.Fourteen
open Sixteen
variable {s a b c p : Nat} {C : Edges} {seed order : List Nat}

def seen (s a b : Nat) :=
  if s.testBit (pos a 0 + b) then 0 else if s.testBit (pos a 1 + b) then 1 else
  if s.testBit (pos a 2 + b) then 2 else 3

theorem Known.seen_eq (k : Known C s) (ha : a < 14) (hb : b < 14) (t : seen s a b < 3) :
    a ≠ b ∧ C a b = seen s a b := by
  unfold seen at t ⊢
  split
  · rename_i h;exact k _ _ _ ha hb (by decide) h
  split
  · rename_i h;exact k _ _ _ ha hb (by decide) h
  split
  · rename_i h;exact k _ _ _ ha hb (by decide) h
  rename_i na nb nc
  simp [na,nb,nc] at t

def mask : List Nat → Nat
  | [] => 0
  | x::xs => put (mask xs) (x/64) (x/4%16) (x%4)

def keeps (s p : Nat) : List Nat → Bool
  | [] => true
  | x::xs =>
    let a := x/64
    let b := x/4%16
    let z := seen s (slot p a) (slot p b)
    edge a b && z < 3 && label p z == x%4 && keeps s p xs

theorem keeps_ok (v : Valid C) (permute : perm p) (h : Known C s) (u : keeps s p seed) :
    Known (moved p C) (mask seed) := by
  obtain ⟨f,g⟩ := perm_ok permute
  induction seed with
  | nil => exact empty _
  | cons x xs ih =>
    simp only [keeps,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at u
    apply (ih u.2).more (turn_good v f g) u.1.1.1
    have w := u.1.1.1
    simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at w
    have eq := (h.seen_eq (f.lt _ (Nat.lt_trans w.1 w.2)) (f.lt _ w.2) u.1.1.2).2
    exact (congrArg (label p) eq).trans u.1.2

def lower (s p : Nat) : List Nat → Bool
  | [] => false
  | x::xs =>
    let a := x/16
    let b := x%16
    let old := seen s a b
    let y := seen s (slot p a) (slot p b)
    let z := label p y
    edge a b && old < 3 && y < 3 && (z < old || (z == old && lower s p xs))

theorem lower_ok (pm : perm p) (h : Known C s) (u : lower s p order) :
    score (moved p C) order < score C order := by
  obtain ⟨f,g⟩ := perm_ok pm
  induction order with
  | nil => simp [lower] at u
  | cons x xs ih =>
    simp only [lower,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at u
    obtain ⟨⟨⟨edge',h1⟩,h2⟩,q⟩ := u
    simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at edge'
    have a := Nat.lt_trans edge'.1 edge'.2
    have b := edge'.2
    have orig := (h.seen_eq a b h1).2
    have new : moved p C (x/16) (x%16) =
        label p (seen s (slot p (x/16)) (slot p (x%16))) :=
      congrArg (label p) (h.seen_eq (f.lt _ a) (f.lt _ b) h2).2
    have h3 := g.lt _ h2
    rw [score,score,new,orig,Nat.mod_eq_of_lt (Nat.lt_trans h3 (by decide : 3<4)),
      Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide : 3<4))]
    rcases q with lt|⟨eq,d⟩
    · have x1 := Nat.mul_le_mul_right (4^xs.length) (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at x1
      have x2 := score_lt (moved p C) xs
      omega
    · rw [eq]
      exact Nat.add_lt_add_left (ih d) _

def prunes (seed order : List Nat) (s p : Nat) :=
  perm p && keeps (mask seed) p seed && lower s p order

theorem no_prune (v : Valid C) (h : Known C (mask seed))
    (m : Minimal C (mask seed) order) (k : Known C s)
    (t : prunes seed order s p) : False := by
  obtain ⟨⟨a,b⟩,d⟩ := (show (perm p = true ∧ keeps (mask seed) p seed = true) ∧
      lower s p order = true from by simpa only [prunes,Bool.and_eq_true] using t)
  obtain ⟨f,g⟩ := perm_ok a
  have act : Moves C (moved p C) := ⟨_,_,f,g,fun _ _ _ _ _ => rfl⟩
  exact Nat.not_lt.mpr (m _ act (turn_good v f g) (keeps_ok v a h b)) (lower_ok a k d)

end Schur.Fourteen
