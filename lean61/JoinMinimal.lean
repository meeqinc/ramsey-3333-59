import JoinFlat

/-! Break all symmetries measured by the score before invoking the
representative exclusions.  This does not require a group-generation
claim.  A single legal move to a smaller score suffices to omit a case. -/
namespace Schur.Join
open Sixteen
variable {G : F59} {s c r i j k b : Nat} {m : Tables} {u v : Nat → Nat}

def typeBit (t : Nat) : Nat := if t = U then 0 else 1

def code (m : Tables) (u v : Nat → Nat) : Nat :=
  let h := ((typeBit m.X * 2 + typeBit m.Y) * 2 + typeBit m.T) * 16 + m.root
  (m.left.map u ++ m.right.map v).foldl (fun n a => 16*n+a) h

def Minimal (b : Nat) : Family := fun m u v =>
  FlatKind b m ∧ Compatible m u v ∧
  ∀ m' u' v', FlatKind b m' → MovesTo m u v m' u' v' → code m u v ≤ code m' u' v'

theorem descend (stop : Absent b (Minimal b))
    (h : Realises G s c r i j k m u v) (kind : FlatKind b m)
    (lo : G.d r c ≤ 14) (more : b = 4 → G.d r c = 14 ∧ G.d r k = 14) : False := by
  generalize hn : code m u v = a
  induction a using Nat.strongRecOn generalizing m u v i j with
  | ind a ih =>
    by_cases z : ∀ m' u' v', FlatKind b m' → MovesTo m u v m' u' v' → code m u v ≤ code m' u' v'
    · exact stop G s c r i j k m u v ⟨kind,h.ok,z⟩ lo more h
    simp only [Classical.not_forall,Nat.not_le] at z
    obtain ⟨m',u',v',kind',d,lt⟩ := z
    rw [hn] at lt
    rcases h.move d with h'|h'
    · exact ih _ lt h' kind' rfl
    exact ih _ lt h' kind' rfl

theorem sameChart (n t : Nat) : Change n t n t id id :=
  ⟨rfl,⟨fun _ h => h,fun _ _ _ _ h => h⟩,fun _ _ _ _ _ => rfl⟩

def AllFlat (b : Nat) : Family := fun m u v => FlatKind b m ∧ Compatible m u v

theorem allFlatCovers (b : Nat) : Covers b (AllFlat b) := by
  intro m u v kind ok
  exact ⟨m,u,v,⟨kind,ok⟩,ok,id,id,id,Or.inl ⟨sameChart _ _,sameChart _ _,sameChart _ _,
    rfl,fun _ a => ⟨a,rfl⟩,fun _ a => ⟨a,rfl⟩⟩⟩

theorem minimalEnough (stop : Absent b (Minimal b)) : Absent b (AllFlat b) :=
  fun _ _ _ _ _ _ _ _ _ _ pair lo more h => descend stop h pair.1 lo more
end Schur.Join

namespace Schur
theorem fromMinimalJoins
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : Join.Absent 5 (Join.Minimal 5)) (four : Join.Absent 4 (Join.Minimal 4))
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) :
    Bound 4 58 :=
  fromFlatJoins m15 m16 nm p x (Join.allFlatCovers _) (Join.minimalEnough five)
    (Join.allFlatCovers _) (Join.minimalEnough four) one two large weighted
end Schur
