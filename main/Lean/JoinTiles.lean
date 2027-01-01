import JoinLift

/-! Check the stabilizer of the chosen root, one move at a time.
No assertion is made that the supplied list generates the stabilizer.
Only successful, checked moves may justify an omitted pair. -/
namespace Schur.Join.Orbit
open Sixteen

def routeOK (m : Tables) (q : Route) : Bool :=
  checkMap m.T q.z q.flip && slot q.z m.root == m.root &&
  (if q.flip then
      across (sy m) (sx m) (slot q.z) q.left && across (sx m) (sy m) (slot q.z) q.right
   else
      across (sx m) (sx m) (slot q.z) q.left && across (sy m) (sy m) (slot q.z) q.right)

def Route.ix (q : Route) (a d : Nat) := nextIndex q.left (if q.flip then d else a)
def Route.iy (q : Route) (a d : Nat) := nextIndex q.right (if q.flip then a else d)

def retained (e a d : Nat) := (selected e).testBit (a*ylen (decode e) + d)

def tile (e : Nat) :=
  (changes e).all (routeOK (decode e)) &&
  (List.range (xlen (decode e))).all fun a =>
    (List.range (ylen (decode e))).all fun d =>
      retained e a d || (changes e).any fun q => retained e (q.ix a d) (q.iy a d)

def casesAt (e : Nat) :=
  (List.range (xlen (decode e))).flatMap fun a =>
    ((List.range (ylen (decode e))).filter (retained e a)).map (fun d => (e,a,d))
def finalCases (b : Nat) := (kept b).flatMap casesAt

variable {e a d b : Nat}
theorem casesAt_mem (x : a < xlen (decode e)) (y : d < ylen (decode e)) (t : retained e a d) :
    (e,a,d) ∈ casesAt e :=
  List.mem_flatMap.mpr ⟨a,List.mem_range.mpr x,
    List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr y,t⟩,rfl⟩⟩

theorem moveOrKeep (ok : tile e) (x : a < xlen (decode e)) (y : d < ylen (decode e)) :
    retained e a d ∨
      ∃ q, routeOK (decode e) q ∧ retained e (q.ix a d) (q.iy a d) := by
  obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp ok
  have r := List.all_eq_true.mp (List.all_eq_true.mp B a (List.mem_range.mpr x)) d
    (List.mem_range.mpr y)
  rcases Bool.or_eq_true_iff.mp r with s|s
  · exact Or.inl s
  obtain ⟨q,h,e⟩ := List.any_eq_true.mp s
  exact Or.inr ⟨q,List.all_eq_true.mp A _ h,e⟩

theorem lengthCases (b : Nat) :
    (finalCases b).length = ((kept b).map (fun e =>
      ((List.range (xlen (decode e))).map fun a =>
        ((List.range (ylen (decode e))).filter (retained e a)).length).sum)).sum := by
  simp only [finalCases,casesAt,List.length_flatMap,List.length_map]
end Schur.Join.Orbit
