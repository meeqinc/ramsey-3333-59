import MarkedCheck

/-! Check each ordered pair of normalised embeddings at every root.
Split the computations to bound the size of kernel reductions. -/
namespace Schur.Join.Marked

def tested (n i : Nat) := tile ((layouts n)[i]?.getD (frame 0 0 0 0))
def tileBlock (n a k : Nat) := (List.range k).all fun i => tested n (a+i)
def Interval (n a b : Nat) := ∀ i, a ≤ i → i < b → tested n i

theorem ofBlock {n a k : Nat} (h : tileBlock n a k) : Interval n a (a+k) := by
  intro i u v
  have z := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  change tested n (a+(i-a)) at z
  rwa [Nat.add_sub_of_le u] at z

theorem chain {n a b c : Nat} (h : Interval n a b) (q : Interval n b c) :
    Interval n a c := by
  intro i x y
  by_cases l : i < b
  · exact h i x l
  exact q i (Nat.le_of_not_gt l) y

theorem onList {n : Nat} (h : Interval n 0 (layouts n).length) :
    ∀ m ∈ layouts n, tile m := by
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
  have z := h i (Nat.zero_le _) hi
  simpa only [tested,List.getElem?_eq_getElem hi,Option.getD_some] using z

set_option maxHeartbeats 60000000
set_option maxRecDepth 32000
theorem chunk16at0 : tileBlock 16 0 20 := by decide +kernel
theorem chunk16at20 : tileBlock 16 20 4 := by decide +kernel
theorem chunk16at24 : tileBlock 16 24 5 := by decide +kernel
theorem chunk16at29 : tileBlock 16 29 1 := by decide +kernel
theorem chunk16at30 : tileBlock 16 30 1 := by decide +kernel
theorem chunk16at31 : tileBlock 16 31 1 := by decide +kernel
theorem verified16 : ∀ m ∈ layouts 16, tile m := by
  apply onList
  rw [show (layouts 16).length = 32 by decide +kernel]
  exact (chain (chain (ofBlock chunk16at0) (chain (ofBlock chunk16at20) (ofBlock chunk16at24))) (chain (ofBlock chunk16at29) (chain (ofBlock chunk16at30) (ofBlock chunk16at31))))
theorem chunk15at0 : tileBlock 15 0 20 := by decide +kernel
theorem chunk15at20 : tileBlock 15 20 20 := by decide +kernel
theorem chunk15at40 : tileBlock 15 40 20 := by decide +kernel
theorem chunk15at60 : tileBlock 15 60 20 := by decide +kernel
theorem chunk15at80 : tileBlock 15 80 20 := by decide +kernel
theorem chunk15at100 : tileBlock 15 100 20 := by decide +kernel
theorem chunk15at120 : tileBlock 15 120 20 := by decide +kernel
theorem chunk15at140 : tileBlock 15 140 20 := by decide +kernel
theorem chunk15at160 : tileBlock 15 160 20 := by decide +kernel
theorem chunk15at180 : tileBlock 15 180 20 := by decide +kernel
theorem chunk15at200 : tileBlock 15 200 13 := by decide +kernel
theorem chunk15at213 : tileBlock 15 213 4 := by decide +kernel
theorem chunk15at217 : tileBlock 15 217 4 := by decide +kernel
theorem chunk15at221 : tileBlock 15 221 4 := by decide +kernel
theorem chunk15at225 : tileBlock 15 225 4 := by decide +kernel
theorem chunk15at229 : tileBlock 15 229 4 := by decide +kernel
theorem chunk15at233 : tileBlock 15 233 4 := by decide +kernel
theorem chunk15at237 : tileBlock 15 237 3 := by decide +kernel
theorem verified15 : ∀ m ∈ layouts 15, tile m := by
  apply onList
  rw [show (layouts 15).length = 240 by decide +kernel]
  exact (chain (chain (chain (chain (ofBlock chunk15at0) (ofBlock chunk15at20)) (chain (ofBlock chunk15at40) (ofBlock chunk15at60))) (chain (chain (ofBlock chunk15at80) (ofBlock chunk15at100)) (chain (ofBlock chunk15at120) (chain (ofBlock chunk15at140) (ofBlock chunk15at160))))) (chain (chain (chain (ofBlock chunk15at180) (ofBlock chunk15at200)) (chain (ofBlock chunk15at213) (ofBlock chunk15at217))) (chain (chain (ofBlock chunk15at221) (ofBlock chunk15at225)) (chain (ofBlock chunk15at229) (chain (ofBlock chunk15at233) (ofBlock chunk15at237))))))
theorem layoutCounts :
    ((layouts 16).length = 32 ∧ count 16 = 10368) ∧
    ((layouts 15).length = 240 ∧ count 15 = 14820) := by decide +kernel
end Schur.Join.Marked
