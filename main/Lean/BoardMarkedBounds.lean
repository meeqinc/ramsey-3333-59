import BoardNames
import MarkedCheck

/-! Verify that every slot in each overlap word is within the relevant
chart. This is needed even though all charts use functions on Nat. -/
namespace Schur.Join.Board.MarkedBounds
open Marked

def checkAt (h : Nat) := valid (dest h).nx (dx h) && valid (dest h).ny (dy h)

def run (a k : Nat) := (List.range k).all fun i => checkAt (a+i)
def Interval (a b : Nat) := ∀ i, a ≤ i → i < b → checkAt i

theorem ofRun {a k : Nat} (ok : run a k) : Interval a (a+k) := by
  intro i l h
  have p := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  change checkAt (a+(i-a)) at p
  rwa [Nat.add_sub_of_le l] at p

theorem chain {a b c : Nat} (p : Interval a b) (q : Interval b c) : Interval a c := by
  intro i l h
  by_cases d : i < b
  · exact p i l d
  exact q i (Nat.le_of_not_gt d) h

set_option maxRecDepth 48000
set_option maxHeartbeats 40000000
theorem piece0 : run 0 128 := by decide +kernel
theorem piece128 : run 128 128 := by decide +kernel
theorem piece256 : run 256 128 := by decide +kernel
theorem piece384 : run 384 128 := by decide +kernel
theorem piece512 : run 512 128 := by decide +kernel
theorem piece640 : run 640 128 := by decide +kernel
theorem piece768 : run 768 128 := by decide +kernel
theorem piece896 : run 896 128 := by decide +kernel
theorem piece1024 : run 1024 128 := by decide +kernel
theorem piece1152 : run 1152 128 := by decide +kernel
theorem piece1280 : run 1280 128 := by decide +kernel
theorem piece1408 : run 1408 128 := by decide +kernel
theorem piece1536 : run 1536 128 := by decide +kernel
theorem piece1664 : run 1664 128 := by decide +kernel
theorem piece1792 : run 1792 128 := by decide +kernel
theorem piece1920 : run 1920 128 := by decide +kernel
theorem piece2048 : run 2048 128 := by decide +kernel
theorem piece2176 : run 2176 128 := by decide +kernel
theorem piece2304 : run 2304 128 := by decide +kernel
theorem piece2432 : run 2432 128 := by decide +kernel
theorem piece2560 : run 2560 128 := by decide +kernel
theorem piece2688 : run 2688 128 := by decide +kernel
theorem piece2816 : run 2816 128 := by decide +kernel
theorem piece2944 : run 2944 128 := by decide +kernel
theorem piece3072 : run 3072 128 := by decide +kernel
theorem piece3200 : run 3200 128 := by decide +kernel
theorem piece3328 : run 3328 128 := by decide +kernel
theorem piece3456 : run 3456 128 := by decide +kernel
theorem piece3584 : run 3584 128 := by decide +kernel
theorem piece3712 : run 3712 128 := by decide +kernel
theorem piece3840 : run 3840 128 := by decide +kernel
theorem piece3968 : run 3968 128 := by decide +kernel
theorem piece4096 : run 4096 128 := by decide +kernel
theorem piece4224 : run 4224 128 := by decide +kernel
theorem piece4352 : run 4352 128 := by decide +kernel
theorem piece4480 : run 4480 128 := by decide +kernel
theorem piece4608 : run 4608 128 := by decide +kernel
theorem piece4736 : run 4736 128 := by decide +kernel
theorem piece4864 : run 4864 128 := by decide +kernel
theorem piece4992 : run 4992 128 := by decide +kernel
theorem piece5120 : run 5120 128 := by decide +kernel
theorem piece5248 : run 5248 128 := by decide +kernel
theorem piece5376 : run 5376 128 := by decide +kernel
theorem piece5504 : run 5504 128 := by decide +kernel
theorem piece5632 : run 5632 128 := by decide +kernel
theorem piece5760 : run 5760 128 := by decide +kernel
theorem piece5888 : run 5888 30 := by decide +kernel
theorem total : Interval 0 5918 :=
  (chain (chain (chain (chain (chain (ofRun piece0) (ofRun piece128)) (chain (ofRun piece256) (chain (ofRun piece384) (ofRun piece512)))) (chain (chain (ofRun piece640) (chain (ofRun piece768) (ofRun piece896))) (chain (ofRun piece1024) (chain (ofRun piece1152) (ofRun piece1280))))) (chain (chain (chain (ofRun piece1408) (chain (ofRun piece1536) (ofRun piece1664))) (chain (ofRun piece1792) (chain (ofRun piece1920) (ofRun piece2048)))) (chain (chain (ofRun piece2176) (chain (ofRun piece2304) (ofRun piece2432))) (chain (ofRun piece2560) (chain (ofRun piece2688) (ofRun piece2816)))))) (chain (chain (chain (chain (ofRun piece2944) (chain (ofRun piece3072) (ofRun piece3200))) (chain (ofRun piece3328) (chain (ofRun piece3456) (ofRun piece3584)))) (chain (chain (ofRun piece3712) (chain (ofRun piece3840) (ofRun piece3968))) (chain (ofRun piece4096) (chain (ofRun piece4224) (ofRun piece4352))))) (chain (chain (chain (ofRun piece4480) (chain (ofRun piece4608) (ofRun piece4736))) (chain (ofRun piece4864) (chain (ofRun piece4992) (ofRun piece5120)))) (chain (chain (ofRun piece5248) (chain (ofRun piece5376) (ofRun piece5504))) (chain (ofRun piece5632) (chain (ofRun piece5760) (ofRun piece5888)))))))

end Schur.Join.Board.MarkedBounds
