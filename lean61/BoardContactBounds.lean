import BoardNames
import ContactAtlas

/-! Verify that every slot in each overlap word is within the relevant
chart. This is needed even though all charts use functions on Nat. -/
namespace Schur.Join.Board.ContactBounds
open Contact

def checkAt (h : Nat) := (List.range (baseCount h)).all fun a => valid 14 (word h a)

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
theorem piece0 : run 0 14 := by decide +kernel
theorem piece14 : run 14 14 := by decide +kernel
theorem piece28 : run 28 14 := by decide +kernel
theorem piece42 : run 42 14 := by decide +kernel
theorem piece56 : run 56 14 := by decide +kernel
theorem piece70 : run 70 14 := by decide +kernel
theorem piece84 : run 84 14 := by decide +kernel
theorem piece98 : run 98 14 := by decide +kernel
theorem piece112 : run 112 14 := by decide +kernel
theorem piece126 : run 126 14 := by decide +kernel
theorem piece140 : run 140 14 := by decide +kernel
theorem piece154 : run 154 14 := by decide +kernel
theorem piece168 : run 168 14 := by decide +kernel
theorem piece182 : run 182 14 := by decide +kernel
theorem piece196 : run 196 14 := by decide +kernel
theorem piece210 : run 210 14 := by decide +kernel
theorem piece224 : run 224 14 := by decide +kernel
theorem piece238 : run 238 14 := by decide +kernel
theorem piece252 : run 252 14 := by decide +kernel
theorem piece266 : run 266 14 := by decide +kernel
theorem piece280 : run 280 14 := by decide +kernel
theorem piece294 : run 294 14 := by decide +kernel
theorem piece308 : run 308 14 := by decide +kernel
theorem piece322 : run 322 14 := by decide +kernel
theorem piece336 : run 336 14 := by decide +kernel
theorem piece350 : run 350 14 := by decide +kernel
theorem piece364 : run 364 14 := by decide +kernel
theorem piece378 : run 378 14 := by decide +kernel
theorem piece392 : run 392 14 := by decide +kernel
theorem piece406 : run 406 14 := by decide +kernel
theorem piece420 : run 420 14 := by decide +kernel
theorem piece434 : run 434 14 := by decide +kernel
theorem piece448 : run 448 14 := by decide +kernel
theorem piece462 : run 462 14 := by decide +kernel
theorem piece476 : run 476 14 := by decide +kernel
theorem piece490 : run 490 14 := by decide +kernel
theorem piece504 : run 504 14 := by decide +kernel
theorem piece518 : run 518 14 := by decide +kernel
theorem piece532 : run 532 14 := by decide +kernel
theorem piece546 : run 546 14 := by decide +kernel
theorem piece560 : run 560 14 := by decide +kernel
theorem piece574 : run 574 14 := by decide +kernel
theorem piece588 : run 588 14 := by decide +kernel
theorem piece602 : run 602 14 := by decide +kernel
theorem piece616 : run 616 14 := by decide +kernel
theorem piece630 : run 630 14 := by decide +kernel
theorem piece644 : run 644 7 := by decide +kernel
theorem total : Interval 0 651 :=
  (chain (chain (chain (chain (chain (ofRun piece0) (ofRun piece14)) (chain (ofRun piece28) (chain (ofRun piece42) (ofRun piece56)))) (chain (chain (ofRun piece70) (chain (ofRun piece84) (ofRun piece98))) (chain (ofRun piece112) (chain (ofRun piece126) (ofRun piece140))))) (chain (chain (chain (ofRun piece154) (chain (ofRun piece168) (ofRun piece182))) (chain (ofRun piece196) (chain (ofRun piece210) (ofRun piece224)))) (chain (chain (ofRun piece238) (chain (ofRun piece252) (ofRun piece266))) (chain (ofRun piece280) (chain (ofRun piece294) (ofRun piece308)))))) (chain (chain (chain (chain (ofRun piece322) (chain (ofRun piece336) (ofRun piece350))) (chain (ofRun piece364) (chain (ofRun piece378) (ofRun piece392)))) (chain (chain (ofRun piece406) (chain (ofRun piece420) (ofRun piece434))) (chain (ofRun piece448) (chain (ofRun piece462) (ofRun piece476))))) (chain (chain (chain (ofRun piece490) (chain (ofRun piece504) (ofRun piece518))) (chain (ofRun piece532) (chain (ofRun piece546) (ofRun piece560)))) (chain (chain (ofRun piece574) (chain (ofRun piece588) (ofRun piece602))) (chain (ofRun piece616) (chain (ofRun piece630) (ofRun piece644)))))))

end Schur.Join.Board.ContactBounds
