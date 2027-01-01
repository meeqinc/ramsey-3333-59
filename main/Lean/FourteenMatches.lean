import FourteenNames

/-! 115 templates in all six colour orders. The concrete placement
in the labelled catalogue is checked on all ordered pairs. -/
namespace Schur.Fourteen
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000

theorem test0 : Block 0 := by decide +kernel
theorem test1 : Block 1 := by decide +kernel
theorem test2 : Block 2 := by decide +kernel
theorem test3 : Block 3 := by decide +kernel
theorem test4 : Block 4 := by decide +kernel
theorem test5 : Block 5 := by decide +kernel
theorem test6 : Block 6 := by decide +kernel
theorem test7 : Block 7 := by decide +kernel
theorem test8 : Block 8 := by decide +kernel
theorem test9 : Block 9 := by decide +kernel
theorem test10 : Block 10 := by decide +kernel
theorem test11 : Block 11 := by decide +kernel
theorem test12 : Block 12 := by decide +kernel
theorem test13 : Block 13 := by decide +kernel
theorem test14 : Block 14 := by decide +kernel
theorem test15 : Block 15 := by decide +kernel
theorem test16 : Block 16 := by decide +kernel
theorem test17 : Block 17 := by decide +kernel
theorem test18 : Block 18 := by decide +kernel
theorem test19 : Block 19 := by decide +kernel
theorem test20 : Block 20 := by decide +kernel
theorem test21 : Block 21 := by decide +kernel
theorem test22 : Block 22 := by decide +kernel

theorem names : Names := by
  apply combine
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15
  · exact test16
  · exact test17
  · exact test18
  · exact test19
  · exact test20
  · exact test21
  · exact test22

end Schur.Fourteen
