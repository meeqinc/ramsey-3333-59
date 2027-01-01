import JoinTiles

/-! All masks and moves are checked by kernel reduction.
Proofs separated by the choice of tables and of root. -/
namespace Schur.Join.Orbit
set_option maxHeartbeats 12500000
set_option maxRecDepth 16384
theorem tile0 : tile 0 := by decide +kernel
theorem tile16 : tile 16 := by decide +kernel
theorem tile17 : tile 17 := by decide +kernel
theorem tile32 : tile 32 := by decide +kernel
theorem tile48 : tile 48 := by decide +kernel
theorem tile49 : tile 49 := by decide +kernel
theorem tile53 : tile 53 := by decide +kernel
theorem tile96 : tile 96 := by decide +kernel
theorem tile112 : tile 112 := by decide +kernel
theorem tile113 : tile 113 := by decide +kernel

theorem verified5 : ∀ e ∈ kept 5, tile e := by
  intro e h
  simp [kept] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tile0
  · exact tile16
  · exact tile17
  · exact tile32
  · exact tile48
  · exact tile49
  · exact tile53
  · exact tile96
  · exact tile112
  · exact tile113

theorem count5 : (finalCases 5).length = 6558 := by
  rw [lengthCases]
  decide +kernel

theorem tile2 : tile 2 := by decide +kernel
theorem tile18 : tile 18 := by decide +kernel
theorem tile19 : tile 19 := by decide +kernel
theorem tile22 : tile 22 := by decide +kernel
theorem tile34 : tile 34 := by decide +kernel
theorem tile35 : tile 35 := by decide +kernel
theorem tile50 : tile 50 := by decide +kernel
theorem tile51 : tile 51 := by decide +kernel
theorem tile52 : tile 52 := by decide +kernel
theorem tile54 : tile 54 := by decide +kernel
theorem tile56 : tile 56 := by decide +kernel
theorem tile61 : tile 61 := by decide +kernel
theorem tile98 : tile 98 := by decide +kernel
theorem tile114 : tile 114 := by decide +kernel
theorem tile115 : tile 115 := by decide +kernel
theorem tile118 : tile 118 := by decide +kernel

theorem verified4 : ∀ e ∈ kept 4, tile e := by
  intro e h
  simp [kept] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tile2
  · exact tile18
  · exact tile19
  · exact tile22
  · exact tile34
  · exact tile35
  · exact tile50
  · exact tile51
  · exact tile52
  · exact tile54
  · exact tile56
  · exact tile61
  · exact tile98
  · exact tile114
  · exact tile115
  · exact tile118

theorem count4 : (finalCases 4).length = 16680 := by
  rw [lengthCases]
  decide +kernel

end Schur.Join.Orbit
