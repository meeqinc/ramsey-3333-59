import ContactAtlas

/-! Independent sweeps for Y, joined at their literal endpoints. -/
namespace Schur.Join.Contact

def Block (a b : Nat) := ∀ y, a ≤ y → y < b → pass y

theorem blockOf {a k : Nat} (ok : sweep a k) : Block a (a+k) := by
  intro y l h
  have p := List.all_eq_true.mp ok (y-a) (List.mem_range.mpr (by omega))
  change pass (a+(y-a)) at p
  rwa [Nat.add_sub_of_le l] at p

theorem chain {a b c : Nat} (p : Block a b) (q : Block b c) : Block a c := by
  intro y l h
  by_cases d : y < b
  · exact p y l d
  exact q y (Nat.le_of_not_gt d) h

set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
theorem checked0 : sweep 0 7 := by decide +kernel
theorem checked7 : sweep 7 7 := by decide +kernel
theorem checked14 : sweep 14 7 := by decide +kernel
theorem checked21 : sweep 21 7 := by decide +kernel
theorem checked28 : sweep 28 7 := by decide +kernel
theorem checked35 : sweep 35 7 := by decide +kernel
theorem checked42 : sweep 42 7 := by decide +kernel
theorem checked49 : sweep 49 7 := by decide +kernel
theorem checked56 : sweep 56 7 := by decide +kernel
theorem checked63 : sweep 63 7 := by decide +kernel
theorem checked70 : sweep 70 7 := by decide +kernel
theorem checked77 : sweep 77 7 := by decide +kernel
theorem checked84 : sweep 84 7 := by decide +kernel
theorem checked91 : sweep 91 7 := by decide +kernel
theorem checked98 : sweep 98 7 := by decide +kernel
theorem checked105 : sweep 105 7 := by decide +kernel
theorem checked112 : sweep 112 7 := by decide +kernel
theorem checked119 : sweep 119 7 := by decide +kernel
theorem checked126 : sweep 126 7 := by decide +kernel
theorem checked133 : sweep 133 7 := by decide +kernel
theorem checked140 : sweep 140 7 := by decide +kernel
theorem checked147 : sweep 147 7 := by decide +kernel
theorem checked154 : sweep 154 7 := by decide +kernel
theorem checked161 : sweep 161 7 := by decide +kernel
theorem checked168 : sweep 168 7 := by decide +kernel
theorem checked175 : sweep 175 7 := by decide +kernel
theorem checked182 : sweep 182 7 := by decide +kernel
theorem checked189 : sweep 189 7 := by decide +kernel
theorem checked196 : sweep 196 7 := by decide +kernel
theorem checked203 : sweep 203 7 := by decide +kernel
theorem checked210 : sweep 210 7 := by decide +kernel
theorem checked217 : sweep 217 7 := by decide +kernel
theorem checked224 : sweep 224 7 := by decide +kernel
theorem checked231 : sweep 231 7 := by decide +kernel
theorem checked238 : sweep 238 7 := by decide +kernel
theorem checked245 : sweep 245 7 := by decide +kernel
theorem checked252 : sweep 252 7 := by decide +kernel
theorem checked259 : sweep 259 7 := by decide +kernel
theorem checked266 : sweep 266 7 := by decide +kernel
theorem checked273 : sweep 273 7 := by decide +kernel
theorem checked280 : sweep 280 7 := by decide +kernel
theorem checked287 : sweep 287 7 := by decide +kernel
theorem checked294 : sweep 294 7 := by decide +kernel
theorem checked301 : sweep 301 7 := by decide +kernel
theorem checked308 : sweep 308 7 := by decide +kernel
theorem checked315 : sweep 315 7 := by decide +kernel
theorem checked322 : sweep 322 7 := by decide +kernel
theorem checked329 : sweep 329 7 := by decide +kernel
theorem checked336 : sweep 336 7 := by decide +kernel
theorem checked343 : sweep 343 7 := by decide +kernel
theorem checked350 : sweep 350 7 := by decide +kernel
theorem checked357 : sweep 357 7 := by decide +kernel
theorem checked364 : sweep 364 7 := by decide +kernel
theorem checked371 : sweep 371 7 := by decide +kernel
theorem checked378 : sweep 378 7 := by decide +kernel
theorem checked385 : sweep 385 7 := by decide +kernel
theorem checked392 : sweep 392 7 := by decide +kernel
theorem checked399 : sweep 399 7 := by decide +kernel
theorem checked406 : sweep 406 7 := by decide +kernel
theorem checked413 : sweep 413 7 := by decide +kernel
theorem checked420 : sweep 420 7 := by decide +kernel
theorem checked427 : sweep 427 7 := by decide +kernel
theorem checked434 : sweep 434 7 := by decide +kernel
theorem checked441 : sweep 441 7 := by decide +kernel
theorem checked448 : sweep 448 7 := by decide +kernel
theorem checked455 : sweep 455 7 := by decide +kernel
theorem checked462 : sweep 462 7 := by decide +kernel
theorem checked469 : sweep 469 7 := by decide +kernel
theorem checked476 : sweep 476 7 := by decide +kernel
theorem checked483 : sweep 483 7 := by decide +kernel
theorem checked490 : sweep 490 7 := by decide +kernel
theorem checked497 : sweep 497 7 := by decide +kernel
theorem checked504 : sweep 504 7 := by decide +kernel
theorem checked511 : sweep 511 7 := by decide +kernel
theorem checked518 : sweep 518 7 := by decide +kernel
theorem checked525 : sweep 525 7 := by decide +kernel
theorem checked532 : sweep 532 7 := by decide +kernel
theorem checked539 : sweep 539 7 := by decide +kernel
theorem checked546 : sweep 546 7 := by decide +kernel
theorem checked553 : sweep 553 7 := by decide +kernel
theorem checked560 : sweep 560 7 := by decide +kernel
theorem checked567 : sweep 567 7 := by decide +kernel
theorem checked574 : sweep 574 7 := by decide +kernel
theorem checked581 : sweep 581 7 := by decide +kernel
theorem checked588 : sweep 588 7 := by decide +kernel
theorem checked595 : sweep 595 7 := by decide +kernel
theorem checked602 : sweep 602 7 := by decide +kernel
theorem checked609 : sweep 609 7 := by decide +kernel
theorem checked616 : sweep 616 7 := by decide +kernel
theorem checked623 : sweep 623 7 := by decide +kernel
theorem checked630 : sweep 630 7 := by decide +kernel
theorem checked637 : sweep 637 7 := by decide +kernel
theorem checked644 : sweep 644 7 := by decide +kernel
theorem allBlocks : Block 0 651 :=
  (chain (chain (chain (chain (chain (chain (blockOf checked0) (blockOf checked7)) (chain (blockOf checked14) (chain (blockOf checked21) (blockOf checked28)))) (chain (chain (blockOf checked35) (chain (blockOf checked42) (blockOf checked49))) (chain (blockOf checked56) (chain (blockOf checked63) (blockOf checked70))))) (chain (chain (chain (blockOf checked77) (chain (blockOf checked84) (blockOf checked91))) (chain (blockOf checked98) (chain (blockOf checked105) (blockOf checked112)))) (chain (chain (blockOf checked119) (chain (blockOf checked126) (blockOf checked133))) (chain (blockOf checked140) (chain (blockOf checked147) (blockOf checked154)))))) (chain (chain (chain (chain (blockOf checked161) (blockOf checked168)) (chain (blockOf checked175) (chain (blockOf checked182) (blockOf checked189)))) (chain (chain (blockOf checked196) (chain (blockOf checked203) (blockOf checked210))) (chain (blockOf checked217) (chain (blockOf checked224) (blockOf checked231))))) (chain (chain (chain (blockOf checked238) (chain (blockOf checked245) (blockOf checked252))) (chain (blockOf checked259) (chain (blockOf checked266) (blockOf checked273)))) (chain (chain (blockOf checked280) (chain (blockOf checked287) (blockOf checked294))) (chain (blockOf checked301) (chain (blockOf checked308) (blockOf checked315))))))) (chain (chain (chain (chain (chain (blockOf checked322) (blockOf checked329)) (chain (blockOf checked336) (chain (blockOf checked343) (blockOf checked350)))) (chain (chain (blockOf checked357) (chain (blockOf checked364) (blockOf checked371))) (chain (blockOf checked378) (chain (blockOf checked385) (blockOf checked392))))) (chain (chain (chain (blockOf checked399) (chain (blockOf checked406) (blockOf checked413))) (chain (blockOf checked420) (chain (blockOf checked427) (blockOf checked434)))) (chain (chain (blockOf checked441) (chain (blockOf checked448) (blockOf checked455))) (chain (blockOf checked462) (chain (blockOf checked469) (blockOf checked476)))))) (chain (chain (chain (chain (blockOf checked483) (chain (blockOf checked490) (blockOf checked497))) (chain (blockOf checked504) (chain (blockOf checked511) (blockOf checked518)))) (chain (chain (blockOf checked525) (chain (blockOf checked532) (blockOf checked539))) (chain (blockOf checked546) (chain (blockOf checked553) (blockOf checked560))))) (chain (chain (chain (blockOf checked567) (chain (blockOf checked574) (blockOf checked581))) (chain (blockOf checked588) (chain (blockOf checked595) (blockOf checked602)))) (chain (chain (blockOf checked609) (chain (blockOf checked616) (blockOf checked623))) (chain (blockOf checked630) (chain (blockOf checked637) (blockOf checked644))))))))
theorem checkedY {y : Nat} (hy : y < 651) : pass y := allBlocks y (Nat.zero_le y) hy
end Schur.Join.Contact
