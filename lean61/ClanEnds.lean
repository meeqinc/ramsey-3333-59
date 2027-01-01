import ClanSum

/-! Eliminate the sizes eleven, twelve and thirteen. The only
lookups here are the facts on a single side in LayerCaps. -/
namespace Schur.F59.DoubleClass
open Join.Layer Clan
variable {G : F59} {i j k l r : Nat} {B : List Nat}
variable (b : DoubleClass G i j k l)
include b

theorem smallSide (n : (G.lowSet j).length = 11)
    (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j) :
    2 * G.incidence i j (G.lowSet j) r + G.incidence j i (G.lowSet i) r ≤ 20 ∧
    (deg G.E (G.lowSet j) i r ≤ 4 ∧ deg G.E (G.lowSet j) j r ≤ 4) ∧
    (4 ≤ deg G.E (G.lowSet j) i r → deg G.E (G.lowSet i) i r ≤ 2) ∧
    (4 ≤ deg G.E (G.lowSet j) j r → deg G.E (G.lowSet i) j r ≤ 2) := by
  have a : deg G.E (G.lowSet j) i r ≤ 4 := by
    rw [← sliceLen]
    exact b.a.aloneEleven n (List.filter_sublist.nodup (G.lowNodup j))
      List.filter_sublist.subset (hitFree rv (G.lowSub j))
  have e : deg G.E (G.lowSet j) j r ≤ 4 := by
    rw [← sliceLen]
    exact b.a.swap.aloneEleven n (List.filter_sublist.nodup (G.lowNodup j))
      List.filter_sublist.subset (hitFree rv (G.lowSub j))
  have c (p : 4 ≤ deg G.E (G.lowSet j) i r) : deg G.E (G.lowSet i) i r ≤ 2 := by
    apply Nat.le_of_not_gt
    intro t
    have d := b.fourAt rv ri rj (Or.inl ⟨rfl,rfl⟩) (Nat.le_antisymm a p) t
    exact b.a.noFourEleven n d.nd d.sub d.clear d.len d.one
  have f (p : 4 ≤ deg G.E (G.lowSet j) j r) : deg G.E (G.lowSet i) j r ≤ 2 := by
    apply Nat.le_of_not_gt
    intro t
    have d := b.swap.fourAt rv rj ri (Or.inr ⟨rfl,rfl⟩) (Nat.le_antisymm e p) t
    exact b.a.swap.noFourEleven n d.nd d.sub d.clear d.len d.one
  refine ⟨?_,⟨a,e⟩,c,f⟩
  have := (b.base rv ri rj).limitsAt.2.2.1
  have := (b.swap.base rv rj ri).limitsAt.1.2.1
  have := (b.base rv ri rj).limitsAt.2.1
  have := (b.swap.base rv rj ri).limitsAt.1.1
  unfold incidence
  omega

theorem noEleven (u : BothList G i j B) (n : (G.lowSet j).length = 11)
    (m : 11 ≤ (G.lowSet i).length)
    (busy : ∃ r ∈ G.V, G.Meets r i ∧ G.Meets r j ∧ 13 ≤ G.loadBoth i j r) : False := by
  by_cases q : (G.lowSet i).length = 11
  · obtain ⟨r,rv,ri,rj,t⟩ := busy
    obtain ⟨_,⟨e,f⟩,g,h⟩ := b.smallSide n rv ri rj
    obtain ⟨_,⟨w,x⟩,y,z⟩ := b.swap.smallSide q rv rj ri
    unfold loadBoth incidence at t
    omega
  have s : total B (fun r => 2 * G.incidence i j (G.lowSet j) r +
      G.incidence j i (G.lowSet i) r) ≤ B.length * 20 := by
    apply bounded
    intro r hr
    obtain ⟨rv,ri,rj⟩ := u.meets r hr
    exact (b.smallSide n rv ri rj).1
  rw [total_add,total_mul] at s
  change 2 * G.received i j B + G.received j i B ≤ B.length * 20 at s
  have := u.size
  have := b.amount11 u n
  have := b.swap.twenty u.swap
  omega

theorem local12 (n : (G.lowSet j).length = 12)
    (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j) :
    G.loadBoth i j r ≤ 15 ∧ (15 ≤ G.loadBoth i j r →
      G.incidence i j (G.lowSet j) r = 7 ∧ G.incidence j i (G.lowSet i) r = 8) ∧
    3 * G.loadBoth i j r + G.incidence i j (G.lowSet j) r ≤ 52 := by
  obtain ⟨⟨a,c,_⟩,⟨d,e,_⟩⟩ := (b.base rv ri rj).limitsAt
  obtain ⟨⟨f,g,_⟩,⟨m,p,_⟩⟩ := (b.swap.base rv rj ri).limitsAt
  have left : deg G.E (G.lowSet j) i r + deg G.E (G.lowSet i) i r ≤ 8 := by omega
  have right : deg G.E (G.lowSet i) j r + deg G.E (G.lowSet j) j r ≤ 8 := by omega
  by_cases h : 15 ≤ G.loadBoth i j r
  · unfold loadBoth incidence at h ⊢
    have li : 3 ≤ deg G.E (G.lowSet i) i r := by omega
    have lj : 3 ≤ deg G.E (G.lowSet i) j r := by omega
    have l1 : deg G.E (G.lowSet j) i r ≤ 4 := by omega
    have l2 : deg G.E (G.lowSet j) j r ≤ 4 := by omega
    have l3 : deg G.E (G.lowSet i) i r ≤ 4 := by omega
    have l4 : deg G.E (G.lowSet i) j r ≤ 4 := by omega
    have ban : deg G.E (G.lowSet j) i r ≠ 4 ∨ deg G.E (G.lowSet j) j r ≠ 4 := by
      by_cases q : deg G.E (G.lowSet j) i r = 4
      · exact Or.inr (fun z => b.noPair n rv ri rj q z li lj)
      exact Or.inl q
    have cnt : deg G.E (G.lowSet j) i r + deg G.E (G.lowSet j) j r ≤ 7 := by omega
    omega
  unfold incidence
  omega

theorem noTwelve (u : BothList G i j B) (n : (G.lowSet j).length = 12)
    (m : 12 ≤ (G.lowSet i).length) : False := by
  have a := b.amount12 u n
  have z := b.totalLimit u
  have q := u.size
  by_cases v : (G.lowSet i).length = 12
  · have d : total B (G.loadBoth i j) ≤ B.length * 14 := by
      apply bounded
      intro r hr
      obtain ⟨rv,ri,rj⟩ := u.meets r hr
      have s := (b.local12 n rv ri rj).2.1
      have t := (b.swap.local12 v rv rj ri).2.1
      unfold loadBoth at *
      omega
    unfold loadBoth at d
    rw [total_add] at d
    change G.received i j B + G.received j i B ≤ B.length * 14 at d
    have := b.swap.amount12 u.swap v
    omega
  have d : total B (fun r => 3 * G.loadBoth i j r + G.incidence i j (G.lowSet j) r)
      ≤ B.length * 52 := by
    apply bounded
    intro r hr
    obtain ⟨rv,ri,rj⟩ := u.meets r hr
    exact (b.local12 n rv ri rj).2.2
  rw [total_add,total_mul] at d
  unfold loadBoth at d
  rw [total_add] at d
  change 3 * (G.received i j B + G.received j i B) + G.received i j B ≤ B.length * 52 at d
  have := b.swap.twenty u.swap
  omega

theorem impossible (n : 11 ≤ (G.lowSet j).length) (m : 11 ≤ (G.lowSet i).length)
    (busy : ∃ r ∈ G.V, G.Meets r i ∧ G.Meets r j ∧ 13 ≤ G.loadBoth i j r) : False := by
  obtain ⟨B,u⟩ := b.t.bothList
  have busy' : ∃ r ∈ G.V, G.Meets r j ∧ G.Meets r i ∧ 13 ≤ G.loadBoth j i r := by
    obtain ⟨r,rv,ri,rj,s⟩ := busy
    exact ⟨r,rv,rj,ri,by simpa only [loadBoth,Nat.add_comm] using s⟩
  have a : (G.lowSet j).length ≠ 11 := fun q => b.noEleven u q m busy
  have c : (G.lowSet i).length ≠ 11 := fun q => b.swap.noEleven u.swap q n busy'
  have := b.totalLimit u
  by_cases h : (G.lowSet j).length = 12
  · exact b.noTwelve u h (by omega)
  exact b.swap.noTwelve u.swap (by omega) (by omega)

end Schur.F59.DoubleClass
