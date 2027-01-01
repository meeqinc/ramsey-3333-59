import LayerSlice

/-! Each full row into the marked side selects a pentagon in the
chart.  The pentagon is disjoint from the own marks. -/
namespace Schur.Join.Layer
open F59 Sixteen DoubleHit
variable {G : F59} {c i k j r a x : Nat} {L : List Nat} {f : Nat → Nat}

theorem Frame.clipOut (p : Frame G c i k r a L f)
    (four : deg G.E (G.lowSet c) c r = 4) (three : 3 ≤ deg G.E (G.lowSet i) c r)
    (xs : x ∈ slice G r i c) : deg G.E (slice G r c c) i x ≤ 1 := by
  have cf : (slots G f c 15).length = 4 := (p.sizesAt (Or.inl rfl)).trans four
  have it : 3 ≤ (slots G f i 15).length := (p.sizesAt (Or.inr rfl)).symm ▸ three
  have whole : L = G.N r c := by
    rcases p.trim with h|⟨z,_⟩
    · exact h
    change slots G f c 15 = [] at z
    simp [z] at cf
  have xa := (mem_hit.mp xs).1
  have xv := G.lowSub _ xa
  have full := (G.lowFork p.sides.swap.either xa).1
  have five : deg G.E L i x = 5 := by
    rw [whole]
    exact Charge.row G.good G.p p.sides.jp p.sides.ip (Ne.symm p.sides.ij) p.rv
      (hitToN (G.lowSub c) xs) full
  let q := fun y => decide (x ≠ y ∧ G.E x y = i)
  let Q := (List.range 15).filter (q ∘ f)
  have len : Q.length = 5 := by
    have eq := (p.perm.filter q).length_eq
    rw [List.filter_map,List.length_map] at eq
    exact eq.trans (hit_len.trans five)
  have yv (u) (hu : u < 15) := ((nbr_mem G.good).mp (p.sub (p.place.member _ hu))).1
  have hq : Q ∈ rings a := by
    refine List.mem_filter.mpr ⟨inBare a (q ∘ f) 15 ?_,by simp [len]⟩
    intro u hu gu v hv gv
    have hv' : v<15 := by omega
    have d := Nat.ne_of_gt hv
    obtain ⟨nu,eu⟩ := of_decide_eq_true (show q (f u) from gu)
    obtain ⟨nv,ev⟩ := of_decide_eq_true (show q (f v) from gv)
    have ne : G.E (f u) (f v) ≠ i := fun e =>
      G.good.triangle x xv _ (yv u hu) _ (yv v hv') nu nv
        (p.place.distinct _ _ hu hv' d) (eu.trans ev.symm) (e.trans eu.symm)
    rw [← p.place.colour _ _ hu hv' d]
    simp [TriangleTree.relabel,ne]
    split <;> decide
  have clear : ∀ u ∈ slots G f i 15, u ∉ Q := by
    intro u hu e
    have ua := (p.was (Nat.le_refl 15) hu).2
    have z := p.sides.swap.external xa
    unfold incidence at z
    obtain ⟨n,edge⟩ := of_decide_eq_true (show q (f u) from (List.mem_filter.mp e).2)
    exact zeroBit (by omega : deg G.E (G.lowSet i) i x = 0) ua n edge
  have lim := clipped (singleResult p.chart (p.ordered (Nat.le_refl 15))).2 cf it Q hq clear
  have eq := ((p.select (Or.inl rfl)).filter q).length_eq
  rw [List.filter_map,List.length_map] at eq
  have same : (slots G f c 15).filter (q ∘ f) =
      (slots G f c 15).filter (fun u => Q.contains u) := by
    apply List.filter_congr
    intro u hu
    have z := (p.was (Nat.le_refl 15) hu).1
    simp [Q,z]
  rw [same] at eq
  exact (eq.trans hit_len) ▸ lim

theorem Base.clipOut (p : Base G c i k r)
    (four : deg G.E (G.lowSet c) c r = 4) (three : 3 ≤ deg G.E (G.lowSet i) c r)
    (xs : x ∈ slice G r i c) : deg G.E (slice G r c c) i x ≤ 1 := by
  obtain ⟨a,L,f,b⟩ := p.frame
  exact b.clipOut four three xs

end Schur.Join.Layer
