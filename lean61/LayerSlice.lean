import LayerCaps
import WeightedFork

/-! Transport each mark separately, including its degree in the
remaining high colour and the restriction on a full row. -/
namespace Schur.Join.Layer
open F59 Sixteen DoubleHit
variable {G : F59} {c i k j r a x : Nat} {L : List Nat} {f : Nat → Nat}

def slice (G : F59) (r c j : Nat) := DoubleHit.hit G.E c r (G.lowSet j)

theorem sliceLen : (slice G r c j).length = deg G.E (G.lowSet j) c r := hit_len

theorem Frame.select (p : Frame G c i k r a L f) (hj : j=c ∨ j=i) :
    ((slots G f j 15).map f).Perm (slice G r c j) := by
  have sub : slots G f j 15 ⊆ List.range 15 := List.filter_sublist.subset
  have nd := labelsNodup p.place
    (show (slots G f j 15).Nodup from List.filter_sublist.nodup List.nodup_range)
    (fun _ h => List.mem_range.mp (sub h))
  apply (List.perm_ext_iff_of_nodup nd (List.filter_sublist.nodup (G.lowNodup j))).mpr
  intro y
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,z⟩ := p.was (Nat.le_refl 15) hu
    obtain ⟨_,ne,e⟩ := (nbr_mem G.good).mp (p.sub (p.place.member u b))
    exact mem_hit.mpr ⟨z,Ne.symm ne,e⟩
  intro h
  obtain ⟨low,ne,e⟩ := mem_hit.mp h
  have b := (G.inLowSet.mp low).2
  have near : y ∈ G.N r c := (nbr_mem G.good).mpr ⟨G.lowSub _ low,Ne.symm ne,e⟩
  have yl : y ∈ L := by
    rcases p.keep with l|⟨z,_,zc,zi,l⟩
    · rwa [l]
    have zz : G.Meets z j := hj.elim (fun e => e.symm ▸ zc) (fun e => e.symm ▸ zi)
    have d : y ≠ z := by intro eq;subst z;unfold Meets at zz;omega
    exact l.symm ▸ (List.mem_erase_of_ne d).mpr near
  obtain ⟨u,lt,hf⟩ := p.place.covers _ yl
  exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨List.mem_range.mpr lt,
    by simp [hf,Meets];omega⟩,hf⟩

theorem Frame.sizesAt (p : Frame G c i k r a L f) (hj : j=c ∨ j=i) :
    (slots G f j 15).length = deg G.E (G.lowSet j) c r := by
  simpa only [List.length_map,sliceLen] using (p.select hj).length_eq

theorem Frame.forward (p : Frame G c i k r a L f) (hj : j=c ∨ j=i)
    (m : x ∈ slots G f j 15) :
    deg G.E (slice G r c j) i (f x) = deg (paint a) (slots G f j 15) 0 x := by
  have eq := ((p.select hj).map (bit G.E i (f x))).sum_nat
  rw [List.map_map] at eq
  unfold deg total
  rw [← eq]
  apply total_eq
  intro y my
  have hx := (p.was (Nat.le_refl 15) m).1
  have hy := (p.was (Nat.le_refl 15) my).1
  by_cases d : x=y
  · subst y;simp [bit]
  simp only [Function.comp_apply,bit,← p.place.colour _ _ hx hy d,
    p.place.distinct _ _ hx hy d,d,ne_eq,not_false_eq_true,true_and]
  by_cases e : G.E (f x) (f y) = i
  · simp [TriangleTree.relabel,e]
  simp [TriangleTree.relabel,e]
  split <;> decide

def limits (G : F59) (r c i j b : Nat) : Prop :=
  let u := deg G.E (G.lowSet j) c r
  let v := deg G.E (G.lowSet b) c r
  u ≤ 5 ∧ 3*u+v ≤ 16 ∧ (4 ≤ u → 3 ≤ v →
    ∀ x ∈ slice G r c j, deg G.E (slice G r c j) i x = 1)

theorem Frame.transport (p : Frame G c i k r a L f) {b}
    (hj : j=c ∨ j=i) (hb : b=c ∨ b=i)
    (h : sideLimits a (slots G f j 15) (slots G f b 15)) : limits G r c i j b := by
  obtain ⟨m,n,q⟩ := limited h
  rw [p.sizesAt hj] at m
  rw [p.sizesAt hj,p.sizesAt hb] at n q
  refine ⟨m,n,?_⟩
  intro u v z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((p.select hj).mem_iff.mpr hz)
  exact (p.forward hj hx).trans (q u v x hx)

theorem Base.limitsAt (p : Base G c i k r) :
    limits G r c i i c ∧ limits G r c i c i := by
  obtain ⟨a,L,f,q⟩ := p.frame
  have z := (singleResult q.chart (q.ordered (Nat.le_refl 15))).1
  exact ⟨q.transport (Or.inr rfl) (Or.inl rfl) z.1,
    q.transport (Or.inl rfl) (Or.inr rfl) z.2⟩

end Schur.Join.Layer
