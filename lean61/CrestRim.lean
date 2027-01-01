import CrestFlip

/-! The common five vertices on each side can be read along one
of the ten cycles, also on the side with colours 0 and 2 exchanged. -/
namespace Schur.Crest
open Wing Sixteen
variable {E : Edges} {V : List Nat} {f g : Nat → Nat} {z r t x a : Nat}

structure Arm (E : Edges) (V : List Nat) (z r x : Nat) (g : Nat → Nat) : Prop where
  tile : Tile E (rightArm E V r) true x g
  meet : ∀ y ∈ rightArm E V r, y ∈ leftArm E V z ↔ y ≠ g 0 ∧ E (g 0) y = 1

theorem arm (d : Roots E V z r) : ∃ x g, Arm E V z r x g := by
  obtain ⟨h,hb,common⟩ := d.common
  obtain ⟨u,g,b,star⟩ := draw (s:=true) d.rightGood d.rightLen hb
  exact ⟨u,g,b,by rw [star]; exact common⟩

theorem Arm.change (d : Arm E V z r x g) {p : Nat} (hp : p ∈ motions x) :
    Arm E V z r x (fun i => g (slot p i)) := by
  refine ⟨d.tile.move hp,?_⟩
  rw [(motion d.tile.chart hp).1]
  exact d.meet

theorem Arm.inside (d : Arm E V z r x g) (l : 1≤a) (h : a≤5) :
    g a ∈ leftArm E V z := by
  apply (d.meet _ (d.tile.member a (by omega))).mpr
  exact ⟨d.tile.inj _ _ (by omega) (by decide) (by omega),
    (d.tile.atRoot l (by omega)).mpr h⟩

theorem Arm.out (d : Arm E V z r x g) (h : a<16) (e : a=0 ∨ 5<a) :
    g a ∉ leftArm E V z := by
  intro b
  obtain ⟨ne,c⟩ := (d.meet _ (d.tile.member a h)).mp b
  rcases e with e|e
  · exact ne (congrArg g e)
  have := (d.tile.atRoot (by omega : 1≤a) h).mp c
  omega

def switch (s : Bool) (c : Nat) := if s then exchange c else c
def scheme (s : Bool) (E : Edges) : Edges := fun i j => switch s (E i j)

theorem sideLeft (s : Bool) (E V z) : leftArm (scheme s E) V z = leftArm E V z := by
  cases s
  · rfl
  exact sameLeft E V z

def Reads (t : Nat) : Prop :=
    (∀ (s : Bool) (j : Fin 16), 0<j.val →
      switch s (useColour false (paint t 0 j.val)) = 0 →
      ∃ i : Fin 5, j.val = rimAt s i.val) ∧
    (∀ (s : Bool) (i j : Fin 5),
      switch s (useColour false (paint t (rimAt s i.val) (rimAt s j.val))) = 2 →
      paint U (i.val+1) (j.val+1)=1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem readOK (ht : t∈charts) : Reads t := by
  simp [charts] at ht
  rcases ht with rfl|rfl <;> unfold Reads <;> decide +kernel

theorem rimSmall (s : Bool) (i) : rimAt s i<16 := by
  unfold rimAt
  split <;> omega

theorem matched (s : Bool) (d : Roots (scheme s E) V z r)
    (m : Tile E (leftArm E V z) false t f) (root : f 0=r)
    (b : Arm (scheme s E) V z r x g) (i : Fin 5) :
    ∃ j : Fin 5, g (i.val+1) = f (rimAt s j.val) := by
  have a := b.inside (by omega : 1≤i.val+1) (by omega)
  have n := d.leftLen
  rw [sideLeft] at a n
  obtain ⟨j,hj,e⟩ := m.covers n a
  obtain ⟨_,ne,c⟩ := (nbr_mem d.good).mp (b.tile.member (i.val+1) (by omega))
  rw [←e,←root] at ne c
  have h : 0<j := by
    by_cases h : j=0
    · exact False.elim (ne (congrArg f h))
    omega
  change switch s (E (f 0) (f j)) = 0 at c
  rw [(m.col 0 j (by decide) hj (by omega)).1] at c
  obtain ⟨l,p⟩ := (readOK m.chart).1 s ⟨j,hj⟩ h c
  exact ⟨l,e.symm.trans (congrArg f p)⟩

theorem record (s : Bool) (d : Roots (scheme s E) V z r)
    (m : Tile E (leftArm E V z) false t f) (root : f 0=r)
    (b : Arm (scheme s E) V z r x g) :
    ∃ w ∈ wheels, ∀ j, 1≤j → j≤5 → g j = f (rimAt s (w[j]?.getD 0 - 1)) := by
  let u := fun i => Classical.choose (matched s d m root b i)
  have same (i : Fin 5) : g (i.val+1) = f (rimAt s (u i).val) :=
    Classical.choose_spec (matched s d m root b i)
  have edge (i j : Fin 5) (ij : i≠j) (p : paint U (i.val+1) (j.val+1) = 1) :
      paint U ((u i).val+1) ((u j).val+1) = 1 := by
    have ne : rimAt s (u i).val ≠ rimAt s (u j).val := by
      intro eq
      exact b.tile.inj (i.val+1) (j.val+1) (by omega) (by omega) (by omega)
        (by rw [same i,same j,eq])
    have h := (b.tile.equiv i j ij).mpr p
    rw [same i,same j] at h
    unfold scheme at h
    rw [(m.col _ _ (rimSmall s _) (rimSmall s _) ne).1] at h
    exact (readOK m.chart).2 s _ _ h
  have ord : orders u ∈ wheels := ringOrders (u 0) (u 1) (u 2) (u 3) (u 4)
    (edge 0 1 (by decide) (by decide)) (edge 1 2 (by decide) (by decide))
    (edge 2 3 (by decide) (by decide)) (edge 3 4 (by decide) (by decide))
    (edge 4 0 (by decide) (by decide))
  refine ⟨orders u,ord,?_⟩
  intro j l h
  exact ringRead (f:=fun k => f (rimAt s (k-1))) (g:=g) u j l h (fun i => same i)

end Schur.Crest
