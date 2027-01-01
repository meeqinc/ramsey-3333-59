import ClanSeal

/-! The two squares cannot be disjoint if every marked full row has
at most one edge of its full colour into the second square. -/
namespace Schur.Clan
open DoubleHit Dense TwoAcross Reach
variable {E : Edges} {A D F : List Nat} {x y i j l : Nat}

structure Four (E : Edges) (A D : List Nat) (i j : Nat) : Prop where
  nd : D.Nodup
  sub : D ⊆ A
  len : D.length = 4
  clear : Clean E D i
  one : ∀ x ∈ D, deg E D j x = 1

theorem Four.twice (d : Four E A D i j) (h : Thick E A i j l) (hx : x ∈ D) :
    deg E D l x = 2 := by
  have := h.internal d.nd d.sub hx
  have := cleanZero d.clear hx
  have := d.one x hx
  have := d.len
  omega

theorem oneEach {f : Nat → Nat} (n : F.length = 4) (s : total F f ≤ 4)
    (p : ∀ y ∈ F, 1 ≤ f y) (y) (hy : y ∈ F) : f y = 1 := by
  have b : (F.erase y).length * 1 ≤ total (F.erase y) f := by
    rw [← total_const]
    exact total_le (fun z hz => p z (List.mem_of_mem_erase hz))
  rw [total_erase hy] at s
  rw [List.length_erase_of_mem hy,n] at b
  have := p y hy
  omega

theorem Thick.block (h : Thick E A i j l) (n : A.length = 12)
    (d : Four E A D i j) (f : Four E A F j i) (dis : ∀ x ∈ D, ∀ y ∈ F, x ≠ y)
    (cap : ∀ x ∈ D, deg E F i x ≤ 1) : False := by
  let R := D ++ F
  have nr : R.Nodup := List.nodup_append.mpr ⟨d.nd,f.nd,dis⟩
  have sr : R ⊆ A := by
    intro v hv
    exact (List.mem_append.mp hv).elim (fun t => d.sub t) (fun t => f.sub t)
  have dr : D ⊆ R := List.subset_append_left _ _
  have fr : F ⊆ R := List.subset_append_right _ _
  have len : R.length = 8 := by simp [R,d.len,f.len]
  have dl := d.len
  have fl := f.len
  have third (z) (hz : z ∈ R) : deg E R l z ≤ 3 :=
    Nat.le_trans (restrictDeg nr sr l z) (by have := h.third (sr hz);omega)
  have sumF (z) (hz : z ∈ F) : deg E D i z + deg E D j z + deg E D l z = 4 :=
    (crossed h.g d.sub (f.sub hz) (fun t => dis z t z hz rfl)).trans dl
  have smallF (z) (hz : z ∈ F) : deg E D j z ≤ 2 ∧ deg E D l z ≤ 1 := by
    have a := third z (fr hz)
    have b := f.twice h.swap hz
    rw [joinDeg] at a
    exact ⟨h.outsideTwo d.nd d.sub d.clear (f.sub hz),by omega⟩
  have lim : total F (deg E D i) ≤ 4 := by
    rw [cross_sum h.g f.sub d.sub]
    exact Nat.le_trans (bounded cap) (by omega)
  have land (z) (hz : z ∈ F) : deg E D i z = 1 :=
    oneEach fl lim (by
      intro u hu
      have := sumF u hu
      obtain ⟨a,b⟩ := smallF u hu
      omega) z hz
  have leave (z) (hz : z ∈ D) : deg E F i z = 1 := by
    apply constant cap _ hz
    rw [cross_sum h.g d.sub f.sub,fixed land]
    omega
  have exactF (z) (hz : z ∈ F) : deg E D j z = 2 ∧ deg E D l z = 1 := by
    obtain ⟨a,b⟩ := smallF z hz
    have := sumF z hz
    have := land z hz
    omega
  have exactD (z) (hz : z ∈ D) : deg E F l z = 1 := by
    apply constant (L:=D) (f:=deg E F l) _ _ hz
    · intro u hu
      have a := third u (dr hu)
      have := d.twice h hu
      rw [joinDeg] at a
      omega
    rw [cross_sum h.g d.sub f.sub,fixed (fun u hu => (exactF u hu).2)]
    omega
  have s : Sealed E A R l := by
    apply closedBy h.g.vertices nr sr
    intro z hz
    have := h.third (sr hz)
    rw [joinDeg]
    rcases List.mem_append.mp hz with q|q
    · rw [d.twice h q,exactD z q]
      omega
    rw [f.twice h.swap q,(exactF z q).2]
    omega
  have big (z) (hz : z ∈ R) : 4 ≤ deg E A i z := by
    have step : 0 < deg E R j z ∧ deg E R j z ≤ 3 := by
      rw [joinDeg]
      rcases List.mem_append.mp hz with q|q
      · have b := crossed h.g f.sub (d.sub q) (fun hf => dis z q z hf rfl)
        have := exactD z q
        have := leave z q
        have := d.one z q
        omega
      rw [(exactF z q).1,cleanZero f.clear q]
      decide
    have := h.swap.separated (sr hz) nr sr s step.1 step.2
    have := h.floor z (sr hz)
    omega
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (show 0 < F.length by omega)
  obtain ⟨x,hx,ne,e⟩ := deg_pos (show 0 < deg E D i y by rw [land y hy];decide)
  have a := degreeApart h.g (show rest A R ⊆ A from List.filter_sublist.subset)
    (f.sub hy) (d.sub hx) ne e
  have b := restDeg (E:=E) h.g.vertices nr sr i x
  have c := restDeg (E:=E) h.g.vertices nr sr i y
  rw [joinDeg,cleanZero d.clear hx] at b
  rw [joinDeg,land y hy,f.one y hy] at c
  have := restLen h.g.vertices nr sr
  have := big x (dr hx)
  have := big y (fr hy)
  have := cap x hx
  omega

end Schur.Clan
