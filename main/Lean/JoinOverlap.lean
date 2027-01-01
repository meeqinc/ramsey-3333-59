import JoinSlots

/-! Only the two displayed ordered lists of slot numbers have to be
enumerated. The off-list values are zero. In particular there is no
assumption that two 4-sets induce a graph of a specified shape. -/
namespace Schur.Join
open Sixteen TriangleTree Fourteen
variable {G : F59} {c i j k s r : Nat}
variable {m : Tables} {f g w u v : Nat → Nat}

structure Compatible (m : Tables) (u v : Nat → Nat) : Prop where
  shapes : Listed m.nx m.X ∧ Listed m.ny m.Y ∧ Listed m.nt m.T
  root : m.root < m.nt
  left : FixedOn m.left m.nx u
  right : FixedOn m.right m.ny v
  agreeX : ∀ a ∈ m.left, ∀ b ∈ m.left, a ≠ b →
    (paint m.T a b = 1 ∧ paint m.X (u a) (u b) = 0) ∨
    (paint m.T a b = 2 ∧ paint m.X (u a) (u b) = 2)
  agreeY : ∀ a ∈ m.right, ∀ b ∈ m.right, a ≠ b →
    (paint m.T a b = 0 ∧ paint m.Y (v a) (v b) = 0) ∨
    (paint m.T a b = 2 ∧ paint m.Y (v a) (v b) = 2)

structure Realises (G : F59) (s c r i j k : Nat) (m : Tables) (u v : Nat → Nat) : Prop where
  ok : Compatible m u v
  placement : ∃ f g w, Present G s c r i j k m f g w ∧
    (∀ a ∈ m.left, f (u a) = w a) ∧ (∀ a ∈ m.right, g (v a) = w a)

theorem Present.subsetAt (h : Present G s c r i j k m f g w) {x} (xp : x ∈ G.P.erase c)
    {a} (ha : a ∈ sectionOf m.nt m.T m.root (relabel i j x)) : w a ∈ G.N r x := by
  have v := (h.atColour xp).mem_iff.mp (List.mem_map_of_mem ha)
  obtain ⟨b,d,e⟩ := DoubleHit.mem_hit.mp v
  exact (nbr_mem G.good).mpr ⟨((nbr_mem G.good).mp b).1,Ne.symm d,e⟩

theorem Present.projections (h : Present G s c r i j k m f g w) :
    ∃ u v, FixedOn m.left m.nx u ∧ FixedOn m.right m.ny v ∧
    (∀ a ∈ m.left, f (u a) = w a) ∧ (∀ a ∈ m.right, g (v a) = w a) := by
  have p := h.colors
  have left : ∀ a ∈ m.left, w a ∈ G.N r i := by
    intro a ha
    apply h.subsetAt p.ip
    simpa [relabel] using (show a ∈ sectionOf m.nt m.T m.root 0 from ha)
  have right : ∀ a ∈ m.right, w a ∈ G.N r j := by
    intro a ha
    apply h.subsetAt p.jp
    simpa [relabel,Ne.symm p.ij] using (show a ∈ sectionOf m.nt m.T m.root 1 from ha)
  obtain ⟨u,hu,eu⟩ := labelSubset h.rows left
    (fun a ha b hb => h.mark.distinct a b (memSection.mp ha).1 (memSection.mp hb).1)
  obtain ⟨v,hv,ev⟩ := labelSubset h.columns right
    (fun a ha b hb => h.mark.distinct a b (memSection.mp ha).1 (memSection.mp hb).1)
  exact ⟨u,v,hu,hv,eu,ev⟩

theorem Present.overlap (h : Present G s c r i j k m f g w)
    (hu : FixedOn m.left m.nx u) (hv : FixedOn m.right m.ny v)
    (eu : ∀ a ∈ m.left, f (u a) = w a)
    (ev : ∀ a ∈ m.right, g (v a) = w a) : Compatible m u v := by
  have p := h.colors
  have non {a b : Nat} (an : a < m.nt) (bn : b < m.nt) (ne : a ≠ b) :
      G.E (w a) (w b) ∈ G.P.erase c :=
    (G.good.neighbors h.sv c).uses _ (h.mark.member a an) _ (h.mark.member b bn)
      (h.mark.distinct _ _ an bn ne)
  have nc {x} (e : x ∈ G.P.erase c) : x ≠ c := fun d => G.good.colors.not_mem_erase (d ▸ e)
  have ij := p.ij
  have ci := p.ci
  have cj := p.rotate.ci
  refine ⟨h.shapes,h.root,hu,hv,?_,?_⟩
  · intro a ha b hb ne
    have an := (memSection.mp ha).1
    have bn := (memSection.mp hb).1
    have ac := hu.1 a ha
    have bc := hu.1 b hb
    have ab := hu.2.1 a ha b hb ne
    have d := (G.good.neighbors h.rv i).uses _ (h.rows.member _ ac) _ (h.rows.member _ bc)
      (h.rows.distinct _ _ ac bc ab)
    have e := h.rows.colour _ _ ac bc ab
    rw [eu _ ha,eu _ hb] at d e
    have ni : G.E (w a) (w b) ≠ i := fun z => G.good.colors.not_mem_erase (z ▸ d)
    have nr := nc (non an bn ne)
    rw [← h.mark.colour _ _ an bn ne,← e]
    by_cases eq : G.E (w a) (w b) = j
    · simp [relabel,eq,Ne.symm ij]
    simp [relabel,ni,nr,eq]
  intro a ha b hb ne
  have an := (memSection.mp ha).1
  have bn := (memSection.mp hb).1
  have ac := hv.1 a ha
  have bc := hv.1 b hb
  have ab := hv.2.1 a ha b hb ne
  have d := (G.good.neighbors h.rv j).uses _ (h.columns.member _ ac) _ (h.columns.member _ bc)
    (h.columns.distinct _ _ ac bc ab)
  have e := h.columns.colour _ _ ac bc ab
  rw [ev _ ha,ev _ hb] at d e
  have nj : G.E (w a) (w b) ≠ j := fun z => G.good.colors.not_mem_erase (z ▸ d)
  have nr := nc (non an bn ne)
  rw [← h.mark.colour _ _ an bn ne,← e]
  by_cases eq : G.E (w a) (w b) = i
  · simp [relabel,eq]
  simp [relabel,nj,nr,eq]

theorem Present.glue (h : Present G s c r i j k m f g w) :
    ∃ u v, Realises G s c r i j k m u v := by
  obtain ⟨u,v,hu,hv,eu,ev⟩ := h.projections
  exact ⟨u,v,h.overlap hu hv eu ev,f,g,w,h,eu,ev⟩
end Schur.Join
