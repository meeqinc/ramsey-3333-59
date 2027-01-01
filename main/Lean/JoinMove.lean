import JoinOverlap

/-! A certificate of equivalence uses new-to-old indices.  It must
agree on every named vertex of the intersection, and on the location
of the central vertex.  No assumption that a colour permutation is an
automorphism of a printed table is needed. -/
namespace Schur.Join
open Sixteen TriangleTree Fourteen
variable {E : Edges} {V : List Nat} {i j k n t n' t' : Nat}
variable {f g w u v u' v' z x y : Nat → Nat}

def exchange (d : Nat) := if d = 0 then 1 else if d = 1 then 0 else 2

theorem exchangeNames (ij : i ≠ j) (a : Nat) :
    relabel j i a = exchange (relabel i j a) := by
  by_cases e : a = i
  · simp [e,relabel,exchange,ij]
  by_cases h : a = j
  · simp [h,relabel,exchange,Ne.symm ij]
  simp [relabel,exchange,e,h]

structure Change (n t n' t' : Nat) (z χ : Nat → Nat) : Prop where
  size : n = n'
  points : Emb n' z
  colours : ∀ a b, a < n' → b < n' → a ≠ b →
    χ (paint t (z a) (z b)) = paint t' a b

theorem Change.positions {χ} (d : Change n t n' t' z χ) (a) (h : a < n) : z a < n :=
  d.size.symm ▸ d.points.lt a (d.size ▸ h)

theorem Change.placed {χ i' j'} (d : Change n t n' t' z χ)
    (h : Placed E V i j t n w) (e : ∀ a, relabel i' j' a = χ (relabel i j a)) :
    Placed E V i' j' t' n' (w ∘ z) := by
  obtain ⟨eq,em,co⟩ := d
  subst n'
  refine ⟨fun _ a => h.member _ (em.lt _ a),
    fun a b ha hb ne => h.distinct _ _ (em.lt a ha) (em.lt b hb) (em.ne a b ha hb ne),?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,ea⟩ := h.covers v hv
    obtain ⟨b,hb,eb⟩ := Sixteen.covers (V:=List.range n) List.length_range
      (fun j hj => List.mem_range.mpr (em.lt j hj)) em.ne a (List.mem_range.mpr ha)
    exact ⟨b,hb,by simp [eb,ea]⟩
  intro a b ha hb ne
  rw [Function.comp_apply,Function.comp_apply,e,h.colour _ _ (em.lt a ha) (em.lt b hb)
    (em.ne a b ha hb ne),co a b ha hb ne]

theorem Change.ordinary (d : Change n t n' t' z id) (h : Placed E V i j t n w) :
    Placed E V i j t' n' (w ∘ z) := d.placed h (fun _ => rfl)

variable {G : F59} {s c r : Nat} {m m' : Tables}

structure Same (m : Tables) (u v : Nat → Nat) (m' : Tables) (u' v' : Nat → Nat)
    (z x y : Nat → Nat) : Prop where
  T : Change m.nt m.T m'.nt m'.T z id
  X : Change m.nx m.X m'.nx m'.X x id
  Y : Change m.ny m.Y m'.ny m'.Y y id
  anchor : z m'.root = m.root
  left : ∀ a ∈ m'.left, z a ∈ m.left ∧ x (u' a) = u (z a)
  right : ∀ a ∈ m'.right, z a ∈ m.right ∧ y (v' a) = v (z a)

structure Swap (m : Tables) (u v : Nat → Nat) (m' : Tables) (u' v' : Nat → Nat)
    (z x y : Nat → Nat) : Prop where
  T : Change m.nt m.T m'.nt m'.T z exchange
  X : Change m.ny m.Y m'.nx m'.X x id
  Y : Change m.nx m.X m'.ny m'.Y y id
  anchor : z m'.root = m.root
  left : ∀ a ∈ m'.left, z a ∈ m.right ∧ x (u' a) = v (z a)
  right : ∀ a ∈ m'.right, z a ∈ m.left ∧ y (v' a) = u (z a)

theorem Realises.same (h : Realises G s c r i j k m u v)
    (ok : Compatible m' u' v') (d : Same m u v m' u' v' z x y) :
    Realises G s c r i j k m' u' v' := by
  obtain ⟨f,g,w,b,hx,hy⟩ := h.placement
  refine ⟨ok,f ∘ x,g ∘ y,w ∘ z,⟨b.colors,b.sv,b.rv,ok.shapes,?_,
    d.X.ordinary b.rows,d.Y.ordinary b.columns,d.T.ordinary b.mark,ok.root,?_⟩,?_,?_⟩
  · exact ⟨b.sizes.1.trans d.X.size,b.sizes.2.1.trans d.Y.size,b.sizes.2.2.trans d.T.size⟩
  · exact (congrArg w d.anchor).trans b.atRoot
  · intro a ha
    obtain ⟨inL,eq⟩ := d.left a ha
    exact (congrArg f eq).trans (hx _ inL)
  intro a ha
  obtain ⟨inR,eq⟩ := d.right a ha
  exact (congrArg g eq).trans (hy _ inR)

theorem Realises.swap (h : Realises G s c r i j k m u v)
    (ok : Compatible m' u' v') (d : Swap m u v m' u' v' z x y) :
    Realises G s c r j i k m' u' v' := by
  obtain ⟨f,g,w,b,hx,hy⟩ := h.placement
  refine ⟨ok,g ∘ x,f ∘ y,w ∘ z,⟨b.colors.rotate.flipLast,b.sv,b.rv,ok.shapes,?_,
    d.X.ordinary b.columns,d.Y.ordinary b.rows,d.T.placed b.mark (exchangeNames b.colors.ij),
    ok.root,?_⟩,?_,?_⟩
  · exact ⟨b.sizes.2.1.trans d.X.size,b.sizes.1.trans d.Y.size,b.sizes.2.2.trans d.T.size⟩
  · exact (congrArg w d.anchor).trans b.atRoot
  · intro a ha
    obtain ⟨inL,eq⟩ := d.left a ha
    exact (congrArg g eq).trans (hy _ inL)
  intro a ha
  obtain ⟨inR,eq⟩ := d.right a ha
  exact (congrArg f eq).trans (hx _ inR)

def MovesTo (m : Tables) (u v : Nat → Nat) (m' : Tables) (u' v' : Nat → Nat) :=
  Compatible m' u' v' ∧ ∃ z x y,
    Same m u v m' u' v' z x y ∨ Swap m u v m' u' v' z x y

theorem Realises.move (h : Realises G s c r i j k m u v) (d : MovesTo m u v m' u' v') :
    Realises G s c r i j k m' u' v' ∨ Realises G s c r j i k m' u' v' := by
  obtain ⟨ok,z,x,y,A|A⟩ := d
  · exact Or.inl (h.same ok A)
  exact Or.inr (h.swap ok A)
end Schur.Join
