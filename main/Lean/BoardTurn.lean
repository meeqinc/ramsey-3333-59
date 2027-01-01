import BoardInside

/-! The two suffix permutations are independent. Present, Compatible
and the exact lists of the sender's neighbours survive both choices. -/
namespace Schur.Join.Board
open Fourteen
variable {G : F59} {s c r i j k nz nw a : Nat} {m : Tables}
  {f g w z h u v σ τ : Nat → Nat} {E : Edges} {A : List Nat}

def display (G : F59) (c i j : Nat) (m : Tables) (nz r : Nat) (f g z h : Nat → Nat) :=
  rename G.E c i j (place m nz r f g z h)

theorem Names.turn (zOK : Names A nz z) (perm : Emb nz σ) : Names A nz (z ∘ σ) :=
  ⟨fun _ hx => zOK.member _ (perm.lt _ hx),fun x y hx hy ne =>
    zOK.ne _ _ (perm.lt _ hx) (perm.lt _ hy) (perm.ne x y hx hy ne)⟩

theorem turnZ (G : F59) (c i j : Nat) (m : Tables) (nz r : Nat)
    (f g z h : Nat → Nat) (q : Emb nz σ) (τ : Nat → Nat) :
    Pulls nz (part (display G c i j m nz r f g (z ∘ σ) (h ∘ τ)) (firstZ m))
      (part (display G c i j m nz r f g z h) (firstZ m)) σ := by
  intro a b ha hb
  unfold part display rename
  rw [(inZ ha).1,(inZ hb).1,(inZ (q.lt _ ha)).1,(inZ (q.lt _ hb)).1]
  rfl

theorem turnW (G : F59) (c i j : Nat) (m : Tables) (nz nw r : Nat)
    (f g z h σ τ : Nat → Nat) :
    Pulls nw (part (display G c i j m nz r f g (z ∘ σ) (h ∘ τ)) (firstW m nz))
      (part (display G c i j m nz r f g z h) (firstW m nz)) τ := by
  intro a b _ _
  unfold part display rename
  rw [inW.1,inW.1,inW.1,inW.1]
  rfl

theorem Layout.turn (p : Layout G s c r i j k m u v nz nw f g w z h)
    (zperm : Emb nz σ) (zfix : Stays 1 σ) (wperm : Emb nw τ) (wfix : Stays m.rest.length τ) :
    Layout G s c r i j k m u v nz nw f g w (z ∘ σ) (h ∘ τ) := by
  refine ⟨p.view,p.compatible,p.ex,p.ey,p.ez.turn zperm,p.eh.turn wperm,?_,?_,
    p.zsize,p.wsize,p.total⟩
  · simp [zfix 0 (by decide),p.origin]
  intro b hb
  rw [Function.comp_apply,wfix _ (List.idxOf_lt_length_of_mem hb)]
  exact p.prefixW _ hb

def StarZ (E : Edges) (m : Tables) (nz : Nat) :=
  Straight (part E (firstZ m)) nz 1 0 0 1 3
def StarW (E : Edges) (m : Tables) (nz nw a : Nat) :=
  Straight (part E (firstW m nz)) nw m.rest.length a 0 1 2

theorem View.sortZ (p : View E m u v nz nw) :
    ∃ σ, Emb nz σ ∧ Stays 1 σ ∧
      ∀ F, Pulls nz F (part E (firstZ m)) σ → Straight F nz 1 0 0 1 3 := by
  have e := p.caps.2.2.1
  apply organise p.zGraph (by decide) (by omega)
  intro y _
  simp [fiber,old,List.range_succ]

theorem View.sortW (p : View E m u v nz nw) (ha : a < m.rest.length) :
    ∃ τ, Emb nw τ ∧ Stays m.rest.length τ ∧
      ∀ F, Pulls nw F (part E (firstW m nz)) τ → Straight F nw m.rest.length a 0 1 2 := by
  have l : m.rest.length ≤ nw := by
    have b := (p.wMarked (j:=m.rest.length-1) (by omega)).1
    have h := p.total
    omega
  exact organise p.wGraph ha l (fun _ => p.short (Nat.le_refl _) ha)

theorem twoStars (p : Realises G s c r i j k m u v) (ha : a < m.rest.length) :
    ∃ E, View E m u v (G.d r c) (G.d r k) ∧ StarZ E m (G.d r c) ∧
      StarW E m (G.d r c) (G.d r k) a := by
  obtain ⟨f,g,w,z,h,l⟩ := coordinates p
  obtain ⟨σ,e,o,ez⟩ := l.view59.sortZ
  obtain ⟨τ,b,mv,ew⟩ := l.view59.sortW ha
  have t := l.turn e o b mv
  exact ⟨_,t.view59,ez _ (turnZ G c i j m _ r f g z h e τ),
    ew _ (turnW G c i j m _ _ r f g z h σ τ)⟩

end Schur.Join.Board
