import RectCosts

/-! First minimise over all admissible first rows and column changes.
After this minimum is fixed, a second position may be required to
avoid a hole. If no such choice exists, the entire orbit is holes.
An arbitrary additional score can also be used (e.g. a label tuple). -/
namespace Schur.Join.Rect.Reorder
open Board Fourteen Sixteen
variable {F : Edges} {w : Flag} {t u a b : Nat} {f g : Nat → Nat} {R : Family}
abbrev Ranking := List Nat → Nat
def word (F : Edges) (a : Nat) := (List.range 14).map fun j => F (row a) (col 16 j)
def atSite (r : Ranking) (F : Edges) (a : Nat) := r (word F a)
theorem wordAt (ha : a<16) : word (moved F 16 f id) a = word F (f a) := by
  simp only [word,line ha,id_eq]

theorem minimum (P : Family) (r : Edges → Nat) (h : ∃ F w, P F w) :
    ∃ F w, P F w ∧ ∀ E s, P E s → r F ≤ r E := by
  obtain ⟨F,w,q⟩ := h
  generalize e : r F = n
  induction n using Nat.strongRecOn generalizing F w with
  | ind n ih =>
    by_cases l : ∀ E s, P E s → n ≤ r E
    · exact ⟨F,w,q,by rwa [e]⟩
    simp only [Classical.not_forall,Nat.not_le] at l
    obtain ⟨E,s,m,k⟩ := l
    exact ih _ k E s m rfl

theorem preferred (P : Family) (B : Flag → Prop) (r : Edges → Nat) (h : ∃ F w, P F w) :
    ∃ F w, P F w ∧ ∀ E s, P E s → B s → B w ∧ r F ≤ r E := by
  by_cases z : ∃ F w, P F w ∧ B w
  · obtain ⟨F,w,⟨q,b⟩,v⟩ := minimum (fun E s => P E s ∧ B s) r z
    exact ⟨F,w,q,fun E s e d => ⟨b,v E s ⟨e,d⟩⟩⟩
  obtain ⟨F,w,q⟩ := h
  exact ⟨F,w,q,fun E s e d => (z ⟨E,s,e,d⟩).elim⟩

structure Instance (R : Family) (t u : Nat) (F : Edges) (w : Flag) : Prop where
  grid : Base F 16 14 t u
  shared : Common F
  result : R F w

theorem Instance.move (h : Instance R t u F w) (d : Stable R)
    (p : Auto 16 t f) (q : Auto 14 u g) :
    Instance R t u (moved F 16 f g) (w ∘ f) :=
  ⟨base h.grid p q,common h.grid h.shared p.points q.points,
    d.change h.grid h.result p.points q.points⟩

structure First (r : Ranking) (u : Nat) (F : Edges) (w : Flag) : Prop where
  here : w 0
  lower : ∀ a < 16, w a → atSite r F 0 ≤ atSite r F a
  columns : ∀ g, Auto 14 u g → atSite r F 0 ≤ atSite r (moved F 16 id g) 0

def Next (B : Flag → Prop) (tie : Edges → Nat) (t : Nat) (F : Edges) (w : Flag) :=
  ∀ f, Auto 16 t f → f 0 = 0 → B (w ∘ f) → B w ∧ tie F ≤ tie (moved F 16 f id)

theorem select (d : Stable R) (x : t=U ∨ t=T) (h : Instance R t u F w)
    (r : Ranking) (B : Flag → Prop) (tie : Edges → Nat) :
    ∃ E s, Instance R t u E s ∧ First r u E s ∧ Next B tie t E s := by
  let P : Family := fun E s => Instance R t u E s ∧ s 0
  obtain ⟨a,ha,v⟩ := d.first h.result
  obtain ⟨f,p,c⟩ := root x ha
  have init : ∃ E s, P E s := ⟨_,_,h.move d p (stay 14 u),by rwa [Function.comp_apply,c]⟩
  obtain ⟨A,z,k,min⟩ := minimum P (fun E => atSite r E 0) init
  let S : Family := fun E s => P E s ∧ atSite r E 0 = atSite r A 0
  obtain ⟨E,s,⟨⟨q,v⟩,e⟩,best⟩ := preferred S B tie ⟨A,z,k,rfl⟩
  refine ⟨E,s,q,⟨v,?_,?_⟩,?_⟩
  · intro b hb t
    obtain ⟨j,m,n⟩ := root x hb
    have y := min _ _ ⟨q.move d m (stay 14 u),by rwa [Function.comp_apply,n]⟩
    rw [e]
    simpa only [atSite,wordAt (show 0<16 by decide),n] using y
  · intro g l
    rw [e]
    exact min _ _ ⟨q.move d (stay 16 t) l,v⟩
  intro j m n b
  refine best _ _ ⟨⟨q.move d m (stay 14 u),by rwa [Function.comp_apply,n]⟩,?_⟩ b
  simpa only [atSite,wordAt (show 0<16 by decide),n] using e

theorem chartType {y} (p : (y,t) ∈ Twin.rectangles) : t=U ∨ t=T := by
  obtain ⟨_,_,q⟩ := List.mem_flatMap.mp p
  simp at q
  rcases q with q|q
  · exact .inl q.2
  exact .inr q.2

end Schur.Join.Rect.Reorder
