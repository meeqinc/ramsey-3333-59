import Std

/-!
Schur bounds by row counts. Uses only the Lean standard library.
Vertices are distinct natural numbers, and so are the labels in the palette.
All external combinatorial hypotheses are explicit arguments.
-/
namespace Schur

abbrev Edges := Nat → Nat → Nat

structure Good (E : Edges) (X P : List Nat) : Prop where
  vertices : X.Nodup
  colors : P.Nodup
  symm : ∀ x ∈ X, ∀ y ∈ X, E x y = E y x
  uses : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → E x y ∈ P
  triangle : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z →
    E x y = E x z → E y z ≠ E x y

def Bound (k M : Nat) : Prop :=
  ∀ {E : Edges} {X P : List Nat}, Good E X P → P.length = k → X.length ≤ M

def fiber (f : Nat → Nat) (i : Nat) (xs : List Nat) :=
  xs.filter (fun x => f x == i)

@[simp] theorem inFiber {x i : Nat} {f : Nat → Nat} {xs : List Nat} :
    x ∈ fiber f i xs ↔ x ∈ xs ∧ f x = i := by simp [fiber]

theorem countColors {f : Nat → Nat} {P X : List Nat} {M : Nat}
    (uses : ∀ x ∈ X, f x ∈ P)
    (each : ∀ i ∈ P, (fiber f i X).length ≤ M) :
    X.length ≤ P.length * M := by
  induction P generalizing X with
  | nil =>
    cases X with
    | nil => simp
    | cons a xs => have := uses a (by simp); simp at this
  | cons i P ih =>
    let Y := X.filter (fun x => !(f x == i))
    have sub : ∀ j, (fiber f j Y).Sublist (fiber f j X) := by
      intro j
      exact List.Sublist.filter _ List.filter_sublist
    have hy : Y.length ≤ P.length * M := by
      apply ih
      · intro x hx
        simp [Y] at hx
        have := uses x hx.1
        simpa [hx.2] using this
      · intro j hj
        exact Nat.le_trans (sub j).length_le (each j (by simp [hj]))
    have hi := each i (by simp)
    have hsum : (fiber f i X).length + Y.length = X.length := by
      clear hi hy uses each sub
      unfold Y fiber
      induction X with
      | nil => simp
      | cons x xs ihx =>
        by_cases hx : f x = i <;> simp [hx] <;> omega
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem Good.neighbors {E : Edges} {X P : List Nat} (g : Good E X P)
    {v : Nat} (hv : v ∈ X) (i : Nat) :
    Good E (fiber (E v) i (X.erase v)) (P.erase i) := by
  let Y := fiber (E v) i (X.erase v)
  have facts : ∀ z ∈ Y, z ∈ X ∧ v ≠ z ∧ E v z = i := by
    intro z hz
    obtain ⟨hz, h⟩ := inFiber.mp hz
    exact ⟨List.mem_of_mem_erase hz, fun e => g.vertices.not_mem_erase (e.symm ▸ hz), h⟩
  refine ⟨List.Pairwise.filter _ (g.vertices.erase v), g.colors.erase i, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact g.symm x (facts x hx).1 y (facts y hy).1
  · intro x hx y hy hxy
    obtain ⟨ax,bx,cx⟩ := facts x hx
    obtain ⟨ay,by',cy⟩ := facts y hy
    have h := g.triangle v hv x ax y ay bx by' hxy (cx.trans cy.symm)
    rw [cx] at h
    exact (List.mem_erase_of_ne h).mpr (g.uses x ax y ay hxy)
  · intro x hx y hy z hz
    exact g.triangle x (facts x hx).1 y (facts y hy).1 z (facts z hz).1

theorem step {k M : Nat} (h : Bound k M) : Bound (k+1) (1+(k+1)*M) := by
  intro E X P g hp
  cases X with
  | nil => simp
  | cons x xs =>
    have q : ∀ y ∈ xs, E x y ∈ P := by
      intro y hy
      refine g.uses x (by simp) y (by simp [hy]) ?_
      exact fun e => (List.nodup_cons.mp g.vertices).1 (e.symm ▸ hy)
    have t : ∀ i ∈ P, (fiber (E x) i xs).length ≤ M := by
      intro i hi
      have r := g.neighbors (v:=x) (by simp) i
      simp only [List.erase_cons_head] at r
      exact h r (by rw [List.length_erase_of_mem hi,hp]; omega)
    have u := countColors q t
    rw [hp] at u
    simp only [List.length_cons]
    omega

theorem zero : Bound 0 1 := by
  intro E X P g hp
  cases X with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hxy : x ≠ y := by
        have := (List.nodup_cons.mp g.vertices).1
        simp at this
        exact this.1
      have h := g.uses x (by simp) y (by simp) hxy
      simp [List.eq_nil_of_length_eq_zero hp] at h

theorem three : Bound 3 16 := step (step (step zero))
theorem elementaryFour : Bound 4 65 := step three


def Valid (c : Nat → Nat) (k N : Nat) : Prop :=
  (∀ d, 1 ≤ d → d ≤ N → c d < k) ∧
  ∀ a b, 1 ≤ a → 1 ≤ b → a+b ≤ N → c a = c b → c (a+b) ≠ c a

def dist (x y : Nat) := x - y + (y - x)
def edge (c : Nat → Nat) : Edges := fun x y => c (dist x y)

theorem distTriangle {x y z : Nat} :
    dist x y + dist x z = dist y z ∨ dist x y + dist y z = dist x z ∨
    dist x z + dist y z = dist x y := by
  unfold dist
  omega

theorem toGraph {c : Nat → Nat} {k N : Nat} (h : Valid c k N) :
    Good (edge c) (List.range (N+1)) (List.range k) := by
  refine ⟨List.nodup_range, List.nodup_range, ?_, ?_, ?_⟩
  · intro x _ y _
    simp only [edge, dist, Nat.add_comm]
  · intro x hx y hy hxy
    simp only [List.mem_range] at *
    exact h.1 _ (by unfold dist; omega) (by unfold dist; omega)
  · intro x hx y hy z hz hxy hxz hyz a b
    simp only [List.mem_range, edge] at *
    have p : 1 ≤ dist x y := by unfold dist; omega
    have q : 1 ≤ dist x z := by unfold dist; omega
    have r : 1 ≤ dist y z := by unfold dist; omega
    have s : dist x y ≤ N := by unfold dist; omega
    have t : dist x z ≤ N := by unfold dist; omega
    have u : dist y z ≤ N := by unfold dist; omega
    rcases distTriangle (x:=x) (y:=y) (z:=z) with e|e|e
    · exact h.2 _ _ p q (by omega) a (by rw [e,b])
    · exact h.2 _ _ p r (by omega) b.symm (by rw [e,a])
    · exact h.2 _ _ q r (by omega) (b.trans a).symm (by rw [e,a])

theorem doubleRow {c : Nat → Nat} {k N M t i : Nat} (h : Valid c (k+1) N)
    (hb : Bound k M) (ht : 2*t ≤ N) (hi : i < k+1) :
    2 * (fiber c i (List.range' 1 t)).length ≤ M := by
  let D := fiber c i (List.range' 1 t)
  have dn : D.Nodup := List.Pairwise.filter _ (List.nodup_range' 1)
  have dmem : ∀ x ∈ D, 1 ≤ x ∧ x ≤ t ∧ c x = i := by
    intro x hx
    obtain ⟨hx, e⟩ := inFiber.mp hx
    obtain ⟨j,hj,he⟩ := List.mem_range'.mp hx
    exact ⟨by omega,by omega,e⟩
  let L := D.map (fun x => t-x)
  let R := D.map (fun x => t+x)
  have nv : (L ++ R).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ dn
      intro x y hx hy hxy
      have := dmem x hx
      have := dmem y hy
      change t - x ≠ t - y
      omega
    · apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ dn
      intro x y _ _ hxy
      change t + x ≠ t + y
      omega
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hy
      have := dmem b hb'
      omega
  have hv : t ∈ List.range (N+1) := by simp; omega
  have g := (toGraph h).neighbors hv i
  have inc : ∀ x ∈ L ++ R, x ∈ fiber (edge c t) i ((List.range (N+1)).erase t) := by
    intro x hx
    have q : x ≤ N ∧ x ≠ t ∧ edge c t x = i := by
      rcases List.mem_append.mp hx with hl|hr
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
        obtain ⟨p,u,e⟩ := dmem a ha
        exact ⟨by omega,by omega,by unfold edge; rw [show dist t (t-a) = a by unfold dist; omega,e]⟩
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
        obtain ⟨p,u,e⟩ := dmem a ha
        exact ⟨by omega,by omega,by unfold edge; rw [show dist t (t+a) = a by unfold dist; omega,e]⟩
    exact inFiber.mpr ⟨(List.mem_erase_of_ne q.2.1).mpr (List.mem_range.mpr (by omega)), q.2.2⟩
  have gg : Good (edge c) (L ++ R) ((List.range (k+1)).erase i) :=
    ⟨nv, g.colors, fun x hx y hy => g.symm x (inc x hx) y (inc y hy),
      fun x hx y hy => g.uses x (inc x hx) y (inc y hy),
      fun x hx y hy z hz => g.triangle x (inc x hx) y (inc y hy) z (inc z hz)⟩
  have bound := hb gg (by rw [List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range]; omega)
  simp only [L,R,List.length_append,List.length_map,D] at bound
  omega

theorem middle {c : Nat → Nat} {k N M : Nat} (h : Valid c (k+1) N)
    (hb : Bound k M) : N ≤ 2 * ((k+1) * (M/2)) + 1 := by
  have each : ∀ i ∈ List.range (k+1), (fiber c i (List.range' 1 (N/2))).length ≤ M/2 := by
    intro i hi
    have := doubleRow (t:=N/2) h hb (by omega) (List.mem_range.mp hi)
    omega
  have cnt := countColors (fun x hx => by
    obtain ⟨j,hj,e⟩ := List.mem_range'.mp hx
    exact List.mem_range.mpr (h.1 x (by omega) (by omega))) each
  rw [List.length_range',List.length_range] at cnt
  omega

theorem selfContained {c : Nat → Nat} {N : Nat} (h : Valid c 7 N) :
    N ≤ 13693 := middle h (step (step elementaryFour))

theorem publishedBase (r62 : Bound 4 61) {c : Nat → Nat} {N : Nat}
    (h : Valid c 7 N) : N ≤ 12853 := middle h (step (step r62))

theorem conditionalBase (r60 : Bound 4 59) {c : Nat → Nat} {N : Nat}
    (h : Valid c 7 N) : N ≤ 12433 := middle h (step (step r60))

end Schur
