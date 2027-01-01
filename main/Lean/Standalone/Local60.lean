import Std

/-! Four-colour Ramsey numbers and the seven-colour Schur consequence.

This file proves two IMPLICATIONS. The three local graph exclusions
are hypotheses, not axioms and not claimed to be proved in this file.
The two main statements are Schur.upperOfThreeLocal and
Schur.schurOfThreeLocal, at the end. Only the Lean standard library
is imported. Source sections are named after the larger development.
-/


/- Schur -/
section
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

theorem conditionalBase (r60 : Bound 4 59) {c : Nat → Nat} {N : Nat}
    (h : Valid c 7 N) : N ≤ 12433 := middle h (step (step r60))
end Schur
end

/- Pivot -/
section
namespace Schur

def total (L : List Nat) (f : Nat → Nat) : Nat := (L.map f).sum

@[simp] theorem total_nil (f : Nat → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons (x : Nat) (L : List Nat) (f : Nat → Nat) :
    total (x::L) f = f x + total L f := by simp [total]

@[simp] theorem total_const (L : List Nat) (n : Nat) :
    total L (fun _ => n) = L.length * n := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem total_add (L : List Nat) (f g : Nat → Nat) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [total_cons,ih]; omega

theorem total_le {L : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    total L f ≤ total L g := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [total_cons,total_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem total_eq {L : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ L, f x = g x) :
    total L f = total L g := by
  unfold total
  rw [List.map_congr_left h]

theorem swap_sum (X Y : List Nat) (f : Nat → Nat → Nat) :
    total X (fun x => total Y (f x)) = total Y (fun y => total X (fun x => f x y)) := by
  induction X with
  | nil => simp
  | cons x X ih =>
    simp only [total_cons,ih]
    rw [total_add]

theorem handshake {X : List Nat} {a : Nat → Nat → Nat}
    (symm : ∀ x ∈ X, ∀ y ∈ X, a x y = a y x)
    (diag : ∀ x ∈ X, a x x = 0) : ∃ m, total X (fun x => total X (a x)) = 2*m := by
  induction X with
  | nil => exact ⟨0,rfl⟩
  | cons x X ih =>
    obtain ⟨m,hm⟩ := ih (fun s hs t ht => symm s (by simp [hs]) t (by simp [ht]))
      (fun s hs => diag s (by simp [hs]))
    refine ⟨m + total X (a x), ?_⟩
    simp only [total_cons]
    rw [total_add, diag x (by simp), hm]
    have ha : total X (fun y => a y x) = total X (a x) :=
      total_eq fun y hy => symm y (by simp [hy]) x (by simp)
    omega

def bit (E : Edges) (i x y : Nat) : Nat :=
  if x ≠ y ∧ E x y = i then 1 else 0

def deg (E : Edges) (X : List Nat) (i x : Nat) := total X (bit E i x)

theorem bit_symm {E : Edges} {X P : List Nat} (g : Good E X P)
    (i x : Nat) (hx : x ∈ X) (y : Nat) (hy : y ∈ X) : bit E i x y = bit E i y x := by
  unfold bit
  by_cases e : x=y
  · subst y; rfl
  · simp [e,Ne.symm e,g.symm x hx y hy]

theorem degree_list {E : Edges} {X P : List Nat} (g : Good E X P)
    (i x : Nat) (hx : x ∈ X) :
    deg E X i x = (fiber (E x) i (X.erase x)).length := by
  have remove : ∀ (L : List Nat) (f : Nat → Nat), x ∈ L → f x = 0 →
      total L f = total (L.erase x) f := by
    intro L f
    induction L with
    | nil => simp
    | cons u L ih =>
      intro hu he
      by_cases eq : u=x
      · subst u; simp [he]
      · rw [List.erase_cons_tail (by simpa using eq), total_cons, total_cons, ih (by simpa [Ne.symm eq] using hu) he]
  unfold deg
  rw [remove X _ hx (by simp [bit])]
  have hne : x ∉ X.erase x := g.vertices.not_mem_erase
  generalize X.erase x = L at *
  clear g hx
  induction L with
  | nil => simp [fiber]
  | cons u L ih =>
    simp at hne
    rw [total_cons,ih hne.2]
    by_cases e : E x u = i <;> simp [bit, hne.1, fiber, e, Nat.add_comm]

theorem deg_le16 {E : Edges} {X P : List Nat} (g : Good E X P) (hp : P.length = 4)
    {i x : Nat} (hi : i ∈ P) (hx : x ∈ X) : deg E X i x ≤ 16 := by
  rw [degree_list g i x hx]
  exact three (g.neighbors hx i) (by rw [List.length_erase_of_mem hi,hp])

theorem sum_degrees {E : Edges} {X P : List Nat} (g : Good E X P) (x : Nat) (hx : x ∈ X) :
    total P (fun i => deg E X i x) = X.length - 1 := by
  unfold deg
  rw [swap_sum P X (fun i => bit E i x)]
  have cnt (y : Nat) (hy : y ∈ X) :
      total P (fun i => bit E i x y) = if x = y then 0 else 1 := by
    by_cases e : x=y
    · simp [bit,e]
    have count (L : List Nat) :
        total L (fun i => bit E i x y) = L.count (E x y) := by
      induction L with
      | nil => simp
      | cons i L ih =>
        rw [total_cons,ih,List.count_cons]
        by_cases h : E x y = i
        · subst i; simp [bit,e,Nat.add_comm]
        · simp [bit,e,h,Ne.symm h]
    rw [count,g.colors.count,ite_eq_left (g.uses x hx y hy e),ite_eq_right e]
  rw [total_eq cnt]
  have nn (L : List Nat) : total L (fun y => if x = y then 0 else 1) + L.count x = L.length := by
    induction L with
    | nil => simp
    | cons y L ih =>
      rw [total_cons,List.count_cons,List.length_cons]
      by_cases e : x=y
      · subst y; simp; omega
      · simp [e,Ne.symm e]; omega
  have q := nn X
  rw [g.vertices.count,ite_eq_left hx] at q
  omega
end Schur
end

/- Bridge -/
section
namespace Schur

def nbr (E : Edges) (L : List Nat) (x i : Nat) :=
  fiber (E x) i (L.erase x)

theorem nbr_mem {E : Edges} {L P : List Nat} (g : Good E L P) {x i y : Nat} :
    y ∈ nbr E L x i ↔ y ∈ L ∧ y ≠ x ∧ E x y = i := by
  unfold nbr
  rw [inFiber]
  constructor
  · rintro ⟨hy,e⟩
    refine ⟨List.mem_of_mem_erase hy,?_,e⟩
    intro h
    subst y
    exact g.vertices.not_mem_erase hy
  · rintro ⟨hy,ne,e⟩
    exact ⟨(List.mem_erase_of_ne ne).mpr hy,e⟩

theorem total_erase {P : List Nat} {i : Nat} (hi : i ∈ P) (f : Nat → Nat) :
    total P f = f i + total (P.erase i) f := by
  induction P with
  | nil => simp at hi
  | cons a P ih =>
    by_cases e : a=i
    · subst a; simp
    · have m : i ∈ P := by simpa [Ne.symm e] using hi
      rw [List.erase_cons_tail (by simpa using e),total_cons,total_cons,ih m]
      omega
end Schur
end

/- Sixty -/
section
namespace Schur

structure Four where
  E : Edges
  V : List Nat
  P : List Nat
  good : Good E V P
  n : V.length = 60
  p : P.length = 4
namespace Four
variable (G : Four)

abbrev d (v i : Nat) := deg G.E G.V i v
abbrev N (v i : Nat) := nbr G.E G.V v i
def Full (v : Nat) : Prop := ∃ i ∈ G.P, G.d v i = 16

theorem cap {v i : Nat} (vV : v ∈ G.V) (iP : i ∈ G.P) : G.d v i ≤ 16 :=
  deg_le16 G.good G.p iP vV

theorem size {v : Nat} (vV : v ∈ G.V) (i : Nat) : (G.N v i).length = G.d v i :=
  (degree_list G.good i v vV).symm

theorem nd {v : Nat} (vV : v ∈ G.V) (i : Nat) : (G.N v i).Nodup :=
  (G.good.neighbors vV i).vertices

theorem m {x v i : Nat} (h : x ∈ G.N v i) : x ∈ G.V ∧ x ≠ v ∧ G.E v x = i :=
  (nbr_mem G.good).mp h

theorem rev {x v i : Nat} (vV : v ∈ G.V) (h : x ∈ G.N v i) : v ∈ G.N x i := by
  obtain ⟨a,b,c⟩ := G.m h
  exact (nbr_mem G.good).mpr ⟨vV,Ne.symm b,(G.good.symm x a v vV).trans c⟩

theorem other {i : Nat} (ip : i ∈ G.P) : ∃ j ∈ G.P, j ≠ i := by
  obtain ⟨j,hj⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (G.P.erase i).length by rw [List.length_erase_of_mem ip,G.p]; decide)
  exact ⟨j,List.mem_of_mem_erase hj,fun e => G.good.colors.not_mem_erase (e ▸ hj)⟩

theorem sum59 {v i j : Nat} (vV : v ∈ G.V) (ip : i ∈ G.P) (jp : j ∈ G.P) (ij : i ≠ j)
    {b : Nat} (h : ∀ k ∈ G.P, k ≠ i → k ≠ j → G.d v k ≤ b) :
    59 ≤ G.d v i + G.d v j + 2*b := by
  have L := sum_degrees G.good v vV
  have q := (List.mem_erase_of_ne (Ne.symm ij)).mpr jp
  rw [G.n,total_erase ip,total_erase q] at L
  have l : ∀ k ∈ (G.P.erase i).erase j, G.d v k ≤ b := by
    intro k hk
    have a := List.mem_of_mem_erase hk
    exact h k (List.mem_of_mem_erase a) (fun e => G.good.colors.not_mem_erase (e ▸ a))
      (fun e => (G.good.colors.erase i).not_mem_erase (e ▸ hk))
  have up := total_le (f:=G.d v) (g:=fun _ => b) l
  rw [total_const,List.length_erase_of_mem q,List.length_erase_of_mem ip,G.p] at up
  unfold d at *
  omega

theorem second {v i : Nat} (vV : v ∈ G.V) (ip : i ∈ G.P) :
    ∃ j ∈ G.P, j ≠ i ∧ 15 ≤ G.d v j := by
  obtain ⟨j,jp,ji⟩ := G.other ip
  apply Classical.byContradiction
  intro bad
  have low : ∀ k ∈ G.P, k ≠ i → G.d v k ≤ 14 := by
    intro k kp ki
    have a : ¬15 ≤ G.d v k := fun w => bad ⟨k,kp,ki,w⟩
    omega
  have := G.sum59 vV ip jp (Ne.symm ji) (b:=14) (fun k kp ki _ => low k kp ki)
  have := low j jp ji
  have := G.cap vV ip
  omega

theorem nofull {v : Nat} (vV : v ∈ G.V) (notF : ¬G.Full v) :
    (∀ i ∈ G.P, G.d v i ≤ 15) ∧
    (∀ i ∈ G.P, ∀ j ∈ G.P, i ≠ j → 29 ≤ G.d v i + G.d v j) := by
  have cap : ∀ i ∈ G.P, G.d v i ≤ 15 := by
    intro i ip
    have := G.cap vV ip
    have : G.d v i ≠ 16 := fun e => notF ⟨i,ip,e⟩
    omega
  refine ⟨cap,?_⟩
  intro i ip j jp ij
  have := G.sum59 vV ip jp ij (b:=15) (fun k kp _ _ => cap k kp)
  omega
end Four
end Schur
end

/- FiftyNine -/
section
namespace Schur

structure F59 where
  E : Edges
  V : List Nat
  P : List Nat
  good : Good E V P
  n : V.length = 59
  p : P.length = 4
namespace F59
variable (G : F59)

abbrev d (v i : Nat) := deg G.E G.V i v
abbrev N (v i : Nat) := nbr G.E G.V v i
def Meets (v i : Nat) : Prop := 15 ≤ G.d v i

def Solo (v i : Nat) : Prop :=
  G.d v i = 16 ∧ ∀ j ∈ G.P, j ≠ i → G.d v j = 14

theorem cap {v i} (vv : v ∈ G.V) (ip : i ∈ G.P) : G.d v i ≤ 16 :=
  deg_le16 G.good G.p ip vv

theorem sum {v} (vv : v ∈ G.V) : total G.P (G.d v) = 58 := by
  rw [show total G.P (G.d v) = _ from sum_degrees G.good v vv,G.n]
end F59
end Schur
end

/- Threshold -/
section
namespace Schur

def ClosedHigh (E : Edges) (V : List Nat) (i : Nat) : Prop :=
  ∀ v ∈ V, 15 ≤ deg E V i v → ∀ w ∈ nbr E V v i, 15 ≤ deg E V i w

theorem lowerDeg {E V P} (g : Good E V P) (hp : P.length = 4)
    {v i} (vv : v ∈ V) (ip : i ∈ P) :
    V.length ≤ 1 + deg E V i v + 48 := by
  have a := sum_degrees g v vv
  rw [total_erase ip] at a
  have b := total_le (L:=P.erase i) (f:=fun j => deg E V j v) (g:=fun _ => 16)
    (fun _ h => deg_le16 g hp (List.mem_of_mem_erase h) vv)
  rw [total_const,List.length_erase_of_mem ip,hp] at b
  omega

theorem closedUniform {E V P} (g : Good E V P) (hp : P.length = 4)
    (big : 51 ≤ V.length) {i} (ip : i ∈ P) (closed : ClosedHigh E V i)
    {v} (vv : v ∈ V) (hi : 15 ≤ deg E V i v) (w) (wv : w ∈ V) :
    15 ≤ deg E V i w := by
  apply Classical.byContradiction
  intro lo
  let A := nbr E V v i
  let B := nbr E V w i
  have high : ∀ x ∈ A, 15 ≤ deg E V i x := closed v vv hi
  have low : ∀ x ∈ B, ¬15 ≤ deg E V i x := by
    intro x hx h
    obtain ⟨xv,ne,e⟩ := (nbr_mem g).mp hx
    exact lo (closed x xv h w ((nbr_mem g).mpr ⟨wv,Ne.symm ne,(g.symm x xv w wv).trans e⟩))
  have sub : ∀ x ∈ A ++ B, x ∈ V := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact ((nbr_mem g).mp h).1
    · exact ((nbr_mem g).mp h).1
  have ga : Good E A (P.erase i) := g.neighbors vv i
  have gb : Good E B (P.erase i) := g.neighbors wv i
  have nodes : (A ++ B).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨ga.vertices,gb.vertices,fun x hx y hy e => low y hy (e ▸ high x hx)⟩
  have cross : ∀ x ∈ A, ∀ y ∈ B, E x y ≠ i := by
    intro x hx y hy e
    have ne : y ≠ x := fun f => low y hy (f.symm ▸ high x hx)
    exact low y hy (closed x ((nbr_mem g).mp hx).1 (high x hx) y
      ((nbr_mem g).mpr ⟨((nbr_mem g).mp hy).1,ne,e⟩))
  have cols : ∀ x ∈ A ++ B, ∀ y ∈ A ++ B, x ≠ y → E x y ∈ P.erase i := by
    intro x hx y hy ne
    have xv := sub x hx
    have yv := sub y hy
    have ok := g.uses x xv y yv ne
    rcases List.mem_append.mp hx with xa|xb <;> rcases List.mem_append.mp hy with ya|yb
    · exact ga.uses x xa y ya ne
    · exact (List.mem_erase_of_ne (cross x xa y yb)).mpr ok
    · have c : E x y ≠ i := fun e => cross y ya x xb ((g.symm y yv x xv).trans e)
      exact (List.mem_erase_of_ne c).mpr ok
    · exact gb.uses x xb y yb ne
  have comb : Good E (A ++ B) (P.erase i) :=
    ⟨nodes,ga.colors,fun x hx y hy => g.symm x (sub x hx) y (sub y hy),cols,
      fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  have cap := three comb (by rw [List.length_erase_of_mem ip,hp])
  rw [List.length_append] at cap
  have u : A.length = deg E V i v := (degree_list g i v vv).symm
  have t : B.length = deg E V i w := (degree_list g i w wv).symm
  have := lowerDeg g hp wv ip
  omega
namespace Four
variable (G : Four)

def NoCross : Prop := ∀ i ∈ G.P, ClosedHigh G.E G.V i
end Four
end Schur
end

/- Threshold59 -/
section
namespace Schur
namespace F59
variable (G : F59)

theorem findHigh {v} (vv : v ∈ G.V) : ∃ i ∈ G.P, G.Meets v i := by
  apply Classical.byContradiction
  intro bad
  have up : ∀ i ∈ G.P, G.d v i ≤ 14 := by
    intro i ip
    have : ¬15 ≤ G.d v i := fun d => bad ⟨i,ip,d⟩
    omega
  have q := total_le (f:=G.d v) (g:=fun _ => 14) up
  rw [total_const,G.p] at q
  have := G.sum vv
  omega

theorem oneHigh {v i} (vv : v ∈ G.V) (ip : i ∈ G.P)
    (only : ∀ j ∈ G.P, j ≠ i → ¬ G.Meets v j) : G.Solo v i := by
  have lo : ∀ j ∈ G.P.erase i, G.d v j ≤ 14 := by
    intro j jp
    have ne : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jp)
    have neg := only j (List.mem_of_mem_erase jp) ne
    unfold Meets at neg
    omega
  have t := G.sum vv
  rw [total_erase ip] at t
  have a := total_le (f:=G.d v) (g:=fun _ => 14) lo
  rw [total_const,List.length_erase_of_mem ip,G.p] at a
  have cap := G.cap vv ip
  refine ⟨by omega,?_⟩
  intro j jp ne
  have m := (List.mem_erase_of_ne ne).mpr jp
  have b := total_le (L:=(G.P.erase i).erase j) (f:=G.d v) (g:=fun _ => 14)
    (fun k hk => lo k (List.mem_of_mem_erase hk))
  rw [total_const,List.length_erase_of_mem m,List.length_erase_of_mem ip,G.p] at b
  rw [total_erase m] at t
  have := lo j m
  omega
end F59
end Schur
end

/- Charge -/
section
namespace Schur
namespace Charge
variable {E : Edges} {V P : List Nat} {r x y i j : Nat}

theorem threeDegree (g : Good E V P) (hp : P.length = 3)
    (ip : i ∈ P) (rv : r ∈ V) :
    deg E V i r ≤ 5 ∧ V.length ≤ 11 + deg E V i r := by
  have upper : ∀ k ∈ P, deg E V k r ≤ 5 := by
    intro k kp
    rw [degree_list g k r rv]
    exact (show Bound 2 5 from step (step zero)) (g.neighbors rv k)
      (by rw [List.length_erase_of_mem kp,hp])
  have b := sum_degrees g r rv
  rw [total_erase ip] at b
  have t := total_le (L:=P.erase i) (f:=fun k => deg E V k r) (g:=fun _ => 5)
    (fun k h => upper k (List.mem_of_mem_erase h))
  rw [total_const,List.length_erase_of_mem ip,hp] at t
  exact ⟨upper i ip,by omega⟩
end Charge
end Schur
end

/- Cuts59 -/
section
namespace Schur
namespace F59
variable (G : F59)

def One (v : Nat) : Prop := ∃ j ∈ G.P, G.Solo v j
def Rich (v : Nat) : Prop := ∃ j ∈ G.P, G.d v j = 16 ∧
    ∃ k ∈ G.P, k ≠ j ∧ G.Meets v k
def Flat (v : Nat) : Prop := (∀ c ∈ G.P, G.d v c ≤ 15) ∧
    ∃ j ∈ G.P, G.d v j = 15 ∧ ∃ k ∈ G.P, k ≠ j ∧ G.d v k = 15
def CrossAt (d : Nat) (pred : Nat → Prop) : Prop :=
  ∃ s ∈ G.V, ∃ i ∈ G.P, G.d s i = d ∧ ∃ r ∈ G.N s i, G.d r i ≤ 14 ∧ pred r

theorem someOther {v} (vv : v ∈ G.V) (notOne : ¬G.One v) {i} (ip : i ∈ G.P) :
    ∃ j ∈ G.P, j ≠ i ∧ G.Meets v j := by
  apply Classical.byContradiction
  intro h
  exact notOne ⟨i,ip,G.oneHigh vv ip (fun j jp ji a => h ⟨j,jp,ji,a⟩)⟩

theorem threeTypes {v} (vv : v ∈ G.V) : G.One v ∨ G.Rich v ∨ G.Flat v := by
  by_cases only : G.One v
  · exact Or.inl only
  right
  by_cases full : ∃ i ∈ G.P, G.d v i = 16
  · obtain ⟨i,ip,e⟩ := full
    exact Or.inl ⟨i,ip,e,G.someOther vv only ip⟩
  have h : ∀ c ∈ G.P, G.d v c ≤ 15 := by
    intro c cp
    have := G.cap vv cp
    have : G.d v c ≠ 16 := fun e => full ⟨c,cp,e⟩
    omega
  obtain ⟨i,ip,hi⟩ := G.findHigh vv
  obtain ⟨j,jp,ji,hj⟩ := G.someOther vv only ip
  exact Or.inr ⟨h,i,ip,Nat.le_antisymm (h i ip) hi,j,jp,ji,Nat.le_antisymm (h j jp) hj⟩
end F59
end Schur
end

/- Deficit -/
section
namespace Schur.Reach
variable {E : Edges} {V P L I T A : List Nat} {i j u x : Nat}

theorem regular_even (g : Good E V P) (sub : L ⊆ V) {d : Nat}
    (reg : ∀ x ∈ L, deg E L i x = d) : ∃ m, L.length*d = 2*m := by
  obtain ⟨m,h⟩ := handshake (X:=L) (a:=bit E i)
    (fun a ha b hb => bit_symm g i a (sub ha) b (sub hb)) (fun a _ => by simp [bit])
  have e : total L (deg E L i) = total L (fun _ => d) := total_eq reg
  rw [total_const] at e
  exact ⟨m,e.symm.trans h⟩
end Schur.Reach
namespace Schur.Reach
variable {E : Edges} {P A : List Nat} {j : Nat}
end Schur.Reach
end

/- PairPrice -/
section
namespace Schur.Price
open Reach
variable {E : Edges} {V P A B C L : List Nat} {c i j k x y z : Nat}

theorem subsetSum (nd : L.Nodup) (sub : L ⊆ A) (f : Nat → Nat) :
    total L f ≤ total A f := by
  induction L generalizing A with
  | nil => simp
  | cons x L ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have hx : x ∈ A := sub (by simp)
    have small : L ⊆ A.erase x := by
      intro y hy
      have n : y ≠ x := fun e => ne (e ▸ hy)
      exact (List.mem_erase_of_ne n).mpr (sub (List.mem_cons_of_mem _ hy))
    rw [total_cons,total_erase hx]
    exact Nat.add_le_add_left (ih nd small) _
end Schur.Price
end

/- BClasses -/
section
namespace Schur
namespace F59
open Price Reach

structure Triple (G : F59) (c i j k : Nat) : Prop where
  cp : c ∈ G.P
  ip : i ∈ G.P.erase c
  jp : j ∈ G.P.erase c
  kp : k ∈ G.P.erase c
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  covers : ∀ a ∈ G.P, a=c ∨ a=i ∨ a=j ∨ a=k
  eq : ∀ f, total (G.P.erase c) f = f i + f j + f k
variable {G : F59} {c i j k u v : Nat}

theorem Triple.rotate (t : G.Triple c i j k) : G.Triple c j k i :=
  ⟨t.cp,t.jp,t.kp,t.ip,t.jk,Ne.symm t.ij,Ne.symm t.ik,
    fun a ap => by rcases t.covers a ap with h|h|h|h <;> simp [h],
    fun f => by rw [t.eq]; omega⟩
variable (G)

theorem takeThree (cp : c ∈ G.P) : ∃ i j k, G.Triple c i j k := by
  have n : (G.P.erase c).length = 3 := by rw [List.length_erase_of_mem cp,G.p]
  obtain ⟨i,j,k,e⟩ : ∃ i j k, G.P.erase c=[i,j,k] := by
    generalize G.P.erase c = L at *
    cases L with
    | nil => simp at n
    | cons i L =>
      cases L with
      | nil => simp at n
      | cons j L =>
        cases L with
        | nil => simp at n
        | cons k L =>
          cases L with
          | nil => exact ⟨i,j,k,rfl⟩
          | cons x L => simp at n
  have nd := G.good.colors.erase c
  rw [e] at nd
  simp at nd
  refine ⟨i,j,k,cp,by simp[e],by simp[e],by simp[e],nd.1.1,nd.1.2,nd.2,?_,?_⟩
  · intro a ap
    by_cases h : a=c
    · exact Or.inl h
    have ak := (List.mem_erase_of_ne h).mpr ap
    exact Or.inr (by simpa [e] using ak)
  intro f
  simp [e,Nat.add_assoc]
variable {G}
end F59
end Schur
end

/- PairCover -/
section
namespace Schur

def PairAt (E : Edges) (V : List Nat) (i j x : Nat) : Prop :=
  15 ≤ deg E V i x ∧ 15 ≤ deg E V j x
section
variable {E : Edges} {V P : List Nat} {i j u v : Nat}
end
end Schur
end

/- CommonSecond -/
section
namespace Schur

/-- Local test on 15 rows and all the columns, allowing rows with
14 neighbours in the column colour if they are full in the row colour. -/
def MixedSideForbidden (n : Nat) : Prop :=
  ∀ {E : Edges} {V P : List Nat}, Good E V P → P.length = 4 →
  ∀ r ∈ V, ∀ c ∈ P, ∀ i ∈ P, c ≠ i → 15 ≤ deg E V c r → deg E V i r = n →
  ∀ X : List Nat, X.Nodup → X ⊆ nbr E V r c → X.length = 15 →
  (∀ x ∈ X, PairAt E V c i x ∨ (deg E V c x = 16 ∧ deg E V i x = 14)) →
  (∀ y ∈ nbr E V r i, 15 ≤ deg E V c y) → False
namespace F59
variable (G : F59) {c i v : Nat}
end F59
end Schur
end

/- FlatRows -/
section
namespace Schur.F59
variable {G : F59} {c i j k s r : Nat}

abbrev part (G : F59) (s c r i : Nat) := deg G.E (G.N s c) i r

theorem splitAtFifteen (sv : s ∈ G.V) (cp : c ∈ G.P)
    (hc : G.d s c = 15) (rn : r ∈ G.N s c) :
    ∃ i j k, G.Triple c i j k ∧ G.part s c r i = 4 ∧
      G.part s c r j = 5 ∧ G.part s c r k = 5 := by
  obtain ⟨i,j,k,t⟩ := G.takeThree cp
  have g := G.good.neighbors sv c
  have n : (G.N s c).length = 15 := (degree_list G.good c s sv).symm.trans hc
  have each : ∀ x ∈ G.P.erase c, G.part s c r x ≤ 5 :=
    fun _ xp => (Charge.threeDegree g (by rw [List.length_erase_of_mem cp,G.p]) xp rn).1
  have a := each i t.ip
  have b := each j t.jp
  have d := each k t.kp
  have eq : total (G.P.erase c) (G.part s c r) = (G.N s c).length - 1 :=
    sum_degrees g r rn
  rw [t.eq,n] at eq
  by_cases h : G.part s c r i = 4
  · exact ⟨i,j,k,t,h,by omega,by omega⟩
  by_cases h' : G.part s c r j = 4
  · exact ⟨j,k,i,t.rotate,h',by omega,by omega⟩
  exact ⟨k,i,j,t.rotate.rotate,by omega,by omega,by omega⟩

def FiveFlat (G : F59) : Prop :=
  ∃ s ∈ G.V, ∃ c ∈ G.P, G.d s c = 15 ∧ ∃ r ∈ G.N s c,
    ∃ i j k, G.Triple c i j k ∧ G.d r i = 15 ∧ G.d r j = 15 ∧
      G.d r c ≤ 14 ∧ G.part s c r i = 5 ∧ G.part s c r j = 5 ∧ G.part s c r k = 4
end Schur.F59
namespace Schur
end Schur
end

/- DropOne -/
section
namespace Schur
namespace F59

/-- At the low end of a 15-crossing, the incoming colour has
degree 14 and some other low colour occupies a block of five. -/
def Reply (H : F59) :=
  ∀ s∈H.V, ∀ c∈H.P, H.d s c=15 → ∀ r∈H.N s c, H.d r c≤14 →
    H.d r c=14 ∧ ∃ j∈H.P.erase c, H.d r j≤14 ∧ H.part s c r j=5

theorem replyOfTwo (H : F59) (x : ¬ H.CrossAt 15 H.Rich) (five : ¬H.FiveFlat) :
    H.Reply := by
  intro s sv c cp a r rn low
  obtain ⟨i,j,k,t,u,v,w⟩ := splitAtFifteen sv cp a rn
  have rv := ((nbr_mem H.good).mp rn).1
  rcases H.threeTypes rv with ⟨l,_,f,b⟩|rich|⟨cap,_⟩
  · have cl : c ≠ l := by intro e;subst l;omega
    refine ⟨b c cp cl,?_⟩
    by_cases jl : j = l
    · exact ⟨k,t.kp,Nat.le_of_eq (b k (List.mem_of_mem_erase t.kp) (jl ▸ Ne.symm t.jk)),w⟩
    exact ⟨j,t.jp,Nat.le_of_eq (b j (List.mem_of_mem_erase t.jp) jl),v⟩
  · exact (x ⟨s,sv,c,cp,a,r,rn,low,rich⟩).elim
  have z := H.sum rv
  rw [total_erase cp,t.eq] at z
  have b := cap i (List.mem_of_mem_erase t.ip)
  have d := cap j (List.mem_of_mem_erase t.jp)
  have e := cap k (List.mem_of_mem_erase t.kp)
  by_cases small : H.d r j≤14
  · exact ⟨by omega,j,t.jp,small,v⟩
  by_cases other : H.d r k≤14
  · exact ⟨by omega,k,t.kp,other,w⟩
  exact (five ⟨s,sv,c,cp,a,r,rn,j,k,i,t.rotate,by omega,by omega,low,v,w,u⟩).elim
end F59
namespace Four
variable (G : Four) {s r c y i : Nat}

def minus (yv : y∈G.V) : F59 where
  E := G.E
  V := G.V.erase y
  P := G.P
  n := by rw [List.length_erase_of_mem yv,G.n]
  p := G.p
  good := ⟨G.good.vertices.erase y,G.good.colors,
    fun _ a _ b => G.good.symm _ (List.mem_of_mem_erase a) _ (List.mem_of_mem_erase b),
    fun _ a _ b => G.good.uses _ (List.mem_of_mem_erase a) _ (List.mem_of_mem_erase b),
    fun _ a _ b _ d => G.good.triangle _ (List.mem_of_mem_erase a)
      _ (List.mem_of_mem_erase b) _ (List.mem_of_mem_erase d)⟩

theorem kept (yv : y∈G.V) (a : s∈G.V) (ne : s ≠ y) : s∈(G.minus yv).V :=
  (List.mem_erase_of_ne ne).mpr a

theorem degMinus (yv : y∈G.V) (s i : Nat) :
    G.d s i = bit G.E i s y + (G.minus yv).d s i := total_erase yv _

theorem sameDeg (yv : y∈G.V) (ne : G.E s y ≠ i) :
    (G.minus yv).d s i = G.d s i := by
  have z := G.degMinus yv s i
  rw [show bit G.E i s y = 0 by simp [bit,ne],Nat.zero_add] at z
  exact z.symm

theorem fallDeg (yv : y∈G.V) (ne : s≠y) (eq : G.E s y = i) :
    G.d s i = 1 + (G.minus yv).d s i := by
  simpa only [show bit G.E i s y = 1 by simp [bit,ne,eq]] using G.degMinus yv s i

theorem keptEdge (yv : y∈G.V) (a : r∈G.N s c) (ne : r ≠ y) :
    r∈(G.minus yv).N s c := by
  obtain ⟨rv,u,v⟩ := G.m a
  exact (nbr_mem (G.minus yv).good).mpr ⟨G.kept yv rv ne,u,v⟩

theorem cutPart (yv : y∈G.V) (sv : s∈G.V) (syn : y∈G.N s c) (r i : Nat) :
    deg G.E (G.N s c) i r = bit G.E i r y + (G.minus yv).part s c r i := by
  let H := G.minus yv
  have a : ((G.N s c).erase y).Perm (H.N s c) := by
    apply (List.perm_ext_iff_of_nodup ((G.nd sv c).erase y)
      (H.good.neighbors (G.kept yv sv (Ne.symm (G.m syn).2.1)) c).vertices).mpr
    intro w
    by_cases e : w=y
    · subst w
      have out : y∉H.N s c := fun m => G.good.vertices.not_mem_erase ((nbr_mem H.good).mp m).1
      exact iff_of_false ((G.nd sv c).not_mem_erase) out
    rw [List.mem_erase_of_ne e]
    change w ∈ G.N s c ↔ w ∈ H.N s c
    refine ⟨fun a => G.keptEdge yv a e,?_⟩
    intro a
    obtain ⟨wv,ws,u⟩ := (nbr_mem H.good).mp a
    exact (nbr_mem G.good).mpr ⟨List.mem_of_mem_erase wv,ws,u⟩
  unfold F59.part
  have z : total ((G.N s c).erase y) (bit G.E i r) =
      total (H.N s c) (bit G.E i r) := (a.map _).sum_nat
  exact (total_erase syn _).trans (congrArg (fun n => bit G.E i r y + n) z)
end Four
end Schur
end

/- ClanTools -/
section
namespace Schur.Clan
variable {E : Edges} {A B L P : List Nat} {x y i j l : Nat}

theorem restrictDeg (nd : B.Nodup) (sub : B ⊆ A) (i x : Nat) :
    deg E B i x ≤ deg E A i x := Price.subsetSum nd sub _
end Schur.Clan
end

/- DropThreshold -/
section
namespace Schur.Four
variable (G : Four) {s r c : Nat}

theorem fromFifteen (all : ∀ H : F59, H.Reply) (sv : s∈G.V) (cp : c∈G.P)
    (sc : G.d s c=15) (rn : r∈G.N s c) (le : G.d r c≤15) :
    G.d r c=15 ∧ ∃ j∈G.P.erase c, G.d r j≤14 ∧ 5 ≤ deg G.E (G.N s c) j r := by
  obtain ⟨rv,rs,_⟩ := G.m rn
  have rem : 0 < ((G.N r c).erase s).length := by
    rw [List.length_erase_of_mem (G.rev sv rn),G.size rv]
    have b := lowerDeg G.good G.p rv cp
    rw [G.n] at b
    unfold d
    omega
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp rem
  have yn := List.mem_of_mem_erase hy
  obtain ⟨yv,yr,col⟩ := G.m yn
  have sy : s≠y := by intro e;subst y;exact (G.nd rv c).not_mem_erase hy
  have notC : G.E s y ≠ c := by
    have u := (G.m (G.rev sv rn)).2.2
    have v := G.good.triangle r rv s sv y yv rs (Ne.symm yr) sy (u.trans col.symm)
    exact fun h => v (h.trans u.symm)
  let H := G.minus yv
  have a : H.d s c=15 := (G.sameDeg yv notC).trans sc
  have d1 : G.d r c = 1+H.d r c := G.fallDeg yv (Ne.symm yr) col
  have e : r∈H.N s c := G.keptEdge yv rn (Ne.symm yr)
  obtain ⟨m,j,jp,lo,f⟩ := all H _ (G.kept yv sv sy) _ cp a _ e (by omega)
  have ne : j ≠ c := fun h => G.good.colors.not_mem_erase (h ▸ jp)
  have h : H.d r j = G.d r j := G.sameDeg yv (fun t => ne (t.symm.trans col))
  have sub : H.N s c ⊆ G.N s c := by
    intro t ht
    obtain ⟨b,y0,u⟩ := (nbr_mem H.good).mp ht
    exact (nbr_mem G.good).mpr ⟨List.mem_of_mem_erase b,y0,u⟩
  have nd : (H.N s c).Nodup := (H.good.neighbors (G.kept yv sv sy) c).vertices
  exact ⟨by omega,j,jp,by omega,Nat.le_trans (Nat.le_of_eq f.symm)
    (Clan.restrictDeg nd sub j r)⟩

theorem secondLow (all : ∀ H : F59, H.Reply) (sv : s∈G.V) (cp : c∈G.P)
    (sc : G.d s c=16) (rn : r∈G.N s c) (low : G.d r c≤14)
    {k} (kp : k∈G.P.erase c) : ∃ i∈G.P.erase c, i≠k ∧ G.d r i≤14 := by
  have g : Good G.E (G.N s c) (G.P.erase c) := G.good.neighbors sv c
  have b := Charge.threeDegree g (by rw [List.length_erase_of_mem cp,G.p]) kp rn
  rw [G.size sv,sc] at b
  have pos : 0 < (nbr G.E (G.N s c) r k).length :=
    Nat.lt_of_lt_of_eq (by omega : 0 < deg G.E (G.N s c) k r) (degree_list g k r rn)
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨yn,yr,col⟩ := (nbr_mem g).mp hy
  obtain ⟨yv,ys,sy⟩ := G.m yn
  let H := G.minus yv
  have hc : H.d s c = 15 := by
    have z : G.d s c=1+H.d s c := G.fallDeg yv (Ne.symm ys) sy
    omega
  have hl : H.d r c ≤ 14 := by
    have z : G.d r c = bit G.E c r y + H.d r c := G.degMinus yv r c
    omega
  obtain ⟨_,i,ip,l,f⟩ := all H s (G.kept yv sv (Ne.symm ys)) c cp hc r
    (G.keptEdge yv rn (Ne.symm yr)) hl
  have ik : i≠k := by
    intro q;subst i
    have z := G.cutPart yv sv yn r k
    rw [show bit G.E k r y=1 by simp [bit,Ne.symm yr,col]] at z
    change (G.minus yv).part s c r k=5 at f
    omega
  have q : H.d r i = G.d r i := G.sameDeg yv (fun t => ik (t.symm.trans col))
  exact ⟨i,ip,ik,by omega⟩

theorem thresholdOfReply (all : ∀ H : F59, H.Reply) : G.NoCross := by
  intro c cp s sv hs r rn
  by_cases rc : 15 ≤ G.d r c
  · exact rc
  have low : G.d r c≤14 := by omega
  have sc : G.d s c = 16 := by
    have cap := G.cap sv cp
    have bad : G.d s c ≠ 15 := fun e => rc (Nat.le_of_eq (G.fromFifteen all sv cp e rn (by omega)).1.symm)
    unfold d at *
    omega
  obtain ⟨k,kp,kc⟩ := G.other cp
  obtain ⟨i,ip,_,loi⟩ := G.secondLow all sv cp sc rn low ((List.mem_erase_of_ne kc).mpr kp)
  obtain ⟨j,jp,ji,loj⟩ := G.secondLow all sv cp sc rn low ip
  have t := (List.mem_erase_of_ne ji).mpr jp
  have rv := (G.m rn).1
  have sum := sum_degrees G.good r rv
  rw [G.n,total_erase cp,total_erase ip,total_erase t] at sum
  let L := ((G.P.erase c).erase i).erase j
  have fin : total L (fun x => G.d r x) ≤ total L (fun _ => 16) :=
    total_le fun _ z => G.cap rv (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase z)))
  unfold L at fin
  rw [total_const,List.length_erase_of_mem t,List.length_erase_of_mem ip,
    List.length_erase_of_mem cp,G.p] at fin
  unfold d at *
  omega
end Schur.Four
end

/- DropFinish -/
section
namespace Schur
namespace Four
variable (G : Four)

theorem noFullOfUniform (mixed : MixedSideForbidden 16) (keep : G.NoCross)
    (s) (sv : s∈G.V) : ¬G.Full s := by
  rintro ⟨i,ip,eq⟩
  obtain ⟨c,cp,ci,cs⟩ := G.second sv ip
  have big : 51 ≤ G.V.length := by rw [G.n];decide
  have a := closedUniform G.good G.p big cp (keep c cp) sv cs
  have b := closedUniform G.good G.p big ip (keep i ip) sv
    (Nat.le_trans (by decide : 15≤16) (Nat.le_of_eq eq.symm))
  let X := G.N s c
  have l : 15≤X.length := Nat.le_trans cs (Nat.le_of_eq (G.size sv c).symm)
  have sub := List.take_sublist 15 X
  apply mixed G.good G.p s sv c cp i ip ci cs eq (X.take 15)
    (sub.nodup (G.nd sv c)) sub.subset (by rw [List.length_take,Nat.min_eq_left l])
  · intro x mem
    have xv : x∈G.V := (G.m (sub.subset mem)).1
    exact .inl ⟨a x xv,b x xv⟩
  exact fun y yn => a y (G.m yn).1

theorem oddStar (all : ∀ H : F59, H.Reply) (keep : G.NoCross)
    (flat : ∀ s∈G.V, ¬G.Full s) : False := by
  obtain ⟨s,sv⟩ := List.length_pos_iff_exists_mem.mp (show 0<G.V.length by rw [G.n];decide)
  obtain ⟨k,kp,low⟩ : ∃ k∈G.P, G.d s k ≤ 14 := by
    apply Classical.byContradiction
    intro no
    have z : total G.P (fun _ => 15) ≤ total G.P (fun c => deg G.E G.V c s) := by
      apply total_le
      intro c cp
      exact Nat.le_of_not_gt fun e => no ⟨c,cp,Nat.le_of_lt_succ e⟩
    rw [total_const,G.p,sum_degrees G.good s sv,G.n] at z
    omega
  have small (r) (rv : r∈G.V) : G.d r k ≤ 14 := by
    by_cases e : 15 ≤ G.d r k
    · have z : 15 ≤ G.d s k := closedUniform G.good G.p (by rw [G.n];decide) kp (keep k kp) rv e s sv
      omega
    omega
  obtain ⟨c,cp,ck,a⟩ := G.second sv kp
  have z := (G.nofull sv (flat _ sv)).1 c cp
  have cs : G.d s c=15 := by omega
  have reg : ∀ r∈G.N s c, deg G.E (G.N s c) k r=5 := by
    intro r rn
    have rv := (G.m rn).1
    obtain ⟨cap,pair⟩ := G.nofull rv (flat _ rv)
    obtain ⟨_,j,jp,b,f⟩ := G.fromFifteen all sv cp cs rn (cap c cp)
    have same : j=k := by
      by_cases t : j=k
      · exact t
      have := pair j (List.mem_of_mem_erase jp) k kp t
      have := small r rv
      omega
    subst j
    exact Nat.le_antisymm (Charge.threeDegree (G.good.neighbors sv c)
      (by rw [List.length_erase_of_mem cp,G.p]) jp rn).1 f
  obtain ⟨m,h⟩ := Reach.regular_even G.good (fun _ a => (G.m a).1) reg
  rw [G.size sv,cs] at h
  omega

include G in
theorem impossibleByDeletion (all : ∀ H : F59, H.Reply) (mixed : MixedSideForbidden 16) :
    False := by
  have keep := G.thresholdOfReply all
  exact G.oddStar all keep (G.noFullOfUniform mixed keep)
end Four

theorem byDeletion (all : ∀ H : F59, H.Reply) (mixed : MixedSideForbidden 16) : Bound 4 59 := by
  intro E L P g hp
  by_cases ok : L.length ≤ 59
  · exact ok
  let V := L.take 60
  have size : V.length = 60 := by simp only [V,List.length_take]; omega
  have sub : ∀ z ∈ V, z ∈ L := fun _ hz => List.mem_of_mem_take hz
  have gg : Good E V P :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  let G : Four := ⟨E,V,P,gg,size,hp⟩
  exact (G.impossibleByDeletion all mixed).elim
end Schur
end

/- FiniteWindow -/
section
namespace Schur

theorem toFiniteRamsey {M k : Nat} (h : Bound k M)
    (f : Fin (M+1) → Fin (M+1) → Fin k) :
    ∃ a b d, a < b ∧ b < d ∧ f a b = f a d ∧ f a b = f b d := by
  apply Classical.byContradiction
  intro bad
  let u (a : Nat) : Fin (M+1) := if z : a<M+1 then ⟨a,z⟩ else ⟨0,by omega⟩
  let E : Edges := fun a b => (f (u (min a b)) (u (max a b))).val
  have sym (a b : Nat) : E a b = E b a := by simp only [E,Nat.min_comm a b,Nat.max_comm a b]
  have ord {a b : Nat} (ab : a<b) : E a b = (f (u a) (u b)).val := by
    simp only [E,Nat.min_eq_left (Nat.le_of_lt ab),Nat.max_eq_right (Nat.le_of_lt ab)]
  have asc {a b : Nat} (ab : a<b) (bn : b<M+1) : u a < u b := by
    have an : a<M+1 := Nat.lt_trans ab bn
    simp only [u,dite_eq_left an,dite_eq_left bn]
    exact ab
  have ordered {a b d : Nat} (ab : a<b) (bd : b<d) (dn : d<M+1)
      (p : E a b = E a d) (q : E a b = E b d) : False := by
    rw [ord ab,ord (Nat.lt_trans ab bd)] at p
    rw [ord ab,ord bd] at q
    exact bad ⟨u a,u b,u d,asc ab (Nat.lt_trans bd dn),asc bd dn,Fin.ext p,Fin.ext q⟩
  have g : Good E (List.range (M+1)) (List.range k) := by
    refine ⟨List.nodup_range,List.nodup_range,fun x _ y _ => sym x y,
      fun _ _ _ _ _ => List.mem_range.mpr (Fin.isLt _),?_⟩
    intro x hx y hy z hz xy xz yz p q
    have xn := List.mem_range.mp hx
    have yn := List.mem_range.mp hy
    have zn := List.mem_range.mp hz
    have a : E y x = E x y := sym _ _
    have b : E z x = E x z := sym _ _
    have c : E z y = E y z := sym _ _
    by_cases s : x<y
    · by_cases t : y<z
      · exact ordered s t zn p q.symm
      by_cases v : x<z
      · exact ordered v (by omega) yn p.symm (by rw [c,q,p])
      exact ordered (a:=z) (b:=x) (by omega) s yn (by rw [b,c,q,p]) (by rw [b,p])
    by_cases t : x<z
    · exact ordered (a:=y) (b:=x) (by omega) t zn (by rw [a,q]) (by rw [a,p])
    by_cases v : y<z
    · exact ordered v (by omega) xn (by rw [a,q]) (by rw [b,q,p])
    exact ordered (a:=z) (b:=y) (by omega) (by omega) xn (by rw [c,b,q,p]) (by rw [a,c,q])
  have z := h g List.length_range
  rw [List.length_range] at z
  omega
end Schur
end

/- LocalEndpoints -/
section
namespace Schur

theorem pure60 (m : MixedSideForbidden 16)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (f : ∀ G : F59, ¬G.FiveFlat) :
    Bound 4 59 :=
  byDeletion (fun H => H.replyOfTwo (x H) (f H)) m

theorem upperOfThreeLocal (m : MixedSideForbidden 16)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (f : ∀ G : F59, ¬G.FiveFlat)
    (χ : Fin 60 → Fin 60 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ χ a b = χ a d ∧ χ a b = χ b d :=
  toFiniteRamsey (pure60 m x f) χ

theorem schurOfThreeLocal (m : MixedSideForbidden 16)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (f : ∀ G : F59, ¬G.FiveFlat)
    {w : Nat → Nat} {N : Nat} (ok : Valid w 7 N) : N ≤ 12433 :=
  conditionalBase (pure60 m x f) ok
end Schur
end

#check Schur.upperOfThreeLocal
#print axioms Schur.upperOfThreeLocal
#check Schur.schurOfThreeLocal
#print axioms Schur.schurOfThreeLocal
