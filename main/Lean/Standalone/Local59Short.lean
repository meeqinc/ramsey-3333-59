import Std

/-! Four-colour Ramsey numbers and the seven-colour Schur consequence.

This file proves two IMPLICATIONS. The ten local graph exclusions
are hypotheses, not axioms and not claimed to be proved in this file.
The two main statements are Schur.upperOfTenLocal and
Schur.schurOfTenLocal, at the end. Only the Lean standard library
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

theorem total_mul (L : List Nat) (n : Nat) (f : Nat → Nat) :
    total L (fun x => n * f x) = n * total L f := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [total_cons,ih,Nat.mul_add]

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

def MarkAt (E : Edges) (L P : List Nat) (r i : Nat) :=
  ∃ j ∈ P, ∃ k ∈ P, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 15 ≤ deg E L j r ∧ 15 ≤ deg E L k r

def NoMark (n : Nat) (d : Nat) : Prop :=
  ∀ {E : Edges} {L P : List Nat}, Good E L P → P.length = 4 → L.length = n →
  ∀ s ∈ L, ∀ i ∈ P, d ≤ deg E L i s → ∀ r ∈ nbr E L s i, ¬ MarkAt E L P r i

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

theorem saturation {E : Edges} {L P : List Nat} (g : Good E L P)
    (hp : P.length = 4) {x i z : Nat} (hx : x ∈ L) (hi : i ∈ P) (hz : z ∈ L)
    (size : deg E L i x = 16) (miss : z ∉ nbr E L x i) :
    ∃ y ∈ nbr E L x i, E y z = i := by
  apply Classical.byContradiction
  intro no
  let Y := nbr E L x i
  have old := g.neighbors hx i
  have sub : ∀ y ∈ Y, y ∈ L := fun y hy => ((nbr_mem g).mp hy).1
  have ext : ∀ y ∈ z::Y, y ∈ L := by
    intro y hy
    rcases List.mem_cons.mp hy with e|h
    · exact e.symm ▸ hz
    · exact sub y h
  have yz : ∀ y ∈ Y, E y z ∈ P.erase i := by
    intro y hy
    have ne : y ≠ z := fun e => miss (e ▸ hy)
    exact (List.mem_erase_of_ne (fun e => no ⟨y,hy,e⟩)).mpr (g.uses y (sub y hy) z hz ne)
  have augmented : Good E (z::Y) (P.erase i) := by
    refine ⟨List.nodup_cons.mpr ⟨miss,old.vertices⟩,old.colors,
       fun u hu v hv => g.symm u (ext u hu) v (ext v hv), ?_,
       fun u hu v hv w hw => g.triangle u (ext u hu) v (ext v hv) w (ext w hw)⟩
    intro u hu v hv hne
    rcases List.mem_cons.mp hu with rfl|a <;> rcases List.mem_cons.mp hv with rfl|b
    · exact False.elim (hne rfl)
    · rw [g.symm _ hz _ (sub v b)]
      exact yz v b
    · exact yz u a
    · exact old.uses u a v b hne
  have q := three augmented (by rw [List.length_erase_of_mem hi,hp])
  have eq : Y.length = 16 := (degree_list g i x hx).symm.trans size
  rw [List.length_cons,eq] at q
  omega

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

theorem card_subset {A B : List Nat} (na : A.Nodup) (sub : ∀ a ∈ A, a ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp na
    have ma := sub a (by simp)
    have less := ih (B:=B.erase a) n (by
      intro b hb
      have ne : b ≠ a := fun e => out (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub b (by simp [hb])))
    rw [List.length_erase_of_mem ma] at less
    have pos := List.length_pos_iff_exists_mem.mpr ⟨a,ma⟩
    rw [List.length_cons]
    omega
namespace Four
variable (G : Four)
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

def Common (i : Nat) : Prop := ∀ v ∈ G.V, G.Meets v i

def Solo (v i : Nat) : Prop :=
  G.d v i = 16 ∧ ∀ j ∈ G.P, j ≠ i → G.d v j = 14
def flag (v i : Nat) := if 15 ≤ G.d v i then 1 else 0
def num (i : Nat) := total G.V (fun v => G.flag v i)
instance (v i : Nat) : Decidable (G.Meets v i) := inferInstanceAs (Decidable (15 ≤ G.d v i))

theorem cap {v i} (vv : v ∈ G.V) (ip : i ∈ G.P) : G.d v i ≤ 16 :=
  deg_le16 G.good G.p ip vv

theorem sum {v} (vv : v ∈ G.V) : total G.P (G.d v) = 58 := by
  rw [show total G.P (G.d v) = _ from sum_degrees G.good v vv,G.n]

theorem rev {x v i} (vv : v ∈ G.V) (h : x ∈ G.N v i) : v ∈ G.N x i := by
  obtain ⟨xv,ne,e⟩ := (nbr_mem G.good).mp h
  exact (nbr_mem G.good).mpr ⟨vv,Ne.symm ne,(G.good.symm x xv v vv).trans e⟩

theorem pick {v i} (vv : v ∈ G.V) (d : 1 ≤ G.d v i) : ∃ z, z ∈ G.N v i := by
  have a := degree_list G.good i v vv
  exact List.length_pos_iff_exists_mem.mp (show 0 < (G.N v i).length from a ▸ d)

/-- The two neighbourhoods of an edge are disjoint. -/
theorem edgeBound {v w i} {f : Nat → Nat} (vv : v ∈ G.V) (hw : w ∈ G.N v i)
    (a : ∀ x ∈ G.N v i, f x = 1) (b : ∀ x ∈ G.N w i, f x = 1) :
    G.d v i + G.d w i ≤ total G.V f := by
  obtain ⟨wv,wv',e⟩ := (nbr_mem G.good).mp hw
  unfold d deg
  rw [← total_add]
  apply total_le
  intro x xv
  unfold bit
  split
  · next ax =>
    have one := a x ((nbr_mem G.good).mpr ⟨xv,Ne.symm ax.1,ax.2⟩)
    split
    · next bx =>
      have ban := G.good.triangle v vv w wv x xv (Ne.symm wv') ax.1 bx.1 (e.trans ax.2.symm)
      exact False.elim (ban (bx.2.trans e.symm))
    omega
  split
  · next bx =>
    have one := b x ((nbr_mem G.good).mpr ⟨xv,Ne.symm bx.1,bx.2⟩)
    omega
  omega

theorem fullSome {i} (ip : i ∈ G.P) (univ : G.Common i) : ∃ v ∈ G.V, G.d v i = 16 := by
  apply Classical.byContradiction
  intro no
  have each : ∀ v ∈ G.V, deg G.E G.V i v = 15 := by
    intro v vv
    have l := univ v vv
    have u := G.cap vv ip
    have n : G.d v i ≠ 16 := fun e => no ⟨v,vv,e⟩
    change G.d v i = 15
    unfold Meets at l
    omega
  have r := total_eq (L:=G.V) (f:=deg G.E G.V i) (g:=fun _ => 15) each
  obtain ⟨m,hm⟩ := handshake (X:=G.V) (a:=bit G.E i)
    (bit_symm G.good i) (fun x _ => by simp [bit])
  unfold deg at r
  rw [hm,total_const,G.n] at r
  omega
end F59
end Schur
end

/- HighPair -/
section
namespace Schur

def HighPairForbidden : Prop :=
  ∀ {E : Edges} {L P : List Nat}, Good E L P → P.length = 4 →
  ∀ r ∈ L, ∀ i ∈ P, ∀ j ∈ P, i ≠ j → deg E L i r = 16 → 15 ≤ deg E L j r →
  (∀ x ∈ nbr E L r i, 15 ≤ deg E L i x ∧ 15 ≤ deg E L j x) →
  (∀ y ∈ nbr E L r j, 15 ≤ deg E L i y ∧ 15 ≤ deg E L j y) → False

theorem commonLim (h : HighPairForbidden)
    {E : Edges} {L P : List Nat} (g : Good E L P) (hp : P.length = 4)
    {i j : Nat} (ip : i ∈ P) (jp : j ∈ P) (ij : i ≠ j)
    (common : ∀ x ∈ L, 15 ≤ deg E L i x ∧ 15 ≤ deg E L j x)
    {v : Nat} (vv : v ∈ L) : deg E L i v = 15 := by
  have low := (common v vv).1
  have cap := deg_le16 g hp ip vv
  have miss : deg E L i v ≠ 16 := by
    intro full
    exact h g hp v vv i ip j jp ij full (common v vv).2
      (fun x hx => common x ((nbr_mem g).mp hx).1)
      (fun y hy => common y ((nbr_mem g).mp hy).1)
  omega

theorem commonEven (h : HighPairForbidden)
    {E : Edges} {L P : List Nat} (g : Good E L P) (hp : P.length = 4)
    {i j : Nat} (ip : i ∈ P) (jp : j ∈ P) (ij : i ≠ j)
    (common : ∀ x ∈ L, 15 ≤ deg E L i x ∧ 15 ≤ deg E L j x) : L.length % 2 = 0 := by
  have each : ∀ v ∈ L, deg E L i v = 15 := fun _ vv => commonLim h g hp ip jp ij common vv
  have r := total_eq (L:=L) (f:=deg E L i) (g:=fun _ => 15) each
  obtain ⟨m,hm⟩ := handshake (X:=L) (a:=bit E i)
    (bit_symm g i) (fun x _ => by simp [bit])
  unfold deg at r
  rw [hm,total_const] at r
  omega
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

theorem weighted (g : Good E V P) (rv : r ∈ V) (j : Nat) (f : Nat → Nat) :
    total (nbr E V r j) f = total V (fun x => bit E j r x * f x) := by
  have removal (L) (u : Nat → Nat) (a : r ∈ L) (b : u r = 0) :
      total L u = total (L.erase r) u := by
    induction L with
    | nil => simp at a
    | cons z L ih =>
      by_cases h : z=r
      · subst z; simp [b]
      · rw [List.erase_cons_tail (by simpa using h),total_cons,total_cons,ih (by simpa [Ne.symm h] using a)]
  rw [removal V _ rv (by simp [bit])]
  have miss : r ∉ V.erase r := g.vertices.not_mem_erase
  unfold nbr
  generalize V.erase r = L at *
  clear g rv
  induction L with
  | nil => simp [fiber]
  | cons z L ih =>
    simp at miss
    rw [total_cons,← ih miss.2]
    by_cases h : E r z = j <;> simp [fiber,h,bit,miss.1]

theorem interchange (g : Good E V P) (rv : r ∈ V) (yv : y ∈ V) (i j : Nat) :
    deg E (nbr E V r i) j y = deg E (nbr E V y j) i r := by
  unfold deg
  rw [weighted g rv,weighted g yv]
  exact total_eq (fun _ _ => Nat.mul_comm _ _)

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

theorem reverseNbr (g : Good E V P) (rv : r ∈ V) (h : y ∈ nbr E V r j) :
    r ∈ nbr E V y j := by
  obtain ⟨yv,ne,e⟩ := (nbr_mem g).mp h
  exact (nbr_mem g).mpr ⟨rv,Ne.symm ne,(g.symm y yv r rv).trans e⟩

theorem row (g : Good E V P) (hp : P.length = 4) (ip : i ∈ P) (jp : j ∈ P)
    (diff : i ≠ j) (rv : r ∈ V) (h : x ∈ nbr E V r i) (full : deg E V i x = 16) :
    deg E (nbr E V r j) i x = 5 := by
  have xv := ((nbr_mem g).mp h).1
  have a := threeDegree (g.neighbors xv i) (by rw [List.length_erase_of_mem ip,hp])
    ((List.mem_erase_of_ne (Ne.symm diff)).mpr jp) (reverseNbr g rv h)
  rw [interchange g rv xv]
  have len : (nbr E V x i).length = deg E V i x := (degree_list g i x xv).symm
  unfold nbr at len ⊢
  omega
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
def NeighboursHigh : Prop :=
  ∀ s ∈ G.V, ∀ i ∈ G.P, G.d s i = 16 → ∀ r ∈ G.N s i, G.Meets r i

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

/- TwoAcross -/
section
namespace Schur
namespace TwoAcross
variable {E : Edges} {V P X Y : List Nat} {i j x : Nat}

def Clean (E : Edges) (X : List Nat) (i : Nat) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → E x y ≠ i

def Has (E : Edges) (X : List Nat) (i x : Nat) : Prop :=
  ∃ y ∈ X, x ≠ y ∧ E x y = i

def Occurs (E : Edges) (X : List Nat) (i : Nat) : Prop :=
  ∃ x ∈ X, Has E X i x

structure Cut (E : Edges) (V P X Y : List Nat) (i j : Nat) : Prop where
  g : Good E V P
  p : P.length = 4
  ip : i ∈ P
  jp : j ∈ P
  diff : i ≠ j
  xs : ∀ x ∈ X, x ∈ V
  ys : ∀ x ∈ Y, x ∈ V
  xn : X.Nodup
  yn : Y.Nodup
  xl : 11 ≤ X.length
  yl : 11 ≤ Y.length
  sep : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y
  two : ∀ x ∈ X, ∀ y ∈ Y, E x y = i ∨ E x y = j

theorem Cut.swap (c : Cut E V P X Y i j) : Cut E V P X Y j i :=
  ⟨c.g,c.p,c.jp,c.ip,Ne.symm c.diff,c.xs,c.ys,c.xn,c.yn,c.xl,c.yl,c.sep,
   fun a h b k => (c.two a h b k).symm⟩

theorem Cut.flip (c : Cut E V P X Y i j) : Cut E V P Y X i j := by
  refine ⟨c.g,c.p,c.ip,c.jp,c.diff,c.ys,c.xs,c.yn,c.xn,c.yl,c.xl,
    fun b k a h => Ne.symm (c.sep a h b k),?_⟩
  intro y hy z hz
  rw [c.g.symm y (c.ys y hy) z (c.xs z hz)]
  exact c.two z hz y hy

theorem noUse (h : ¬Occurs E X i) : Clean E X i :=
  fun a ha b hb ab e => h ⟨a,ha,b,hb,ab,e⟩

theorem trim (g : Good E V P) (nd : X.Nodup) (sub : ∀ a ∈ X, a ∈ V) (cl : Clean E X i) :
    Good E X (P.erase i) :=
  ⟨nd,g.colors.erase i,fun a ha b hb => g.symm a (sub a ha) b (sub b hb),
    fun a ha b hb ab => (List.mem_erase_of_ne (cl a ha b hb ab)).mpr
      (g.uses a (sub a ha) b (sub b hb) ab),
    fun a ha b hb d hd => g.triangle a (sub a ha) b (sub b hb) d (sub d hd)⟩

theorem small (g : Good E V P) (p : P.length = 4) (ip : i ∈ P) (jp : j ∈ P)
    (diff : i ≠ j) (nd : X.Nodup) (sub : ∀ a ∈ X, a ∈ V)
    (ci : Clean E X i) (cj : Clean E X j) : X.length ≤ 5 := by
  have t := trim g nd sub ci
  have q := trim t nd (fun _ h => h) cj
  have b : Bound 2 5 := step (step zero)
  have m := (List.mem_erase_of_ne (Ne.symm diff)).mpr jp
  exact b q (by rw [List.length_erase_of_mem m,List.length_erase_of_mem ip,p])

theorem slices (c : Cut E V P X Y i j) {f : Nat → Nat}
    (cov : ∀ a ∈ X, f a = i ∨ f a = j)
    (ai : ∀ t ∈ [i,j], Clean E (fiber f t X) i)
    (aj : ∀ t ∈ [i,j], Clean E (fiber f t X) j) : False := by
  have part : ∀ t ∈ [i,j], (fiber f t X).length ≤ 5 := by
    intro t ht
    exact small c.g c.p c.ip c.jp c.diff (List.Pairwise.filter _ c.xn)
      (fun _ h => c.xs _ (inFiber.mp h).1) (ai t ht) (aj t ht)
  have use : ∀ a ∈ X, f a ∈ [i,j] := fun a ha => by simpa using cov a ha
  have t := countColors use part
  have := c.xl
  simp at t
  omega

theorem blockSelf (c : Cut E V P X Y i j) (hx : x ∈ X) : Clean E (fiber (E x) i Y) i := by
  intro a ha b hb ab
  obtain ⟨ay,ea⟩ := inFiber.mp ha
  obtain ⟨byy,eb⟩ := inFiber.mp hb
  have h := c.g.triangle x (c.xs x hx) a (c.ys a ay) b (c.ys b byy)
    (c.sep x hx a ay) (c.sep x hx b byy) ab (ea.trans eb.symm)
  rw [ea] at h
  exact h

theorem blockOther (c : Cut E V P X Y i j) (hx : x ∈ X)
    (inc : Has E X i x) : Clean E (fiber (E x) i Y) j := by
  obtain ⟨u,hu,ne,e⟩ := inc
  have force : ∀ z ∈ fiber (E x) i Y, z ∈ fiber (E u) j Y := by
    intro z hz
    obtain ⟨zy,ez⟩ := inFiber.mp hz
    have no := c.g.triangle x (c.xs x hx) u (c.xs u hu) z (c.ys z zy)
      ne (c.sep x hx z zy) (c.sep u hu z zy) (e.trans ez.symm)
    rw [e] at no
    exact inFiber.mpr ⟨zy,(c.two u hu z zy).resolve_left no⟩
  exact fun a ha b hb => blockSelf c.swap hu a (force a ha) b (force b hb)

theorem noBoth (c : Cut E V P X Y i j) (hx : x ∈ X)
    (h : Has E X i x) (k : Has E X j x) : False := by
  apply slices c.flip (f:=E x) (c.two x hx)
  · intro t ht
    rcases (show t=i ∨ t=j by simpa using ht) with rfl|rfl
    · exact blockSelf c hx
    · exact blockOther c.swap hx k
  · intro t ht
    rcases (show t=i ∨ t=j by simpa using ht) with rfl|rfl
    · exact blockOther c hx h
    · exact blockSelf c.swap hx

theorem pass (c : Cut E V P X Y i j) (missing : Clean E Y i) : Clean E X i := by
  intro a ha b hb ab e
  apply slices c.flip (f:=E a) (c.two a ha)
  · intro t ht
    rcases (show t=i ∨ t=j by simpa using ht) with rfl|rfl
    · exact blockSelf c ha
    · exact fun u hu v hv => missing u (inFiber.mp hu).1 v (inFiber.mp hv).1
  · intro t ht
    rcases (show t=i ∨ t=j by simpa using ht) with rfl|rfl
    · exact blockOther c ha ⟨b,hb,ab,e⟩
    · exact blockSelf c.swap ha

theorem splitEdge (c : Cut E V P X Y i j) {a b y}
    (ay : a ∈ X) (byy : b ∈ X) (ab : a ≠ b) (e : E a b = i)
    (hy : y ∈ Y) (hj : Has E Y j y) : E a y ≠ E b y := by
  intro eq
  have u := c.g.symm y (c.ys y hy) a (c.xs a ay)
  have v := c.g.symm y (c.ys y hy) b (c.xs b byy)
  rcases c.two a ay y hy with q|q
  · exact blockSelf c.flip hy a (inFiber.mpr ⟨ay,u.trans q⟩)
      b (inFiber.mpr ⟨byy,v.trans (eq.symm.trans q)⟩) ab e
  · exact blockOther c.flip.swap hy hj a (inFiber.mpr ⟨ay,u.trans q⟩)
      b (inFiber.mpr ⟨byy,v.trans (eq.symm.trans q)⟩) ab e

theorem exclusive (c : Cut E V P X Y i j)
    (a : Occurs E Y i) (b : Occurs E Y j) : False := by
  classical
  obtain ⟨u,uy,ui⟩ := a
  obtain ⟨w,wy,wj⟩ := b
  let f := fun x => if Has E X i x then E x w else E x u
  have use : ∀ x ∈ X, f x = i ∨ f x = j := by
    intro x hx
    unfold f
    split
    · exact c.two x hx w wy
    · exact c.two x hx u uy
  apply slices c use
  · intro t _ x hx y hy xy e
    obtain ⟨xx,ex⟩ := inFiber.mp hx
    obtain ⟨yx,ey⟩ := inFiber.mp hy
    have xh : Has E X i x := ⟨y,yx,xy,e⟩
    have yh : Has E X i y := ⟨x,xx,Ne.symm xy,(c.g.symm y (c.xs y yx) x (c.xs x xx)).trans e⟩
    apply splitEdge c xx yx xy e wy wj
    simpa [f,xh,yh] using ex.trans ey.symm
  · intro t _ x hx y hy xy e
    obtain ⟨xx,ex⟩ := inFiber.mp hx
    obtain ⟨yx,ey⟩ := inFiber.mp hy
    have xh : ¬Has E X i x := fun h => noBoth c xx h ⟨y,yx,xy,e⟩
    have yh : ¬Has E X i y := fun h => noBoth c yx h
      ⟨x,xx,Ne.symm xy,(c.g.symm y (c.xs y yx) x (c.xs x xx)).trans e⟩
    apply splitEdge c.swap xx yx xy e uy ui
    simpa [f,xh,yh] using ex.trans ey.symm

theorem omitted (c : Cut E V P X Y i j) :
    (Clean E X i ∧ Clean E Y i) ∨ (Clean E X j ∧ Clean E Y j) := by
  by_cases h : Occurs E Y i
  · have y := noUse (fun k => exclusive c h k)
    exact Or.inr ⟨pass c.swap y,y⟩
  have y := noUse h
  exact Or.inl ⟨pass c y,y⟩

theorem sizes (c : Cut E V P X Y i j) : X.length ≤ 16 ∧ Y.length ≤ 16 := by
  rcases omitted c with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨three (trim c.g c.xn c.xs a) (by rw [List.length_erase_of_mem c.ip,c.p]),
           three (trim c.g c.yn c.ys b) (by rw [List.length_erase_of_mem c.ip,c.p])⟩
  · exact ⟨three (trim c.g c.xn c.xs a) (by rw [List.length_erase_of_mem c.jp,c.p]),
           three (trim c.g c.yn c.ys b) (by rw [List.length_erase_of_mem c.jp,c.p])⟩
end TwoAcross
end Schur
end

/- DoubleHit -/
section
namespace Schur
namespace DoubleHit
open TwoAcross
variable {E : Edges} {i u v : Nat} {V P H L A B : List Nat}

def lim : Nat → Nat
  | 0 => 0
  | k+1 => lim k + (k+1) + 1

theorem splitLen (L : List Nat) (p : Nat → Bool) :
    (L.filter p).length + (L.filter (fun a => !p a)).length = L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases h : p x <;> simp [h] <;> omega

theorem splitSum (L : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    total (L.filter p) f + total (L.filter (fun a => !p a)) f = total L f := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases h : p x <;> simp [h] <;> omega

theorem inStar (g : Good E V P) (uv : u ∈ V) (sub : A ⊆ V)
    (edge : ∀ a ∈ A, u ≠ a ∧ E u a = i) : Clean E A i := by
  intro a ha b hb ab e
  have x := edge a ha
  have y := edge b hb
  exact g.triangle u uv a (sub ha) b (sub hb) x.1 y.1 ab
    (x.2.trans y.2.symm) (e.trans x.2.symm)

/-- Triangle-free subsets with independence number at most k have at
most 0,2,5,9,14,... vertices. The simple recursion suffices. -/
theorem ramBound (g : Good E V P) {k : Nat} (nd : L.Nodup) (sub : L ⊆ V)
    (bound : ∀ A : List Nat, A.Nodup → A ⊆ L → Clean E A i → A.length ≤ k) :
    L.length ≤ lim k := by
  induction k generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons a L =>
      have b := bound [a] (by simp) (by simp) (by simp [Clean])
      simp at b
  | succ k ih =>
    cases L with
    | nil => simp
    | cons a L =>
      obtain ⟨fresh,ld⟩ := List.nodup_cons.mp nd
      have av := sub (by simp : a ∈ a :: L)
      let p := fun x => E a x == i
      let X := L.filter p
      let Y := L.filter (fun b => !p b)
      have xl : X ⊆ L := List.filter_sublist.subset
      have yl : Y ⊆ L := List.filter_sublist.subset
      have ls : L ⊆ a :: L := fun _ h => List.mem_cons_of_mem _ h
      have xs := xl.trans (ls.trans sub)
      have ys := yl.trans (ls.trans sub)
      have xclean : Clean E X i := by
        apply inStar g av xs
        intro x hx
        exact ⟨fun e => fresh (e.symm ▸ xl hx),beq_iff_eq.mp (List.mem_filter.mp hx).2⟩
      have xlen := bound X (List.filter_sublist.nodup ld) (xl.trans ls) xclean
      have ylen : Y.length ≤ lim k := by
        apply ih (List.filter_sublist.nodup ld) ys
        intro B bd bys bc
        have bv := bys.trans ys
        have ay : ∀ b ∈ B, E a b ≠ i := by
          intro b hb
          have h := bys hb
          simp [p] at h
          exact h.2
        have ad : (a :: B).Nodup := List.nodup_cons.mpr
          ⟨fun ha => fresh (yl (bys ha)),bd⟩
        have abs : a :: B ⊆ a :: L := by
          intro b hb
          rcases List.mem_cons.mp hb with h|h
          · simp [h]
          exact ls (yl (bys h))
        have ac : Clean E (a :: B) i := by
          intro b hb c hc ne
          rcases List.mem_cons.mp hb with rfl|h <;> rcases List.mem_cons.mp hc with rfl|t
          · exact (ne rfl).elim
          · exact ay c t
          · rw [g.symm b (bv h) _ av]
            exact ay b h
          exact bc b h c t ne
        have b := bound _ ad abs ac
        simpa using b
      have len : X.length + Y.length = L.length := splitLen L p
      rw [List.length_cons,lim]
      omega

def hit (E : Edges) (i u : Nat) (A : List Nat) :=
  A.filter (fun x => decide (u ≠ x ∧ E u x = i))

@[simp] theorem mem_hit {x} : x ∈ hit E i u A ↔ x ∈ A ∧ u ≠ x ∧ E u x = i := by
  simp [hit]

theorem hit_len : (hit E i u A).length = deg E A i u := by
  induction A with
  | nil => simp [hit,deg]
  | cons x A ih =>
    unfold hit at ih ⊢
    unfold deg at ih ⊢
    by_cases h : u ≠ x ∧ E u x = i <;> simp [h,bit] at * <;> omega

def avoid (E : Edges) (i : Nat) (A L : List Nat) :=
  L.filter (fun x => decide (deg E A i x = 0))

@[simp] theorem mem_avoid {x} : x ∈ avoid E i A L ↔ x ∈ L ∧ deg E A i x = 0 := by
  simp [avoid]

theorem takeTwo (nd : H.Nodup) (len : 1 < H.length) :
    ∃ x ∈ H, ∃ y ∈ H, x ≠ y := by
  cases H with
  | nil => simp at len
  | cons x L =>
    obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < L.length by simp at len;omega)
    exact ⟨x,by simp,y,by simp [hy],fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hy)⟩
end DoubleHit
namespace F59
open DoubleHit
variable (G : F59)

def richSet (i : Nat) := G.V.filter (fun v => decide (G.Meets v i))
def lowSet (i : Nat) := G.V.filter (fun v => !decide (G.Meets v i))

@[simp] theorem inRichSet {i v} : v ∈ G.richSet i ↔ v ∈ G.V ∧ G.Meets v i := by
  simp [richSet]
@[simp] theorem inLowSet {i v} : v ∈ G.lowSet i ↔ v ∈ G.V ∧ G.d v i ≤ 14 := by
  simp [lowSet];unfold Meets; omega
end F59
end Schur
namespace Schur
namespace F59
variable (G : F59)

theorem numRich (i : Nat) : (G.richSet i).length = G.num i := by
  have q (L : List Nat) :
      (L.filter (fun v => decide (G.Meets v i))).length = total L (fun v => G.flag v i) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      by_cases h : G.Meets a i
      · have e : G.flag a i = 1 := ite_eq_left h
        simp [h,e,ih,Nat.add_comm]
      · have e : G.flag a i = 0 := ite_eq_right h
        simp [h,e,ih]
  exact q G.V

def score (K : List Nat) (v : Nat) := total K (G.flag v)
theorem sumScore (K : List Nat) : total G.V (G.score K) = total K G.num :=
  swap_sum G.V K G.flag
theorem scoreHigh {K : List Nat} {v i} (ik : i ∈ K) (h : G.Meets v i) :
    1 ≤ G.score K v := by
  unfold score
  have e : G.flag v i = 1 := ite_eq_left h
  rw [total_erase ik,e]
  omega
end F59
end Schur
end

/- Reach -/
section
namespace Schur
namespace Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P A B W : List Nat} {x y z i j k : Nat}

theorem lengthSum (a : A.Nodup) (b : B.Nodup) (av : A ⊆ V) (bv : B ⊆ V)
    (dis : ∀ u ∈ A, ∀ v ∈ B, u ≠ v) : A.length + B.length ≤ V.length := by
  rw [← List.length_append]
  apply card_subset (List.nodup_append.mpr ⟨a,b,dis⟩)
  intro u hu
  exact (List.mem_append.mp hu).elim (fun h => av h) (fun h => bv h)

theorem lower (g : Good E V P) (xv : x ∈ V) (ip : i ∈ P)
    {m b : Nat} (size : P.length = m+1) (bound : Bound m b) :
    V.length ≤ deg E V i x + m*b + 1 := by
  have h := sum_degrees g x xv
  rw [total_erase ip] at h
  have small : total (P.erase i) (fun j => deg E V j x) ≤ total (P.erase i) (fun _ => b) := by
    apply total_le
    intro j jp
    rw [degree_list g j x xv]
    have jP := List.mem_of_mem_erase jp
    exact bound (g.neighbors xv j) (by rw [List.length_erase_of_mem jP,size];omega)
  rw [total_const,List.length_erase_of_mem ip,size,Nat.add_sub_cancel] at small
  omega

theorem deg_pos (d : 0 < deg E A i x) :
    ∃ y ∈ A, x ≠ y ∧ E x y = i := by
  rw [← hit_len,List.length_pos_iff_exists_mem] at d
  simpa only [mem_hit] using d

/-- In a three-colouring on eight or more vertices one vertex sees all
three colours. If not, a vertex missing a colour has four equal neighbours;
each of these four sees all three colours. -/
theorem allColours (g : Good E A P) (p : P.length = 3) (len : 8 ≤ A.length) :
    ∃ r ∈ A, ∀ c ∈ P, ∃ x ∈ A, r ≠ x ∧ E r x = c := by
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
  by_cases all : ∀ c ∈ P, 0 < deg E A c u
  · exact ⟨u,hu,fun c hc => deg_pos (all c hc)⟩
  have big : ∃ j ∈ P, 4 ≤ deg E A j u := by
    apply Classical.byContradiction
    intro bad
    apply all
    intro i ip
    have h := sum_degrees g u hu
    rw [total_erase ip] at h
    have t : total (P.erase i) (fun j => deg E A j u) ≤ total (P.erase i) (fun _ => 3) := by
      apply total_le
      intro j jp
      have hn : ¬4 ≤ deg E A j u := fun k => bad ⟨j,List.mem_of_mem_erase jp,k⟩
      omega
    rw [total_const,List.length_erase_of_mem ip,p] at t
    omega
  obtain ⟨j,jp,big⟩ := big
  have size : 4 ≤ (nbr E A u j).length := by rw [degree_list g j u hu] at big; exact big
  obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (nbr E A u j).length)
  obtain ⟨ra,ne,e⟩ := (nbr_mem g).mp hr
  refine ⟨r,ra,?_⟩
  intro c cp
  by_cases equal : c = j
  · subst c; exact ⟨u,hu,ne,(g.symm r ra u hu).trans e⟩
  have cm := (List.mem_erase_of_ne equal).mpr cp
  have t := lower (g.neighbors hu j) hr cm (m:=1)
    (by rw [List.length_erase_of_mem jp,p]) (step zero)
  change (nbr E A u j).length ≤ deg E (nbr E A u j) c r + 1 * 2 + 1 at t
  obtain ⟨w,hw,rw,ec⟩ := deg_pos (by omega : 0 < deg E (nbr E A u j) c r)
  exact ⟨w,((nbr_mem g).mp hw).1,rw,ec⟩

def around (E : Edges) (i : Nat) (L A : List Nat) : List Nat :=
  L.filter (fun x => decide (0 < deg E A i x))

@[simp] theorem mem_around : x ∈ around E i V A ↔ x ∈ V ∧ 0 < deg E A i x := by
  simp [around]

theorem link (g : Good E V P) (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y)
    (e : E x y = i) (xa : x ∈ A) {L} (yl : y ∈ L) : y ∈ around E i L A := by
  apply mem_around.mpr
  refine ⟨yl,?_⟩
  rw [← hit_len, List.length_pos_iff_exists_mem]
  exact ⟨x,mem_hit.mpr ⟨xa,Ne.symm ne,(g.symm y yv x xv).trans e⟩⟩

theorem apart (cl : Clean E A i) {L} :
    ∀ a ∈ A, ∀ b ∈ around E i L A, a ≠ b := by
  intro a ha b hb e
  subst b
  obtain ⟨x,hx,ax,ex⟩ := deg_pos (mem_around.mp hb).2
  exact cl a ha x hx ax ex

theorem starLower (g : Good E V P) (p : P.length = 4) (xv : x ∈ V)
    (jp : j ∈ P) (ip : i ∈ P) (ne : i ≠ j)
    (yw : y ∈ nbr E V x j) :
    deg E V j x ≤ deg E (nbr E V x j) i y + 11 := by
  have t := lower (g.neighbors xv j) yw ((List.mem_erase_of_ne ne).mpr ip) (m:=2)
    (by rw [List.length_erase_of_mem jp,p]) (step (step zero))
  rw [degree_list g j x xv]
  exact t

theorem localSum (g : Good E V P) (av : A ⊆ V) (xv : x ∈ V)
    (notin : x ∉ A) : total P (fun j => deg E A j x) = A.length := by
  unfold deg
  rw [swap_sum P A (fun j => bit E j x)]
  have cnt (y : Nat) (hy : y ∈ A) : total P (fun i => bit E i x y) = 1 := by
    have ne : x ≠ y := fun e => notin (e.symm ▸ hy)
    have count (Q : List Nat) : total Q (fun i => bit E i x y) = Q.count (E x y) := by
      induction Q with
      | nil => simp
      | cons c Q ih =>
        rw [total_cons,ih,List.count_cons]
        by_cases e : E x y = c
        · subst c;simp [bit,ne,Nat.add_comm]
        · simp [bit,ne,e,Ne.symm e]
    rw [count,g.colors.count,ite_eq_left (g.uses x xv y (av hy) ne)]
  rw [total_eq cnt,total_const,Nat.mul_one]
end Reach
end Schur
namespace Schur.F59
open DoubleHit Reach TwoAcross
variable (G : F59) {A : List Nat} {x y r i j k : Nat}

def FewContacts (i k : Nat) : Prop :=
  ∀ x ∈ G.lowSet i, deg G.E (G.richSet i) i x ≤ k

theorem lowNodup (i) : (G.lowSet i).Nodup := List.filter_sublist.nodup G.good.vertices
theorem lowSub (i) : G.lowSet i ⊆ G.V := List.filter_sublist.subset

theorem lowBound (few : G.FewContacts i k) (hx : x ∈ G.lowSet i) :
    G.d x i ≤ deg G.E (G.lowSet i) i x + k := by
  have v := few x hx
  have h : deg G.E (G.richSet i) i x + deg G.E (G.lowSet i) i x = G.d x i :=
    splitSum G.V (fun v => decide (G.Meets v i)) (bit G.E i x)
  omega
end Schur.F59
namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P A L : List Nat} {u a b v w i : Nat}
end Schur.Reach
namespace Schur.F59
open DoubleHit Reach TwoAcross
variable (G : F59) {i k x : Nat}

theorem minLow (few : G.FewContacts i k) (ip : i ∈ G.P) (hx : x ∈ G.lowSet i) :
    10 ≤ deg G.E (G.lowSet i) i x + k := by
  have h := lower G.good (G.lowSub i hx) ip (m:=3) G.p three
  rw [G.n] at h
  have l := G.lowBound few hx
  unfold d at l
  omega

theorem lowPos (nc : ¬G.Common i) : 0 < (G.lowSet i).length := by
  apply Classical.byContradiction
  intro h
  apply nc
  intro v hv
  apply Classical.byContradiction
  intro lo
  have vl : v ∈ G.lowSet i := G.inLowSet.mpr ⟨hv,by unfold Meets at lo;omega⟩
  exact h (List.length_pos_iff_exists_mem.mpr ⟨v,vl⟩)
end Schur.F59
end

/- Deficit -/
section
namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P L I T A : List Nat} {i j u x : Nat}

theorem regular_even (g : Good E V P) (sub : L ⊆ V) {d : Nat}
    (reg : ∀ x ∈ L, deg E L i x = d) : ∃ m, L.length*d = 2*m := by
  obtain ⟨m,h⟩ := handshake (X:=L) (a:=bit E i)
    (fun a ha b hb => bit_symm g i a (sub ha) b (sub hb)) (fun a _ => by simp [bit])
  have e : total L (deg E L i) = total L (fun _ => d) := total_eq reg
  rw [total_const] at e
  exact ⟨m,e.symm.trans h⟩

theorem plusOneClean (g : Good E V P) (xv : x ∈ V) (sub : L ⊆ V)
    (cl : Clean E L i) (miss : ∀ y ∈ L, E x y ≠ i) : Clean E (x::L) i := by
  intro a ha b hb ne
  rcases List.mem_cons.mp ha with rfl|h <;> rcases List.mem_cons.mp hb with rfl|t
  · exact (ne rfl).elim
  · exact miss b t
  · rw [g.symm a (sub h) _ xv]
    exact miss a h
  exact cl a h b t ne

/-- A triangle-free graph with independence number at most three has
at most eight vertices. At order nine it would have to be cubic. -/
theorem alphaThree (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V)
    (bound : ∀ B : List Nat, B.Nodup → B ⊆ L → Clean E B i → B.length ≤ 3) :
    L.length ≤ 8 := by
  have upper : L.length ≤ 9 := ramBound g nd sub bound
  apply Classical.byContradiction
  intro too
  have exactSize : L.length = 9 := by omega
  have all (a : Nat) (ha : a ∈ L) : deg E L i a = 3 := by
    let X := hit E i a L
    have xs : X ⊆ L := List.filter_sublist.subset
    have xl := bound X (List.filter_sublist.nodup nd) xs
      (inStar g (sub ha) (xs.trans sub) (fun _ h => (mem_hit.mp h).2))
    let Y := (L.erase a).filter (fun y => E a y != i)
    have ys : Y ⊆ L.erase a := List.filter_sublist.subset
    have yl := ys.trans (List.erase_subset (a:=a) (l:=L))
    have small : Y.length ≤ 5 := by
      apply ramBound (k:=2) (i:=i) g (List.filter_sublist.nodup (nd.erase a)) (yl.trans sub)
      intro B bd bys bc
      have bs := bys.trans yl
      have fresh : a ∉ B := fun h => nd.not_mem_erase (ys (bys h))
      have avoid : ∀ b ∈ B, E a b ≠ i := by
        intro b hb
        exact bne_iff_ne.mp (List.mem_filter.mp (bys hb)).2
      have both : a::B ⊆ L := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|h
        · exact ha
        exact bs h
      have q := bound (a::B) (List.nodup_cons.mpr ⟨fresh,bd⟩) both
        (plusOneClean g (sub ha) (bs.trans sub) bc avoid)
      simpa using q
    have cover : (L.erase a).length ≤ (X ++ Y).length := by
      apply card_subset (nd.erase a)
      intro b hb
      by_cases h : E a b = i
      · exact List.mem_append.mpr (Or.inl (mem_hit.mpr ⟨List.mem_of_mem_erase hb,
          fun e => nd.not_mem_erase (e.symm ▸ hb),h⟩))
      exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hb,bne_iff_ne.mpr h⟩))
    rw [List.length_append,List.length_erase_of_mem ha] at cover
    rw [← hit_len]
    change X.length = 3
    omega
  obtain ⟨m,h⟩ := regular_even g sub all
  omega

def remote (E : Edges) (i : Nat) (A I : List Nat) :=
  A.filter (fun x => decide (x ∉ I ∧ deg E I i x = 0))
@[simp] theorem mem_remote : x ∈ remote E i A I ↔ x ∈ A ∧ x ∉ I ∧ deg E I i x = 0 := by
  simp [remote]

theorem triIndependent (g : Good E A P) (p : P.length = 3) (ip : i ∈ P)
    (nd : I.Nodup) (sub : I ⊆ A) (cl : Clean E I i) : I.length ≤ 5 :=
  (show Bound 2 5 from step (step zero)) (trim g nd (fun _ h => sub h) cl)
    (by rw [List.length_erase_of_mem ip,p])

theorem remoteBound (g : Good E A P) (p : P.length = 3) (ip : i ∈ P)
    (nd : I.Nodup) (sub : I ⊆ A) (cl : Clean E I i)
    {B} (bd : B.Nodup) (bs : B ⊆ remote E i A I) (bc : Clean E B i) :
    I.length + B.length ≤ 5 := by
  have ba : B ⊆ A := fun _ h => (mem_remote.mp (bs h)).1
  have sep : ∀ a ∈ I, ∀ b ∈ B, a ≠ b := by
    intro a ha b hb e
    exact (mem_remote.mp (bs hb)).2.1 (e ▸ ha)
  have miss (b) (hb : b ∈ B) (a) (ha : a ∈ I) : E b a ≠ i := by
    intro e
    have hp := List.length_pos_iff_exists_mem.mpr
      ⟨a,mem_hit.mpr ⟨ha,Ne.symm (sep a ha b hb),e⟩⟩
    rw [hit_len,(mem_remote.mp (bs hb)).2.2] at hp
    omega
  rw [← List.length_append]
  refine triIndependent g p ip (List.nodup_append.mpr ⟨nd,bd,sep⟩) ?_ ?_
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => sub h) (fun h => ba h)
  intro x hx y hy ne
  rcases List.mem_append.mp hx with a|b <;> rcases List.mem_append.mp hy with c|d
  · exact cl x a y c ne
  · rw [g.symm x (sub a) y (ba d)]
    exact miss y d x a
  · exact miss x b y c
  exact bc x b y d ne

theorem independentDefect (g : Good E A P) (p : P.length = 3) (ip : i ∈ P)
    (nd : I.Nodup) (sub : I ⊆ A) (cl : Clean E I i) :
    I.length ≤ (around E i A I).length + (12 - A.length) := by
  have q := triIndependent g p ip nd sub cl
  by_cases small : I.length ≤ 1
  · by_cases z : I.length = 0
    · omega
    obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < I.length)
    have h := lower g (sub ha) ip (m:=2) p (step (step zero))
    have s : (hit E i a A).length ≤ (around E i A I).length := by
      apply card_subset (List.filter_sublist.nodup g.vertices)
      intro x hx
      obtain ⟨xa,ne,e⟩ := mem_hit.mp hx
      exact link g (sub ha) xa ne e ha xa
    rw [hit_len] at s
    omega
  let R := remote E i A I
  have rs : R ⊆ A := List.filter_sublist.subset
  have rd : R.Nodup := List.filter_sublist.nodup g.vertices
  have b : 2*I.length + R.length ≤ 12 := by
    have cap : ∀ B : List Nat, B.Nodup → B ⊆ R → Clean E B i → I.length + B.length ≤ 5 :=
      fun _ => remoteBound g p ip nd sub cl
    by_cases e : I.length = 2
    · have h := alphaThree (i:=i) g rd rs (fun B bd bs bc => by have := cap B bd bs bc;omega)
      omega
    by_cases f : I.length = 3
    · have h : R.length ≤ 5 := ramBound (i:=i) (k:=2) g rd rs
        (fun B bd bs bc => by have := cap B bd bs bc;omega)
      omega
    have h : R.length ≤ 2 := ramBound (i:=i) (k:=1) g rd rs
      (fun B bd bs bc => by have := cap B bd bs bc;omega)
    omega
  have cover : A.length ≤ (I ++ around E i A I ++ R).length := by
    apply card_subset g.vertices
    intro x hx
    by_cases h : x ∈ I
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
    by_cases k : deg E I i x = 0
    · exact List.mem_append.mpr (Or.inr (mem_remote.mpr ⟨hx,h,k⟩))
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (mem_around.mpr ⟨hx,Nat.pos_of_ne_zero k⟩))))
  simp only [List.length_append] at cover
  omega

/-- For an arbitrary set T the worst deficiency occurs on the subset
of T with no neighbours in T. -/
theorem defect (g : Good E A P) (p : P.length = 3) (ip : i ∈ P)
    (nd : T.Nodup) (sub : T ⊆ A) :
    T.length ≤ (around E i A T).length + (12 - A.length) := by
  let I := avoid E i T T
  let B := T.filter (fun x => !decide (deg E T i x = 0))
  have size : I.length+B.length=T.length := splitLen T (fun x => decide (deg E T i x = 0))
  have it : I ⊆ T := List.filter_sublist.subset
  have no (x) (hx : x ∈ I) (y) (hy : y ∈ T) (ne : x ≠ y) : E x y ≠ i := by
    intro e
    have h := List.length_pos_iff_exists_mem.mpr ⟨y,mem_hit.mpr ⟨hy,ne,e⟩⟩
    rw [hit_len,(mem_avoid.mp hx).2] at h
    omega
  have cl : Clean E I i := fun x hx y hy => no x hx y (it hy)
  have a := independentDefect g p ip (List.filter_sublist.nodup nd) (it.trans sub) cl
  change I.length ≤ (around E i A I).length + (12 - A.length) at a
  have s : (around E i A I).length + B.length ≤ (around E i A T).length := by
    refine lengthSum (List.filter_sublist.nodup g.vertices) (List.filter_sublist.nodup nd) ?_ ?_ ?_
    · intro x hx
      obtain ⟨xa,h⟩ := mem_around.mp hx
      obtain ⟨y,hy,ne,e⟩ := deg_pos h
      exact link g (sub (it hy)) xa (Ne.symm ne) ((g.symm y (sub (it hy)) x xa).trans e) (it hy) xa
    · intro x hx
      simp [B] at hx
      exact mem_around.mpr ⟨sub hx.1,Nat.pos_of_ne_zero hx.2⟩
    intro x hx y hy e
    subst y
    obtain ⟨xa,h⟩ := mem_around.mp hx
    obtain ⟨z,hz,ne,f⟩ := deg_pos h
    exact no z hz x (List.mem_filter.mp hy).1 (Ne.symm ne) ((g.symm z (sub (it hz)) x xa).trans f)
  omega
end Schur.Reach
namespace Schur.Reach
variable {E : Edges} {P A : List Nat} {j : Nat}

/-- Count one layer of a natural weight. -/
def level (A : List Nat) (f : Nat → Nat) (t : Nat) :=
  A.filter (fun x => decide (t < f x))

theorem layerSum (A : List Nat) (f : Nat → Nat) (m : Nat) :
    total (List.range m) (fun t => (level A f t).length) =
      total A (fun x => min m (f x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have last : total A (fun x => min (m+1) (f x)) =
        total A (fun x => min m (f x)) + (level A f m).length := by
      clear ih
      induction A with
      | nil => simp [level]
      | cons a A step =>
        unfold level at *
        by_cases h : m < f a <;> simp [h,step] <;> omega
    rw [List.range_succ,total,List.map_append,List.sum_append]
    change total (List.range m) _ + (_ + 0) = _
    rw [ih,Nat.add_zero,last]

theorem layerBound (g : Good E A P) (p : P.length = 3) (jp : j ∈ P)
    (w c : Nat → Nat) (adj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y = j → w x ≤ c y)
    (t : Nat) : (level A w t).length ≤ (level A c t).length + (12-A.length) := by
  let T := A.filter (fun x => !decide (t < c x))
  have sum : (level A c t).length + T.length = A.length :=
    DoubleHit.splitLen A (fun x => decide (t < c x))
  have d : T.length ≤ (around E j A T).length + (12-A.length) :=
    defect g p jp (List.filter_sublist.nodup g.vertices) List.filter_sublist.subset
  have s : (level A w t).length + (around E j A T).length ≤ A.length := by
    refine lengthSum (List.filter_sublist.nodup g.vertices) (List.filter_sublist.nodup g.vertices)
      List.filter_sublist.subset List.filter_sublist.subset ?_
    intro x hx y hy e
    subst y
    obtain ⟨xa,pos⟩ := mem_around.mp hy
    obtain ⟨z,hz,xz,col⟩ := deg_pos pos
    simp [T] at hz
    simp [level] at hx
    have b := adj x xa z hz.1 xz col
    omega
  omega

/-- In particular this compares the minimum cost of a j-neighbour to
the cost of the vertex itself, with a defect when |A| is below 12. -/
theorem weighted (g : Good E A P) (p : P.length = 3) (jp : j ∈ P)
    (w c : Nat → Nat) (cap : ∀ x ∈ A, w x ≤ 5)
    (adj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y = j → w x ≤ c y) :
    total A w ≤ total A c + 5*(12-A.length) := by
  have b := total_le (L:=List.range 5) (f:=fun t => (level A w t).length)
    (g:=fun t => (level A c t).length + (12-A.length)) (fun t _ => layerBound g p jp w c adj t)
  rw [total_add,total_const,List.length_range,layerSum,layerSum] at b
  have q : total A (fun x => min 5 (w x)) = total A w :=
    total_eq fun x hx => Nat.min_eq_right (cap x hx)
  have r : total A (fun x => min 5 (c x)) ≤ total A c := total_le fun _ _ => Nat.min_le_right _ _
  omega
end Schur.Reach
end

/- Weigh -/
section
namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P H L A : List Nat} {i x : Nat}

theorem peak (f : Nat → Nat) (pos : 0 < H.length) :
    ∃ a ∈ H, ∀ b ∈ H, f b ≤ f a := by
  induction H with
  | nil => simp at pos
  | cons a H ih =>
    by_cases hp : 0 < H.length
    · obtain ⟨b,hb,m⟩ := ih hp
      by_cases ab : f a ≤ f b
      · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|h
        · exact ab
        exact m c h
      refine ⟨a,by simp,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|h
      · exact Nat.le_refl _
      exact Nat.le_trans (m c h) (by omega)
    have eq := List.length_eq_zero_iff.mp (by omega : H.length = 0)
    simp [eq]

theorem cross_sum (g : Good E V P) (hv : H ⊆ V) (lv : L ⊆ V) :
    total H (deg E L i) = total L (deg E H i) := by
  unfold deg
  rw [swap_sum]
  exact total_eq (fun y hy => total_eq (fun x hx => bit_symm g i x (hv hx) y (lv hy)))

theorem weight_sum (g : Good E V P) (hv : H ⊆ V) (i : Nat) (c : Nat → Nat) :
    total H (fun x => total (hit E i x H) c) = total H (fun x => deg E H i x * c x) := by
  have expand (x) (L : List Nat) :
      total (hit E i x L) c = total L (fun y => bit E i x y * c y) := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      unfold hit at *
      by_cases h : x ≠ a ∧ E x a = i <;> simp [h,bit] at ih ⊢ <;> exact ih
  simp only [expand]
  rw [swap_sum H H (fun x y => bit E i x y * c y)]
  apply total_eq
  intro x hx
  rw [Nat.mul_comm,deg,← total_mul]
  exact total_eq (fun y hy => by rw [bit_symm g i y (hv hy) x (hv hx), Nat.mul_comm])

theorem mantel (g : Good E V P) (hv : H ⊆ V) (nd : H.Nodup) (pos : 0 < H.length)
    (i : Nat) :
    ∃ d ≤ H.length, total H (deg E H i) ≤ 2*(H.length-d)*d := by
  obtain ⟨x,hx,high⟩ := peak (deg E H i) pos
  let A := hit E i x H
  let B := H.filter (fun y => !decide (x ≠ y ∧ E x y = i))
  have size : A.length+B.length=H.length := splitLen H (fun y => decide (x ≠ y ∧ E x y = i))
  have av : A ⊆ V := (show A ⊆ H from List.filter_sublist.subset).trans hv
  have bv : B ⊆ V := (show B ⊆ H from List.filter_sublist.subset).trans hv
  have degA : A.length = deg E H i x := hit_len
  have cl : Clean E A i := inStar g (hv hx) av (fun _ h => (mem_hit.mp h).2)
  have z (y) (hy : y ∈ A) : deg E H i y = deg E B i y := by
    have zero : deg E A i y = 0 := by
      have e : total A (bit E i y) = total A (fun _ => 0) := by
        apply total_eq
        intro u hu
        unfold bit
        split
        · rename_i h;exact (cl y hy u hu h.1 h.2).elim
        rfl
      simpa [deg] using e
    have s : deg E A i y + deg E B i y = deg E H i y :=
      splitSum H (fun u => decide (x ≠ u ∧ E x u = i)) (bit E i y)
    omega
  have s : total A (deg E H i) + total B (deg E H i) = total H (deg E H i) :=
    splitSum H (fun y => decide (x ≠ y ∧ E x y = i)) (deg E H i)
  rw [total_eq z,cross_sum g av bv] at s
  have upper : total B (deg E H i) ≤ total B (fun _ => A.length) := by
    apply total_le
    intro y hy
    rw [degA]
    exact high y (List.mem_filter.mp hy).1
  have mono : total B (deg E A i) ≤ total B (deg E H i) := by
    apply total_le
    intro y _
    rw [← hit_len,← hit_len]
    apply card_subset (List.filter_sublist.nodup (List.filter_sublist.nodup nd))
    intro u hu
    obtain ⟨ua,ne,e⟩ := mem_hit.mp hu
    exact mem_hit.mpr ⟨(mem_hit.mp ua).1,ne,e⟩
  rw [total_const] at upper
  refine ⟨A.length,by omega,?_⟩
  rw [show H.length-A.length = B.length by omega,Nat.mul_assoc]
  omega
end Schur.Reach
namespace Schur.F59
open Reach DoubleHit TwoAcross
variable (G : F59) {A : List Nat} {i j x r : Nat}

theorem richNodup (i) : (G.richSet i).Nodup := List.filter_sublist.nodup G.good.vertices
theorem richSub (i) : G.richSet i ⊆ G.V := List.filter_sublist.subset
theorem richSplit (i x) :
    deg G.E (G.richSet i) i x + deg G.E (G.lowSet i) i x = G.d x i :=
  splitSum G.V (fun v => decide (G.Meets v i)) (bit G.E i x)
theorem sizeSplit (i) : (G.richSet i).length + (G.lowSet i).length = 59 :=
  (splitLen G.V (fun v => decide (G.Meets v i))).trans G.n
theorem budget (few : G.FewContacts i 2) :
    total (G.richSet i) (deg G.E (G.lowSet i) i) ≤ (G.lowSet i).length*2 := by
  rw [cross_sum G.good (G.richSub i) (G.lowSub i),← total_const]
  exact total_le few

/-- A high-side cost, measured only where the elementary bound is insufficient. -/
def price (i : Nat) (A : List Nat) (j r : Nat) :=
  G.d r j - (deg G.E (around G.E i (G.richSet i) A) j r + 11)

theorem priceBound (ip : i ∈ G.P) (jp : j ∈ G.P) (ij : i ≠ j)
    (ah : A ⊆ G.richSet i) (ra : r ∈ A) (xa : x ∈ A) (ne : r ≠ x) (e : G.E r x = j) :
    G.price i A j r ≤ deg G.E (G.lowSet i) i x := by
  let W := G.N r j
  let D := around G.E i (G.richSet i) A
  have rv := G.richSub i (ah ra)
  have xv := G.richSub i (ah xa)
  have xw : x ∈ W := (nbr_mem G.good).mpr ⟨xv,Ne.symm ne,e⟩
  have less : (hit G.E i x W).length ≤
      (hit G.E i x (G.lowSet i) ++ hit G.E j r D).length := by
    have wn : W.Nodup := List.filter_sublist.nodup (G.good.vertices.erase r)
    apply card_subset (List.filter_sublist.nodup wn)
    intro y hy
    obtain ⟨yw,xy,cy⟩ := mem_hit.mp hy
    obtain ⟨yv,yr,ey⟩ := (nbr_mem G.good).mp yw
    by_cases h : G.Meets y i
    · have yh := G.inRichSet.mpr ⟨yv,h⟩
      have yd : y ∈ D := link G.good xv yv xy cy xa yh
      exact List.mem_append.mpr (Or.inr (mem_hit.mpr ⟨yd,Ne.symm yr,ey⟩))
    · have yl : y ∈ G.lowSet i := G.inLowSet.mpr ⟨yv,by unfold Meets at h;omega⟩
      exact List.mem_append.mpr (Or.inl (mem_hit.mpr ⟨yl,xy,cy⟩))
  rw [List.length_append,hit_len,hit_len,hit_len] at less
  have s := starLower G.good G.p rv jp ip ij xw
  change G.d r j ≤ deg G.E W i x + 11 at s
  change G.d r j - (deg G.E D j r + 11) ≤ _
  omega

theorem pricePoint (ip : i ∈ G.P) (ad : A.Nodup) (ah : A ⊆ G.richSet i)
    (cl : Clean G.E A i) (ra : r ∈ A) :
    25 + A.length ≤ (G.richSet i).length + deg G.E (G.lowSet i) i r +
        total (G.P.erase i) (fun j => G.price i A j r) := by
  let D := around G.E i (G.richSet i) A
  have av := ah.trans (G.richSub i)
  have dh : D ⊆ G.richSet i := List.filter_sublist.subset
  have dis : A.length+D.length ≤ (G.richSet i).length :=
    lengthSum ad (List.filter_sublist.nodup (G.richNodup i)) ah dh (apart cl)
  let p := fun j => deg G.E D j r
  have sum : total G.P p = D.length :=
    localSum G.good (dh.trans (G.richSub i)) (av ra) (fun h => apart cl r ra _ h rfl)
  have le : total (G.P.erase i) (G.d r) ≤
      total (G.P.erase i) (fun j => p j + 11 + G.price i A j r) := by
    apply total_le
    intro j _
    change G.d r j ≤ p j + 11 + (G.d r j - (p j + 11))
    omega
  have h : (hit G.E i r (G.richSet i)).length ≤ (hit G.E i r D).length := by
    apply card_subset (List.filter_sublist.nodup (G.richNodup i))
    intro y hy
    obtain ⟨yh,ry,e⟩ := mem_hit.mp hy
    exact mem_hit.mpr ⟨link G.good (av ra) (G.richSub i yh) ry e ra yh,ry,e⟩
  rw [hit_len,hit_len] at h
  change deg G.E (G.richSet i) i r ≤ p i at h
  have ds := G.richSplit i r
  have rs := G.sum (av ra)
  rw [total_erase ip] at rs sum
  rw [total_add,total_add,total_const,List.length_erase_of_mem ip,G.p] at le
  omega

theorem highExpansion (ip : i ∈ G.P) (ad : A.Nodup) (ah : A ⊆ G.richSet i)
    (cl : Clean G.E A i) :
    A.length * (25 + A.length) ≤ A.length * (G.richSet i).length +
        4 * total A (deg G.E (G.lowSet i) i) + 15 * (12 - A.length) := by
  have av := ah.trans (G.richSub i)
  have g := trim G.good ad (fun _ h => av h) cl
  have p : (G.P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,G.p]
  let c := deg G.E (G.lowSet i) i
  have b : total (G.P.erase i) (fun j => total A (G.price i A j)) ≤
      total (G.P.erase i) (fun _ => total A c + 5*(12-A.length)) := by
    apply total_le
    intro j hj
    have jp := List.mem_of_mem_erase hj
    have ne : i ≠ j := fun e => G.good.colors.not_mem_erase (e.symm ▸ hj)
    apply weighted g p hj
    · intro r ra
      have := G.cap (av ra) jp
      unfold price
      omega
    intro r ra x xa rx col
    exact G.priceBound ip jp ne ah ra xa rx col
  rw [total_const,p,swap_sum (G.P.erase i) A (G.price i A)] at b
  have v : total A (fun _ => 25 + A.length) ≤
      total A (fun r => (G.richSet i).length + c r +
        total (G.P.erase i) (fun j => G.price i A j r)) :=
    total_le (fun _ h => G.pricePoint ip ad ah cl h)
  rw [total_const,total_add,total_add,total_const] at v
  unfold c at *
  omega
end Schur.F59
namespace Schur.Reach

set_option maxHeartbeats 5000000 in
theorem lowNumeric (h d : Nat) (lo : 10 ≤ h) (hi : h ≤ 24) (dh : d ≤ h) :
    2*(h-d)*d + (59-h)*2 < h*15 := by
  have s : ∀ a b : Fin 25, 10 ≤ a.val → b.val ≤ a.val →
      2*(a.val-b.val)*b.val + (59-a.val)*2 < a.val*15 := by decide
  exact s ⟨h,by omega⟩ ⟨d,by omega⟩ lo dh

set_option maxHeartbeats 12000000 in
theorem affine (a c h : Nat) (lo : 25 ≤ h) (hi : h ≤ 31)
    (minD : 15 ≤ a+c) (maxD : a+c ≤ 16) :
    528 + (a*h + 4*(a*c) + 15*(12-a)) ≤ a*(25+a) + 69*c + 13*h := by
  have s : ∀ b : Fin 17, ∀ t : Fin 7, ∀ d : Fin 2,
      b.val ≤ 15+d.val →
      528 + (b.val*(25+t.val) + 4*(b.val*(15+d.val-b.val)) + 15*(12-b.val)) ≤
        b.val*(25+b.val) + 69*(15+d.val-b.val) + 13*(25+t.val) := by decide
  have r := s ⟨a,by omega⟩ ⟨h-25,by omega⟩ ⟨a+c-15,by omega⟩ (by simp;omega)
  change 528 + (a*(25+(h-25)) + 4*(a*(15+(a+c-15)-a)) + 15*(12-a)) ≤
        a*(25+a) + 69*(15+(a+c-15)-a) + 13*(25+(h-25)) at r
  rwa [show 25+(h-25) = h by omega, show 15+(a+c-15)-a = c by omega] at r

theorem numeric (h : Nat) (lo : 25 ≤ h) (hi : h ≤ 31) :
    69 * ((59-h)*2) + h*(13*h) < h*528 := by
  have s : ∀ a : Fin 32, 25 ≤ a.val →
      69 * ((59-a.val)*2) + a.val*(13*a.val) < a.val*528 := by decide
  exact s ⟨h,by omega⟩ lo
end Schur.Reach
namespace Schur.F59
open DoubleHit Reach TwoAcross
variable (G : F59) {i : Nat}

theorem fewSmall (few : G.FewContacts i 2) (lo : 10 ≤ (G.richSet i).length)
    (hi : (G.richSet i).length ≤ 24) : False := by
  let H := G.richSet i
  let L := G.lowSet i
  obtain ⟨d,dh,m⟩ := mantel G.good (G.richSub i) (G.richNodup i) (by omega) i
  have t : total H (fun _ => 15) ≤ total H (fun x => deg G.E H i x + deg G.E L i x) :=
    total_le (fun x hx => by
      rw [show deg G.E H i x + deg G.E L i x = G.d x i from G.richSplit i x]
      exact (G.inRichSet.mp hx).2)
  rw [total_const,total_add] at t
  have b := G.budget few
  have n := G.sizeSplit i
  have k := lowNumeric _ _ lo hi dh
  rw [show 59 - (G.richSet i).length = (G.lowSet i).length by omega] at k
  unfold H L at t
  omega

theorem fewMiddle (ip : i ∈ G.P) (few : G.FewContacts i 2)
    (lo : 25 ≤ (G.richSet i).length) (hi : (G.richSet i).length ≤ 31) : False := by
  let H := G.richSet i
  let h := H.length
  let a := deg G.E H i
  let c := deg G.E (G.lowSet i) i
  let star := fun x => hit G.E i x H
  have hv : H ⊆ G.V := G.richSub i
  have grow (x) (hx : x ∈ H) :
      a x * (25 + a x) ≤ a x * h + 4 * total (star x) c + 15 * (12 - a x) := by
    have ah : star x ⊆ H := List.filter_sublist.subset
    have cl : Clean G.E (star x) i := inStar G.good (hv hx) (ah.trans hv)
      (fun _ h => (mem_hit.mp h).2)
    have v := G.highExpansion ip (List.filter_sublist.nodup (G.richNodup i)) ah cl
    rw [← show (star x).length = a x from hit_len]
    exact v
  have pt (x) (hx : x ∈ H) :
      528 + 4*(a x*c x) ≤ 4*total (star x) c + 69*c x + 13*h := by
    have t : a x+c x = G.d x i := G.richSplit i x
    have bot : 15 ≤ G.d x i := (G.inRichSet.mp hx).2
    have top := G.cap (hv hx) ip
    have v := affine (a x) (c x) h lo hi (by omega) (by omega)
    have u := grow x hx
    omega
  have s : total H (fun x => 528 + 4*(a x*c x)) ≤
      total H (fun x => 4*total (star x) c + 69*c x + 13*h) := total_le pt
  rw [total_add,total_const,total_mul,total_add,total_add,total_mul,total_mul,total_const] at s
  have w : total H (fun x => total (star x) c) = total H (fun x => a x*c x) :=
    weight_sum G.good hv i c
  have v : total H c ≤ (G.lowSet i).length * 2 := G.budget few
  have n : h + (G.lowSet i).length = 59 := G.sizeSplit i
  have t := numeric h lo hi
  rw [show 59-h = (G.lowSet i).length by omega] at t
  unfold h at *
  omega

theorem hitMiddle (ip : i ∈ G.P) (lo : 10 ≤ (G.richSet i).length)
    (hi : (G.richSet i).length ≤ 31) : ¬ G.FewContacts i 2 := by
  intro few
  by_cases k : (G.richSet i).length ≤ 24
  · exact G.fewSmall few lo k
  exact G.fewMiddle ip few (by omega) hi
end Schur.F59
end

/- NoBox -/
section
namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P H L A B : List Nat} {x y z u v i j : Nat}

theorem monoDegree (E : Edges) (i x : Nat) (nd : A.Nodup) (sub : A ⊆ B) :
    deg E A i x ≤ deg E B i x := by
  rw [← hit_len,← hit_len]
  apply card_subset (List.filter_sublist.nodup nd)
  intro y hy
  obtain ⟨h,n,e⟩ := mem_hit.mp hy
  exact mem_hit.mpr ⟨sub h,n,e⟩

theorem allIfFull (nd : L.Nodup) (len : L.length ≤ deg E L i x)
    (hy : y ∈ L) : x ≠ y ∧ E x y = i := by
  by_cases h : x ≠ y ∧ E x y = i
  · exact h
  have s : (hit E i x L).length ≤ (L.erase y).length := by
    apply card_subset (List.filter_sublist.nodup nd)
    intro z hz
    obtain ⟨zl,e⟩ := mem_hit.mp hz
    have ne : z ≠ y := fun b => h (b ▸ e)
    exact (List.mem_erase_of_ne ne).mpr zl
  rw [hit_len,List.length_erase_of_mem hy] at s
  have pos := List.length_pos_iff_exists_mem.mpr ⟨y,hy⟩
  omega

theorem twoSteps (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (xv : x ∈ V) (yv : y ∈ V) (xy : x ≠ y) (ip : i ∈ P) (diff : E x y ≠ i) :
    2 ≤ (hit E i x (nbr E V y (E x y))).length := by
  have jp := g.uses x xv y yv xy
  have big := lower g yv jp (m:=2) p (step (step zero))
  have sub : x ∈ nbr E V y (E x y) :=
    (nbr_mem g).mpr ⟨xv,xy,g.symm y yv x xv⟩
  have q := lower (g.neighbors yv (E x y)) sub
    ((List.mem_erase_of_ne (Ne.symm diff)).mpr ip) (m:=1)
    (by rw [List.length_erase_of_mem jp,p]) (step zero)
  rw [degree_list g _ y yv] at big
  rw [hit_len]
  unfold nbr
  omega

theorem forceOutside (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (xv : x ∈ V) (yv : y ∈ V) (xy : x ≠ y) (ip : i ∈ P) (diff : E x y ≠ i)
    (ad : A.Nodup) (al : 3 ≤ A.length) (ax : A ⊆ hit E i x V) (ay : A ⊆ hit E i y V)
    (uh : u ∈ hit E i x V) (ua : u ∉ A) : E y u = E x y := by
  let C := hit E i x (nbr E V y (E x y))
  have big : 2 ≤ C.length := twoSteps g p n xv yv xy ip diff
  have cn : C.Nodup := List.filter_sublist.nodup (g.neighbors yv (E x y)).vertices
  have sub : C ⊆ hit E i x V := by
    intro z hz
    obtain ⟨zn,xz,e⟩ := mem_hit.mp hz
    exact mem_hit.mpr ⟨((nbr_mem g).mp zn).1,xz,e⟩
  have h : (hit E i x V).length ≤ 5 := by
    rw [hit_len,degree_list g i x xv]
    exact (show Bound 2 5 from step (step zero)) (g.neighbors xv i)
      (by rw [List.length_erase_of_mem ip,p])
  apply Classical.byContradiction
  intro bad
  have r : (u::A).length+C.length ≤ (hit E i x V).length := by
    apply lengthSum (List.nodup_cons.mpr ⟨ua,ad⟩) cn _ sub
    · intro z hz t ht e
      subst t
      have c := ((nbr_mem g).mp (mem_hit.mp ht).1).2.2
      rcases List.mem_cons.mp hz with rfl|za
      · exact bad c
      exact diff (c.symm.trans (mem_hit.mp (ay za)).2.2)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|za
    · exact uh
    exact ax za
  rw [List.length_cons] at r
  omega

theorem takeThree (nd : H.Nodup) (len : 3 ≤ H.length) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases H with
  | nil => simp at len
  | cons x L =>
    obtain ⟨fresh,ld⟩ := List.nodup_cons.mp nd
    obtain ⟨y,hy,z,hz,ne⟩ := takeTwo ld (by simp at len;omega)
    exact ⟨x,by simp,y,by simp [hy],z,by simp [hz],fun e => fresh (e.symm ▸ hy),
      fun e => fresh (e.symm ▸ hz),ne⟩

theorem twoColours (g : Good E V P) (bd : B.Nodup) (bs : B ⊆ V) (bl : 3 ≤ B.length) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x ≠ y ∧ x ≠ z ∧ E x y ≠ E x z := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := takeThree bd bl
  by_cases e : E x y = E x z
  · have ne := g.triangle x (bs hx) y (bs hy) z (bs hz) xy xz yz e
    exact ⟨y,hy,x,hx,z,hz,Ne.symm xy,yz,by rw [g.symm y (bs hy) x (bs hx)];exact Ne.symm ne⟩
  exact ⟨x,hx,y,hy,z,hz,xy,xz,e⟩

theorem noBox (g : Good E V P) (p : P.length = 3) (n : V.length = 16) (ip : i ∈ P)
    (ad : A.Nodup) (al : 3 ≤ A.length) (bd : B.Nodup) (bs : B ⊆ V) (bl : 3 ≤ B.length)
    (all : ∀ x ∈ B, A ⊆ hit E i x V) : False := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,dist⟩ := twoColours g bd bs bl
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
  have av := (mem_hit.mp (all x hx ha)).1
  have clean : Clean E B i := by
    refine inStar g av bs ?_
    intro t ht
    have h := mem_hit.mp (all t ht ha)
    exact ⟨Ne.symm h.2.1,(g.symm a av t (bs ht)).trans h.2.2⟩
  have col := clean x hx y hy xy
  have other := clean x hx z hz xz
  let C := hit E i x (nbr E V y (E x y))
  have big : 2 ≤ C.length := twoSteps g p n (bs hx) (bs hy) xy ip col
  have cn : C.Nodup := List.filter_sublist.nodup (g.neighbors (bs hy) (E x y)).vertices
  obtain ⟨u,hu,v,hv,uv⟩ := takeTwo cn big
  have both (w) (hw : w ∈ C) :
      w ∈ V ∧ (x ≠ w ∧ E x w = i) ∧ (y ≠ w ∧ E y w = E x y) ∧ (z ≠ w ∧ E z w = E x z) := by
    obtain ⟨wn,xw,e⟩ := mem_hit.mp hw
    obtain ⟨wv,wy,d⟩ := (nbr_mem g).mp wn
    have miss : w ∉ A := fun h => col (d.symm.trans (mem_hit.mp (all y hy h)).2.2)
    have f := forceOutside g p n (bs hx) (bs hz) xz ip other ad al (all x hx) (all z hz)
      (mem_hit.mpr ⟨wv,xw,e⟩) miss
    have zw : z ≠ w := fun h => other (by rw [h];exact e)
    exact ⟨wv,⟨xw,e⟩,⟨Ne.symm wy,d⟩,⟨zw,f⟩⟩
  obtain ⟨um,⟨xu,eu⟩,⟨yu,du⟩,⟨zu,fu⟩⟩ := both u hu
  obtain ⟨vm,⟨xv,ev⟩,⟨yv,dv⟩,⟨zv,fv⟩⟩ := both v hv
  have ni : E u v ≠ i := fun e => g.triangle x (bs hx) u um v vm xu xv uv
    (eu.trans ev.symm) (e.trans eu.symm)
  have nb : E u v ≠ E x y := fun e => g.triangle y (bs hy) u um v vm yu yv uv
    (du.trans dv.symm) (e.trans du.symm)
  have nc : E u v ≠ E x z := fun e => g.triangle z (bs hz) u um v vm zu zv uv
    (fu.trans fv.symm) (e.trans fu.symm)
  have size : [i,E x y,E x z,E u v].length ≤ P.length := by
    apply card_subset
    · simp [Ne.symm col,Ne.symm other,Ne.symm ni,dist,Ne.symm nb,Ne.symm nc]
    exact List.cons_subset.mpr ⟨ip,List.cons_subset.mpr ⟨g.uses x (bs hx) y (bs hy) xy,
      List.cons_subset.mpr ⟨g.uses x (bs hx) z (bs hz) xz,
        List.cons_subset.mpr ⟨g.uses u um v vm uv,List.nil_subset _⟩⟩⟩⟩
  simp [p] at size
end Schur.Reach
namespace Schur.Reach
open TwoAcross DoubleHit
variable {E : Edges} {V P L A : List Nat} {x y i : Nat}

/-- The complement of an independent subset contains all the neighbours
of each of its vertices. -/
def rest (L A : List Nat) := L.filter (fun x => decide (x ∉ A))
@[simp] theorem mem_rest : x ∈ rest L A ↔ x ∈ L ∧ x ∉ A := by simp [rest]

theorem restLength (nd : L.Nodup) (ad : A.Nodup) (sub : A ⊆ L) :
    A.length+(rest L A).length = L.length := by
  apply Nat.le_antisymm
  · exact lengthSum ad (List.filter_sublist.nodup nd) sub List.filter_sublist.subset
      (fun a ha b hb e => (mem_rest.mp hb).2 (e ▸ ha))
  rw [← List.length_append]
  apply card_subset nd
  intro x hx
  by_cases h : x ∈ A
  · exact List.mem_append.mpr (Or.inl h)
  exact List.mem_append.mpr (Or.inr (mem_rest.mpr ⟨hx,h⟩))

theorem restDegree (nd : L.Nodup) (cl : Clean E A i) (ha : x ∈ A) :
    deg E L i x ≤ deg E (rest L A) i x := by
  rw [← hit_len,← hit_len]
  apply card_subset (List.filter_sublist.nodup nd)
  intro b hb
  obtain ⟨bl,ne,e⟩ := mem_hit.mp hb
  exact mem_hit.mpr ⟨mem_rest.mpr ⟨bl,fun h => cl x ha b h ne e⟩,ne,e⟩

theorem independentGap (nd : L.Nodup) (ad : A.Nodup) (sub : A ⊆ L) (cl : Clean E A i)
    (ha : x ∈ A) : A.length + deg E L i x ≤ L.length := by
  rw [← hit_len]
  apply lengthSum ad (List.filter_sublist.nodup nd) sub List.filter_sublist.subset
  intro a h b k e
  subst b
  obtain ⟨_,ne,f⟩ := mem_hit.mp k
  exact cl x ha a h ne f

theorem strictGap (g : Good E V P) (p : P.length = 3) (n : V.length = 16) (ip : i ∈ P)
    (nd : L.Nodup) (sub : L ⊆ V) (minD : ∀ a ∈ L, 3 ≤ deg E L i a)
    (ad : A.Nodup) (al : 3 ≤ A.length) (asub : A ⊆ L) (cl : Clean E A i) :
    A.length + 4 ≤ L.length := by
  have b := restLength nd ad asub
  have ls : rest L A ⊆ L := List.filter_sublist.subset
  have ld : (rest L A).Nodup := List.filter_sublist.nodup nd
  have bound (x) (hx : x ∈ A) : 3 ≤ deg E (rest L A) i x :=
    Nat.le_trans (minD x (asub hx)) (restDegree nd cl hx)
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
  have size := bound x hx
  have cap : deg E (rest L A) i x ≤ (rest L A).length := by
    rw [← hit_len]
    exact List.filter_sublist.length_le
  apply Classical.byContradiction
  intro small
  refine noBox g p n ip ld (by omega) ad (asub.trans sub) al ?_
  intro y hy z hz
  obtain ⟨ne,e⟩ := allIfFull ld (Nat.le_trans (by omega : (rest L A).length ≤ 3) (bound y hy)) hz
  exact mem_hit.mpr ⟨sub (ls hz),ne,e⟩

theorem minThree (g : Good E V P) (p : P.length = 3) (n : V.length = 16) (ip : i ∈ P)
    (nd : L.Nodup) (sub : L ⊆ V) (pos : 0 < L.length) (minD : ∀ a ∈ L, 3 ≤ deg E L i a) :
    8 ≤ L.length := by
  have lower (x) (hx : x ∈ L) : deg E L i x + 4 ≤ L.length := by
    have hs : hit E i x L ⊆ L := List.filter_sublist.subset
    have cl : Clean E (hit E i x L) i :=
      inStar g (sub hx) (hs.trans sub) (fun _ h => (mem_hit.mp h).2)
    have b := strictGap (A:=hit E i x L) g p n ip nd sub minD (List.filter_sublist.nodup nd)
      (by rw [hit_len];exact minD x hx) hs cl
    rw [hit_len] at b
    exact b
  apply Classical.byContradiction
  intro small
  have reg (x) (hx : x ∈ L) : deg E L i x = 3 := by
    have t := lower x hx
    have m := minD x hx
    omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  have e := minD x hx
  have v := lower x hx
  obtain ⟨m,h⟩ := regular_even g sub reg
  omega
end Schur.Reach
end

/- ThreeReach -/
section
namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P L : List Nat} {x i : Nat}

theorem restrictGood (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) :
    Good E L P :=
  ⟨nd,g.colors,fun a ha b hb => g.symm a (sub ha) b (sub hb),
    fun a ha b hb => g.uses a (sub ha) b (sub hb),
    fun a ha b hb c hc => g.triangle a (sub ha) b (sub hb) c (sub hc)⟩
end Schur.Reach
namespace Schur.F59
open Reach DoubleHit TwoAcross
variable (G : F59) {i j x r : Nat} {A : List Nat}

theorem sliceMin (few : G.FewContacts i 2) (ip : i ∈ G.P) (jp : j ∈ G.P)
    (ij : i ≠ j) (rv : r ∈ G.V) (hx : x ∈ hit G.E j r (G.lowSet i)) :
    G.d r j ≤ deg G.E (hit G.E j r (G.lowSet i)) i x + 13 := by
  let W := G.N r j
  let T := hit G.E j r (G.lowSet i)
  obtain ⟨xl,rx,e⟩ := mem_hit.mp hx
  have xw : x ∈ W := (nbr_mem G.good).mpr ⟨G.lowSub i xl,Ne.symm rx,e⟩
  have a := starLower G.good G.p rv jp ip ij xw
  change G.d r j ≤ deg G.E W i x + 11 at a
  have b : (hit G.E i x W).length ≤
      (hit G.E i x (G.richSet i) ++ hit G.E i x T).length := by
    have wn : W.Nodup := (G.good.neighbors rv j).vertices
    apply card_subset (List.filter_sublist.nodup wn)
    intro y hy
    obtain ⟨yw,ne,c⟩ := mem_hit.mp hy
    obtain ⟨yv,yr,f⟩ := (nbr_mem G.good).mp yw
    by_cases h : G.Meets y i
    · exact List.mem_append.mpr (Or.inl (mem_hit.mpr ⟨G.inRichSet.mpr ⟨yv,h⟩,ne,c⟩))
    have yl := G.inLowSet.mpr ⟨yv,show G.d y i ≤ 14 by unfold Meets at h;omega⟩
    exact List.mem_append.mpr (Or.inr (mem_hit.mpr ⟨mem_hit.mpr ⟨yl,Ne.symm yr,f⟩,ne,c⟩))
  rw [List.length_append,hit_len,hit_len,hit_len] at b
  have t := few x xl
  change G.d r j ≤ deg G.E T i x + 13
  omega

/-- Each colour j other than i accounts for a gap of twice the excess
of d_j(r) over 14. When d_j(r) is 16, use noBox in its neighbourhood. -/
theorem sliceGap (few : G.FewContacts i 2) (ip : i ∈ G.P) (jp : j ∈ G.P)
    (ij : i ≠ j) (rv : r ∈ G.V) (nd : A.Nodup) (al : A ⊆ G.lowSet i)
    (cl : Clean G.E A i) (pos : 0 < deg G.E A j r) :
    deg G.E A j r + 2 * G.d r j ≤ deg G.E (G.lowSet i) j r + 28 := by
  by_cases small : G.d r j ≤ 14
  · have h := monoDegree G.E j r nd al
    omega
  let U := hit G.E j r A
  let T := hit G.E j r (G.lowSet i)
  have ud : U.Nodup := List.filter_sublist.nodup nd
  have td : T.Nodup := List.filter_sublist.nodup (G.lowNodup i)
  have ul : U.length = deg G.E A j r := hit_len
  have tl : T.length = deg G.E (G.lowSet i) j r := hit_len
  have ut : U ⊆ T := by
    intro y hy
    obtain ⟨ya,ne,e⟩ := mem_hit.mp hy
    exact mem_hit.mpr ⟨al ya,ne,e⟩
  have uc : Clean G.E U i :=
    fun u hu v hv => cl u (mem_hit.mp hu).1 v (mem_hit.mp hv).1
  have minD (x) (hx : x ∈ T) : G.d r j ≤ deg G.E T i x + 13 :=
    G.sliceMin few ip jp ij rv hx
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < U.length)
  have edge := minD x (ut hx)
  have gap := independentGap td ud ut uc hx
  have cap := G.cap rv jp
  by_cases h : G.d r j = 15
  · omega
  have g := G.good.neighbors rv j
  have p : (G.P.erase j).length = 3 := by rw [List.length_erase_of_mem jp,G.p]
  have n : (G.N r j).length = 16 := by
    have t : G.d r j = (G.N r j).length := degree_list G.good j r rv
    omega
  have ts : T ⊆ G.N r j := by
    intro y hy
    obtain ⟨yl,ne,e⟩ := mem_hit.mp hy
    exact (nbr_mem G.good).mpr ⟨G.lowSub i yl,Ne.symm ne,e⟩
  have high (x) (hx : x ∈ T) : 3 ≤ deg G.E T i x := by
    have := minD x hx
    omega
  have color := (List.mem_erase_of_ne ij).mpr ip
  by_cases big : 3 ≤ U.length
  · have v := strictGap g p n color td ts high ud big ut uc
    omega
  have v := minThree g p n color td ts (List.length_pos_iff_exists_mem.mpr ⟨x,ut hx⟩) high
  omega

/-- The low side has at least 28 vertices. No catalogue of three-colourings is used. -/
theorem lowTwentyEight (ip : i ∈ G.P) (few : G.FewContacts i 2)
    (pos : 0 < (G.lowSet i).length) : 28 ≤ (G.lowSet i).length := by
  let L := G.lowSet i
  obtain ⟨x,hx,maxD⟩ := peak (deg G.E L i) pos
  let A := hit G.E i x L
  have nd : A.Nodup := List.filter_sublist.nodup (G.lowNodup i)
  have al : A ⊆ L := List.filter_sublist.subset
  have av := al.trans (G.lowSub i)
  have m : A.length = deg G.E L i x := hit_len
  have cl : Clean G.E A i := inStar G.good (G.lowSub i hx) av (fun _ h => (mem_hit.mp h).2)
  have q : (G.P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,G.p]
  have big : 8 ≤ A.length := by
    have t : 10 ≤ deg G.E L i x + 2 := G.minLow few ip hx
    omega
  obtain ⟨r,ra,seen⟩ := allColours (trim G.good nd (fun _ h => av h) cl) q big
  have rl := al ra
  have rv := av ra
  have gap : total (G.P.erase i) (fun j => deg G.E A j r + 2*G.d r j) ≤
      total (G.P.erase i) (fun j => deg G.E L j r + 28) := by
    apply total_le
    intro j h
    obtain ⟨y,ya,ne,e⟩ := seen j h
    have ij : i ≠ j := fun f => G.good.colors.not_mem_erase (f.symm ▸ h)
    apply G.sliceGap few ip (List.mem_of_mem_erase h) ij rv nd al cl
    rw [← hit_len]
    exact List.length_pos_iff_exists_mem.mpr ⟨y,mem_hit.mpr ⟨ya,ne,e⟩⟩
  rw [total_add,total_mul,total_add,total_const,q] at gap
  have s := G.sum rv
  have a := sum_degrees (trim G.good nd (fun _ h => av h) cl) r ra
  have l := sum_degrees (restrictGood G.good (G.lowNodup i) (G.lowSub i)) r rl
  rw [total_erase ip] at s l
  have maxR : deg G.E L i r ≤ deg G.E L i x := maxD r rl
  have low : G.d r i ≤ deg G.E L i r + 2 := G.lowBound few rl
  change 28 ≤ L.length
  change deg G.E L i r + total (G.P.erase i) (fun j => deg G.E L j r) = L.length - 1 at l
  omega

theorem tripleTen (ip : i ∈ G.P) (lo : 10 ≤ (G.richSet i).length)
    (hi : (G.richSet i).length ≤ 58) :
    ∃ r ∈ G.lowSet i, 3 ≤ deg G.E (G.richSet i) i r := by
  apply Classical.byContradiction
  intro bad
  have few : G.FewContacts i 2 := by
    intro r hr
    have t : ¬3 ≤ deg G.E (G.richSet i) i r := fun h => bad ⟨r,hr,h⟩
    omega
  by_cases short : (G.richSet i).length ≤ 31
  · exact G.hitMiddle ip lo short few
  have sz := G.sizeSplit i
  have n := G.lowTwentyEight ip few (by omega)
  omega
end Schur.F59
namespace Schur.F59
open Reach DoubleHit
variable (G : F59)
end Schur.F59
namespace Schur
end Schur
end

/- Exceptions -/
section
namespace Schur.F59
open Reach DoubleHit
variable (G : F59) {i j r v : Nat}

def exc (i x : Nat) := min 1 (G.score (G.P.erase i) x)
def exceptionCount (i : Nat) := total G.V (G.exc i)
def charges (j x : Nat) := if G.Meets x j then 2 else deg G.E (G.richSet j) j x

theorem excLe (i x) : G.exc i x ≤ 1 := Nat.min_le_left _ _
theorem excScore (i x) : G.exc i x ≤ G.score (G.P.erase i) x := Nat.min_le_right _ _
theorem excTotal (i) : G.exceptionCount i ≤ total (G.P.erase i) G.num := by
  rw [← G.sumScore]
  exact total_le fun v _ => G.excScore i v

theorem zeroExc (ip : i ∈ G.P) (vv : v ∈ G.V) (e : G.exc i v = 0) : G.Solo v i := by
  apply G.oneHigh vv ip
  intro j jp ji m
  have h := G.scoreHigh ((List.mem_erase_of_ne ji).mpr jp) m
  unfold exc at e
  omega

theorem soloCommon (ip : i ∈ G.P) (hi : G.Common i) (vv : v ∈ G.V)
    (only : G.One v) : G.Solo v i := by
  obtain ⟨j,jp,h⟩ := only
  by_cases e : i = j
  · exact e.symm ▸ h
  have t := h.2 i ip e
  have b : 15 ≤ G.d v i := hi v vv
  omega

theorem oneExc (ip : i ∈ G.P) (vv : v ∈ G.V) (non : ¬G.One v) : G.exc i v = 1 := by
  obtain ⟨j,jp,ji,m⟩ := G.someOther vv non ip
  have h := G.scoreHigh ((List.mem_erase_of_ne ji).mpr jp) m
  exact Nat.min_eq_left h

theorem chargeSum (j) :
    total G.V (G.charges j) =
      G.num j * 2 + total (G.richSet j) (deg G.E (G.lowSet j) j) := by
  have e : total (G.richSet j) (G.charges j) + total (G.lowSet j) (G.charges j) =
      total G.V (G.charges j) :=
    splitSum G.V (fun v => decide (G.Meets v j)) (G.charges j)
  have h : total (G.richSet j) (G.charges j) = total (G.richSet j) (fun _ => 2) :=
    total_eq fun _ hx => ite_eq_left (G.inRichSet.mp hx).2
  have l : total (G.lowSet j) (G.charges j) =
      total (G.lowSet j) (deg G.E (G.richSet j) j) :=
    total_eq fun x hx => ite_eq_right (show ¬G.Meets x j by
      have := (G.inLowSet.mp hx).2;unfold Meets;omega)
  rw [← e,h,l,total_const,G.numRich,cross_sum G.good (G.richSub j) (G.lowSub j)]

theorem chargeLower (pos : 0 < G.num j) :
    ∃ d ≤ G.num j, G.num j * 17 ≤ 2 * (G.num j - d) * d + total G.V (G.charges j) := by
  obtain ⟨d,dh,m⟩ := mantel G.good (G.richSub j) (G.richNodup j) (by rw [G.numRich];exact pos) j
  have sum : total (G.richSet j) (fun _ => 15) ≤ total (G.richSet j) (fun x =>
      deg G.E (G.richSet j) j x + deg G.E (G.lowSet j) j x) := by
    apply total_le
    intro x hx
    rw [G.richSplit j]
    exact (G.inRichSet.mp hx).2
  rw [total_const,total_add,G.numRich] at sum
  rw [G.numRich] at dh m
  refine ⟨d,dh,?_⟩
  rw [G.chargeSum]
  omega
end Schur.F59
namespace Schur.F59
open Reach DoubleHit
variable (G : F59) {i j x v : Nat}
end Schur.F59
namespace Schur.F59
open Reach DoubleHit
variable (G : F59) {i j r x : Nat}

theorem excCommon (ip : i ∈ G.P) (vv : x ∈ G.V) : G.exc i x = 0 ↔ G.Solo x i := by
  refine ⟨G.zeroExc ip vv,?_⟩
  intro h
  have low (c) (hc : c ∈ G.P.erase i) : G.flag x c = 0 := by
    have ne : c ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ hc)
    have u := h.2 c (List.mem_of_mem_erase hc) ne
    simp [flag,u]
  have e : G.score (G.P.erase i) x = total (G.P.erase i) (fun _ => 0) := total_eq low
  simp [exc,e]

theorem exceptionSum (i) :
    total G.V (fun v => total (G.N v i) (G.exc i)) ≤ 16 * G.exceptionCount i := by
  have h : total G.V (fun v => total (G.N v i) (G.exc i)) =
      total G.V (fun v => total G.V (fun x => bit G.E i v x * G.exc i x)) :=
    total_eq fun v vv => Charge.weighted G.good vv i (G.exc i)
  rw [h,swap_sum]
  unfold exceptionCount
  rw [← total_mul]
  apply total_le
  intro x xv
  have q : total G.V (fun v => bit G.E i v x * G.exc i x) =
      G.exc i x * G.d x i := by
    unfold d deg
    rw [← total_mul]
    exact total_eq fun v vv => by rw [bit_symm G.good i v vv x xv,Nat.mul_comm]
  rw [q,Nat.mul_comm]
  have cap : G.d x i ≤ 16 := by
    by_cases jp : i ∈ G.P
    · exact G.cap xv jp
    have e : G.d x i = total G.V (fun _ => 0) := by
      apply total_eq
      intro y yv
      unfold bit
      split
      · rename_i a; exact (jp (a.2 ▸ G.good.uses x xv y yv a.1)).elim
      rfl
    simp [e]
  exact Nat.mul_le_mul_right _ cap

def acrossI (i j r : Nat) := total (G.N r i) (fun x => deg G.E (G.N r j) i x)

theorem longRows (ip : i ∈ G.P) (hi : G.Common i) (rv : r ∈ G.V)
    (solo : G.Solo r i) (few : total (G.N r i) (G.exc i) ≤ 5) :
    ∃ j ∈ G.P.erase i, 79 ≤ G.acrossI i j r := by
  let X := G.N r i
  let K := G.P.erase i
  have xl : X.length = 16 := (degree_list G.good i r rv).symm.trans solo.1
  have p : K.length = 3 := by unfold K;rw [List.length_erase_of_mem ip,G.p]
  have one (x) (hx : x ∈ X) :
      15 ≤ total K (fun j => deg G.E (G.N r j) i x) + G.exc i x := by
    have xv := ((nbr_mem G.good).mp hx).1
    have n : (G.N x i).length = G.d x i := (degree_list G.good i x xv).symm
    have q : total K (fun j => deg G.E (G.N r j) i x) =
        total K (fun j => deg G.E (G.N x i) j r) :=
      total_eq fun j _ => Charge.interchange G.good rv xv j i
    have s : total K (fun j => deg G.E (G.N x i) j r) = (G.N x i).length - 1 :=
      sum_degrees (G.good.neighbors xv i) r (G.rev rv hx)
    rw [q,s,n]
    have low : 15 ≤ G.d x i := hi x xv
    by_cases e : G.exc i x = 0
    · rw [(G.zeroExc ip xv e).1];omega
    omega
  have a : total X (fun _ => 15) ≤
      total X (fun x => total K (fun j => deg G.E (G.N r j) i x) + G.exc i x) := total_le one
  rw [total_const,xl,total_add,swap_sum] at a
  apply Classical.byContradiction
  intro bad
  have u : total K (fun j => total X (fun x => deg G.E (G.N r j) i x)) ≤
      total K (fun _ => 78) := by
    apply total_le
    intro j jk
    have b : ¬79 ≤ total X (fun x => deg G.E (G.N r j) i x) := fun v => bad ⟨j,jk,v⟩
    omega
  rw [total_const,p] at u
  change total X (G.exc i) ≤ 5 at few
  omega
end Schur.F59
namespace Schur
end Schur
end

/- ShortRow -/
section
namespace Schur.F59
open Reach DoubleHit

theorem dropOneOfSixteen {L : List Nat} {f e : Nat → Nat} (size : L.length = 16)
    (top : ∀ x ∈ L, f x ≤ 5) (amount : 79 ≤ total L f)
    (long : ∀ x ∈ L, e x = 0 → f x = 5) (few : total L e ≤ 5) :
    ∃ h ∈ L, total (L.erase h) e ≤ 4 ∧ ∀ x ∈ L.erase h, f x = 5 := by
  by_cases all : ∀ x ∈ L, f x = 5
  · obtain ⟨h,hl,maximal⟩ := peak (H:=L) e (by omega)
    refine ⟨h,hl,?_,fun x hx => all x (List.mem_of_mem_erase hx)⟩
    have t := total_le (g:=fun _ => e h) maximal
    rw [total_const,size] at t
    rw [total_erase hl] at few t
    omega
  have short : ∃ h ∈ L, f h ≠ 5 := by
    apply Classical.byContradiction
    intro no
    exact all (fun h hl => Classical.byContradiction (fun a => no ⟨h,hl,a⟩))
  obtain ⟨h,hl,hf⟩ := short
  have cap := top h hl
  have pos : e h ≠ 0 := fun z => hf (long h hl z)
  rw [total_erase hl] at few amount
  refine ⟨h,hl,by omega,?_⟩
  intro x hx
  have xl := List.mem_of_mem_erase hx
  have cx := top x xl
  have b : total ((L.erase h).erase x) f ≤ total ((L.erase h).erase x) (fun _ => 5) :=
    total_le fun u hu => top u (List.mem_of_mem_erase (List.mem_of_mem_erase hu))
  rw [total_const,List.length_erase_of_mem hx,List.length_erase_of_mem hl,size] at b
  rw [total_erase hx] at amount
  omega
variable (G : F59) {i j r : Nat}
end Schur.F59
namespace Schur
end Schur
end

/- Shield -/
section
namespace Schur.F59
variable (G : F59) {r v s x i j k : Nat}

def Buffered : Prop := ∀ s ∈ G.V, ∀ i ∈ G.P, G.Meets s i →
    ∀ r ∈ G.N s i, ¬G.One r → G.Meets r i
def Active (i : Nat) : Prop := ∃ v ∈ G.V, G.d v i = 16

theorem bufferedOfCuts (full : G.NeighboursHigh)
    (xr : ¬G.CrossAt 15 G.Rich) (xb : ¬G.CrossAt 15 G.Flat) : G.Buffered := by
  intro s sv i ip hi r rn b
  by_cases a : G.d s i = 16
  · exact full s sv i ip a r rn
  have t := G.cap sv ip
  have e : G.d s i = 15 := by unfold Meets at hi;omega
  apply Classical.byContradiction
  intro low
  have lo : G.d r i ≤ 14 := by unfold Meets at low;omega
  rcases G.threeTypes ((nbr_mem G.good).mp rn).1 with h|h|h
  · exact b h
  · exact xr ⟨s,sv,i,ip,e,r,rn,lo,h⟩
  exact xb ⟨s,sv,i,ip,e,r,rn,lo,h⟩

theorem bReceives (full : G.NeighboursHigh) (buf : G.Buffered)
    (ip : i ∈ G.P) (active : G.Active i) (rv : r ∈ G.V) (b : ¬G.One r) : G.Meets r i := by
  obtain ⟨v,vv,h⟩ := active
  by_cases rn : r ∈ G.N v i
  · exact full v vv i ip h r rn
  obtain ⟨x,hx,c⟩ := saturation G.good G.p vv ip rv h rn
  have ne : r ≠ x := fun w => rn (w.symm ▸ hx)
  exact buf x ((nbr_mem G.good).mp hx).1 i ip (full v vv i ip h x hx)
    r ((nbr_mem G.good).mpr ⟨rv,ne,c⟩) b

theorem notOne15 (ip : i ∈ G.P) (e : G.d s i = 15) : ¬G.One s := by
  rintro ⟨j,_,m,n⟩
  by_cases h : i = j
  · subst j;omega
  have := n i ip h
  omega

/-- The 15-source has a second high colour, namely the receiver's
unique high colour. Every common point of the two displayed groups
has the receiver's high colour; it is either solo or high in both. -/
theorem atFifteen (full : G.NeighboursHigh) (buf : G.Buffered)
    (sv : s ∈ G.V) (ip : i ∈ G.P) (e : G.d s i = 15) (rn : r ∈ G.N s i)
    (jp : j ∈ G.P) (solo : G.Solo r j) :
    G.Meets s j ∧ ∀ x ∈ G.N r j, x ∈ G.N s i →
      G.Meets x j ∧ (G.Solo x j ∨ G.Meets x i) := by
  have rv := ((nbr_mem G.good).mp rn).1
  refine ⟨G.bReceives full buf jp ⟨r,rv,solo.1⟩ sv (G.notOne15 ip e),?_⟩
  intro x xr xs
  have hj := full r rv j jp solo.1 x xr
  refine ⟨hj,?_⟩
  by_cases b : G.One x
  · obtain ⟨k,kp,sk⟩ := b
    by_cases eq : j = k
    · subst k;exact Or.inl sk
    have z := sk.2 j jp eq
    unfold Meets at hj
    omega
  exact Or.inr (buf s sv i ip (by unfold Meets;omega) x xs b)
end Schur.F59
namespace Schur.F59
variable (G : F59) {i j k : Nat}

theorem soloWhenThree (full : G.NeighboursHigh) (buf : G.Buffered)
    (nm : NoMark 59 16) (ip : i ∈ G.P) (jp : j ∈ G.P) (kp : k ∈ G.P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (aj : G.Active j) (ak : G.Active k)
    {v : Nat} (vv : v ∈ G.V) (fv : G.d v i = 16) :
    ∀ x ∈ G.N v i, G.Solo x i := by
  intro x hx
  have xv := ((nbr_mem G.good).mp hx).1
  have hi := full v vv i ip fv x hx
  have h : G.One x := by
    apply Classical.byContradiction
    intro b
    exact nm G.good G.p G.n v vv i ip (Nat.le_of_eq fv.symm) x hx
      ⟨j,jp,k,kp,ij,ik,jk,G.bReceives full buf jp aj xv b,G.bReceives full buf kp ak xv b⟩
  obtain ⟨u,_,a⟩ := h
  by_cases e : i = u
  · subst u;exact a
  have := a.2 i ip e
  unfold Meets at hi
  omega

def sixteens (i v : Nat) := if G.d v i = 16 then 1 else 0

theorem countWhenThree (full : G.NeighboursHigh) (buf : G.Buffered)
    (nm : NoMark 59 16) (ip : i ∈ G.P) (jp : j ∈ G.P) (kp : k ∈ G.P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ai : G.Active i) (aj : G.Active j) (ak : G.Active k) :
    32 ≤ total G.V (G.sixteens i) := by
  obtain ⟨v,vv,fv⟩ := ai
  have only := fun {z} (zv : z ∈ G.V) (f : G.d z i = 16) =>
    G.soloWhenThree full buf nm ip jp kp ij ik jk aj ak zv f
  obtain ⟨x,hx⟩ := G.pick vv (i:=i) (by omega)
  have xv := ((nbr_mem G.good).mp hx).1
  have fx := (only vv fv x hx).1
  have b := G.edgeBound (f:=G.sixteens i) vv hx
    (fun y hy => by simp [sixteens,(only vv fv y hy).1])
    (fun y hy => by simp [sixteens,(only xv fx y hy).1])
  omega

/-- The two counts are made separately and are disjoint: the
neighbours counted above are solo, even if another vertex were double. -/
theorem noThreeActive (full : G.NeighboursHigh) (buf : G.Buffered)
    (nm : NoMark 59 16) (ip : i ∈ G.P) (jp : j ∈ G.P) (kp : k ∈ G.P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ai : G.Active i) (aj : G.Active j) (ak : G.Active k) : False := by
  have a := G.countWhenThree full buf nm ip jp kp ij ik jk ai aj ak
  have b := G.countWhenThree full buf nm jp ip kp (Ne.symm ij) jk ik aj ai ak
  have dis : total G.V (fun v => G.sixteens i v + G.sixteens j v) ≤ total G.V (fun _ => 1) := by
    apply total_le
    intro v vv
    have ne : G.d v i = 16 → G.d v j = 16 → False := by
      intro fi fj
      obtain ⟨x,hx⟩ := G.pick vv (i:=i) (by omega)
      have xv := ((nbr_mem G.good).mp hx).1
      have fx := (G.soloWhenThree full buf nm ip jp kp ij ik jk aj ak vv fi x hx).1
      have si := G.soloWhenThree full buf nm ip jp kp ij ik jk aj ak xv fx v (G.rev vv hx)
      have := si.2 j jp (Ne.symm ij)
      omega
    unfold sixteens
    split
    · rename_i fi
      rw [ite_eq_right (ne fi)]
      decide
    split <;> omega
  rw [total_add,total_const,G.n] at dis
  omega

theorem existsActive (buf : G.Buffered) :
    ∃ i ∈ G.P, G.Active i := by
  apply Classical.byContradiction
  intro none
  have b : ∀ r ∈ G.V, ¬G.One r := by
    rintro r rv ⟨i,ip,h⟩
    exact none ⟨i,ip,r,rv,h.1⟩
  obtain ⟨v,vv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < G.V.length by rw [G.n];decide)
  obtain ⟨i,ip,mi⟩ := G.findHigh vv
  have c : ClosedHigh G.E G.V i := fun s sv hs r rn =>
    buf s sv i ip hs r rn (b r ((nbr_mem G.good).mp rn).1)
  exact none ⟨i,ip,G.fullSome ip
    (closedUniform G.good G.p (by rw [G.n];decide) ip c vv mi)⟩

theorem twoActiveOfNoncommon (full : G.NeighboursHigh) (buf : G.Buffered)
    (ip : i ∈ G.P) (a : G.Active i) (nc : ¬G.Common i) :
    ∃ j ∈ G.P, i ≠ j ∧ ∃ v ∈ G.V, G.Solo v j := by
  apply Classical.byContradiction
  intro bad
  apply nc
  intro v vv
  by_cases b : G.One v
  · obtain ⟨j,jp,h⟩ := b
    by_cases e : i = j
    · subst j;unfold Meets;rw [h.1];decide
    exact (bad ⟨j,jp,e,v,vv,h⟩).elim
  exact G.bReceives full buf ip a vv b

def Fork : Prop := ∃ i ∈ G.P, ∃ j ∈ G.P, i ≠ j ∧ G.Active i ∧ G.Active j ∧
    (∀ v ∈ G.V, G.Solo v i ∨ G.Solo v j ∨ (G.Meets v i ∧ G.Meets v j)) ∧
    (∃ r ∈ G.V, G.Solo r i) ∧ (∃ s ∈ G.V, G.Solo s j)

theorem commonOrFork (full : G.NeighboursHigh) (buf : G.Buffered) (nm : NoMark 59 16) :
    (∃ i ∈ G.P, G.Common i) ∨ G.Fork := by
  by_cases yes : ∃ i ∈ G.P, G.Common i
  · exact Or.inl yes
  obtain ⟨i,ip,ai⟩ := G.existsActive buf
  obtain ⟨j,jp,ij,v,vv,h⟩ := G.twoActiveOfNoncommon full buf ip ai (fun c => yes ⟨i,ip,c⟩)
  have aj : G.Active j := ⟨v,vv,h.1⟩
  have either : ∀ k ∈ G.P, G.Active k → i = k ∨ j = k := by
    intro k kp ak
    by_cases e : i = k
    · exact Or.inl e
    exact Or.inr (Classical.byContradiction (fun ne =>
      G.noThreeActive full buf nm ip jp kp ij e ne ai aj ak))
  obtain ⟨k,kp,jk,r,rv,g⟩ := G.twoActiveOfNoncommon full buf jp aj (fun c => yes ⟨j,jp,c⟩)
  have ik : i = k := (either k kp ⟨r,rv,g.1⟩).resolve_right jk
  refine Or.inr ⟨i,ip,j,jp,ij,ai,aj,?_,⟨r,rv,ik.symm ▸ g⟩,v,vv,h⟩
  intro x xv
  by_cases b : G.One x
  · obtain ⟨u,up,t⟩ := b
    rcases either u up ⟨x,xv,t.1⟩ with e|e
    · subst u;exact Or.inl t
    subst u;exact Or.inr (Or.inl t)
  exact Or.inr (Or.inr ⟨G.bReceives full buf ip ai xv b,G.bReceives full buf jp aj xv b⟩)
end Schur.F59
namespace Schur
end Schur
end

/- BCounts -/
section
namespace Schur.F59
open DoubleHit Reach
variable (G : F59) {i j v : Nat}

def ThreeSolo : Prop := ∃ i ∈ G.P, ∃ r ∈ G.lowSet i,
  G.One r ∧ 3 ≤ deg G.E (G.richSet i) i r

theorem noBHits (buf : G.Buffered) (jp : j ∈ G.P)
    (vl : v ∈ G.lowSet j) (b : ¬G.One v) : deg G.E (G.richSet j) j v = 0 := by
  obtain ⟨vv,low⟩ := G.inLowSet.mp vl
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx,ne,c⟩ := deg_pos (Nat.pos_of_ne_zero bad)
  obtain ⟨xv,hi⟩ := G.inRichSet.mp hx
  have e : v ∈ G.N x j := (nbr_mem G.good).mpr
    ⟨vv,ne,(G.good.symm x xv v vv).trans c⟩
  have := buf x xv j jp hi v e b
  unfold Meets at this
  omega

theorem atMostTwo (buf : G.Buffered) (few : ¬G.ThreeSolo) (jp : j ∈ G.P) :
    G.FewContacts j 2 := by
  intro v vl
  by_cases a : G.One v
  · have u : ¬ 3 ≤ deg G.E (G.richSet j) j v := fun h => few ⟨j,jp,v,vl,a,h⟩
    omega
  rw [G.noBHits buf jp vl a]
  decide

theorem fewNine (buf : G.Buffered) (few : ¬G.ThreeSolo)
    (jp : j ∈ G.P) (n : ¬G.Common j) : G.num j ≤ 9 := by
  rw [← G.numRich]
  have s := G.sizeSplit j
  have t := G.lowPos n
  apply Classical.byContradiction
  intro bad
  obtain ⟨v,vl,h⟩ := G.tripleTen jp (by omega) (by omega)
  have z := G.atMostTwo buf few jp v vl
  omega

theorem sharedOfFew (buf : G.Buffered) (few : ¬G.ThreeSolo) :
    ∃ i ∈ G.P, G.Common i := by
  by_cases b : ∃ j ∈ G.P, G.Common j
  · exact b
  have u := total_le (L:=G.P) (f:=G.num) (g:=fun _ => 9)
    (fun j jp => G.fewNine buf few jp (fun h => b ⟨j,jp,h⟩))
  have z : ∀ r ∈ G.V, 1 ≤ G.score G.P r := by
    intro r rv
    obtain ⟨j,jp,h⟩ := G.findHigh rv
    exact G.scoreHigh jp h
  have l := total_le (f:=fun _ => 1) z
  rw [total_const,G.p] at u
  rw [total_const,G.n,G.sumScore] at l
  omega

theorem populationCost (buf : G.Buffered) (few : ¬G.ThreeSolo) (ip : i ∈ G.P)
    (hi : G.Common i) (jk : j ∈ G.P.erase i) :
    total G.V (G.charges j) + 2*G.exceptionCount i ≤ 118 + 2*G.num j := by
  have jp := List.mem_of_mem_erase jk
  have upper : total G.V (fun v => G.charges j v + 2*G.exc i v) ≤
      total G.V (fun v => 2 + 2*G.flag v j) := by
    apply total_le
    intro v vv
    have cap := G.excLe i v
    unfold charges flag
    by_cases h : G.Meets v j
    · rw [ite_eq_left h,ite_eq_left (show 15 ≤ G.d v j from h)]
      omega
    rw [ite_eq_right h]
    have vl := G.inLowSet.mpr ⟨vv,show G.d v j ≤ 14 by unfold Meets at h;omega⟩
    by_cases one : G.One v
    · have lo := G.atMostTwo buf few jp v vl
      have e := (G.excCommon ip vv).mpr (G.soloCommon ip hi vv one)
      omega
    rw [G.noBHits buf jp vl one]
    omega
  rw [total_add,total_add,total_const,total_mul,total_mul,G.n] at upper
  unfold exceptionCount num
  exact upper

theorem sizeLimits (pair : HighPairForbidden) (buf : G.Buffered) (few : ¬G.ThreeSolo)
    (ip : i ∈ G.P) (hi : G.Common i) :
    G.exceptionCount i ≤ 18 ∧
    (17 ≤ G.exceptionCount i → ∀ j ∈ G.P.erase i, G.num j ≤ 7) := by
  have sz : (G.P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,G.p]
  obtain ⟨a,ak,big⟩ := peak (H:=G.P.erase i) G.num (by omega)
  have ap := List.mem_of_mem_erase ak
  have ai : a ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ ak)
  have nine : G.num a ≤ 9 := by
    apply G.fewNine buf few ap
    intro b
    have par := commonEven pair G.good G.p ip ap (Ne.symm ai) (fun v vv => ⟨hi v vv,b v vv⟩)
    rw [G.n] at par
    contradiction
  have bd : total (G.P.erase i) G.num ≤ total (G.P.erase i) (fun _ => G.num a) := total_le big
  rw [total_const,sz] at bd
  have e := G.excTotal i
  by_cases b : 17 ≤ G.exceptionCount i
  · have u := G.populationCost buf few ip hi ak
    obtain ⟨d,dh,m⟩ := G.chargeLower (by omega : 0 < G.num a)
    have costs : ∀ x y : Fin 10, y.val ≤ x.val →
        (7 ≤ x.val → 81+2*(x.val-y.val)*y.val ≤ x.val*15) ∧
        (8 ≤ x.val → 88+2*(x.val-y.val)*y.val ≤ x.val*15) := by decide
    have s : (7 ≤ G.num a → 81+2*(G.num a-d)*d ≤ G.num a*15) ∧
        (8 ≤ G.num a → 88+2*(G.num a-d)*d ≤ G.num a*15) :=
      costs ⟨G.num a,by omega⟩ ⟨d,by omega⟩ dh
    have seven : G.num a ≤ 7 := by
      apply Classical.byContradiction; intro h
      have := s.2 (by omega)
      omega
    refine ⟨?_,fun _ j jk => Nat.le_trans (big j jk) seven⟩
    by_cases t : 7 ≤ G.num a
    · have := s.1 t;omega
    omega
  exact ⟨by omega,fun h => (b h).elim⟩
end Schur.F59
end

/- PairPrice -/
section
namespace Schur.Price
open Reach DoubleHit TwoAcross
variable {E : Edges} {V P A B C L : List Nat} {c i j k x y z : Nat}

def wt (n a : Nat) := if n=17 ∨ a≤4 then 1 else if a=5 then 2 else 3
def cost (n a : Nat) :=
  if n=17 then a-2 else (3*a-11) + (if a≥6 then 1 else 0)

theorem pairFactor (n a b : Nat) (range : n = 17 ∨ n = 18)
    (ha : n ≤ a+14 ∧ a ≤ 7) (hb : n ≤ b+14 ∧ b ≤ 7) :
    a * wt n a + b * wt n b ≤ a*b := by
  have table : ∀ d : Fin 2, ∀ r s : Fin 8,
      d.val+17 ≤ r.val+14 → d.val+17 ≤ s.val+14 →
      r.val * wt (d.val+17) r.val + s.val * wt (d.val+17) s.val ≤ r.val*s.val := by decide
  have p : n-17+17=n := by omega
  have v := table ⟨n-17,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩
  simp only [p] at v
  exact v ha.1 hb.1

theorem chargePair (n a b t u q : Nat) (range : n = 17 ∨ n = 18)
    (ha : n ≤ a+14 ∧ a ≤ 7) (hb : n ≤ b+14 ∧ b ≤ 7)
    (hp : b*t ≤ q) (hq : a*u ≤ q) :
    wt n a*t + wt n b*u ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<a by omega) (show 0<b by omega))
  calc
    a*b*(wt n a*t + wt n b*u) = (a*wt n a)*(b*t) + (b*wt n b)*(a*u) := by
      simp only [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
    _ ≤ (a*wt n a)*q + (b*wt n b)*q :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)
    _ = (a*wt n a + b*wt n b)*q := (Nat.add_mul _ _ _).symm
    _ ≤ a*b*q := Nat.mul_le_mul_right _ (pairFactor n a b range ha hb)

theorem priceTag (n a m t e : Nat) (_range : n=17 ∨ n=18) (size : n ≤ a+14 ∧ a≤7)
    (rem : a ≤ m+t) (small : m≤5) (three : m=3 → 2≤e)
    (four : m=4 → 4≤e) (five : m=5 → 10≤e) :
    2*cost n a ≤ e+2*(wt n a*t) := by
  unfold cost wt
  by_cases z : n=17
  · simp only [z,ite_true,true_or];omega
  simp only [z,ite_false,false_or]
  split <;> split <;> try split
  all_goals omega

theorem twoLower (g : Good E L P) (p : P.length=2) (cp : c ∈ P) :
    L.length ≤ 5 ∧
    (L.length = 3 → 2 ≤ total L (deg E L c)) ∧
    (L.length = 4 → 4 ≤ total L (deg E L c)) ∧
    (L.length = 5 → 10 ≤ total L (deg E L c)) := by
  have upper := (show Bound 2 5 from step (step zero)) g p
  have minD : total L (fun _ => L.length-3) ≤ total L (deg E L c) := by
    apply total_le
    intro u hu
    have sum := sum_degrees g u hu
    rw [total_erase cp] at sum
    have b : total (P.erase c) (fun j => deg E L j u) ≤ total (P.erase c) (fun _ => 2) := by
      apply total_le
      intro j hj
      have jp := List.mem_of_mem_erase hj
      rw [degree_list g j u hu]
      exact (show Bound 1 2 from step zero) (g.neighbors hu j)
        (by rw [List.length_erase_of_mem jp,p])
    rw [total_const,List.length_erase_of_mem cp,p] at b
    omega
  rw [total_const] at minD
  refine ⟨upper,?_,fun e => ?_,fun e => ?_⟩
  · intro len
    obtain ⟨t,ht⟩ := handshake (X:=L) (a:=bit E c) (bit_symm g c) (fun _ _ => by simp [bit])
    change total L (deg E L c) = 2*t at ht
    apply Classical.byContradiction
    intro bad
    have clean : Clean E L c := by
      intro u hu v hv ne eq
      have z := total_erase hu (deg E L c)
      have edge := total_erase hv (bit E c u)
      change deg E L c u = _ at edge
      have b : bit E c u v = 1 := by simp [bit,ne,eq]
      omega
    have a := (show Bound 1 2 from step zero)
      (trim g g.vertices (fun _ h => h) clean) (by rw [List.length_erase_of_mem cp,p])
    omega
  · rw [e] at minD;omega
  rw [e] at minD;omega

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

def avoidTwo (E : Edges) (c y z : Nat) (A : List Nat) :=
  A.filter fun x => decide (E y x ≠ c ∧ E z x ≠ c)

theorem leftSize (byy : y ∉ A) (bzz : z ∉ A) :
    A.length ≤ (avoidTwo E c y z A).length + (deg E A c y + deg E A c z) := by
  unfold avoidTwo deg
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.mem_cons,not_or] at byy bzz
    have := ih byy.2 bzz.2
    by_cases m : E y a = c <;> by_cases n : E z a = c <;>
      simp [bit,m,n,byy.1,bzz.1] at * <;> omega

theorem groupPrice (g : Good E V P) (p : P.length = 4)
    (cp : c ∈ P) (jp : j ∈ P) (kp : k ∈ P) (cj : c ≠ j) (ck : c ≠ k) (jk : j ≠ k)
    (ad : A.Nodup) (av : A ⊆ V) (yv : y ∈ V) (zv : z ∈ V)
    (ya : y ∉ A) (za : z ∉ A)
    (yb : ∀ u ∈ A, E y u = c ∨ E y u = k) (zb : ∀ u ∈ A, E z u = c ∨ E z u = j)
    {n : Nat} (range : n=17 ∨ n=18) (size : n ≤ A.length+14 ∧ A.length≤7) :
    2*cost n A.length ≤ total A (deg E A c) + 2*(wt n A.length*(deg E A c y + deg E A c z)) := by
  let R := avoidTwo E c y z A
  have rd : R.Nodup := List.filter_sublist.nodup ad
  have ra : R ⊆ A := List.filter_sublist.subset
  have rv : R ⊆ V := fun _ h => av (ra h)
  have lk : Clean E R k := by
    apply inStar g yv rv
    intro u hu
    have a := (List.mem_filter.mp hu).2
    have ne := (of_decide_eq_true a).1
    exact ⟨fun e => ya (e.symm ▸ ra hu),(yb u (ra hu)).resolve_left ne⟩
  have lj : Clean E R j := by
    apply inStar g zv rv
    intro u hu
    have a := (List.mem_filter.mp hu).2
    have ne := (of_decide_eq_true a).2
    exact ⟨fun e => za (e.symm ▸ ra hu),(zb u (ra hu)).resolve_left ne⟩
  have W := trim (trim g rd (fun _ h => rv h) lk) rd (fun _ h => h) lj
  have pp : ((P.erase k).erase j).length = 2 := by
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne jk).mpr jp),List.length_erase_of_mem kp,p]
  have cc : c ∈ (P.erase k).erase j :=
    (List.mem_erase_of_ne cj).mpr ((List.mem_erase_of_ne ck).mpr cp)
  obtain ⟨u,h3,h4,h5⟩ := twoLower W pp cc
  have t := priceTag n A.length R.length (deg E A c y + deg E A c z)
    (total R (deg E R c)) range size (leftSize ya za) u h3 h4 h5
  have b := total_le (L:=R) (f:=deg E R c) (g:=deg E A c)
    (fun x _ => monoDegree E c x rd ra)
  have a := subsetSum rd ra (deg E A c)
  omega
end Schur.Price
end

/- ThreePrices -/
section
namespace Schur.Price
open Reach DoubleHit
variable {E : Edges} {V P A B C : List Nat} {c i j k n : Nat}

theorem minCross (E : Edges) (A : List Nat) (c : Nat) (pos : 0 < B.length) :
    ∃ y ∈ B, B.length * deg E A c y ≤ total B (deg E A c) := by
  obtain ⟨y,hy,m⟩ := peak (fun x => A.length - deg E A c x) pos
  refine ⟨y,hy,?_⟩
  rw [← total_const]
  apply total_le
  intro x hx
  have t := m x hx
  have b (u : Nat) : deg E A c u ≤ A.length := by
    rw [← hit_len]
    exact List.length_filter_le _ _
  have := b y
  have := b x
  omega

def Links (E : Edges) (c k : Nat) (A B : List Nat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ (E x y = c ∨ E x y = k)

theorem Links.flip (g : Good E V P) (av : A ⊆ V) (bv : B ⊆ V)
    (l : Links E c k A B) : Links E c k B A := by
  intro y hy x hx
  rw [g.symm y (bv hy) x (av hx)]
  exact ⟨Ne.symm (l x hx y hy).1,(l x hx y hy).2⟩

theorem Links.out (l : Links E c k A B) {x} (hx : x ∈ A) : x ∉ B :=
  fun h => (l x hx x h).1 rfl

theorem threePrices (g : Good E V P) (p : P.length = 4)
    (cp : c ∈ P) (ip : i ∈ P) (jp : j ∈ P) (kp : k ∈ P)
    (ci : c ≠ i) (cj : c ≠ j) (ck : c ≠ k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ad : A.Nodup) (bd : B.Nodup) (cd : C.Nodup) (av : A ⊆ V) (bv : B ⊆ V) (cv : C ⊆ V)
    (ab : Links E c k A B) (ac : Links E c j A C) (bc : Links E c i B C)
    (range : n=17 ∨ n=18) (sa : n ≤ A.length+14 ∧ A.length≤7)
    (sb : n ≤ B.length+14 ∧ B.length≤7) (sc : n ≤ C.length+14 ∧ C.length≤7) :
    2*(cost n A.length + cost n B.length + cost n C.length) ≤
    total A (deg E A c) + total B (deg E B c) + total C (deg E C c) +
    2*(total A (deg E B c) + total A (deg E C c) + total B (deg E C c)) := by
  have ba := ab.flip g av bv
  have ca := ac.flip g av cv
  have cb := bc.flip g bv cv
  obtain ⟨x,xb,hx⟩ := minCross E A c (by omega : 0 < B.length)
  obtain ⟨y,yc,hy⟩ := minCross E A c (by omega : 0 < C.length)
  obtain ⟨u,ua,hu⟩ := minCross E B c (by omega : 0 < A.length)
  obtain ⟨v,vc,hv⟩ := minCross E B c (by omega : 0 < C.length)
  obtain ⟨w,wa,hw⟩ := minCross E C c (by omega : 0 < A.length)
  obtain ⟨s,sb',hs⟩ := minCross E C c (by omega : 0 < B.length)
  rw [cross_sum g bv av] at hx
  rw [cross_sum g cv av] at hy
  rw [cross_sum g cv bv] at hv
  have p1 := chargePair _ _ _ _ _ _ range sa sb hx hu
  have p2 := chargePair _ _ _ _ _ _ range sa sc hy hw
  have p3 := chargePair _ _ _ _ _ _ range sb sc hv hs
  have a := groupPrice g p cp jp kp cj ck jk ad av (bv xb) (cv yc) (ba.out xb) (ca.out yc)
    (fun t ht => (ba x xb t ht).2) (fun t ht => (ca y yc t ht).2) range sa
  have b := groupPrice g p cp ip kp ci ck ik bd bv (av ua) (cv vc) (ab.out ua) (cb.out vc)
    (fun t ht => (ab u ua t ht).2) (fun t ht => (cb v vc t ht).2) range sb
  have d := groupPrice g p cp ip jp ci cj ij cd cv (av wa) (bv sb') (ac.out wa) (bc.out sb')
    (fun t ht => (ac w wa t ht).2) (fun t ht => (bc s sb' t ht).2) range sc
  rw [Nat.mul_add (wt n A.length)] at a
  rw [Nat.mul_add (wt n B.length)] at b
  rw [Nat.mul_add (wt n C.length)] at d
  omega

theorem priceEnough (n a b c d : Nat) (range : n=17 ∨ n=18)
    (sa : n ≤ a+14 ∧ a≤7) (sb : n ≤ b+14 ∧ b≤7) (sc : n ≤ c+14 ∧ c≤7)
    (size : n=a+b+c+d) :
    16*n < 6*(59-n) + 2*(cost n a + cost n b + cost n c + d*(n-14)) := by
  unfold cost
  rcases range with rfl|rfl
  · simp; omega
  simp
  split <;> split <;> split <;> omega
end Schur.Price
end

/- BClasses -/
section
namespace Schur

theorem filteredTotal (L : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    total (L.filter p) f = total L (fun v => if p v then f v else 0) := by
  induction L with
  | nil => simp
  | cons x L ih => by_cases a : p x <;> simp [a,ih]
namespace F59
open Price Reach DoubleHit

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

theorem Triple.ci (t : G.Triple c i j k) : c ≠ i :=
  fun e => G.good.colors.not_mem_erase (e.symm ▸ t.ip)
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

def exList (c : Nat) := G.V.filter fun v => decide (G.exc c v = 1)
def singleList (c i : Nat) := G.V.filter fun v =>
  decide (G.score (G.P.erase c) v = 1 ∧ G.flag v i = 1)
def moreList (c : Nat) := G.V.filter fun v => decide (2 ≤ G.score (G.P.erase c) v)

theorem flagCap (v i : Nat) : G.flag v i ≤ 1 := by unfold flag; split <;> decide
theorem inEx : v ∈ G.exList c ↔ v ∈ G.V ∧ G.exc c v = 1 := by simp [exList]
theorem inSingle : v ∈ G.singleList c i ↔
    v ∈ G.V ∧ G.score (G.P.erase c) v = 1 ∧ G.flag v i = 1 := by simp [singleList]
theorem inMore : v ∈ G.moreList c ↔
    v ∈ G.V ∧ 2 ≤ G.score (G.P.erase c) v := by simp [moreList]

theorem singleSub (c i) : G.singleList c i ⊆ G.exList c := by
  intro v s
  obtain ⟨vv,p,_⟩ := G.inSingle.mp s
  exact G.inEx.mpr ⟨vv,by simp [exc,p]⟩
theorem moreSub (c) : G.moreList c ⊆ G.exList c := by
  intro v s
  obtain ⟨vv,p⟩ := G.inMore.mp s
  exact G.inEx.mpr ⟨vv,by unfold exc; omega⟩

theorem exWeight (c : Nat) (f : Nat → Nat) :
    total (G.exList c) f = total G.V (fun v => f v * G.exc c v) := by
  rw [exList,filteredTotal]
  apply total_eq
  intro v _
  have a := G.excLe c v
  by_cases z : G.exc c v = 0
  · simp [z]
  simp [show G.exc c v = 1 by omega]

theorem exSize (c) : (G.exList c).length = G.exceptionCount c := by
  simpa [exceptionCount] using G.exWeight c (fun _ => 1)
variable {G}

theorem Triple.scores (t : G.Triple c i j k) (v : Nat) :
    G.score (G.P.erase c) v = G.flag v i + G.flag v j + G.flag v k := t.eq (G.flag v)

theorem Triple.splitSum (t : G.Triple c i j k) (f : Nat → Nat) :
    total (G.exList c) f =
    total (G.singleList c i) f + total (G.singleList c j) f +
    total (G.singleList c k) f + total (G.moreList c) f := by
  unfold exList singleList moreList
  simp only [filteredTotal, ← total_add]
  apply total_eq
  intro v _
  have f1 := G.flagCap v i
  have f2 := G.flagCap v j
  have f3 := G.flagCap v k
  simp only [exc,t.scores,decide_eq_true_eq]
  by_cases a : G.flag v i = 1 <;> by_cases b : G.flag v j = 1 <;>
    by_cases d : G.flag v k = 1
  all_goals
    first | rw [a] | rw [show G.flag v i=0 by omega]
    first | rw [b] | rw [show G.flag v j=0 by omega]
    first | rw [d] | rw [show G.flag v k=0 by omega]
    simp

theorem Triple.splitSize (t : G.Triple c i j k) :
    G.exceptionCount c = (G.singleList c i).length + (G.singleList c j).length +
    (G.singleList c k).length + (G.moreList c).length := by
  simpa [G.exSize] using t.splitSum (fun _ => 1)

theorem Triple.singleBounds (t : G.Triple c i j k)
    (small : ∀ a ∈ G.P.erase c, G.num a ≤ 7) :
    G.exceptionCount c ≤ (G.singleList c i).length + 14 ∧ (G.singleList c i).length ≤ 7 := by
  have ij := small j t.jp
  have ik := small k t.kp
  have ii := small i t.ip
  have a : G.exceptionCount c ≤ total (G.singleList c i) (fun _ => 1) + G.num j + G.num k := by
    unfold singleList num exceptionCount
    rw [filteredTotal,← total_add,← total_add]
    apply total_le
    intro v vv
    have := G.flagCap v i
    simp only [exc,t.scores,decide_eq_true_eq]
    split <;> omega
  have b : total (G.singleList c i) (fun _ => 1) ≤ G.num i := by
    unfold singleList num
    rw [filteredTotal]
    apply total_le
    intro v vv
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [total_const,Nat.mul_one] at a b
  omega
end F59
end Schur
end

/- BLinks -/
section
namespace Schur.F59
open Price Reach DoubleHit
variable (G : F59) {c i j k u v a : Nat}

theorem notSoloEx (cp : c ∈ G.P) (hi : G.Common c)
    (e : u ∈ G.exList c) : ¬G.One u := by
  obtain ⟨uv,exp⟩ := G.inEx.mp e
  intro one
  have h := (G.excCommon cp uv).mpr (G.soloCommon cp hi uv one)
  omega

theorem matchFlag (buf : G.Buffered) (cp : c ∈ G.P) (hi : G.Common c)
    (eu : u ∈ G.exList c) (ev : v ∈ G.exList c) (ne : u ≠ v) (e : G.E u v = a) :
    G.flag u a = G.flag v a := by
  have uv := (G.inEx.mp eu).1
  have vv := (G.inEx.mp ev).1
  have ap := e ▸ G.good.uses u uv v vv ne
  have n : v ∈ G.N u a := (nbr_mem G.good).mpr ⟨vv,Ne.symm ne,e⟩
  have t : G.Meets u a ↔ G.Meets v a :=
    ⟨fun h => buf u uv a ap h v n (G.notSoloEx cp hi ev),
     fun h => buf v vv a ap h u (G.rev uv n) (G.notSoloEx cp hi eu)⟩
  unfold Meets at t
  simp [flag,t]
variable {G}

theorem Triple.singleStatus (t : G.Triple c i j k) (su : u ∈ G.singleList c i) :
    G.flag u i = 1 ∧ G.flag u j = 0 ∧ G.flag u k = 0 := by
  obtain ⟨_,p,a⟩ := G.inSingle.mp su
  rw [t.scores] at p
  omega

theorem Triple.singleLinks (t : G.Triple c i j k) (buf : G.Buffered) (hi : G.Common c) :
    Links G.E c k (G.singleList c i) (G.singleList c j) := by
  intro u su v sv
  obtain ⟨a,b,_⟩ := t.singleStatus su
  obtain ⟨d,_,h⟩ := t.rotate.singleStatus sv
  have ne : u ≠ v := by intro e; subst u;omega
  have l {a} (e : G.E u v = a) := G.matchFlag buf t.cp hi (G.singleSub c i su) (G.singleSub c j sv) ne e
  refine ⟨ne,?_⟩
  have used := G.good.uses u (G.inSingle.mp su).1 v (G.inSingle.mp sv).1 ne
  rcases t.covers _ used with e|e|e|e
  · exact Or.inl e
  · have := l e;omega
  · have := l e;omega
  exact Or.inr e

theorem Triple.fourImpossible (t : G.Triple c i j k)
    (hi : G.Common c) (uv : u ∈ G.V) :
    G.flag u i = 0 ∨ G.flag u j = 0 ∨ G.flag u k = 0 := by
  have h := hi u uv
  have s := G.sum uv
  rw [total_erase t.cp,t.eq] at s
  unfold Meets at h
  unfold flag
  split <;> split <;> split <;> omega

theorem Triple.moreHit (t : G.Triple c i j k) (buf : G.Buffered) (hi : G.Common c)
    (mu : u ∈ G.moreList c) (miss : G.flag u i = 0) :
    deg G.E (G.singleList c i) c u = (G.singleList c i).length := by
  obtain ⟨uv,big⟩ := G.inMore.mp mu
  rw [t.scores] at big
  have bj := G.flagCap u j
  have bk := G.flagCap u k
  have q : deg G.E (G.singleList c i) c u = total (G.singleList c i) (fun _ => 1) := by
    apply total_eq
    intro v sv
    obtain ⟨a,d,h⟩ := t.singleStatus sv
    have ne : u ≠ v := by intro e;subst u;omega
    have l {a} (e : G.E u v = a) := G.matchFlag buf t.cp hi (G.moreSub c mu) (G.singleSub c i sv) ne e
    have used := G.good.uses u uv v (G.inSingle.mp sv).1 ne
    have ec : G.E u v = c := by
      rcases t.covers _ used with e|e|e|e
      · exact e
      · have := l e; omega
      · have := l e; omega
      have := l e; omega
    simp [bit,ne,ec]
  simpa using q

theorem Triple.moreCost (t : G.Triple c i j k) (buf : G.Buffered) (hi : G.Common c)
    (small : ∀ a ∈ G.P.erase c, G.num a ≤ 7) :
    (G.moreList c).length * (G.exceptionCount c - 14) ≤
    total (G.moreList c) (deg G.E (G.singleList c i) c) +
    total (G.moreList c) (deg G.E (G.singleList c j) c) +
    total (G.moreList c) (deg G.E (G.singleList c k) c) := by
  rw [← total_const,← total_add,← total_add]
  apply total_le
  intro u mu
  rcases t.fourImpossible hi (G.inMore.mp mu).1 with h|h|h
  · rw [t.moreHit buf hi mu h]
    have := t.singleBounds small;omega
  · rw [t.rotate.moreHit buf hi mu h]
    have := t.rotate.singleBounds small;omega
  rw [t.rotate.rotate.moreHit buf hi mu h]
  have := t.rotate.rotate.singleBounds small;omega
end Schur.F59
end

/- BInternal -/
section
namespace Schur.F59
open Price Reach DoubleHit
variable {G : F59} {c i j k : Nat}

theorem Triple.expand (t : G.Triple c i j k) {L : List Nat} (lv : L ⊆ G.V) :
    total L (deg G.E (G.exList c) c) =
    total (G.singleList c i) (deg G.E L c) +
    total (G.singleList c j) (deg G.E L c) +
    total (G.singleList c k) (deg G.E L c) +
    total (G.moreList c) (deg G.E L c) := by
  rw [cross_sum G.good lv (show G.exList c ⊆ G.V from List.filter_sublist.subset),t.splitSum]

theorem Triple.internal (t : G.Triple c i j k) (buf : G.Buffered) (hi : G.Common c)
    (range : G.exceptionCount c=17 ∨ G.exceptionCount c=18)
    (small : ∀ a ∈ G.P.erase c, G.num a ≤ 7) :
    16*G.exceptionCount c < 6*(59-G.exceptionCount c) +
      total (G.exList c) (deg G.E (G.exList c) c) := by
  have av : G.singleList c i ⊆ G.V := List.filter_sublist.subset
  have bv : G.singleList c j ⊆ G.V := List.filter_sublist.subset
  have cv : G.singleList c k ⊆ G.V := List.filter_sublist.subset
  have dv : G.moreList c ⊆ G.V := List.filter_sublist.subset
  have nd (a : Nat) : (G.singleList c a).Nodup := List.filter_sublist.nodup G.good.vertices
  have sa := t.singleBounds small
  have sb := t.rotate.singleBounds small
  have sc := t.rotate.rotate.singleBounds small
  have three := threePrices G.good G.p t.cp (List.mem_of_mem_erase t.ip)
    (List.mem_of_mem_erase t.jp) (List.mem_of_mem_erase t.kp) t.ci t.rotate.ci t.rotate.rotate.ci
    t.ij t.ik t.jk (nd i) (nd j) (nd k) av bv cv
    (t.singleLinks buf hi) ((t.rotate.rotate.singleLinks buf hi).flip G.good cv av)
    (t.rotate.singleLinks buf hi) range sa sb sc
  have more := t.moreCost buf hi small
  have enough := priceEnough _ _ _ _ _ range sa sb sc t.splitSize
  rw [t.splitSum,t.expand av,t.expand bv,t.expand cv,t.expand dv]
  rw [cross_sum G.good bv av,cross_sum G.good cv av,cross_sum G.good cv bv,
      cross_sum G.good av dv,cross_sum G.good bv dv,cross_sum G.good cv dv]
  omega
variable (G)

theorem touchEx {v} (vv : v ∈ G.V) (c) :
    total (G.N v c) (G.exc c) = deg G.E (G.exList c) c v := by
  rw [Charge.weighted G.good vv,deg,G.exWeight]

theorem exUpper (cp : c ∈ G.P)
    (bad : ¬∃ r ∈ G.V, G.Solo r c ∧ total (G.N r c) (G.exc c) ≤ 5) :
    6*(59-G.exceptionCount c) + total (G.exList c) (deg G.E (G.exList c) c) ≤
      16*G.exceptionCount c := by
  have h : total G.V (fun v => 6+(deg G.E (G.exList c) c v)*G.exc c v) ≤
      total G.V (fun v => total (G.N v c) (G.exc c) + 6*G.exc c v) := by
    apply total_le
    intro v vv
    by_cases e : G.exc c v = 0
    · have nn : ¬ total (G.N v c) (G.exc c) ≤ 5 :=
        fun b => bad ⟨v,vv,G.zeroExc cp vv e,b⟩
      simp [e];omega
    have cap := G.excLe c v
    rw [G.touchEx vv,show G.exc c v=1 by omega,Nat.mul_one];omega
  rw [total_add,total_const,G.n,← G.exWeight,total_add,total_mul] at h
  have n := List.length_filter_le (fun v => decide (G.exc c v=1)) G.V
  change (G.exList c).length ≤ G.V.length at n
  rw [G.exSize,G.n] at n
  have m := G.exceptionSum c
  unfold exceptionCount at *
  omega

theorem fiveNear18 (pair : HighPairForbidden) (buf : G.Buffered) (few : ¬G.ThreeSolo)
    (cp : c ∈ G.P) (hi : G.Common c) :
    ∃ r ∈ G.V, G.Solo r c ∧ total (G.N r c) (G.exc c) ≤ 5 := by
  obtain ⟨upper,small⟩ := G.sizeLimits pair buf few cp hi
  apply Classical.byContradiction
  intro bad
  have up := G.exUpper cp bad
  have big : 17 ≤ G.exceptionCount c := by omega
  obtain ⟨i,j,k,t⟩ := G.takeThree cp
  exact Nat.not_le_of_lt (t.internal buf hi (by omega) (small big)) up
end Schur.F59
end

/- ThreeSolo -/
section
namespace Schur.F59
open Reach DoubleHit
variable (G : F59)

def Rows18 : Prop := ∃ i ∈ G.P, G.Common i ∧ G.exceptionCount i ≤ 18 ∧
    ∃ r ∈ G.V, G.Solo r i ∧ ∃ j ∈ G.P.erase i, ∃ h ∈ G.N r i,
      total ((G.N r i).erase h) (G.exc i) ≤ 4 ∧
      ∀ x ∈ (G.N r i).erase h, deg G.E (G.N r j) i x = 5

theorem rowsOfBuffered (pair : HighPairForbidden)
    (buf : G.Buffered) (few : ¬G.ThreeSolo) : G.Rows18 := by
  obtain ⟨i,ip,h⟩ := G.sharedOfFew buf few
  have b := (G.sizeLimits pair buf few ip h).1
  obtain ⟨r,rv,solo,few⟩ := G.fiveNear18 pair buf few ip h
  obtain ⟨j,jk,amt⟩ := G.longRows ip h rv solo few
  have jp := List.mem_of_mem_erase jk
  have ji : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jk)
  have sz : (G.N r i).length = 16 := (degree_list G.good i r rv).symm.trans solo.1
  refine ⟨i,ip,h,b,r,rv,solo,j,jk,dropOneOfSixteen sz ?_ amt ?_ few⟩
  · intro x hx
    have xv := ((nbr_mem G.good).mp hx).1
    have q := Charge.threeDegree (G.good.neighbors xv i)
       (by rw [List.length_erase_of_mem ip,G.p]) jk (G.rev rv hx)
    exact Nat.le_trans (Nat.le_of_eq (Charge.interchange G.good rv xv j i)) q.1
  · intro x hx e
    have xv := ((nbr_mem G.good).mp hx).1
    exact Charge.row G.good G.p ip jp (Ne.symm ji) rv hx (G.zeroExc ip xv e).1

theorem alternative18 (pair : HighPairForbidden) :
    G.Rows18 ∨ G.ThreeSolo ∨ ¬G.Buffered := by
  by_cases b : G.Buffered
  · by_cases t : G.ThreeSolo
    · exact Or.inr (Or.inl t)
    exact Or.inl (G.rowsOfBuffered pair b t)
  exact Or.inr (Or.inr b)
end Schur.F59
namespace Schur
end Schur
end

/- Windows -/
section
namespace Schur.F59
open Reach DoubleHit
variable (G : F59) {i j r : Nat}

def LocalRows : Prop := ∃ i ∈ G.P, G.Common i ∧
    ∃ r ∈ G.V, G.Solo r i ∧ ∃ j ∈ G.P.erase i, ∃ h ∈ G.N r i,
      total ((G.N r i).erase h) (G.exc i) ≤ 4 ∧
      ∀ x ∈ (G.N r i).erase h, deg G.E (G.N r j) i x = 5

theorem noFewNearby (no : ¬G.LocalRows) (ip : i ∈ G.P) (hi : G.Common i)
    (rv : r ∈ G.V) (solo : G.Solo r i) :
    6 ≤ total (G.N r i) (G.exc i) := by
  apply Classical.byContradiction
  intro small
  have few : total (G.N r i) (G.exc i) ≤ 5 := by omega
  obtain ⟨j,jk,amt⟩ := G.longRows ip hi rv solo few
  have jp := List.mem_of_mem_erase jk
  have ji : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jk)
  have sz : (G.N r i).length = 16 := (degree_list G.good i r rv).symm.trans solo.1
  apply no
  refine ⟨i,ip,hi,r,rv,solo,j,jk,dropOneOfSixteen sz ?_ amt ?_ few⟩
  · intro x hx
    have xv := ((nbr_mem G.good).mp hx).1
    have q := Charge.threeDegree (G.good.neighbors xv i)
       (by rw [List.length_erase_of_mem ip,G.p]) jk (G.rev rv hx)
    exact Nat.le_trans (Nat.le_of_eq (Charge.interchange G.good rv xv j i)) q.1
  · intro x hx e
    have xv := ((nbr_mem G.good).mp hx).1
    exact Charge.row G.good G.p ip jp (Ne.symm ji) rv hx (G.zeroExc ip xv e).1

def Window (i j r : Nat) : Prop :=
    (∀ x ∈ G.N r j, G.Meets x j ∧ ¬MarkAt G.E G.V G.P x j) ∧
    (∀ y ∈ G.N r i, G.Meets y j) ∧
    ((G.Common j ∧ 6 ≤ total (G.N r j) (G.exc j)) ∨
      (∀ z ∈ G.V, G.Solo z j ∨ G.Solo z i ∨ (G.Meets z j ∧ G.Meets z i))) ∧
    ∃ L : List Nat, L.Nodup ∧ 3 ≤ L.length ∧ L ⊆ G.N r i ∧
      ∀ s ∈ L, G.d s i = 15 ∧ G.Meets s j ∧
        ∀ x ∈ G.N r j, x ∈ G.N s i → G.Solo x j ∨ G.Meets x i

def ThreeWindows : Prop := ∃ i ∈ G.P, ∃ j ∈ G.P, i ≠ j ∧
    ∃ r ∈ G.V, G.Solo r j ∧ G.Window i j r

theorem makeWindow (full : G.NeighboursHigh) (buf : G.Buffered) (nm : NoMark 59 16)
    (ip : i ∈ G.P) (jp : j ∈ G.P) (ne : i ≠ j) (rv : r ∈ G.V)
    (solo : G.Solo r j) (a : 3 ≤ deg G.E (G.richSet i) i r)
    (either : (G.Common j ∧ 6 ≤ total (G.N r j) (G.exc j)) ∨
      (∀ z ∈ G.V, G.Solo z j ∨ G.Solo z i ∨ (G.Meets z j ∧ G.Meets z i))) :
    G.ThreeWindows := by
  have low := solo.2 i ip ne
  have notFull (s) (sn : s ∈ G.N r i) : G.d s i ≠ 16 := by
    intro e
    have u : 15 ≤ G.d r i := full s ((nbr_mem G.good).mp sn).1 i ip e r (G.rev rv sn)
    omega
  refine ⟨i,ip,j,jp,ne,r,rv,solo,?_,?_,either,?_⟩
  · intro x hx
    exact ⟨full r rv j jp solo.1 x hx,nm G.good G.p G.n r rv j jp (Nat.le_of_eq solo.1.symm) x hx⟩
  · intro y hy
    have yv := ((nbr_mem G.good).mp hy).1
    rcases either with c|b
    · exact c.1 y yv
    rcases b y yv with t|t|t
    · unfold Meets; rw [t.1]; decide
    · exact (notFull y hy t.1).elim
    exact t.1
  · let L := hit G.E i r (G.richSet i)
    have nd : L.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup G.good.vertices)
    have sz : 3 ≤ L.length := by rw [show L.length = _ from hit_len];exact a
    have sub : L ⊆ G.N r i := by
      intro s sl
      obtain ⟨sh,n,c⟩ := mem_hit.mp sl
      exact (nbr_mem G.good).mpr ⟨(G.inRichSet.mp sh).1,Ne.symm n,c⟩
    refine ⟨L,nd,sz,sub,?_⟩
    intro s sl
    obtain ⟨sv,hi⟩ := G.inRichSet.mp (mem_hit.mp sl).1
    have h := notFull s (sub sl)
    have up := G.cap sv ip
    have fifteen : G.d s i = 15 := by unfold Meets at hi;omega
    obtain ⟨jhigh,extra⟩ := G.atFifteen full buf sv ip fifteen (G.rev rv (sub sl)) jp solo
    exact ⟨fifteen,jhigh,fun x hx h => (extra x hx h).2⟩

theorem activeSize (full : G.NeighboursHigh) (ip : i ∈ G.P) (act : G.Active i) :
    16 ≤ (G.richSet i).length := by
  obtain ⟨v,vv,f⟩ := act
  have nd : (G.N v i).Nodup := List.filter_sublist.nodup (G.good.vertices.erase v)
  have sub : G.N v i ⊆ G.richSet i := by
    intro x hx
    exact G.inRichSet.mpr ⟨((nbr_mem G.good).mp hx).1,full v vv i ip f x hx⟩
  have h := nd.length_le_of_subset sub
  have size : (G.N v i).length = 16 := (degree_list G.good i v vv).symm.trans f
  exact Nat.le_trans (Nat.le_of_eq size.symm) h

theorem getWindows (pair : HighPairForbidden) (no : ¬G.LocalRows)
    (full : G.NeighboursHigh) (buf : G.Buffered) (nm : NoMark 59 16) :
    G.ThreeWindows := by
  rcases G.commonOrFork full buf nm with ⟨j,jp,common⟩|fork
  · rcases G.alternative18 pair with ⟨c,cp,h,_,e⟩|⟨i,ip,r,rl,⟨k,_,solo⟩,a⟩|b
    · exact (no ⟨c,cp,h,e⟩).elim
    · obtain ⟨rv,low⟩ := G.inLowSet.mp rl
      have hj : 15 ≤ G.d r j := common r rv
      have eq : j = k := by
        apply Classical.byContradiction
        intro bad
        have := solo.2 j jp bad
        omega
      subst k
      have ne : i ≠ j := by intro e;subst i;omega
      exact G.makeWindow full buf nm ip jp ne rv solo a
        (Or.inl ⟨common,G.noFewNearby no jp common rv solo⟩)
    exact (b buf).elim
  obtain ⟨j,jp,i,ip,ji,_,ai,split,⟨v,vv,sv⟩,_⟩ := fork
  have n : ¬G.Common i := by
    intro c
    have h : 15 ≤ G.d v i := c v vv
    have := sv.2 i ip (Ne.symm ji)
    omega
  have size := G.activeSize full ip ai
  have splitSize := G.sizeSplit i
  have pos := G.lowPos n
  obtain ⟨r,rl,a⟩ := G.tripleTen ip (by omega) (by omega)
  obtain ⟨rv,lo⟩ := G.inLowSet.mp rl
  rcases split r rv with t|t|t
  · exact G.makeWindow full buf nm ip jp (Ne.symm ji) rv t a (Or.inr split)
  · have := t.1;omega
  have h : 15 ≤ G.d r i := t.2
  omega

theorem fullOfOnly (nm : NoMark 59 16) (p : ¬G.CrossAt 16 G.One) :
    G.NeighboursHigh := by
  intro s sv i ip f r rn
  have rv := ((nbr_mem G.good).mp rn).1
  apply Classical.byContradiction
  intro no
  have lo : G.d r i ≤ 14 := by unfold Meets at no;omega
  have b : ¬G.One r := fun w => p ⟨s,sv,i,ip,f,r,rn,lo,w⟩
  obtain ⟨j,jp,ji,hj⟩ := G.someOther rv b ip
  obtain ⟨k,kp,kj,hk⟩ := G.someOther rv b jp
  have ik : i ≠ k := by intro e;subst k;exact no hk
  exact nm G.good G.p G.n s sv i ip (Nat.le_of_eq f.symm) r rn
    ⟨j,jp,k,kp,Ne.symm ji,ik,Ne.symm kj,hj,hk⟩
end Schur.F59
namespace Schur
end Schur
end

/- LocalAgreement -/
section
namespace Schur
namespace Agreement
variable {E : Edges} {V P : List Nat} {i : Nat}

theorem side (g : Good E V P) (hp : P.length = 3) (big : 15 ≤ V.length)
    (ip : i ∈ P) (f : Nat → Nat)
    (agree : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → E u v = i → f u = f v)
    {u : Nat} (hu : u ∈ V) (one : f u = 1) :
    2 * V.length ≤ 22 + total V f := by
  have a := (Charge.threeDegree g hp ip hu).2
  obtain ⟨v,hv,uv,e⟩ := Reach.deg_pos (show 0 < deg E V i u by omega)
  have b := (Charge.threeDegree g hp ip hv).2
  have y : f v = 1 := (agree u hu v hv uv e).symm.trans one
  have upper : deg E V i u + deg E V i v ≤ total V f := by
    unfold deg
    rw [← total_add]
    apply total_le
    intro z hz
    unfold bit
    split
    · next x =>
      have o : f z = 1 := (agree u hu z hz x.1 x.2).symm.trans one
      split
      · next w =>
        exact (g.triangle u hu v hv z hz uv x.1 w.1 (e.trans x.2.symm) (w.2.trans e.symm)).elim
      omega
    split
    · next w =>
      have o : f z = 1 := (agree v hv z hz w.1 w.2).symm.trans y
      omega
    omega
  omega

theorem connected (g : Good E V P) (hp : P.length = 3) (big : 15 ≤ V.length)
    (ip : i ∈ P) (p : Nat → Prop)
    (agree : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → E u v = i → (p u ↔ p v)) :
    ∀ u ∈ V, ∀ v ∈ V, p u → p v := by
  classical
  intro u hu v hv a
  apply Classical.byContradiction
  intro b
  have s := side g hp big ip (fun x => if p x then 1 else 0)
    (fun r hr t ht ne e => by simp [agree r hr t ht ne e]) hu (by simp[a])
  have t := side g hp big ip (fun x => if p x then 0 else 1)
    (fun r hr t ht ne e => by simp [agree r hr t ht ne e]) hv (by simp[b])
  have z : total V (fun x => if p x then 1 else 0) +
      total V (fun x => if p x then 0 else 1) = V.length := by
    rw [← total_add]
    have h := total_eq (L:=V) (f:=fun x => (if p x then 1 else 0) + (if p x then 0 else 1))
      (g:=fun _ => 1) (fun x _ => by split <;> rfl)
    simpa using h
  omega
end Agreement
namespace F59
variable (G : F59) {i c v : Nat}

def AllB (v c : Nat) := ∀ x ∈ G.N v c, ¬G.One x

theorem agreement (buf : G.Buffered) (cp : c ∈ G.P)
    (vv : v ∈ G.V) (hi : G.Meets v c) (only : G.AllB v c)
    (ip : i ∈ G.P) :
    ∀ x ∈ G.N v c, ∀ y ∈ G.N v c, G.Meets x i → G.Meets y i := by
  by_cases e : i = c
  · subst i
    exact fun _ _ y hy _ => buf v vv c cp hi y hy (only y hy)
  have h : (G.N v c).length = G.d v c := (degree_list G.good c v vv).symm
  apply Agreement.connected (G.good.neighbors vv c) (by rw [List.length_erase_of_mem cp,G.p])
    (Nat.le_trans hi (Nat.le_of_eq h.symm)) ((List.mem_erase_of_ne e).mpr ip)
  intro u hu w hw ne a
  have uv := ((nbr_mem G.good).mp hu).1
  have wv := ((nbr_mem G.good).mp hw).1
  have t : w ∈ G.N u i := (nbr_mem G.good).mpr ⟨wv,Ne.symm ne,a⟩
  exact ⟨fun h => buf u uv i ip h w t (only w hw),
    fun h => buf w wv i ip h u (G.rev uv t) (only u hu)⟩

theorem uniformOther (buf : G.Buffered) (cp : c ∈ G.P)
    (vv : v ∈ G.V) (hi : G.Meets v c) (only : G.AllB v c) :
    ∃ j ∈ G.P, j ≠ c ∧ ∀ x ∈ G.N v c, G.Meets x j := by
  obtain ⟨x,hx⟩ := G.pick vv (i:=c) (Nat.le_trans (by decide : 1 ≤ 15) hi)
  obtain ⟨j,jp,ne,t⟩ := G.someOther ((nbr_mem G.good).mp hx).1 (only x hx) cp
  exact ⟨j,jp,ne,fun y hy => G.agreement buf cp vv hi only jp x hx y hy t⟩

theorem markAvoidsSolo (nm : NoMark 59 16) (cp : c ∈ G.P)
    (common : G.Common c) (vv : v ∈ G.V) (mv : MarkAt G.E G.V G.P v c) :
    G.AllB v c := by
  intro x hx a
  have xv := ((nbr_mem G.good).mp hx).1
  have f := (G.soloCommon cp common xv a).1
  exact nm G.good G.p G.n x xv c cp (Nat.le_of_eq f.symm) v (G.rev vv hx) mv

theorem markSeparated (nm : NoMark 59 16) (buf : G.Buffered) (cp : c ∈ G.P)
    (common : G.Common c) (vv : v ∈ G.V) (mv : MarkAt G.E G.V G.P v c) :
    ∀ x ∈ G.N v c, ¬MarkAt G.E G.V G.P x c := by
  obtain ⟨r,rv,fr⟩ := G.fullSome cp common
  have miss : v ∉ G.N r c := fun h =>
    nm G.good G.p G.n r rv c cp (Nat.le_of_eq fr.symm) v h mv
  obtain ⟨y,yr,a⟩ := saturation G.good G.p rv cp vv fr miss
  have yv := ((nbr_mem G.good).mp yr).1
  have yn : y ∈ G.N v c :=
    (nbr_mem G.good).mpr ⟨yv,fun e => miss (e ▸ yr),(G.good.symm v vv y yv).trans a⟩
  have only := G.markAvoidsSolo nm cp common vv mv
  intro x hx
  rintro ⟨i,ip,j,jp,ci,cj,ij,hi,hj⟩
  exact nm G.good G.p G.n r rv c cp (Nat.le_of_eq fr.symm) y yr
    ⟨i,ip,j,jp,ci,cj,ij,G.agreement buf cp vv (common v vv) only ip x hx y yn hi,
      G.agreement buf cp vv (common v vv) only jp x hx y yn hj⟩
end Schur.F59
end

/- PairCover -/
section
namespace Schur
open TwoAcross

def PairAt (E : Edges) (V : List Nat) (i j x : Nat) : Prop :=
  15 ≤ deg E V i x ∧ 15 ≤ deg E V j x
section
variable {E : Edges} {V P : List Nat} {i j u v : Nat}
end
end Schur
end

/- CommonMarks -/
section
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v : Nat}

theorem chosenTriple (G : F59) (cp : c ∈ G.P) (ip : i ∈ G.P) (ic : i ≠ c) :
    ∃ j k, G.Triple c i j k := by
  obtain ⟨a,b,d,t⟩ := G.takeThree cp
  rcases t.covers i ip with e|e|e|e
  · exact (ic e).elim
  · exact ⟨b,d,e.symm ▸ t⟩
  · exact ⟨d,a,e.symm ▸ t.rotate⟩
  exact ⟨a,b,e.symm ▸ t.rotate.rotate⟩

theorem ofMarked (G : F59) (vv : v ∈ G.V) (m : MarkAt G.E G.V G.P v c) :
    v ∈ G.moreList c := by
  obtain ⟨i,ip,j,jp,ci,cj,ij,hi,hj⟩ := m
  apply G.inMore.mpr
  refine ⟨vv,?_⟩
  have h := (List.mem_erase_of_ne (Ne.symm ci)).mpr ip
  have z := (List.mem_erase_of_ne (Ne.symm ij)).mpr
    ((List.mem_erase_of_ne (Ne.symm cj)).mpr jp)
  have ai : G.flag v i = 1 := ite_eq_left hi
  have aj : G.flag v j = 1 := ite_eq_left hj
  unfold score
  rw [total_erase h,total_erase z,ai,aj]
  omega

theorem Triple.asMarked (t : G.Triple c i j k) (mv : v ∈ G.moreList c) :
    MarkAt G.E G.V G.P v c := by
  have h := (G.inMore.mp mv).2
  rw [t.scores] at h
  have ip := List.mem_of_mem_erase t.ip
  have jp := List.mem_of_mem_erase t.jp
  have kp := List.mem_of_mem_erase t.kp
  unfold flag at h
  by_cases a : 15 ≤ G.d v i
  · by_cases b : 15 ≤ G.d v j
    · exact ⟨i,ip,j,jp,t.ci,t.rotate.ci,t.ij,a,b⟩
    refine ⟨i,ip,k,kp,t.ci,t.rotate.rotate.ci,t.ik,a,?_⟩
    by_cases z : 15 ≤ G.d v k
    · exact z
    simp [a,b,z] at h
  have b : 15 ≤ G.d v j := by
    by_cases b : 15 ≤ G.d v j
    · exact b
    simp only [a,b,ite_false] at h
    split at h <;> omega
  refine ⟨j,jp,k,kp,t.rotate.ci,t.rotate.rotate.ci,t.jk,b,?_⟩
  by_cases z : 15 ≤ G.d v k
  · exact z
  simp [a,b,z] at h

theorem Triple.distinct (t : G.Triple c i j k) {u v}
    (a : u ∈ G.singleList c i) (b : v ∈ G.singleList c j) : u ≠ v := by
  intro e
  subst v
  have := (t.singleStatus a).2.1
  have := (t.rotate.singleStatus b).1
  omega

theorem Triple.moreInside (t : G.Triple c i j k) (nm : NoMark 59 16) (buf : G.Buffered)
    (hi : G.Common c) (v) (mv : v ∈ G.moreList c) :
    15 ≤ deg G.E (G.exList c) c v ∧ deg G.E (G.moreList c) c v = 0 := by
  have vv := (G.inMore.mp mv).1
  have a := t.asMarked mv
  have o := G.markAvoidsSolo nm t.cp hi vv a
  have sep := G.markSeparated nm buf t.cp hi vv a
  constructor
  · rw [← G.touchEx vv]
    have h := total_eq (L:=G.N v c) (f:=G.exc c) (g:=fun _ => 1)
      (fun y hy => G.oneExc t.cp ((nbr_mem G.good).mp hy).1 (o y hy))
    have z : 15 ≤ G.d v c := hi v vv
    rw [h,total_const,Nat.mul_one]
    exact Nat.le_trans z (Nat.le_of_eq (degree_list G.good c v vv))
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx,ne,h⟩ := deg_pos (Nat.pos_of_ne_zero bad)
  exact sep x ((nbr_mem G.good).mpr ⟨(G.inMore.mp hx).1,Ne.symm ne,h⟩) (t.asMarked hx)

theorem intoIndependent {E : Edges} {V P A : List Nat} {u : Nat}
    (g : Good E V P) (p : P.length = 4) (cp : c ∈ P) (kp : k ∈ P) (ck : c ≠ k)
    (ad : A.Nodup) (av : A ⊆ V) (cl : Clean E A c) (uv : u ∈ V)
    (lim : ∀ x ∈ A, u ≠ x ∧ (E u x = c ∨ E u x = k)) :
    A.length ≤ deg E A c u + 5 := by
  let B := hit E k u A
  have ba : B ⊆ A := List.filter_sublist.subset
  have bv := ba.trans av
  have bc : Clean E B c := fun x hx y hy => cl x (ba hx) y (ba hy)
  have bk := inStar (i:=k) g uv bv (fun x hx => (mem_hit.mp hx).2)
  have h := small g p cp kp ck (List.filter_sublist.nodup ad) bv bc bk
  have eq : total A (fun _ => 1) = deg E A c u + deg E A k u := by
    unfold deg
    rw [← total_add]
    apply total_eq
    intro x hx
    obtain ⟨ne,t⟩ := lim x hx
    rcases t with a|b
    · simp [bit,ne,a,ck]
    simp [bit,ne,b,Ne.symm ck]
  change (hit E k u A).length ≤ 5 at h
  rw [hit_len] at h
  rw [total_const,Nat.mul_one] at eq
  omega

theorem independentExcess {E : Edges} {V P A U : List Nat} {d : Nat}
    (g : Good E V P) (p : P.length = 4) (cp : c ∈ P) (dv : d ∈ V)
    (un : U.Nodup) (uv : U ⊆ V) (av : A ⊆ V)
    (big : 15 ≤ A.length) (out : d ∉ U) (miss : ∀ u ∈ U, E d u ≠ c)
    (lower : ∀ u ∈ U, A.length ≤ deg E A c u + 5) :
    U.length ≤ 15 := by
  have cl : Clean E U c := by
    intro u hu w hw ne e
    have h : deg E A c u + deg E A c w ≤ total A (fun _ => 1) := by
      unfold deg
      rw [← total_add]
      apply total_le
      intro x hx
      unfold bit
      split
      · next a =>
        split
        · next b =>
          exact (g.triangle u (uv hu) w (uv hw) x (av hx) ne a.1 b.1
            (e.trans a.2.symm) (b.2.trans e.symm)).elim
        decide
      split <;> decide
    rw [total_const] at h
    have := lower u hu
    have := lower w hw
    omega
  have nd := List.nodup_cons.mpr ⟨out,un⟩
  have sub : d :: U ⊆ V := fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ dv) (fun b => uv b)
  have m := three (trim g nd (fun _ h => sub h) (plusOneClean g dv uv cl miss))
    (by rw [List.length_erase_of_mem cp,p])
  rw [List.length_cons] at m
  omega

theorem Triple.blocks (t : G.Triple c i j k) (buf : G.Buffered)
    (hi : G.Common c) (vv : v ∈ G.V) (mv : v ∈ G.moreList c)
    (cone : ∀ x, x ∈ G.N v c ↔ x ∈ G.singleList c i) :
    (G.singleList c j).length + (G.singleList c k).length ≤ 15 ∧
    (G.singleList c j).length * ((G.singleList c i).length - 5) ≤
      total (G.singleList c j) (deg G.E (G.singleList c i) c) ∧
    (G.singleList c k).length * ((G.singleList c i).length - 5) ≤
      total (G.singleList c k) (deg G.E (G.singleList c i) c) := by
  let U := G.singleList c j ++ G.singleList c k
  have sv (a) : G.singleList c a ⊆ G.V := List.filter_sublist.subset
  have snd (a) : (G.singleList c a).Nodup := List.filter_sublist.nodup G.good.vertices
  have uv : U ⊆ G.V := fun _ h => (List.mem_append.mp h).elim (fun r => sv j r) (fun r => sv k r)
  have ud : U.Nodup := List.nodup_append.mpr
    ⟨snd j,snd k,fun _ a _ b => t.rotate.distinct a b⟩
  have vc : v ∉ U := by
    intro h
    have z := (G.inMore.mp mv).2
    rcases List.mem_append.mp h with a|a <;> have := (G.inSingle.mp a).2.1 <;> omega
  have miss (u) (hu : u ∈ U) : G.E v u ≠ c := by
    intro e
    have n : u ∈ G.N v c := (nbr_mem G.good).mpr ⟨uv hu,fun q => vc (q ▸ hu),e⟩
    have a := (cone u).mp n
    rcases List.mem_append.mp hu with b|b
    · exact t.distinct a b rfl
    exact t.rotate.rotate.distinct b a rfl
  have cl : Clean G.E (G.singleList c i) c :=
    inStar G.good vv (sv i) (fun x hx =>
      let h := (nbr_mem G.good).mp ((cone x).mpr hx)
      ⟨Ne.symm h.2.1,h.2.2⟩)
  have l (u) (hu : u ∈ U) :
      (G.singleList c i).length ≤ deg G.E (G.singleList c i) c u + 5 := by
    rcases List.mem_append.mp hu with a|a
    · exact intoIndependent G.good G.p t.cp (List.mem_of_mem_erase t.kp)
        t.rotate.rotate.ci (snd i) (sv i) cl (sv j a)
        ((t.singleLinks buf hi).flip G.good (sv i) (sv j) u a)
    exact intoIndependent G.good G.p t.cp (List.mem_of_mem_erase t.jp)
      t.rotate.ci (snd i) (sv i) cl (sv k a) (t.rotate.rotate.singleLinks buf hi u a)
  have big : 15 ≤ (G.singleList c i).length := by
    have a : (G.N v c).Nodup := (G.good.neighbors vv c).vertices
    exact Nat.le_trans (hi v vv) (Nat.le_trans (Nat.le_of_eq (degree_list G.good c v vv))
      (a.length_le_of_subset (fun x hx => (cone x).mp hx)))
  refine ⟨?_,?_,?_⟩
  · rw [← List.length_append]
    exact independentExcess G.good G.p t.cp vv ud uv (sv i) big vc miss l
  · rw [← total_const]
    apply total_le
    intro u hu
    have := l u (List.mem_append.mpr (Or.inl hu))
    omega
  rw [← total_const]
  apply total_le
  intro u hu
  have := l u (List.mem_append.mpr (Or.inr hu))
  omega

theorem Triple.noCone (t : G.Triple c i j k) (nm : NoMark 59 16) (buf : G.Buffered)
    (hi : G.Common c) (no : ¬G.LocalRows) (vv : v ∈ G.V) (mv : v ∈ G.moreList c)
    (cone : ∀ x, x ∈ G.N v c ↔ x ∈ G.singleList c i) : False := by
  have av : G.singleList c i ⊆ G.V := List.filter_sublist.subset
  have bv : G.singleList c j ⊆ G.V := List.filter_sublist.subset
  have cv : G.singleList c k ⊆ G.V := List.filter_sublist.subset
  have dv : G.moreList c ⊆ G.V := List.filter_sublist.subset
  have nd : (G.singleList c i).Nodup := List.filter_sublist.nodup G.good.vertices
  have sn : (G.N v c).Nodup := (G.good.neighbors vv c).vertices
  have len : (G.singleList c i).length = G.d v c := by
    refine Eq.trans ?_ (degree_list G.good c v vv).symm
    exact Nat.le_antisymm (nd.length_le_of_subset (fun x hx => (cone x).mpr hx))
      (sn.length_le_of_subset (fun x hx => (cone x).mp hx))
  have up := G.exUpper t.cp (by
    rintro ⟨r,rv,s,small⟩
    have := G.noFewNearby no t.cp hi rv s
    omega)
  have ne := List.length_pos_iff_exists_mem.mpr ⟨v,mv⟩
  obtain ⟨bound,bj,bk⟩ := t.blocks buf hi vv mv cone
  have d : 15 * (G.moreList c).length ≤ total (G.moreList c) (deg G.E (G.exList c) c) := by
    rw [Nat.mul_comm,← total_const]
    exact total_le (fun x hx => (t.moreInside nm buf hi x hx).1)
  have z : total (G.moreList c) (deg G.E (G.moreList c) c) = 0 := by
    have a := total_eq (L:=G.moreList c) (f:=deg G.E (G.moreList c) c) (g:=fun _ => 0)
      (fun x hx => (t.moreInside nm buf hi x hx).2)
    simpa using a
  rw [t.splitSum,t.expand av,t.expand bv,t.expand cv,t.expand dv] at up
  rw [cross_sum G.good av bv,cross_sum G.good av cv,
      cross_sum G.good av dv,cross_sum G.good bv dv,cross_sum G.good cv dv] at up
  rw [t.expand dv,cross_sum G.good av dv,cross_sum G.good bv dv,cross_sum G.good cv dv] at d
  have s := t.splitSize
  have lower : 15 ≤ G.d v c := hi v vv
  have upper := G.cap vv t.cp
  rcases (show (G.singleList c i).length=15 ∨ (G.singleList c i).length=16 by omega) with h|h
  · rw [h,show 15-5=10 by decide] at bj bk
    omega
  rw [h,show 16-5=11 by decide] at bj bk
  omega

/-- A marked vertex can only see a single class for an additional
colour that is high at the vertex itself. -/
theorem markShares (G : F59) (nm : NoMark 59 16) (buf : G.Buffered)
    (cp : c ∈ G.P) (hi : G.Common c) (no : ¬G.LocalRows)
    (vv : v ∈ G.V) (mv : MarkAt G.E G.V G.P v c) :
    ∃ i ∈ G.P, i ≠ c ∧ G.Meets v i ∧ ∀ x ∈ G.N v c, G.Meets x i := by
  obtain ⟨i,ip,ic,all⟩ := G.uniformOther buf cp vv (hi v vv)
    (G.markAvoidsSolo nm cp hi vv mv)
  refine ⟨i,ip,ic,?_,all⟩
  apply Classical.byContradiction
  intro low
  obtain ⟨j,k,t⟩ := G.chosenTriple cp ip ic
  have md := G.ofMarked vv mv
  have vi : G.flag v i = 0 := ite_eq_right low
  apply t.noCone nm buf hi no vv md
  intro x
  constructor
  · intro hx
    have xv := ((nbr_mem G.good).mp hx).1
    have xi := all x hx
    have f : G.flag x i = 1 := ite_eq_left xi
    have s := G.scoreHigh t.ip xi
    have b : ¬2 ≤ G.score (G.P.erase c) x :=
      fun h => G.markSeparated nm buf cp hi vv mv x hx (t.asMarked (G.inMore.mpr ⟨xv,h⟩))
    exact G.inSingle.mpr ⟨xv,by omega,f⟩
  intro hx
  have xv := (G.inSingle.mp hx).1
  have ne : v ≠ x := by
    have a := (t.singleStatus hx).1
    intro w
    subst x
    omega
  have q := (G.inMore.mp md).2
  rw [t.scores] at q
  have bj := G.flagCap v j
  have bk := G.flagCap v k
  obtain ⟨a,b,d⟩ := t.singleStatus hx
  have same {l} (e : G.E v x = l) := G.matchFlag buf cp hi (G.moreSub c md)
    (G.singleSub c i hx) ne e
  refine (nbr_mem G.good).mpr ⟨xv,Ne.symm ne,?_⟩
  rcases t.covers _ (G.good.uses v vv x xv ne) with e|e|e|e
  · exact e
  · have := same e; omega
  · have := same e; omega
  have := same e; omega
end Schur.F59
namespace Schur

/-- A local obstruction with no hypothesis on the degree in the
second colour on the second side. -/
def OneSideForbidden : Prop :=
  ∀ {E : Edges} {V P : List Nat}, Good E V P → P.length = 4 →
  ∀ r ∈ V, ∀ c ∈ P, ∀ i ∈ P, c ≠ i → 15 ≤ deg E V c r → 15 ≤ deg E V i r →
  (∀ x ∈ nbr E V r c, PairAt E V c i x) →
  (∀ y ∈ nbr E V r i, 15 ≤ deg E V c y) → False

theorem OneSideForbidden.large (side : OneSideForbidden) : HighPairForbidden := by
  intro E V P g p r rv c cp i ip ci a b x y
  exact side g p r rv c cp i ip ci (by omega) b x (fun z hz => (y z hz).1)

theorem F59.commonNoMark (G : F59) (nm : NoMark 59 16) (buf : G.Buffered)
    {c : Nat} (cp : c ∈ G.P) (hi : G.Common c) (no : ¬G.LocalRows)
    (side : OneSideForbidden) : ∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c := by
  intro v vv mv
  obtain ⟨i,ip,ic,h,all⟩ := G.markShares nm buf cp hi no vv mv
  exact side G.good G.p v vv c cp i ip (Ne.symm ic) (hi v vv) h
    (fun x hx => ⟨hi x ((nbr_mem G.good).mp hx).1,all x hx⟩)
    (fun y hy => hi y ((nbr_mem G.good).mp hy).1)
end Schur
end

/- ForkDense -/
section
namespace Schur
namespace Dense
open TwoAcross DoubleHit Reach
variable {E : Edges} {V P A B : List Nat} {i j k l x y : Nat}

theorem degreeApart (g : Good E V P) (sub : A ⊆ V)
    (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y) (e : E x y = i) :
    deg E A i x + deg E A i y ≤ A.length := by
  have h : deg E A i x + deg E A i y ≤ total A (fun _ => 1) := by
    unfold deg
    rw [← total_add]
    apply total_le
    intro z hz
    unfold bit
    split
    · next a =>
      split
      · next b => exact (g.triangle x xv y yv z (sub hz) ne a.1 b.1
          (e.trans a.2.symm) (b.2.trans e.symm)).elim
      decide
    split <;> decide
  simpa using h

theorem smallAt (g : Good E V P) (p : P.length = 4) (ip : i ∈ P)
    (kp : k ∈ P) (ik : i ≠ k) (nd : A.Nodup) (sub : A ⊆ V)
    (cl : Clean E A k) (xa : x ∈ A) : deg E A i x ≤ 5 := by
  let W := hit E i x A
  have ws : W ⊆ A := List.filter_sublist.subset
  have wv := ws.trans sub
  have wn : W.Nodup := List.filter_sublist.nodup nd
  have clean : Clean E W i := inStar g (sub xa) wv (fun z hz => (mem_hit.mp hz).2)
  rw [← hit_len]
  exact small g p ip kp ik wn (fun _ h => wv h) clean (fun _ a _ b => cl _ (ws a) _ (ws b))
end Dense
end Schur
namespace Schur.F59
variable (G : F59) {c i j k r : Nat}

theorem lowFork (either : ∀ z ∈ G.V, G.Solo z c ∨ G.Solo z i ∨ (G.Meets z c ∧ G.Meets z i))
    {x} (a : x ∈ G.lowSet i) : G.Solo x c := by
  obtain ⟨xv,k⟩ := G.inLowSet.mp a
  rcases either x xv with h|h|h
  · exact h
  · have := h.1;omega
  have b : 15 ≤ G.d x i := h.2
  omega

def ClearCommon : Prop := ∃ c ∈ G.P, G.Common c ∧
    (∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c) ∧ G.ThreeWindows
end Schur.F59
namespace Schur
end Schur
end

/- ForkMarks -/
section
namespace Schur.F59
open Reach DoubleHit
variable {G : F59} {i j k u v r x y : Nat}

structure Sides (G : F59) (i j : Nat) : Prop where
  ip : i ∈ G.P
  jp : j ∈ G.P
  ij : i ≠ j
  either : ∀ z ∈ G.V, G.Solo z i ∨ G.Solo z j ∨ (G.Meets z i ∧ G.Meets z j)
  nm : NoMark 59 16
  full : G.NeighboursHigh
  buf : G.Buffered

theorem Sides.swap (t : G.Sides i j) : G.Sides j i :=
  ⟨t.jp,t.ip,Ne.symm t.ij,fun z h => by
    rcases t.either z h with a|a|a
    · exact Or.inr (Or.inl a)
    · exact Or.inl a
    · exact Or.inr (Or.inr a.symm),t.nm,t.full,t.buf⟩

structure Third (G : F59) (i j k : Nat) : Prop extends Sides G i j where
  kp : k ∈ G.P
  ik : i ≠ k
  jk : j ≠ k

theorem Third.swap (t : G.Third i j k) : G.Third j i k :=
  ⟨t.toSides.swap,t.kp,t.jk,t.ik⟩

theorem Third.other (t : G.Third i j k) (xv : x ∈ G.V)
    (hi : G.Meets x k) : G.Meets x j := by
  rcases t.either x xv with a|a|a
  · have := a.2 k t.kp (Ne.symm t.ik)
    unfold Meets at hi;omega
  · have := a.1
    unfold Meets;omega
  exact a.2

theorem Third.mark (t : G.Third i j k) (xv : x ∈ G.V)
    (hi : G.Meets x k) : MarkAt G.E G.V G.P x i :=
  ⟨j,t.jp,k,t.kp,t.ij,t.ik,t.jk,t.other xv hi,hi⟩

theorem Third.miss (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (yN : y ∈ G.N x i) (yi : G.Solo y i) : False :=
  t.nm G.good G.p G.n y ((nbr_mem G.good).mp yN).1 i t.ip (Nat.le_of_eq yi.1.symm)
    x (G.rev xv yN) (t.mark xv hi)

theorem Third.across (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (yN : y ∈ G.N x i) : G.Meets y j := by
  rcases t.either y ((nbr_mem G.good).mp yN).1 with a|a|a
  · exact (t.miss xv hi yN a).elim
  · have := a.1;unfold Meets;omega
  exact a.2

/-- Each principal colour neighbourhood of a third-high vertex contains
a solo vertex of the opposite principal colour. -/
theorem Third.arrives (t : G.Third i j k) (side : OneSideForbidden)
    (xv : x ∈ G.V) (hi : G.Meets x k) :
    ∃ y ∈ G.N x i, G.Solo y j := by
  apply Classical.byContradiction
  intro no
  apply side G.good G.p x xv i t.ip j t.jp t.ij (t.swap.other xv hi) (t.other xv hi)
  · intro y hy
    refine ⟨?_,t.across xv hi hy⟩
    rcases t.either y ((nbr_mem G.good).mp hy).1 with e|e|e
    · exact (t.miss xv hi hy e).elim
    · exact (no ⟨y,hy,e⟩).elim
    exact e.1
  exact fun _ hy => t.swap.across xv hi hy

/-- The solo label i cannot change along an edge of colour i whose
two ends both occur in the k-neighbourhood of a k-high vertex. -/
theorem Third.propagate (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (a : u ∈ G.N x k) (b : v ∈ G.N x k) (e : v ∈ G.N u i)
    (p : G.Solo u i) : G.Solo v i := by
  have uv := ((nbr_mem G.good).mp a).1
  have vv := ((nbr_mem G.good).mp b).1
  have vi : 15 ≤ G.d v i := t.full u uv i t.ip p.1 v e
  by_cases z : G.One v
  · obtain ⟨w,_,q⟩ := z
    by_cases g : i=w
    · subst w;exact q
    have := q.2 i t.ip g
    omega
  exact (t.miss vv (t.buf x xv k t.kp hi v b z) (G.rev uv e) p).elim

theorem Third.same (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (a : u ∈ G.N x k) (p : G.Solo u i) : ∀ z ∈ G.N x k, G.Solo z i := by
  have len : 15 ≤ (G.N x k).length := Nat.le_trans hi (Nat.le_of_eq (degree_list G.good k x xv))
  have p' := (List.mem_erase_of_ne t.ik).mpr t.ip
  apply fun z hz => Agreement.connected (G.good.neighbors xv k)
    (by rw [List.length_erase_of_mem t.kp,G.p]) len p' (fun w => G.Solo w i) ?_ u a z hz p
  intro w hw d hd ne ed
  have wv := ((nbr_mem G.good).mp hw).1
  have dn : d ∈ G.N w i := (nbr_mem G.good).mpr
    ⟨((nbr_mem G.good).mp hd).1,Ne.symm ne,ed⟩
  exact ⟨t.propagate xv hi hw hd dn,t.propagate xv hi hd hw (G.rev wv dn)⟩

/-- If one neighbour is high in k, they all are. -/
theorem Third.pure (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (a : u ∈ G.N x k) (p : G.Meets u k) : ∀ z ∈ G.N x k, G.Meets z k := by
  intro z hz
  apply t.buf x xv k t.kp hi z hz
  rintro ⟨f,_,hf⟩
  have bad (g : G.Solo u i) : False := by
    have := g.2 k t.kp (Ne.symm t.ik)
    unfold Meets at p;omega
  have zV := ((nbr_mem G.good).mp hz).1
  rcases t.either z zV with h|h|h
  · exact bad (t.same xv hi hz h u a)
  · have q := (t.swap.same xv hi hz h u a).2 k t.kp (Ne.symm t.jk)
    unfold Meets at p;omega
  by_cases fi : i=f
  · have q := hf.2 j t.jp (fun e => t.ij (fi.trans e.symm))
    have v : 15 ≤ G.d z j := h.2
    omega
  have q := hf.2 i t.ip fi
  have v : 15 ≤ G.d z i := h.1
  omega
end Schur.F59
namespace Schur.F59
open Reach DoubleHit
variable {G : F59} {i j k u v r x y : Nat}

/-- A solo witness in the first colour prevents two adjacent k-high
vertices. Otherwise the witness must send 30 edges in two low colours. -/
theorem Third.noPair (t : G.Third i j k) (rv : r ∈ G.V) (sr : G.Solo r i)
    (xv : x ∈ G.V) (hx : G.Meets x k) (yN : y ∈ G.N x k) (hy : G.Meets y k) : False := by
  obtain ⟨yv,yx,xy⟩ := (nbr_mem G.good).mp yN
  have xN := G.rev xv yN
  let L := G.N x k ++ G.N y k
  have nd : L.Nodup := by
    refine List.nodup_append.mpr
      ⟨(G.good.neighbors xv k).vertices,(G.good.neighbors yv k).vertices,?_⟩
    intro a ha b hb e
    subst b
    obtain ⟨av,ax,xa⟩ := (nbr_mem G.good).mp ha
    obtain ⟨_,ay,ya⟩ := (nbr_mem G.good).mp hb
    exact G.good.triangle x xv y yv a av (Ne.symm yx) (Ne.symm ax) (Ne.symm ay)
      (xy.trans xa.symm) (ya.trans xy.symm)
  have size : 30 ≤ L.length := by
    have u := degree_list G.good k x xv
    have v := degree_list G.good k y yv
    unfold L
    rw [List.length_append]
    unfold Meets d at hx hy
    unfold N nbr
    omega
  have rk := sr.2 k t.kp (Ne.symm t.ik)
  have close (a) (ha : a ∈ L) : a ∈ G.V ∧ G.Meets a k ∧ ∀ z ∈ G.N a k, G.Meets z k := by
    rcases List.mem_append.mp ha with h|h
    · have av := ((nbr_mem G.good).mp h).1
      have m := t.pure xv hx yN hy a h
      exact ⟨av,m,t.pure av m (G.rev xv h) hx⟩
    have av := ((nbr_mem G.good).mp h).1
    have m := t.pure yv hy xN hx a h
    exact ⟨av,m,t.pure av m (G.rev yv h) hy⟩
  let Q := (G.P.erase i).erase k
  have qk := (List.mem_erase_of_ne (Ne.symm t.ik)).mpr t.kp
  have ql : Q.length=2 := by
    unfold Q
    rw [List.length_erase_of_mem qk,List.length_erase_of_mem t.ip,G.p]
  have neq (a) (ha : a ∈ L) : a ≠ r := by
    intro e;subst a
    have f : 15 ≤ G.d r k := (close r ha).2.1
    omega
  have used : ∀ a ∈ L, G.E r a ∈ Q := by
    intro a ha
    obtain ⟨av,aa,al⟩ := close a ha
    have e := neq a ha
    have ni : G.E r a ≠ i := fun w =>
      t.miss av aa (G.rev rv ((nbr_mem G.good).mpr ⟨av,e,w⟩)) sr
    have nk : G.E r a ≠ k := by
      intro w
      have f : 15 ≤ G.d r k := al r (G.rev rv ((nbr_mem G.good).mpr ⟨av,e,w⟩))
      omega
    exact (List.mem_erase_of_ne nk).mpr ((List.mem_erase_of_ne ni).mpr
      (G.good.uses r rv a av (Ne.symm e)))
  have cap : ∀ d ∈ Q, (fiber (G.E r) d L).length ≤ 14 := by
    intro c hc
    have c' := List.mem_of_mem_erase hc
    have ci : c ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ c')
    have low := sr.2 c (List.mem_of_mem_erase c') ci
    have s : fiber (G.E r) c L ⊆ G.N r c := by
      intro a ha
      obtain ⟨al,e⟩ := inFiber.mp ha
      exact (nbr_mem G.good).mpr ⟨(close a al).1,neq a al,e⟩
    exact Nat.le_trans ((List.filter_sublist.nodup nd).length_le_of_subset s)
      (Nat.le_of_eq ((degree_list G.good c r rv).symm.trans low))
  have le := countColors used cap
  omega
end Schur.F59
namespace Schur.F59
variable {G : F59} {i j k u v r x y : Nat}

theorem Third.allSolo (t : G.Third i j k) (rv : r ∈ G.V) (sr : G.Solo r i)
    (xv : x ∈ G.V) (hx : G.Meets x k) :
    (∀ z ∈ G.N x k, G.Solo z i) ∨ (∀ z ∈ G.N x k, G.Solo z j) := by
  obtain ⟨y,h⟩ := G.pick xv (i:=k) (Nat.le_trans (by decide : 1 ≤ 15) hx)
  have yv := ((nbr_mem G.good).mp h).1
  have s : G.One y := by
    apply Classical.byContradiction
    intro no
    exact t.noPair rv sr xv hx h (t.buf x xv k t.kp hx y h no)
  rcases t.either y yv with a|a|a
  · exact Or.inl (t.same xv hx h a)
  · exact Or.inr (t.swap.same xv hx h a)
  obtain ⟨b,_,q⟩ := s
  have hi : 15 ≤ G.d y i := a.1
  have hj : 15 ≤ G.d y j := a.2
  have ij := t.ij
  by_cases e : i=b
  · have := q.2 j t.jp (by omega);omega
  have := q.2 i t.ip e
  omega
end Schur.F59
namespace Schur.F59
open Reach
variable {G : F59} {i j k x y : Nat}

/-- The i-neighbourhood of a solo-j vertex contains no solo-i vertex.
It has fourteen vertices, so from any vertex inside it at least three
edges of colour k stay inside it. -/
theorem Third.notMono (t : G.Third i j k) (side : OneSideForbidden)
    (xv : x ∈ G.V) (hx : G.Meets x k) (a : ∀ z ∈ G.N x k, G.Solo z i) : False := by
  obtain ⟨y,yn,p⟩ := t.arrives side xv hx
  have yv := ((nbr_mem G.good).mp yn).1
  have xn : x ∈ G.N y i := G.rev xv yn
  have d : (G.N y i).length = 14 :=
    (degree_list G.good i y yv).symm.trans (p.2 i t.ip t.ij)
  have q : (G.N y i).length ≤ 11 + deg G.E (G.N y i) k x :=
    (Charge.threeDegree (G.good.neighbors yv i) (by rw [List.length_erase_of_mem t.ip,G.p])
      ((List.mem_erase_of_ne (Ne.symm t.ik)).mpr t.kp) xn).2
  obtain ⟨z,zh,xz,e⟩ := deg_pos (by omega : 0 < deg G.E (G.N y i) k x)
  have zv := ((nbr_mem G.good).mp zh).1
  have zi := a z ((nbr_mem G.good).mpr ⟨zv,Ne.symm xz,e⟩)
  have h : 15 ≤ G.d y i := t.full z zv i t.ip zi.1 y (G.rev yv zh)
  have := p.2 i t.ip t.ij
  omega

/-- The two-way fork has no vertex high in a third colour. -/
theorem Third.impossible (t : G.Third i j k) (side : OneSideForbidden)
    (xv : x ∈ G.V) (hx : G.Meets x k) : False := by
  obtain ⟨r,h,sr⟩ := t.swap.arrives side xv hx
  have rv := ((nbr_mem G.good).mp h).1
  rcases t.allSolo rv sr xv hx with a|a
  · exact t.notMono side xv hx a
  exact t.swap.notMono side xv hx a

theorem Sides.twoOnly (t : G.Sides i j) (side : OneSideForbidden) (xv : x ∈ G.V)
    (kp : k ∈ G.P) (hi : G.Meets x k) : k=i ∨ k=j := by
  by_cases ki : k=i
  · exact Or.inl ki
  by_cases kj : k=j
  · exact Or.inr kj
  have a : G.Third i j k := ⟨t,kp,Ne.symm ki,Ne.symm kj⟩
  exact (a.impossible side xv hi).elim
end Schur.F59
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

theorem monoInCommon (cp : c ∈ G.P) (hc : G.Common c) (vv : v ∈ G.V)
    (one : G.One v) : G.Solo v c := by
  obtain ⟨j,_,q⟩ := one
  by_cases e : c = j
  · exact e.symm ▸ q
  have a := q.2 c cp e
  have b : 15 ≤ G.d v c := hc v vv
  omega

theorem mixedSideNot {n s : Nat} (mixed : MixedSideForbidden n) (cp : c ∈ G.P) (ip : i ∈ G.P)
    (ci : c ≠ i) (hc : G.Common c) (sv : s ∈ G.V) (h : G.d s i = n)
    (X : List Nat) (nd : X.Nodup) (sub : X ⊆ G.N s c) (size : 15 ≤ X.length)
    (ok : ∀ x ∈ X, G.One x ∨ G.Meets x i) : False := by
  apply mixed G.good G.p s sv c cp i ip ci (hc s sv) h (X.take 15)
    ((List.take_sublist 15 X).nodup nd) ((List.take_sublist 15 X).subset.trans sub)
    (by rw [List.length_take,Nat.min_eq_left size])
  · intro x hx
    have h' := (List.take_sublist 15 X).subset hx
    have xv := ((nbr_mem G.good).mp (sub h')).1
    rcases ok x h' with one|hi
    · have u := G.monoInCommon cp hc xv one
      exact Or.inr ⟨u.1,u.2 i ip (Ne.symm ci)⟩
    exact Or.inl ⟨hc x xv,hi⟩
  exact fun y hy => hc y ((nbr_mem G.good).mp hy).1

/-- A colour other than the common one is never full.
No assumption on the number of marked vertices or short rows is needed. -/
theorem onlyCommonFull (mixed : MixedSideForbidden 16)
    (full : G.NeighboursHigh) (buf : G.Buffered) (cp : c ∈ G.P) (hc : G.Common c)
    (ip : i ∈ G.P) (ci : c ≠ i) : ¬ G.Active i := by
  rintro ⟨s,sv,eq⟩
  have nd : (G.N s c).Nodup := List.filter_sublist.nodup (G.good.vertices.erase s)
  have sz : 15 ≤ (G.N s c).length :=
    Nat.le_trans (hc s sv) (Nat.le_of_eq (degree_list G.good c s sv))
  refine G.mixedSideNot mixed cp ip ci hc sv eq (G.N s c) nd (fun _ h => h) sz ?_
  intro x hx
  by_cases h : G.One x
  · exact Or.inl h
  exact Or.inr (G.bReceives full buf ip ⟨s,sv,eq⟩ ((nbr_mem G.good).mp hx).1 h)

def RegularCommon : Prop := ∃ c ∈ G.P, G.Common c ∧
    (∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c) ∧
    (∀ i ∈ G.P, c ≠ i → ¬G.Active i) ∧ G.ThreeWindows

theorem regularCommon (mixed : MixedSideForbidden 16)
    (full : G.NeighboursHigh) (buf : G.Buffered) (com : G.ClearCommon) :
    G.RegularCommon := by
  obtain ⟨c,cp,h,no,w⟩ := com
  exact ⟨c,cp,h,no,fun _ ip => G.onlyCommonFull mixed full buf cp h ip,w⟩

theorem secondProfile (cp : c ∈ G.P) (ip : i ∈ G.P) (ci : c ≠ i)
    (hc : G.Common c) (none : ∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c)
    (off : ¬G.Active i) (vv : v ∈ G.V) (hi : G.Meets v i) :
    G.d v i = 15 ∧
    ∀ j k, G.Triple c i j k →
      (G.d v c = 15 ∧ G.d v j = 14 ∧ G.d v k = 14) ∨
      (G.d v c = 16 ∧ ((G.d v j = 13 ∧ G.d v k = 14) ∨
        (G.d v j = 14 ∧ G.d v k = 13))) := by
  have a : G.d v i ≠ 16 := fun h => off ⟨v,vv,h⟩
  have b := G.cap vv ip
  have val : G.d v i = 15 := by unfold Meets at hi;omega
  refine ⟨val,?_⟩
  intro j k t
  have c1 : 15 ≤ G.d v c := hc v vv
  have c2 := G.cap vv cp
  have low {u} (up : u ∈ G.P) (cu : c ≠ u) (iu : i ≠ u) : ¬15 ≤ G.d v u :=
    fun d => none v vv ⟨i,ip,u,up,ci,cu,iu,hi,d⟩
  have lj := low (List.mem_of_mem_erase t.jp) t.rotate.ci t.ij
  have lk := low (List.mem_of_mem_erase t.kp) t.rotate.rotate.ci t.ik
  have total := G.sum vv
  rw [total_erase cp,t.eq] at total
  omega
end F59
end Schur
end

/- TriangleTree -/
section
namespace Schur.TriangleTree

abbrev Graph := Nat → Nat → Nat

structure Valid (C : Graph) : Prop where
  symm : ∀ a b, a < 15 → b < 15 → C a b = C b a
  col : ∀ a b, a < 15 → b < 15 → a ≠ b → C a b < 3
  tri : ∀ a b d, a < 15 → b < 15 → d < 15 → a ≠ b → a ≠ d → b ≠ d →
    C a b = C a d → C a b = C b d → False

def pos (x c : Nat) := 48*x+16*c
def put (s a b c : Nat) : Nat :=
  s ||| 2^(pos a c + b) ||| 2^(pos b c + a)

def hit (s a b c : Nat) : Bool :=
  (((s >>> pos a c) &&& (s >>> pos b c)) &&& 32767) != 0

def Known (C : Graph) (s : Nat) : Prop :=
  ∀ a b c, a < 15 → b < 15 → c < 3 → s.testBit (pos a c + b) → a ≠ b ∧ C a b = c

theorem empty (C : Graph) : Known C 0 := by
  intro a b c _ _ _ e
  simp at e
variable {C : Graph} {s a b c : Nat}

theorem Known.more (h : Known C s) (v : Valid C) (ha : a < 15) (hb : b < 15)
    (neq : a ≠ b) (col : C a b = c) : Known C (put s a b c) := by
  have hc : c < 3 := col ▸ v.col a b ha hb neq
  intro x y k hx hy hk hp
  simp only [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hp
  rcases hp with (hp|hp)|hp
  · exact h x y k hx hy hk hp
  · unfold pos at hp
    have : x = a := by omega
    have : y = b := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨neq,col⟩
  · unfold pos at hp
    have : x = b := by omega
    have : y = a := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨Ne.symm neq,(v.symm b a hb ha).trans col⟩

theorem Known.free (h : Known C s) (v : Valid C) (ha : a < 15) (hb : b < 15)
    (neq : a ≠ b) (col : C a b = c) : hit s a b c = false := by
  have hc : c < 3 := col ▸ v.col a b ha hb neq
  suffices (((s >>> pos a c) &&& (s >>> pos b c)) &&& 32767) = 0 by simp [hit,this]
  apply Classical.byContradiction
  intro bad
  obtain ⟨d,hd⟩ := Nat.exists_testBit_of_ne_zero bad
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hd
  have dh : d < 15 := by
    apply Classical.byContradiction
    intro t
    have w : (32767 : Nat) < 2^d := Nat.lt_of_lt_of_le (by decide : 32767 < 2^15)
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow w).symm.trans hd.2)
  obtain ⟨ad,e⟩ := h a d c ha dh hc hd.1.1
  obtain ⟨bd,f⟩ := h b d c hb dh hc hd.1.2
  exact v.tri a b d ha hb dh neq ad bd (col.trans e.symm) (col.trans f.symm)

def ok (x y : Nat) : Bool := x < y && y < 15

def force (s a b k : Nat) : Bool :=
  (k == 0 || hit s a b 0) && (k == 1 || hit s a b 1) && (k == 2 || hit s a b 2)

theorem Known.forced (h : Known C s) (v : Valid C) (ab : ok a b)
    (e : force s a b c) : Known C (put s a b c) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ab
  have ha := Nat.lt_trans ab.1 ab.2
  have ne := Nat.ne_of_lt ab.1
  have lim := v.col a b ha ab.2 ne
  have k := h.free v ha ab.2 ne rfl
  apply h.more v ha ab.2 ne
  rcases (by omega : C a b = 0 ∨ C a b = 1 ∨ C a b = 2) with eq|eq|eq <;>
    rw [eq] at k ⊢ <;> simp [force,k] at e <;> simp_all

/-- For n forced edges, each ten-bit word contains the pair and the colour.
The last eight bits specify the next split. -/
def follow (done : Nat → Nat → Nat → Bool) (s w : Nat) : Nat → Bool
  | 0 => ok (w / 16) (w % 16) && done s (w / 16) (w % 16)
  | n+1 =>
    let i := w / 16 % 16
    let j := w % 16
    let k := w / 256 % 4
    ok i j && force s i j k && follow done (put s i j k) (w / 1024) n

theorem follow_sound {f : Nat → Nat → Nat → Bool} (v : Valid C)
    (finish : ∀ s a b, Known C s → ok a b → f s a b → False)
    (w n : Nat) (h : Known C s) (e : follow f s w n) : False := by
  induction n generalizing s w with
  | zero =>
    simp only [follow,Bool.and_eq_true] at e
    exact finish s _ _ h e.1 e.2
  | succ n ih =>
    simp only [follow,Bool.and_eq_true] at e
    exact ih _ (h.forced v e.1.1 e.1.2) e.2

inductive Tree
  | d
  | b (w : Nat) (x y z : Tree)
open Tree

def check : Tree → Nat → Bool
  | d, _ => false
  | Tree.b w x y z, s =>
    follow (fun t i j =>
      (hit t i j 0 || check x (put t i j 0)) &&
      (hit t i j 1 || check y (put t i j 1)) &&
      (hit t i j 2 || check z (put t i j 2))) s (w / 128) (w % 128)

theorem check_sound (v : Valid C) (p : Tree) (h : Known C s) (e : check p s) : False := by
  induction p generalizing s with
  | d => simp [check] at e
  | b w x y z ix iy iz =>
    simp only [check] at e
    refine follow_sound v ?_ _ _ h e
    intro t i j u ij e'
    simp only [ok,decide_eq_true_eq,Bool.and_eq_true] at ij e'
    have hi := Nat.lt_trans ij.1 ij.2
    have ne := Nat.ne_of_lt ij.1
    have lim := v.col i j hi ij.2 ne
    rcases (by omega : C i j = 0 ∨ C i j = 1 ∨ C i j = 2) with eq|eq|eq
    · exact ix (u.more v hi ij.2 ne eq) (by simpa [u.free v hi ij.2 ne eq] using e'.1.1)
    · exact iy (u.more v hi ij.2 ne eq) (by simpa [u.free v hi ij.2 ne eq] using e'.1.2)
    · exact iz (u.more v hi ij.2 ne eq) (by simpa [u.free v hi ij.2 ne eq] using e'.2)
end Schur.TriangleTree
namespace Schur.TriangleTree

def stars (t : List Nat) (s : Nat) (x : Nat) : Nat :=
  match t with
  | [] => s
  | u :: t => stars t (put (put s 0 x (u / 3)) 1 x (u % 3)) (x+1)

def start (t : List Nat) : Nat := stars t (put 0 0 1 0) 2

def Absent (t : List Nat) : Prop := ∀ C : Graph, Valid C → Known C (start t) → False

theorem checked (t : List Nat) (p : Tree) (ok : check p (start t)) : Absent t :=
  fun _ v h => check_sound v p h ok
end Schur.TriangleTree
end

/- ThreeClasses -/
section
namespace Schur.Fan
open Price DoubleHit Reach TwoAcross
variable {E : Edges} {V P A B C H : List Nat} {c i j k x y z : Nat}

def No23 : Prop := ∀ {F : Edges} {L Q : List Nat}, Good F L Q → Q.length=3 →
    15 ≤ L.length → ∀ h ∈ Q, ∀ U W : List Nat, U.Nodup → W.Nodup →
    U ⊆ L → W ⊆ L → 3 ≤ U.length → 2 ≤ W.length →
    (∀ a ∈ U, ∀ b ∈ W, a ≠ b ∧ F a b = h) → False
end Schur.Fan
end

/- TriangleIndex -/
section
namespace Schur.TriangleTree
variable {F : Graph} {x y i j : Nat} {L R P U W : List Nat}

theorem down (g : Good F L P) (nd : R.Nodup) (sub : R ⊆ L) : Good F R P :=
  ⟨nd,g.colors,fun a ha b hb => g.symm a (sub ha) b (sub hb),
    fun a ha b hb => g.uses a (sub ha) b (sub hb),
    fun a ha b hb d hd => g.triangle a (sub ha) b (sub hb) d (sub hd)⟩

theorem reorder {f : Nat → Nat} {t : List Nat} (e : (R.map f).Perm t) :
    ∃ S, R.Perm S ∧ S.map f = t := by
  induction t generalizing R with
  | nil =>
    have h := e.length_eq
    simp at h
    subst R
    exact ⟨[],List.Perm.nil,rfl⟩
  | cons a t ih =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (e.mem_iff.mpr (List.mem_cons_self ..))
    have pm := List.perm_cons_erase hu
    have ee := (pm.map f).symm.trans e
    obtain ⟨S,hS,tS⟩ := ih ee.cons_inv
    exact ⟨u::S,pm.trans (hS.cons u),by simp [tS]⟩

def name (L : List Nat) (i : Nat) := L.getD i 0
def matrix (F : Graph) (L : List Nat) : Graph := fun i j => F (name L i) (name L j)

theorem name_eq (h : i < L.length) : name L i = L[i] := by
  simp [name,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

theorem name_mem (n : L.length=15) (h : i < 15) : name L i ∈ L := by
  rw [name_eq (n ▸ h : i < L.length)]
  exact List.getElem_mem _

theorem name_ne (nd : L.Nodup) (n : L.length=15) (a : i < 15) (b : j < 15)
    (ab : i ≠ j) : name L i ≠ name L j := by
  have hi : i < L.length := by omega
  have hj : j < L.length := by omega
  intro e
  apply ab
  apply (List.Nodup.getElem?_inj hi nd).mp
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,←name_eq hi,←name_eq hj,e]

theorem valid (g : Good F L [0,1,2]) (n : L.length = 15) : Valid (matrix F L) := by
  have neq := fun {a b} (ha : a < 15) (hb : b < 15) => name_ne g.vertices n ha hb
  refine ⟨fun _ _ a b => g.symm _ (name_mem n a) _ (name_mem n b),?_,?_⟩
  · intro a b ha hb ab
    have e := g.uses _ (name_mem n ha) _ (name_mem n hb) (neq ha hb ab)
    simp at e
    unfold matrix
    omega
  intro a b d ha hb hd ab ad bd r t
  exact g.triangle _ (name_mem n ha) _ (name_mem n hb) _ (name_mem n hd)
    (neq ha hb ab) (neq ha hd ad) (neq hb hd bd) r t.symm

def pair (F : Graph) (x y u : Nat) := 3 * F x u + F y u

theorem label_lt (g : Good F (x::y::R) [0,1,2]) (hu : i ∈ R) :
    F x i < 3 ∧ F y i < 3 := by
  have nd := g.vertices
  simp at nd
  have xi : x ≠ i := fun e => nd.1.2 (e.symm ▸ hu)
  have yi : y ≠ i := fun e => nd.2.1 (e.symm ▸ hu)
  have a := g.uses x (by simp) i (by simp [hu]) xi
  have b := g.uses y (by simp) i (by simp [hu]) yi
  simp at a b
  omega

theorem starFacts {C : Graph} (g : Valid C) {s z : Nat} (h : Known C s)
    (z2 : 2 ≤ z) (z15 : z + R.length ≤ 15)
    (inc : ∀ j, j < R.length → C 0 (z+j) = F x (name R j) ∧ C 1 (z+j) = F y (name R j)) :
    Known C (stars (R.map (pair F x y)) s z) := by
  induction R generalizing z s with
  | nil => exact h
  | cons a R ih =>
    rw [List.length_cons] at z15
    have az : z < 15 := by omega
    have b := inc 0 (by simp)
    have ea : C 0 z = F x a := b.1
    have eb : C 1 z = F y a := b.2
    have bnd := g.col 1 z (by decide) az (by omega)
    have ca : C 0 z = pair F x y a / 3 := by unfold pair; omega
    have cb : C 1 z = pair F x y a % 3 := by unfold pair; omega
    have p := h.more g (by decide) az (by omega) ca
    have q := p.more g (by decide) az (by omega) cb
    simp only [List.map_cons,stars]
    apply ih q (by omega) (by omega)
    intro j hj
    have d := inc (j+1) (by simp [hj])
    simpa only [name,List.getD_cons_succ,show z + (j+1) = z+1+j by omega] using d

theorem byProfile {t : List Nat} (g : Good F (x::y::R) [0,1,2]) (n : R.length=13)
    (uv : F x y = 0) (p : (R.map (pair F x y)).Perm t) (bad : Absent t) : False := by
  obtain ⟨S,pm,rfl⟩ := reorder p
  have ps := (pm.cons y).cons x
  have g' := down g (ps.nodup g.vertices) ps.symm.subset
  have sn := pm.length_eq.symm.trans n
  have v := valid g' (by simp [sn])
  apply bad _ v
  have e : matrix F (x::y::S) 0 1 = 0 := uv
  have h := (empty _).more v (by decide) (by decide) (by decide) e
  apply starFacts v h (by decide) (by omega)
  intro j _
  rw [Nat.add_comm 2 j]
  exact ⟨rfl,rfl⟩
end Schur.TriangleTree
end

/- TriangleProfile -/
section
namespace Schur.TriangleTree
open DoubleHit TwoAcross

def ordered (a b c d e f g h : Nat) :=
  List.replicate a 1 ++ List.replicate b 2 ++ List.replicate c 3 ++ List.replicate d 4 ++
  List.replicate e 5 ++ List.replicate f 6 ++ List.replicate g 7 ++ List.replicate h 8

structure Fits (a b c d e f g h : Nat) : Prop where
  sum : a+b+c+d+e+f+g+h = 13
  off : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ e ≤ 2 ∧ f ≤ 2 ∧ g ≤ 2
  box : 3 ≤ d
  row : a+b ≤ 4 ∧ c+d+e ≤ 5 ∧ f+g+h ≤ 5
  col : c+f ≤ 4 ∧ a+d+g ≤ 5 ∧ b+e+h ≤ 5
variable {F : Graph} {x y i j : Nat} {L R : List Nat}

theorem order (range : ∀ u ∈ L, 0 < u ∧ u < 9) :
    L.Perm (ordered (L.count 1) (L.count 2) (L.count 3) (L.count 4)
      (L.count 5) (L.count 6) (L.count 7) (L.count 8)) := by
  apply List.perm_iff_count.mpr
  intro k
  by_cases cases : 0 < k ∧ k < 9
  · rcases (by omega : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8) with
      a|a|a|a|a|a|a|a <;> subst k <;>
      simp [ordered,List.count_append,List.count_replicate]
  have z := List.count_eq_zero_of_not_mem (show k ∉ L from fun t => cases (range k t))
  have ne : ∀ x, 0 < x → x < 9 → x ≠ k := by omega
  simp only [ordered,List.count_append,List.count_replicate,beq_iff_eq,z]
  simp [ne 1 (by decide) (by decide),ne 2 (by decide) (by decide),
    ne 3 (by decide) (by decide),ne 4 (by decide) (by decide),
    ne 5 (by decide) (by decide),ne 6 (by decide) (by decide),
    ne 7 (by decide) (by decide),ne 8 (by decide) (by decide)]

theorem countPair (i : Nat) :
    (R.map (pair F x y)).count i = (fiber (pair F x y) i R).length := by
  simp [List.count_eq_length_filter,List.filter_map,fiber,Function.comp_def]

theorem off (q : Good F (x::y::R) [0,1,2]) (ip : i ∈ [0,1,2])
    (jp : j ∈ [0,1,2]) (ne : i ≠ j) :
    (R.map (pair F x y)).count (3*i+j) ≤ 2 := by
  rw [countPair]
  let A := fiber (pair F x y) (3*i+j) R
  have nd := q.vertices
  simp at nd
  have ad : A.Nodup := List.filter_sublist.nodup nd.2.2
  have sub : A ⊆ x::y::R := fun {_} h => List.mem_cons_of_mem x
    (List.mem_cons_of_mem y (inFiber.mp h).1)
  have fact (a) (h : a ∈ A) : (x ≠ a ∧ F x a = i) ∧ (y ≠ a ∧ F y a = j) := by
    obtain ⟨ar,k⟩ := inFiber.mp h
    unfold pair at k
    have hn := label_lt q ar
    have hj : j < 3 := by simp at jp; omega
    exact ⟨⟨fun e => nd.1.2 (e.symm ▸ ar),by omega⟩,⟨fun e => nd.2.1 (e.symm ▸ ar),by omega⟩⟩
  have ci := inStar q (by simp : x ∈ x::y::R) sub (fun a h => (fact a h).1)
  have cj := inStar q (by simp : y ∈ x::y::R) sub (fun a h => (fact a h).2)
  have r := trim q ad (fun _ h => sub h) ci
  have t := trim r ad (fun _ h => h) cj
  have jj := (List.mem_erase_of_ne (Ne.symm ne)).mpr jp
  exact (show Bound 1 2 from step zero) t (by rw [List.length_erase_of_mem jj,List.length_erase_of_mem ip];rfl)

theorem countStar (q : Good F (x::R) [0,1,2]) (ip : i ∈ [0,1,2]) :
    (R.map (F x)).count i ≤ 5 := by
  have a := q.neighbors (by simp : x ∈ x::R) i
  rw [List.erase_cons_head] at a
  have b := (show Bound 2 5 from step (step zero)) a (by rw [List.length_erase_of_mem ip];rfl)
  simpa [List.count_eq_length_filter,List.filter_map,fiber,Function.comp_def] using b

def caps (t : List Nat) : Prop := t.count 0 ≤ 5 ∧ t.count 1 ≤ 5 ∧ t.count 2 ≤ 5

theorem asCaps (q : Good F (x::y::R) [0,1,2]) (eq : F x y = 0)
    {T : List Nat} (h : (R.map (F x)).Perm T) : caps (0::T) := by
  have p : ((y::R).map (F x)).Perm (0::T) := by rw [List.map_cons,eq];exact h.cons _
  unfold caps
  rw [← p.count_eq,← p.count_eq,← p.count_eq]
  exact ⟨countStar q (by simp),countStar q (by simp),countStar q (by simp)⟩

theorem rows (q : Good F (x::y::R) [0,1,2]) (eq : F x y = 0)
    {T : List Nat} (h : (R.map (pair F x y)).Perm T) :
    caps (0::T.map (· / 3)) ∧ caps (0::T.map (· % 3)) := by
  have e := q.symm y (by simp) x (by simp)
  have p : (x::y::R).Perm (y::x::R) := List.Perm.swap .. 
  have r := down q (p.nodup q.vertices) p.symm.subset
  constructor
  · apply asCaps q eq
    have v := h.map (· / 3)
    rw [List.map_map] at v
    have a : R.map (F x) = R.map ((· / 3) ∘ (pair F x y)) := by
      apply List.map_congr_left
      intro u hu
      have := label_lt q hu
      simp only [Function.comp_apply,pair]
      omega
    rw [a]
    exact v
  apply asCaps r (e.trans eq)
  have v := h.map (· % 3)
  rw [List.map_map] at v
  have a : R.map (F y) = R.map ((· % 3) ∘ (pair F x y)) := by
    apply List.map_congr_left
    intro u hu
    have := label_lt q hu
    simp only [Function.comp_apply,pair]
    omega
  rw [a]
  exact v

theorem rangePair (q : Good F (x::y::R) [0,1,2]) (eq : F x y = 0) :
    ∀ u ∈ R.map (pair F x y), 0 < u ∧ u < 9 := by
  intro u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  have k := label_lt q ha
  have nd := q.vertices
  simp at nd
  have c := q.triangle x (by simp) y (by simp) a (by simp [ha]) nd.1.1
    (fun e => nd.1.2 (e.symm ▸ ha)) (fun e => nd.2.1 (e.symm ▸ ha))
  unfold pair
  omega

theorem profile (q : Good F (x::y::R) [0,1,2]) (eq : F x y = 0) (len : R.length=13)
    (many : 3 ≤ (R.map (pair F x y)).count 4) :
    ∃ a b c d e f g h, Fits a b c d e f g h ∧
      (R.map (pair F x y)).Perm (ordered a b c d e f g h) := by
  have p := order (rangePair q eq)
  refine ⟨_,_,_,_,_,_,_,_,?_,p⟩
  have n := p.length_eq
  have le := rows q eq p
  constructor
  · simpa [ordered,len,Nat.add_assoc] using n.symm
  · exact ⟨off (i:=0) (j:=1) q (by simp) (by simp) (by decide),
      off (i:=0) (j:=2) q (by simp) (by simp) (by decide),
      off (i:=1) (j:=0) q (by simp) (by simp) (by decide),
      off (i:=1) (j:=2) q (by simp) (by simp) (by decide),
      off (i:=2) (j:=0) q (by simp) (by simp) (by decide),
      off (i:=2) (j:=1) q (by simp) (by simp) (by decide)⟩
  · exact many
  · have u := le.1
    simp [caps,ordered,List.count_append,List.count_replicate] at u
    omega
  have u := le.2
  simp [caps,ordered,List.count_append,List.count_replicate] at u
  omega
end Schur.TriangleTree
end

/- TriangleSelect -/
section
namespace Schur.TriangleTree
open DoubleHit Reach
variable {F : Graph} {x y h k : Nat} {L P A R U W : List Nat}

def relabel (k h a : Nat) : Nat := if a=k then 0 else if a=h then 1 else 2

theorem inj {a b : Nat} (len : P.length=3) (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h)
    (ap : a ∈ P) (bp : b ∈ P) (e : relabel k h a = relabel k h b) : a = b := by
  by_cases ak : a = k
  · simp [relabel,ak] at e
    split at e <;> simp_all
  by_cases bk : b = k
  · simp [relabel,ak,bk] at e
    split at e <;> contradiction
  by_cases ah : a = h
  · simp [relabel,bk,ah,Ne.symm kh] at e
    simp_all
  by_cases bh : b = h
  · simp [relabel,ak,ah,bh,Ne.symm kh] at e
  apply Classical.byContradiction
  intro ab
  have le : [a,b,k,h].length ≤ P.length := by
    apply card_subset
    · simp [ak,ah,bk,bh,ab,kh]
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  simp [len] at le

theorem recolor (g : Good F L P) (p : P.length=3) (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h) :
    Good (fun a b => relabel k h (F a b)) L [0,1,2] := by
  refine ⟨g.vertices,by decide,?_,?_,?_⟩
  · intro a ha b hb
    rw [g.symm a ha b hb]
  · intro a ha b hb _
    unfold relabel
    split <;> first | decide | split <;> decide
  intro a ha b hb c hc ab ac bc dab e
  have u := inj p kp hp kh (g.uses a ha b hb ab) (g.uses a ha c hc ac) dab
  exact g.triangle a ha b hb c hc ab ac bc u
    (inj p kp hp kh (g.uses b hb c hc bc) (g.uses a ha b hb ab) e)

theorem extend (g : Good F L P) (n : 15 ≤ L.length) (ad : A.Nodup)
    (sub : A ⊆ L) (al : A.length = 5) :
    ∃ B, B.length = 10 ∧ Good F (A ++ B) P := by
  let D := rest L A
  have len : A.length + D.length = L.length := restLength g.vertices ad sub
  have dn : D.Nodup := List.filter_sublist.nodup g.vertices
  have inside {x} (t : x ∈ D.take 10) : x ∈ L ∧ x ∉ A := by
    have u : x ∈ D := List.mem_of_mem_take t
    simpa [D,rest] using u
  refine ⟨D.take 10,by rw [List.length_take];omega,down g ?_ ?_⟩
  · exact List.nodup_append.mpr ⟨ad,(List.take_sublist _ _).nodup dn,
      fun a ha _ hb e => (inside hb).2 (e ▸ ha)⟩
  intro u hu
  exact (List.mem_append.mp hu).elim (fun a => sub a) (fun a => (inside a).1)

def AllCases : Prop := ∀ a b c d e f g j, Fits a b c d e f g j →
    Absent (ordered a b c d e f g j)

theorem reduction (table : AllCases) : Schur.Fan.No23 := by
  intro F L P g p n h hp U W ud wd ul wl un wn cross
  obtain ⟨x,hx,y,hy,xy⟩ := takeTwo wd wn
  have xl := wl hx
  have yl := wl hy
  have nx : x ∉ U := fun e => (cross x e x hx).1 rfl
  have ny : y ∉ U := fun e => (cross y e y hy).1 rfl
  have kp := g.uses x xl y yl xy
  have kh : F x y ≠ h := by
    obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (show 0 < U.length by omega)
    have r := cross a ha x hx
    have s := cross a ha y hy
    exact fun e => g.triangle a (ul ha) x xl y yl r.1 s.1 xy (r.2.trans s.2.symm)
      (e.trans r.2.symm)
  let A := U.take 3
  have al : A.length = 3 := by simp only [A,List.length_take];omega
  have ad : A.Nodup := (List.take_sublist _ _).nodup ud
  have ar : A ⊆ U := List.take_subset .. 
  have dn : (x::y::A).Nodup := List.nodup_cons.mpr
    ⟨fun w => (List.mem_cons.mp w).elim xy (fun e => nx (ar e)),
     List.nodup_cons.mpr ⟨fun e => ny (ar e),ad⟩⟩
  have sub : x::y::A ⊆ L := List.cons_subset.mpr
    ⟨xl,List.cons_subset.mpr ⟨yl,fun {_} a => ul (ar a)⟩⟩
  obtain ⟨B,bl,t⟩ := extend g n dn sub (by simp [al])
  let R := A ++ B
  let G : Graph := fun a b => relabel (F x y) h (F a b)
  have q : Good G (x::y::R) [0,1,2] := recolor t p kp hp kh
  have ll : R.length = 13 := by simp [R,al,bl]
  have eq : G x y = 0 := by simp [G,relabel]
  have shared : 3 ≤ (R.map (pair G x y)).count 4 := by
    rw [countPair,←al]
    apply card_subset ad
    intro a ha
    have e := (g.symm x xl a (ul (ar ha))).trans (cross a (ar ha) x hx).2
    have f := (g.symm y yl a (ul (ar ha))).trans (cross a (ar ha) y hy).2
    exact inFiber.mpr ⟨List.mem_append_left _ ha,by simp [pair,G,relabel,e,f,Ne.symm kh]⟩
  obtain ⟨a,b,c,d,e,f,m,j,hfit,pm⟩ := profile q eq ll shared
  exact byProfile q ll eq pm (table a b c d e f m j hfit)
end Schur.TriangleTree
end

/- StarExchange -/
section

/-! A smaller search for the 15-vertex obstruction. Two vertices may
be exchanged exactly when the current partial table permits it. For
two edges with two possible colours, only three children are needed. -/
namespace Schur.TriangleTree
namespace Exchange
variable {C : Graph} {s a b x y z u v k : Nat}

def change (a b x : Nat) := if x=a then b else if x=b then a else x

theorem within (ha : a<15) (hb : b<15) (hx : x<15) : change a b x < 15 := by
  unfold change
  split
  · exact hb
  split
  · exact ha
  exact hx

theorem twice (a b x : Nat) : change a b (change a b x) = x := by
  by_cases p : x=a
  · subst x
    by_cases q : a=b
    · simp [change,q]
    simp [change,Ne.symm q]
  by_cases q : x=b
  · simp [change,q,show b≠a by omega]
  simp [change,p,q]

theorem distinct {a b : Nat} (h : x≠y) : change a b x ≠ change a b y := by
  intro e
  exact h ((twice a b x).symm.trans ((congrArg (change a b) e).trans (twice a b y)))

def swap (C : Graph) (a b : Nat) : Graph :=
  fun x y => C (change a b x) (change a b y)

theorem valid (g : Valid C) (ha : a<15) (hb : b<15) : Valid (swap C a b) :=
  ⟨fun _ _ hx hy => g.symm _ _ (within ha hb hx) (within ha hb hy),
   fun _ _ hx hy e => g.col _ _ (within ha hb hx) (within ha hb hy) (distinct e),
   fun _ _ _ hx hy hz e f h => g.tri _ _ _ (within ha hb hx) (within ha hb hy)
     (within ha hb hz) (distinct e) (distinct f) (distinct h)⟩

def twins (s a b : Nat) :=
  (List.range 15).all fun z => z==a || z==b || (List.range 3).all fun k =>
    (s.testBit (pos a k + z) == s.testBit (pos b k + z)) &&
    (s.testBit (pos z k + a) == s.testBit (pos z k + b))

theorem sides (t : twins s a b) (hz : z<15) (hk : k<3) (za : z≠a) (zb : z≠b) :
    s.testBit (pos a k + z) = s.testBit (pos b k + z) ∧
    s.testBit (pos z k + a) = s.testBit (pos z k + b) := by
  have h := List.all_eq_true.mp t z (List.mem_range.mpr hz)
  simp only [beq_eq_false_iff_ne.mpr za,beq_eq_false_iff_ne.mpr zb,Bool.false_or] at h
  simpa using List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem known (g : Valid C) (h : Known C s) (t : twins s a b)
    (ha : a<15) (hb : b<15) (ab : a≠b) : Known (swap C a b) s := by
  intro x y k hx hy hk q
  obtain ⟨ne,old⟩ := h x y k hx hy hk q
  refine ⟨ne,?_⟩
  by_cases p : x=a
  · subst x
    by_cases w : y=b
    · subst y
      simpa [swap,change,Ne.symm ab] using (g.symm b a hb ha).trans old
    have e := (sides t hy hk (Ne.symm ne) w).1
    rw [e] at q
    simpa [swap,change,Ne.symm ne,w] using (h b y k hb hy hk q).2
  by_cases p' : x=b
  · subst x
    by_cases w : y=a
    · subst y
      simpa [swap,change,p] using (g.symm a b ha hb).trans old
    have e := (sides t hy hk w (Ne.symm ne)).1
    rw [←e] at q
    simpa [swap,change,p,w,Ne.symm ne] using (h a y k ha hy hk q).2
  have e := (sides t hx hk p p').2
  by_cases w : y=a
  · subst y
    rw [e] at q
    simpa [swap,change,p,p'] using (h x b k hx hb hk q).2
  by_cases w' : y=b
  · subst y
    rw [←e] at q
    simpa [swap,change,p,p',w] using (h x a k hx ha hk q).2
  simpa [swap,change,p,p',w,w'] using old

def binary (s a z u v : Nat) :=
  (u==0 || v==0 || hit s a z 0) && (u==1 || v==1 || hit s a z 1) &&
  (u==2 || v==2 || hit s a z 2)

theorem options (g : Valid C) (h : Known C s) (ha : a<15) (hz : z<15)
    (az : a≠z) (e : binary s a z u v) : C a z=u ∨ C a z=v := by
  have b := g.col _ _ ha hz az
  have l := h.free g ha hz az rfl
  rcases (by omega : C a z=0 ∨ C a z=1 ∨ C a z=2) with c|c|c <;>
    rw [c] at l ⊢ <;> simp [binary,l] at e <;> grind

end Exchange
end Schur.TriangleTree
end

/- ExchangeCheck -/
section

/-! The split (u,v) covers (v,u) only after rechecking that the
two endpoints can be exchanged at *this* state of the search. -/
namespace Schur.TriangleTree.Exchange
variable {C : Graph} {s a b z u v : Nat}

inductive Plan where
  | basic (p : Tree)
  | pair (w z u v : Nat) (p q r : Plan)

def extend (test : Nat → Bool) (s a b z u v : Nat) : Bool :=
  let t := put s a z u
  hit t b z v || test (put t b z v)

def check : Plan → Nat → Bool
  | .basic p, s => TriangleTree.check p s
  | .pair w z u v p q r, s =>
    follow (fun t i j =>
      (z < 15 && z != i && z != j) && twins t i j &&
      binary t i z u v && binary t j z u v &&
      extend (check p) t i j z u u &&
      extend (check q) t i j z u v &&
      extend (check r) t i j z v v) s (w / 128) (w % 128)

def Correct (test : Nat → Bool) :=
  ∀ {D : Graph} {s : Nat}, Valid D → Known D s → test s → False

theorem extend_sound {test : Nat → Bool} (ih : Correct test) (g : Valid C) (h : Known C s)
    (ha : a<15) (hb : b<15) (hz : z<15) (az : a≠z) (bz : b≠z)
    (first : C a z=u) (second : C b z=v) (e : extend test s a b z u v) : False := by
  have t := h.more g ha hz az first
  exact ih g (t.more g hb hz bz second) (by simpa [extend,t.free g hb hz bz second] using e)

theorem sound (p : Plan) : Correct (check p) := by
  induction p with
  | basic cert =>
    intro C s g h ok
    exact check_sound g cert h ok
  | pair w z u v p q r ip iq ir =>
    intro C s g h good
    simp only [check] at good
    refine follow_sound g ?_ _ _ h good
    intro t a b H eq e
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at eq e
    obtain ⟨ab,hb⟩ := eq
    have ha := Nat.lt_trans ab hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,za⟩,zb⟩,sym⟩,left⟩,right⟩,ll⟩,lr⟩,rr⟩ := e
    have az := Ne.symm za
    have bz := Ne.symm zb
    rcases options g H ha hz az left with U|U <;> rcases options g H hb hz bz right with V|V
    · exact extend_sound ip g H ha hb hz az bz U V ll
    · exact extend_sound iq g H ha hb hz az bz U V lr
    · have Y := known g H sym ha hb (Nat.ne_of_lt ab)
      apply extend_sound iq (valid g ha hb) Y ha hb hz az bz _ _ lr
      · simpa [swap,change,za,zb] using V
      · simpa [swap,change,za,zb,Ne.symm (Nat.ne_of_lt ab)] using U
    exact extend_sound ir g H ha hb hz az bz U V rr

theorem proved (t : List Nat) (p : Plan) (pass : check p (start t)) : Absent t :=
  fun _ g h => sound p g h pass

end Schur.TriangleTree.Exchange
end

/- ExchangeLabels -/
section

/-! Relabel two stars at once. The list of labels is tested by the kernel
on every directed edge, independent of the procedure suggesting the map. -/
namespace Schur.TriangleTree.Exchange

def at15 (p a : Nat) := (p >>> (4*a)) % 16
def recolor (d : Bool) (a : Nat) := if d then change 1 2 a else a

theorem invol (d : Bool) (a : Nat) : recolor d (recolor d a)=a := by
  cases d
  · rfl
  exact twice 1 2 a

theorem small {a} (d : Bool) (h : a<3) : recolor d a<3 := by
  unfold recolor change
  grind

def relabelTest (A B : List Nat) (p : Nat) (d : Bool) :=
  (List.range 15).all fun x =>
    at15 p x < 15 && (List.range 15).all fun y =>
      (x==y || at15 p x != at15 p y) && (List.range 3).all fun k =>
        !(start B).testBit (pos x k+y) ||
        (start A).testBit (pos (at15 p x) (recolor d k) + at15 p y)

theorem relabel (A B : List Nat) (p : Nat) (d : Bool)
    (old : Absent B) (pass : relabelTest A B p d) : Absent A := by
  intro C g h
  let f := at15 p
  let D := fun x y => recolor d (C (f x) (f y))
  have each {x} (hx : x<15) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass x (List.mem_range.mpr hx))
  have inside {x} (hx : x<15) : f x<15 := of_decide_eq_true (each hx).1
  have pair {x y} (hx : x<15) (hy : y<15) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (each hx).2 y (List.mem_range.mpr hy))
  have inj {x y} (hx : x<15) (hy : y<15) (ne : x≠y) : f x ≠ f y := by
    simpa [f,ne] using (pair hx hy).1
  have back {x y u v} (e : D x y = D u v) : C (f x) (f y) = C (f u) (f v) := by
    have a := congrArg (recolor d) e
    simpa only [D,invol] using a
  refine old D ⟨?_,?_,?_⟩ ?_
  · exact fun _ _ hx hy => congrArg (recolor d) (g.symm _ _ (inside hx) (inside hy))
  · exact fun _ _ hx hy ne => small d (g.col _ _ (inside hx) (inside hy) (inj hx hy ne))
  · intro x y z hx hy hz a b c e u
    exact g.tri _ _ _ (inside hx) (inside hy) (inside hz)
      (inj hx hy a) (inj hx hz b) (inj hy hz c) (back e) (back u)
  intro x y k hx hy hk bit
  have e := List.all_eq_true.mp (pair hx hy).2 k (List.mem_range.mpr hk)
  obtain ⟨n,c⟩ := h _ _ _ (inside hx) (inside hy) (small d hk) (by simpa [bit,f] using e)
  exact ⟨fun q => n (congrArg f q),(congrArg (recolor d) c).trans (invol d k)⟩

end Schur.TriangleTree.Exchange
end

/- ExchangeCases -/
section

/- Generated by exchange23.py. All splitting and exchanges are kernel-checked. -/
namespace Schur.TriangleTree.Exchange
open Tree
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private def leaf (n : Nat) : Tree := Tree.b n d d d

private def sub0_0 : Plan :=
  (Plan.pair 0x3380 9 0 2 (Plan.pair 0xcf3381 3 1 2 (Plan.basic (leaf 0xfd3701)) (Plan.basic (Tree.b 0x572fd3702 (Tree.b 0x4f4d35b3e8f91e19ae707 (Tree.b 0xf14e299122471605 (leaf 0x1191401) d (leaf 0x46b14465123404)) d (Tree.b 0xf0134489183 (leaf 0x5514a5a16498ce5194487) d (leaf 0xd01401))) (Tree.b 0x1399d4e39a364f83d4745688 (Tree.b 0x3c00 (leaf 0x45470c7078a6458134d04644894d13140c) d (leaf 0x1183401)) d (leaf 0x581301)) d)) (Plan.basic d)) (Plan.basic (Tree.b 0x6680 (Tree.b 0x2c97d1e39d4d15cd686 (Tree.b 0x1132b01 (leaf 0xd12c01) d (Tree.b 0x6c3c01 d (Tree.b 0xf92e8b91aabd3705 (leaf 0x119360b1340cf2b85) d (Tree.b 0x16498ce02 (Tree.b 0x3600 (leaf 0xb4954d4b6a4b1305) d (leaf 0x1182c4d03383)) d (leaf 0x489181))) (Tree.b 0xf936adc364bc9a85 (leaf 0x3eaf53382) d (Tree.b 0x16498ce02 (leaf 0x5514a5a12a471305) d (leaf 0x489181))))) d (Tree.b 0x44b372dab42b84 (Tree.b 0xd93401 (leaf 0x47271464dcb6cfabd0f1338f94e0a) d (leaf 0xfabd4f03e53946b1c464dc9b09)) d (leaf 0xf02c01))) (Tree.b 0x2597d1d15ad70f94e19c5e88 d (Tree.b 0xb34d81 (Tree.b 0x1132b01 (leaf 0xd12c01) d (leaf 0x1183c01)) d (leaf 0x2e2b62b82)) (Tree.b 0x4480 (Tree.b 0xb33401 (leaf 0xb12b01) d (Tree.b 0x22b372dab82b84 (Tree.b 0xad2e81 (Tree.b 0x58365192c0f13385 (leaf 0x4f1301) d (Tree.b 0x70c5a98a3857122521344e1409 d (leaf 0x3726d1b86aaf51d1d86) (leaf 0xf4a54d4b5c8d1b8789b07))) d (Tree.b 0x58464d833cf02c05 (leaf 0x511381) d (Tree.b 0x6cb5a8e15c4894c4e1307 d (leaf 0x472711b86aaf4dd1d86) (leaf 0x474dcb68d49c04)))) (Tree.b 0x492601 d (Tree.b 0x1480 (leaf 0x511301) d (leaf 0x4e1281)) (Tree.b 0x1544e1602 d (leaf 0x511305296cfa1bcf4bf45c1589) (leaf 0xfcbd45c9183))) d)) d (leaf 0x1183c01))) d)) (Plan.basic (Tree.b 0x19a3381 (Tree.b 0xb31e39d4d15cd685 (Tree.b 0x4480 (Tree.b 0x712c01 d (Tree.b 0xd92e8b91aabd4705 (leaf 0x36ad52b02) d (Tree.b 0x16498ce02 (Tree.b 0x3e00 (leaf 0x119340f12b83) d (Tree.b 0x4600 (leaf 0xb495514c6a4b1405) d (leaf 0xf03401))) d (leaf 0x489181))) (Tree.b 0xd946b1c464bc9a85 (leaf 0x36ad53402) d (Tree.b 0x16498ce02 (leaf 0x5514a5a12a471405) d (leaf 0x489181)))) d (leaf 0xf03401)) d (leaf 0xae2b01)) (leaf 0xf8365386703) d)))

private def sub0_1 : Plan :=
  (Plan.pair 0x1a3569a02 9 0 1 (Plan.pair 0x1a00 13 0 1 (Plan.basic (Tree.b 0x13cce81 (leaf 0x9c9f01) (leaf 0x2727c6f02) d)) (Plan.pair 0x156ce81 12 0 1 (Plan.pair 0x5580 13 0 1 (Plan.basic (Tree.b 0x6f00 (leaf 0x17cd701) (leaf 0x13c2701) d)) (Plan.pair 0xcee681 9 0 2 (Plan.pair 0xcf3381 12 0 2 (Plan.basic (Tree.b 0x1134e01 (leaf 0xf13401) d (leaf 0x3c4d04602))) (Plan.basic (Tree.b 0x1bd4e01 (Tree.b 0x44b9d2597d1d35ccf09c9f08 (leaf 0xf13401) d (Tree.b 0x583c4d04603 (leaf 0x511301) d (Tree.b 0x1ba52134501384 d (leaf 0xda16d1a1c2914531735c94b50991b28d238d) (leaf 0x3705d470909c516c54d51dad7230789b0c)))) (leaf 0x13c2701) d)) (Plan.basic d)) (Plan.basic (Tree.b 0x6f00 (Tree.b 0x4e39d2597d1d35ccf09c9f08 (leaf 0x2326d364991e04) d (Tree.b 0x1123e01 (Tree.b 0xb33401 (leaf 0xb12b01) d (Tree.b 0x4d2b82b82 (Tree.b 0x1b00 d (leaf 0x11c2f0b12b0cf3c119374d835ad5253151c291230f) (leaf 0x474dc36cfa1ba8f3d2f63c4d7338d82651845b15252d4a34909c14)) d (Tree.b 0xd64dcf6bd4b6ad05 d (Tree.b 0x1b00 d (leaf 0x46cb03c4ce364bb2606aa288e9b87946114c5c70a448d1d92) (leaf 0x460f1338ad2ec981aa8a23a6f1db1736879360d4a34909c12)) (leaf 0x45a769c46ca304)))) d (leaf 0x1183c01))) (leaf 0x13c2701) d)) (Plan.basic (Tree.b 0x1bc3381 (Tree.b 0x4e39c5f35c9f04 (Tree.b 0x44c991e02 (leaf 0x242714602) d (leaf 0xf03401)) d (leaf 0xf83601)) (leaf 0x13c2701) d))) (Plan.basic d)) (Plan.basic (Tree.b 0x6680 (Tree.b 0x6f17ad682 (leaf 0x19cdf01) (leaf 0x13c2701) d) (Tree.b 0x1bc5e81 (leaf 0x6715cdf02) (leaf 0x13c2701) d) d)) (Plan.basic d)) (Plan.basic d)) (Plan.pair 0x6f00 3 0 1 (Plan.basic (leaf 0x6f33cce82)) (Plan.pair 0x1564f3bc26b3a2705 12 0 1 (Plan.basic (Tree.b 0x6680 (leaf 0x17ad681) (leaf 0x5f35c6702) d)) sub0_0 (Plan.basic d)) (Plan.basic (leaf 0x6f09c2682))) (Plan.basic d))


theorem case0 : Absent [1, 2, 2, 3, 4, 4, 4, 5, 6, 6, 7, 8, 8] := by
  apply proved _ sub0_1
  decide +kernel

private def sub2_0 : Plan :=
  (Plan.pair 0x1a00 14 0 1 (Plan.basic (Tree.b 0x19aef01 (leaf 0x989e01) (leaf 0x262786702) d)) (Plan.pair 0xacef01 7 0 2 (Plan.pair 0x2b00 8 0 2 (Plan.basic (Tree.b 0xf33c01 (leaf 0xd32c81) d (leaf 0x34cb24482))) (Plan.basic (Tree.b 0xf33c01 (leaf 0xd32c81) d (Tree.b 0xf634cb24483 (Tree.b 0x1380 (Tree.b 0x19b1581 (leaf 0x989e01) (Tree.b 0x178262786703 (Tree.b 0x2da765ec4692496df06 d (Tree.b 0x5580 (leaf 0x15ad601) (leaf 0x158b65189c06b1d15d140534d9162324d35ad52d0f) d) (Tree.b 0x1b2911485145936b588a9288 (leaf 0x4e4f824c8e9bc70474dc9c88) d (leaf 0x4e4b89ca6a1c04))) (Tree.b 0x2d97ca5c4891c765e86 d (Tree.b 0x5580 (leaf 0x15cd681) (leaf 0x15cb751ca408b25159140534d9161b24d35ad52d0f) d) (Tree.b 0x232711485145936b586a9288 (leaf 0x4f4fc1cc6ea3c90464d8a488) d (leaf 0x4f4bca4a8a2404))) d) d) d (leaf 0x521401)) d (leaf 0x1364581)))) (Plan.basic d)) (Plan.pair 0x4480 5 0 2 (Plan.basic (leaf 0x44cf33c02)) (Plan.basic (Tree.b 0xf63cd12344f03485 (Tree.b 0x4e45ab74d83 (leaf 0x571481) d (Tree.b 0x17b15a4c1403 (Tree.b 0x6680 (leaf 0x989e01) (Tree.b 0x15a262786703 (Tree.b 0x1dcd6b54b4d584 d (leaf 0x56058b64f85e08c9b85511a492586b1d0c) (leaf 0x5705cb74fc5f28e22855252961b448918c)) (leaf 0x15c5601) d) d) (Tree.b 0x19c5f01 (leaf 0x19ade0989e03) (leaf 0x19a2601) d) d)) d (Tree.b 0x13ad64582 (Tree.b 0x17a4dc561424b1485 (Tree.b 0x6680 (leaf 0x989e01) (Tree.b 0x15a262786703 (Tree.b 0x1dcb6ad4d4d584 d (leaf 0x56058ae5385e08a9c85511a492586d1d0c) (leaf 0x5705caf53c5f29223055252961ac48918c)) (leaf 0x15c5601) d) d) (Tree.b 0x19c5f01 (leaf 0x19ade0989e03) (leaf 0x19a2601) d) d) d (leaf 0x561401)))) (Plan.basic (leaf 0x448d23402))) (Plan.basic d)) (Plan.basic d))


theorem case2 : Absent [1, 2, 2, 3, 3, 4, 4, 4, 6, 7, 8, 8, 8] := by
  apply proved _ (Plan.pair 0x1a4ac9a02 13 0 1 sub2_0 (Plan.pair 0x6700 3 0 1 (Plan.basic (leaf 0x6f39ce682)) (Plan.pair 0xac6f39c2639a2705 7 0 2 (Plan.pair 0x2b00 8 0 2 (Plan.basic (Tree.b 0xf33c01 (leaf 0xd32c81) d (leaf 0x34cb24482))) (Plan.basic (Tree.b 0xf33c01 (leaf 0xd32c81) d (Tree.b 0xf634cb24483 (Tree.b 0x1380 (Tree.b 0x1791581 (Tree.b 0x5600 (Tree.b 0x76d581 d (Tree.b 0x2db5c56b7a5f446924971d08 d (leaf 0x450511c31c45cdc23054934d6b506b2d0c) (leaf 0x4f27314851459372f2b41b4d4b588a928c)) (Tree.b 0x2db5a5737c5ec94a5c489188 d (leaf 0x450512431a45cda1b054934d6b508b2d0c) (leaf 0x4ea9314851459372eab4234d4b586a928c))) (leaf 0x15c5681) d) (leaf 0x17c5e81) d) d (leaf 0x521401)) d (leaf 0x1364581)))) (Plan.basic d)) (Plan.pair 0x4480 5 0 2 (Plan.basic (leaf 0x44cf33c02)) (Plan.basic (Tree.b 0xf63cd12344f03485 (Tree.b 0x17845ab74d83 (Tree.b 0x5600 (Tree.b 0x1dcd6b54b4d584 d (Tree.b 0x2335c56cbade97d2586b1d08 (leaf 0x4e8dab64f83d46ebf4dca488) (leaf 0x3f4dc9bc6c3684) d) (Tree.b 0x1580 (leaf 0x511381) d (leaf 0x15a16adb3e97aa388a15494a586d13a4c14c48918f))) (leaf 0x15c5681) d) (leaf 0x17c5e81) d) d (Tree.b 0x13ad64582 (Tree.b 0x1784dc561424b1485 (Tree.b 0x5600 (Tree.b 0x1dcb6ad4d4d584 d (leaf 0x5705caf53c5f08a9c85511a492586d1d0c) (leaf 0x5685aaed3a5ea9223055252961ac48918c)) (leaf 0x15c5681) d) (leaf 0x17c5e81) d) d (leaf 0x561401)))) (Plan.basic (leaf 0x448d23402))) (Plan.basic d)) (Plan.basic (leaf 0x6709c2602))) (Plan.basic d))
  decide +kernel

private def sub6_0 : Plan :=
  (Plan.pair 0x5e26c3402 4 0 1 (Plan.pair 0x178de01 10 0 1 (Plan.pair 0x5e00 13 0 1 (Plan.basic (Tree.b 0x17ca681 (leaf 0x1bca701) (leaf 0x6f29c6702) d)) (Plan.basic (Tree.b 0xf32535aa683 (Tree.b 0x17c2c4f033a4b2b86f1387 (leaf 0x1bca701) (Tree.b 0x121bcd729c6704 d (Tree.b 0x2280 (Tree.b 0x2480 d (Tree.b 0x4e80 (Tree.b 0x11d4f2fb1683 (leaf 0x3727d1702) (leaf 0x3727c3f2f72dc5c162b93e08f240a) d) d (Tree.b 0x4680 (leaf 0x36a7b1682) (Tree.b 0x1d1152402 d (leaf 0x13c1747c1e83) (leaf 0x4f05d1f07a9a04)) d)) (Tree.b 0x11aa408c9a03 (leaf 0x7b1681) d (Tree.b 0x3e80 (leaf 0xb695cf63d48ebf07d1705b1e89) (leaf 0xfcbdcb61f45c162b93e0f52389) d))) d (Tree.b 0x8cad01 (Tree.b 0xfaa381 (leaf 0x36cba2f26b1a27b1685d3f08) d (leaf 0x3727c3f4bc2ec5c1686)) (Tree.b 0x36c691302 (leaf 0x4f29223afb1685d3706) d (leaf 0x4ea9223afc3745c1686)) d)) (Tree.b 0x8c9a01 (Tree.b 0xfaa381 (Tree.b 0x474fd1e82 (leaf 0xbc9701) (leaf 0x1705a951152404) d) d (Tree.b 0x4680 (leaf 0xba9681) (leaf 0x3f07d1705a951152406) d)) d (Tree.b 0x8a152d49303 (Tree.b 0x13aa481 (leaf 0x370d92e26b2ea791625b1e87d4f0a) d (leaf 0x1152431a1e83)) (Tree.b 0xbb1a81 (leaf 0x4ea9223afd1e87d2f06) d (leaf 0x4f29223afa2f47c1e86)) d))) d) d (leaf 0xf01b81))) (Plan.basic d)) (Plan.pair 0x6f00 11 0 1 (Plan.basic (leaf 0x6f29ca682)) (Plan.basic (leaf 0x1bca719c66b5aa685)) (Plan.basic (leaf 0x6f19c6682))) (Plan.basic d)) (Plan.pair 0x6f00 4 0 1 (Plan.basic (leaf 0x6f37cde82)) (Plan.pair 0x5e99cde82 10 0 1 (Plan.pair 0x6700 10 0 1 (Plan.basic d) (Plan.basic (leaf 0x19ade01)) (Plan.basic (Tree.b 0xf32501 (Tree.b 0x482c4f033a4b2b86f1387 d (Tree.b 0x2280 (Tree.b 0x2480 d (Tree.b 0x4e00 (Tree.b 0x4753d1602 (leaf 0x3727d1702) (Tree.b 0x1d1152402 d (leaf 0x7c1e01) (leaf 0x1f0789a02)) d) d (Tree.b 0x4600 (leaf 0x362791602) (Tree.b 0x1d1152402 d (leaf 0x13c1747c1e03) (leaf 0x4f05d1f0789a04)) d)) (Tree.b 0x118a408c9a03 (leaf 0x791601) d (Tree.b 0x3e00 (leaf 0x4e3343d48ebf07d170591e08) (leaf 0x13d1f07916138cd0f52387) d))) d (Tree.b 0x8cad01 (Tree.b 0xf8a381 (leaf 0x364b82f26b1a2791605d3f08) d (leaf 0x3727c3f4bc2e45c1606)) (Tree.b 0x364691302 (leaf 0x4f29223af91605d3706) d (leaf 0x4e29223afc3745c1606)) d)) (Tree.b 0x8c9a01 (Tree.b 0xf8a381 (Tree.b 0x474fd1e02 (leaf 0xbc9701) (leaf 0x17058951152404) d) d (Tree.b 0x4600 (leaf 0xb89601) (leaf 0x3f07d17058951152406) d)) d (Tree.b 0x8a152d49303 (Tree.b 0x138a481 (leaf 0x370d92e2591e07d4f06) d (leaf 0x115243181e03)) (Tree.b 0xb91a81 (leaf 0x4e29223afd1e07d2f06) d (leaf 0x4f29223af82f47c1e06)) d))) d (leaf 0xf01b81)))) (Plan.basic (Tree.b 0x5600 (leaf 0x1bc66b78d703) (leaf 0x17c573bc6683) d)) (Plan.basic d)) (Plan.basic (leaf 0x6f19c6682))) (Plan.pair 0x1785e01 10 0 1 (Plan.basic d) (Plan.basic (Tree.b 0x5e80 (leaf 0x19ad681) (Tree.b 0x17c2681 (leaf 0x19cd701) (leaf 0x1bc2701) d) d)) (Plan.pair 0x5e00 13 0 1 (Plan.basic d) (Plan.basic (Tree.b 0xf32515a2683 (Tree.b 0x17c2c4f033a4b2b86f1387 (leaf 0x1bce701) (Tree.b 0x1219cef15c2704 d (Tree.b 0x2280 (Tree.b 0x2480 d (Tree.b 0x4d80 (Tree.b 0x1194e2f71583 (leaf 0x362791602) (leaf 0x362783e2fb2ec58172bd3f08f240a) d) d (Tree.b 0x4580 (leaf 0x35a771582) (Tree.b 0x1d1152402 d (leaf 0x138164781d83) (leaf 0x4e0591e0769a04)) d)) (Tree.b 0x116a408c9a03 (leaf 0x771581) d (Tree.b 0x3d80 (leaf 0xba96cfa3d48ebe079160571d89) (leaf 0xfabe4ba1e458172bd3f0f52389) d))) d (Tree.b 0x8cad01 (Tree.b 0xf6a381 (leaf 0x35cb62e26b1a277158593e08) d (leaf 0x362783e4b82dc581586)) (Tree.b 0x35c691302 (leaf 0x4e29223af7158593606) d (leaf 0x4da9223af8364581586)) d)) (Tree.b 0x8c9a01 (Tree.b 0xf6a381 (Tree.b 0x464f91d82 (leaf 0xb89601) (leaf 0x16056951152404) d) d (Tree.b 0x4580 (leaf 0xb69581) (leaf 0x3e07916056951152406) d)) d (Tree.b 0x8a152d49303 (Tree.b 0x136a481 (leaf 0x360d72da571d8794e06) d (leaf 0x115243161d83)) (Tree.b 0xb71a81 (leaf 0x4da9223af91d8792e06) d (leaf 0x4e29223af62e4781d86)) d))) d) d (leaf 0xf01b81))) (Plan.basic (Tree.b 0x17c2681 (leaf 0x6f09ce702) (leaf 0x1bc2701) d)))))

private def sub6_1 : Plan :=
  (Plan.pair 0x5e0ae9b24a348cf2c86 4 0 1 (Plan.pair 0x178de01 10 0 1 (Plan.pair 0x5e00 13 0 1 (Plan.basic (Tree.b 0x17ca681 (leaf 0x1bca701) (leaf 0x6f29c6702) d)) (Plan.basic (Tree.b 0x17d2535aa683 (leaf 0x1bca701) (Tree.b 0x121bcd729c6704 d (Tree.b 0x2280 (Tree.b 0x2400 d (Tree.b 0x4680 (Tree.b 0xfcced1d1683 (leaf 0x3727d1702) (leaf 0xdc9f13d17058ae538cdcf63d093238b) d) d (Tree.b 0x3e80 (leaf 0x36a7b1682) (Tree.b 0x1d0f52382 d (leaf 0x11c1747c1e83) (leaf 0x4705d1f07a9a04)) d)) (Tree.b 0xfaa388c9a03 (leaf 0x7b1681) d (Tree.b 0x4e80 (leaf 0x3627946114c687d1705b1e88) (leaf 0x11d1f07b1691ac51352487) d))) d (Tree.b 0x8cad01 (Tree.b 0x13aa481 (leaf 0x36cba2f26b1a27b1685d4f08) d (leaf 0x4f07c9a46a9d4543d48ebec5c168a)) (Tree.b 0x36c691302 (leaf 0x4ea922431d1685d3706) d (leaf 0x4f2922431a3745c1686)) d)) (Tree.b 0x8c9a01 (Tree.b 0x13aa481 (Tree.b 0x3f53d1e82 (leaf 0xbc9701) (leaf 0x1705a950f52384) d) d (Tree.b 0x3e80 (leaf 0xba9681) (leaf 0x4f07d1705a950f52386) d)) d (Tree.b 0x8a152d49303 (Tree.b 0x11aa401 (leaf 0x370d92e26b2ea791625b1e87d470a) d (leaf 0xf523afa1e83)) (Tree.b 0xbb1a81 (leaf 0x4f2922431b1e87d2f06) d (leaf 0x4ea922431c2f47c1e86)) d))) d)) (Plan.basic d)) (Plan.pair 0x6f00 11 0 1 (Plan.basic (leaf 0x6f29ca682)) (Plan.basic (leaf 0x1bca719c66b5aa685)) (Plan.basic (leaf 0x6f19c6682))) (Plan.basic d)) (Plan.pair 0x6f00 4 0 1 (Plan.basic (leaf 0x6f37cde82)) (Plan.pair 0x5e99cde82 10 0 1 (Plan.pair 0x6700 10 0 1 (Plan.basic d) (Plan.basic (leaf 0x19ade01)) (Plan.basic (Tree.b 0x492501 d (Tree.b 0x2280 (Tree.b 0x2400 d (Tree.b 0x4600 (Tree.b 0x3f51d1602 (leaf 0x3727d1702) (Tree.b 0x1d0f52382 d (leaf 0x7c1e01) (leaf 0x1f0789a02)) d) d (Tree.b 0x3e00 (leaf 0x362791602) (Tree.b 0x1d0f52382 d (leaf 0x11c1747c1e03) (leaf 0x4705d1f0789a04)) d)) (Tree.b 0xf8a388c9a03 (leaf 0x791601) d (Tree.b 0x4e00 (leaf 0x4d492cf114c607d170591e08) (leaf 0x11d1f07916118c51352487) d))) d (Tree.b 0x8cad01 (Tree.b 0x138a481 (leaf 0x364b82f26b1a2791605d4f08) d (leaf 0x4f07c9a46a9d4543d48ebe45c160a)) (Tree.b 0x364691302 (leaf 0x4e2922431d1605d3706) d (leaf 0x4f292243183745c1606)) d)) (Tree.b 0x8c9a01 (Tree.b 0x138a481 (Tree.b 0x3f53d1e02 (leaf 0xbc9701) (leaf 0x17058950f52384) d) d (Tree.b 0x3e00 (leaf 0xb89601) (leaf 0x4f07d17058950f52386) d)) d (Tree.b 0x8a152d49303 (Tree.b 0x118a401 (leaf 0x370d92e2591e07d4706) d (leaf 0xf523af81e03)) (Tree.b 0xb91a81 (leaf 0x4f292243191e07d2f06) d (leaf 0x4e2922431c2f47c1e06)) d))))) (Plan.basic (Tree.b 0x5600 (leaf 0x1bc66b78d703) (leaf 0x17c573bc6683) d)) (Plan.basic d)) (Plan.basic (leaf 0x6f19c6682))) (Plan.pair 0x1785e01 10 0 1 (Plan.basic d) (Plan.basic (Tree.b 0x5e80 (leaf 0x19ad681) (Tree.b 0x17c2681 (leaf 0x19cd701) (leaf 0x1bc2701) d) d)) (Plan.pair 0x5e00 13 0 1 (Plan.basic d) (Plan.basic (Tree.b 0x17d2515a2683 (leaf 0x1bce701) (Tree.b 0x1219cef15c2704 d (Tree.b 0x2280 (Tree.b 0x2400 d (Tree.b 0x4580 (Tree.b 0xf8cdd191583 (leaf 0x362791602) (leaf 0xd89e1391605caf53ccecfa3d093238b) d) d (Tree.b 0x3d80 (leaf 0x35a771582) (Tree.b 0x1d0f52382 d (leaf 0x118164781d83) (leaf 0x460591e0769a04)) d)) (Tree.b 0xf6a388c9a03 (leaf 0x771581) d (Tree.b 0x4d80 (leaf 0x3727d47114c5879160571d88) (leaf 0x1191e07715916c51352487) d))) d (Tree.b 0x8cad01 (Tree.b 0x136a481 (leaf 0x35cb62e26b1a277158594e08) d (leaf 0x4e0789a46a9d4543d48ebdc58158a)) (Tree.b 0x35c691302 (leaf 0x4da9224319158593606) d (leaf 0x4e29224316364581586)) d)) (Tree.b 0x8c9a01 (Tree.b 0x136a481 (Tree.b 0x3e5391d82 (leaf 0xb89601) (leaf 0x16056950f52384) d) d (Tree.b 0x3d80 (leaf 0xb69581) (leaf 0x4e07916056950f52386) d)) d (Tree.b 0x8a152d49303 (Tree.b 0x116a401 (leaf 0x360d72da571d8794606) d (leaf 0xf523af61d83)) (Tree.b 0xb71a81 (leaf 0x4e292243171d8792e06) d (leaf 0x4da92243182e4781d86)) d))) d)) (Plan.basic (Tree.b 0x17c2681 (leaf 0x6f09ce702) (leaf 0x1bc2701) d)))))


theorem case6 : Absent [1, 1, 2, 3, 3, 4, 4, 4, 6, 8, 8, 8, 8] := by
  apply proved _ (Plan.pair 0x11cad1182 8 0 2 (Plan.pair 0x1180 9 0 2 (Plan.basic (Tree.b 0xf14481 (leaf 0x6f1381) d (leaf 0x1bc4e3c82))) (Plan.pair 0xad4481 9 0 2 (Plan.basic (Tree.b 0x3c80 (leaf 0xcf2b81) d (leaf 0xf01b81))) sub6_0 (Plan.basic d)) (Plan.basic d)) (Plan.pair 0x3c80 2 0 2 (Plan.basic (leaf 0x44cf33c02)) (Plan.pair 0xac44cf21bcf01c85 8 0 2 (Plan.basic (leaf 0xd32c81)) sub6_1 (Plan.basic d)) (Plan.basic (leaf 0x3c8721b82))) (Plan.basic d))
  decide +kernel

private def sub9_0 : Plan :=
  (Plan.pair 0x1791c1133ccf01c85 6 1 2 (Plan.basic d) (Plan.basic (Tree.b 0x3400 (Tree.b 0x13433a4d3483 (Tree.b 0x234d43d2b22d2754506 (Tree.b 0xbaa401 (Tree.b 0xbcd681 (leaf 0x1bcd701) (Tree.b 0x13c2701 (leaf 0xfa1ed1aa69bcd70b12ba8f2489) d (Tree.b 0x2e4ac2c4aebf05cb706 (leaf 0x19ad601) (leaf 0x19c264784e03) d)) d) (Tree.b 0x13a2681 (Tree.b 0x1bcd68b12ba8f2485 (leaf 0x5727d170fd470bca706) (leaf 0x15c2f01) d) d (Tree.b 0x2e4ac2c4aebe85ab686 (Tree.b 0xbcd601 (leaf 0x19cd701) (leaf 0x1bc2701) d) (leaf 0x19a264784e03) d)) d) d (Tree.b 0x26294a40929b04 (Tree.b 0x2680 (Tree.b 0x9ce681 (leaf 0x1bce701) (leaf 0x15c2f01) d) (leaf 0x15a2e81) d) (leaf 0x1192c0ac164b85605) d)) d (leaf 0xf43501)) d (Tree.b 0x4526c3382 (Tree.b 0xac34cd43d290252554d07 (Tree.b 0x9aac81 (Tree.b 0x9cd681 (leaf 0x1bcd701) (Tree.b 0x11c2f01 (leaf 0xfa16d3aae9bcd709323aaf2c09) d (Tree.b 0x2648c24c8ebf07cb706 (leaf 0x19ad601) (leaf 0x19c2e4584603) d)) d) (Tree.b 0x11a2e81 (Tree.b 0x1bcd689323aaf2c05 (leaf 0x15c970fd4f09caf05) (leaf 0x15c2701) d) d (Tree.b 0x2648c24c8ebe87ab686 (Tree.b 0x9cd601 (leaf 0x19cd701) (leaf 0x1bc2f01) d) (leaf 0x19a2e4584603) d)) d) d (Tree.b 0x2e2b4ac8b09304 (Tree.b 0x2e80 (Tree.b 0xbce681 (leaf 0x1bce701) (leaf 0x15c2701) d) (leaf 0x15a2681) d) (leaf 0x1392488c1e4985605) d)) d (leaf 0xf43501)))) (Plan.basic (Tree.b 0x3400 (Tree.b 0x13433a4d3483 (Tree.b 0x234d43d2b22d2754506 (Tree.b 0x156a401 (leaf 0x2629424c8eabcb02b26d1e3584e4b6cd8c) (leaf 0x25a9424c8eabcb02b26d1d9372e338560c) d) d (Tree.b 0x25a942482 (leaf 0x158a6138cd83) (leaf 0x1564db382603) d)) d (leaf 0xf43501)) d (Tree.b 0x4526c3382 (Tree.b 0xac34cd43d290252554d07 (Tree.b 0x156ac81 (leaf 0x2e2b42c4aea3c922324d1635846496c58c) (leaf 0x2dab42c4aea3c922324d1591726318560c) d) d (Tree.b 0x2dab42c02 (leaf 0x158ae118c583) (leaf 0x15645b182e03) d)) d (leaf 0xf43501)))))

private def sub9_1 : Plan :=
  (Plan.pair 0x1783cd121c4f01c85 6 1 2 (Plan.basic d) (Plan.basic (Tree.b 0x3380 (Tree.b 0x1343424d3483 (Tree.b 0x2b4d445292252753d06 (Tree.b 0x9aab81 (Tree.b 0x9cd681 (leaf 0x1bcd701) (Tree.b 0x13c2f01 (leaf 0x11a1ecfaae9bcd708f242b12c89) d (Tree.b 0x2648c23c90c705cb706 (leaf 0x19ad601) (leaf 0x19c2e4784e03) d)) d) (Tree.b 0x13a2e81 (Tree.b 0x1bcd688f242b12c85 (leaf 0x5727d1711d3f09caf06) (leaf 0x15c2701) d) d (Tree.b 0x2648c23c90c685ab686 (Tree.b 0x9cd601 (leaf 0x19cd701) (leaf 0x1bc2f01) d) (leaf 0x19a2e4784e03) d)) d) d (Tree.b 0x2e2b4ab8b29b04 (Tree.b 0x2e80 (Tree.b 0xbce681 (leaf 0x1bce701) (leaf 0x15c2701) d) (leaf 0x15a2681) d) (leaf 0xf92388c164985605) d)) d (leaf 0x1143501)) d (Tree.b 0x3d26c3402 (Tree.b 0x8c34cd4452ae2d2554d07 (Tree.b 0xbaa481 (Tree.b 0xbcd681 (leaf 0x1bcd701) (Tree.b 0xfc2701 (leaf 0x11a16d3aa69bcd70b32c2912389) d (Tree.b 0x2e4ac2ccb0c707cb706 (leaf 0x19ad601) (leaf 0x19c264583e03) d)) d) (Tree.b 0xfa2681 (Tree.b 0x1bcd68b32c2912385 (leaf 0x15c9711d4f0bca705) (leaf 0x15c2f01) d) d (Tree.b 0x2e4ac2ccb0c687ab686 (Tree.b 0xbcd601 (leaf 0x19cd701) (leaf 0x1bc2701) d) (leaf 0x19a264583e03) d)) d) d (Tree.b 0x26294a488e9304 (Tree.b 0x2680 (Tree.b 0x9ce681 (leaf 0x1bce701) (leaf 0x15c2f01) d) (leaf 0x15a2e81) d) (leaf 0x1392c8ac1e4b85605) d)) d (leaf 0x1143501)))) (Plan.basic (Tree.b 0x3380 (Tree.b 0x1343424d3483 (Tree.b 0x2b4d445292252753d06 (Tree.b 0x156ab81 (leaf 0x2e2b42ccb0a448e2326d1e3584e496cd8c) (leaf 0x2dab42ccb0a448e2326d1d93726338560c) d) d (Tree.b 0x2dab42c82 (leaf 0x158ae138cd83) (leaf 0x1564db382e03) d)) d (leaf 0x1143501)) d (Tree.b 0x3d26c3402 (Tree.b 0x8c34cd4452ae2d2554d07 (Tree.b 0x156a481 (leaf 0x2629423c90ac4b22b24d163583e4b6bd8c) (leaf 0x25a9423c90ac4b22b24d158f72e2f8560c) d) d (Tree.b 0x25a942382 (leaf 0x158a60f8bd83) (leaf 0x1563daf82603) d)) d (leaf 0x1143501)))))


theorem case9 : Absent [1, 1, 2, 2, 3, 4, 4, 4, 5, 6, 6, 8, 8] := by
  apply proved _ (Plan.pair 0x46de28b1183 7 0 2 (Plan.pair 0x1180 4 1 2 (Plan.basic (leaf 0x6b1281)) (Plan.pair 0x44a6b1282 2 0 2 (Plan.basic (leaf 0x44cf33c02)) sub9_0 (Plan.basic (leaf 0x448721c02))) (Plan.basic d)) (Plan.pair 0x2280 3 1 2 (Plan.basic d) (Plan.pair 0x44c489282 2 0 2 (Plan.basic (leaf 0x44cf33c02)) sub9_1 (Plan.basic (leaf 0x448721c02))) (Plan.basic (leaf 0x4a9201))) (Plan.basic d))
  decide +kernel

private def sub10_0 : Plan :=
  (Plan.pair 0x1180 9 0 2 (Plan.basic (Tree.b 0x554481 (leaf 0x1354501) d (leaf 0x4d5141d02))) (Plan.pair 0xcf4481 9 0 2 (Plan.basic (Tree.b 0x4d00 (leaf 0xf53501) d (leaf 0x1141d01))) (Plan.pair 0x22a6e3c02 3 1 2 (Plan.basic d) (Plan.pair 0x66c489282 4 0 1 (Plan.basic (Tree.b 0x134e681 (Tree.b 0x8e345143d24d350751507 (Tree.b 0x9ca501 (leaf 0x1bce701) (Tree.b 0xac2f01 (Tree.b 0x15cac81 (Tree.b 0x4e33c24c90ac4b51f06 d (leaf 0x19c2e01) (leaf 0x6f0bacecfabe04)) d (Tree.b 0xb824c90c705cb705 (leaf 0x6f0bacecfabe4d8e706) (leaf 0x1bcb6cfabe5382e85) d)) d (Tree.b 0x4755cacaae2d04 (leaf 0xdc9701) (Tree.b 0x2e0932402 (leaf 0x4ecfaae9bce704) (leaf 0x1393e01) d) d)) d) d (Tree.b 0x929381 (Tree.b 0x270aca546ca304 (leaf 0x1bce701) (leaf 0x15c1f4dc2f03) d) (Tree.b 0x9c252b42b88c9b4ac2c87 (leaf 0x1bce701) (Tree.b 0xb8bf53c2f03 (leaf 0x6f0bad6cdab64f8e706) (leaf 0x1bcbecdab65582e85) d) d) d)) d (leaf 0x1141d01))) (Plan.basic (Tree.b 0x1342e81 (Tree.b 0x8e345143d24d350751507 (Tree.b 0x9ca501 (Tree.b 0xace701 (Tree.b 0x15aac81 (Tree.b 0x4e33a24c90ac4b51e86 d (leaf 0x19a2e01) (leaf 0x6f0bccf4fcbe04)) d (Tree.b 0xb824c90c685ab685 (leaf 0x6f0bccf4fcbe4d8e686) (leaf 0x1bcb74fcbe5382f05) d)) d (Tree.b 0x46d5aacaae2d04 (leaf 0xda9681) (Tree.b 0x2e0932402 (leaf 0x4f4fcaf1bce684) (leaf 0x1393e01) d) d)) (leaf 0x1bc2f01) d) d (Tree.b 0xac9381 (leaf 0x15a1ecdaa546ca3092ac87) d (Tree.b 0x9cbed3a252b42c8aea488c9b09 (Tree.b 0xb8e701 (leaf 0x6f0bcd74dcb64f8e686) (leaf 0x1bcbf4dcb65582f05) d) (leaf 0x1bc2f01) d))) d (leaf 0x1141d01))) (Plan.basic (leaf 0x668ba2e02))) (Plan.basic (leaf 0x4a9201))) (Plan.basic d)) (Plan.basic d))


theorem case10 : Absent [1, 1, 2, 2, 3, 3, 4, 4, 4, 6, 8, 8, 8] := by
  apply proved _ (Plan.pair 0x4733a8b1183 8 0 2 sub10_0 (Plan.pair 0x2280 3 1 2 (Plan.basic d) (Plan.pair 0x4d4489282 2 0 2 (Plan.basic (leaf 0x4d5154482)) (Plan.pair 0xce455341cd121d05 8 0 2 (Plan.basic (leaf 0xf53501)) (Plan.pair 0x668d29ba4c3d0f33506 4 0 1 (Plan.basic (Tree.b 0x8ee681 (Tree.b 0x9ca501 (leaf 0x1bce701) (Tree.b 0xac2f01 (Tree.b 0x15cac01 (Tree.b 0x4631c24492accb51f06 d (leaf 0x19c2e01) (leaf 0x6f0bac6cfabe04)) d (Tree.b 0xb824492cf05cb705 (leaf 0x6f0bac6cfabe4d8e706) (leaf 0x1bcb6cfabe5182e85) d)) d (Tree.b 0x4f55cac2ae2d04 (leaf 0xdc9701) (Tree.b 0x2e0912482 (leaf 0x46cfaae9bce704) (leaf 0x1193e01) d) d)) d) d (Tree.b 0x909381 (Tree.b 0x270aca546ca304 (leaf 0x1bce701) (leaf 0x15c1f4dc2f03) d) (Tree.b 0x9c252b42b88c9b4ac2c07 (leaf 0x1bce701) (Tree.b 0xb8bf51c2f03 (leaf 0x6f0bad6cdab64f8e706) (leaf 0x1bcbecdab65582e85) d) d) d))) (Plan.basic (Tree.b 0x8e2e81 (Tree.b 0x9ca501 (Tree.b 0xace701 (Tree.b 0x15aac01 (Tree.b 0x4631a24492accb51e86 d (leaf 0x19a2e01) (leaf 0x6f0bcc74fcbe04)) d (Tree.b 0xb824492ce85ab685 (leaf 0x6f0bcc74fcbe4d8e686) (leaf 0x1bcb74fcbe5182f05) d)) d (Tree.b 0x4ed5aac2ae2d04 (leaf 0xda9681) (Tree.b 0x2e0912482 (leaf 0x474fcaf1bce684) (leaf 0x1193e01) d) d)) (leaf 0x1bc2f01) d) d (Tree.b 0xac9381 (leaf 0x15a1ecdaa546ca3090ac07) d (Tree.b 0x9cbed1a252b42c0aea408c9b09 (Tree.b 0xb8e701 (leaf 0x6f0bcd74dcb64f8e686) (leaf 0x1bcbf4dcb65582f05) d) (leaf 0x1bc2f01) d)))) (Plan.basic (leaf 0x668ba2e02))) (Plan.basic d)) (Plan.basic (leaf 0x4d0741c82))) (Plan.basic (leaf 0x4a9201))) (Plan.basic d))
  decide +kernel

private def sub11_0 : Plan :=
  (Plan.pair 0x1bcef01 11 0 1 (Plan.basic (Tree.b 0x3480 (Tree.b 0x563c26f3c8f43424d3507 (Tree.b 0x8ecd81 (Tree.b 0x78a501 (Tree.b 0xacd601 (Tree.b 0xbaac81 (Tree.b 0x19b2d81 (Tree.b 0x932601 (Tree.b 0x7b25c6ca303 d (leaf 0x46317242b12d0ae1624f16adb3e8a) (leaf 0xda9681)) d (leaf 0x463172e2ae2d4b0a406)) (leaf 0x6707d172fd4f33a24c90ac4b42ba4f16adb3e8e) d) (Tree.b 0xfb2d8bd1683 d (leaf 0x19a1e81) (leaf 0x4e893242b12d0ae9386)) d) d (Tree.b 0x2e8b8acc4eab8b49b06 (leaf 0xfc9f45c96cfae68772d87) (leaf 0xfb1681) d)) d (Tree.b 0x66ab22e44e961389b06 (leaf 0x3ea7a1dcb62f45aae86) (leaf 0xfb1681) d)) d (leaf 0x2488ca582)) d (Tree.b 0x1e936ad0ae9b4ac2ca922348e253561da96938e d (leaf 0x15aae8fb3683) (leaf 0x572bc3f4dc9f53cce86))) d (Tree.b 0x763c0d493cf43ca6c3407 (Tree.b 0x8cd581 (Tree.b 0x16496a502 (Tree.b 0xaece01 (Tree.b 0x92ac81 (Tree.b 0x4e80 d (leaf 0x3727d4f02) (leaf 0xda9e81)) d (Tree.b 0x4ea564dcb0a404 d (leaf 0x19a2e518c5cb62e85) (leaf 0xda9e81))) d (leaf 0x2f2ba2daac2d04)) d (leaf 0x6739a262785604)) d (Tree.b 0x989301 (leaf 0x19ce681) (leaf 0x2f2ba2dab42b4ae2ca922388) d)) d (Tree.b 0x8c9b81 (Tree.b 0xb6a501 (leaf 0xbcae81) (leaf 0x2d4ae2cb361584) d) d (Tree.b 0x15a252b42b4ae2ca92238569309 d (leaf 0x3f25d5702) (leaf 0xfa9681)))))) (Plan.basic (Tree.b 0xd26701 (Tree.b 0x238f09bcf23d24d3506 (Tree.b 0x56a501 (Tree.b 0x13ccd81 (leaf 0x16c4e9747c1e5393eafd3708) d (leaf 0x668ba2e25b13a584e4fb1e07cbf0a)) d (leaf 0x55876a582)) d (leaf 0x573561dc564dcdc252b42bcac2ca9223296938e)) d (Tree.b 0x8c3c0d493cf43ca6c3407 (Tree.b 0x164dca502 (Tree.b 0x5cce01 d (leaf 0x558b62d29723a6f2b8fc2f08) (Tree.b 0x769301 (leaf 0x15c56518c5d3615c96d587) d (leaf 0x1361581))) d (leaf 0x56078a602)) d (leaf 0xba2dabc3727d4f3371d956d6079161382b4ae2c85725a9223a989315)))) (Plan.basic d))

private def sub11_1 : Plan :=
  (Plan.pair 0x1bcef01 11 0 1 (Plan.basic (Tree.b 0x3400 (Tree.b 0x563ca6f3c0f434a4d3507 (Tree.b 0x8ec581 (Tree.b 0x78a501 (Tree.b 0xacd601 (Tree.b 0xbaac01 (Tree.b 0x19b2d81 (Tree.b 0x912601 (Tree.b 0x1ec6ca302 d (leaf 0x19cbf07d4731b3e85) (leaf 0xda9681)) d (leaf 0x4e3372e2ae2d4b2a486)) (leaf 0x6707d172fd4731a24492accb42ba4f16adb3e8e) d) (Tree.b 0xfb2d8bd1683 d (leaf 0x19a1e81) (leaf 0x4689124ab32d0ae9386)) d) d (Tree.b 0x2e8b8ac44eab8b49b06 (leaf 0xfc9f45c96cfae68772d87) (leaf 0xfb1681) d)) d (Tree.b 0x66ab02e44e961189b06 (leaf 0x3ea7a1dcb62f45aae86) (leaf 0xfb1681) d)) d (leaf 0x2408ca582)) d (Tree.b 0x1e916ad0ae9b4ac2c2902348e253561da96938e d (leaf 0x15aae8fb3683) (leaf 0x572bc3f4dc9f51cc686))) d (Tree.b 0x763c8d493cf43c26c3487 (Tree.b 0x8cd581 (Tree.b 0x16496a502 (Tree.b 0xaec601 (Tree.b 0x90ac01 (Tree.b 0x4680 d (leaf 0x3727d4702) (leaf 0xda9e81)) d (Tree.b 0x11a4581 d (leaf 0x3727d4702) (leaf 0xda9e81))) d (leaf 0x2f2ba2daac2d04)) d (leaf 0x6739a262785604)) d (Tree.b 0x989301 (leaf 0x19ce681) (leaf 0x2f2ba2dab42b4ae2c2902388) d)) d (Tree.b 0x8c9b81 (Tree.b 0xb6a501 (leaf 0xbcae81) (leaf 0x2d4ae2c3161584) d) d (Tree.b 0x15a252b42b4ae2c290238569309 d (leaf 0x3f25d5702) (leaf 0xfa9681)))))) (Plan.basic (Tree.b 0xd06701 (Tree.b 0x238f29bcf03d24d3506 (Tree.b 0x56a501 (Tree.b 0x11cc581 (leaf 0x16c4e9747c1e5193eafd3708) d (leaf 0x668ba2e25b13a58464fb1e07cbf0a)) d (leaf 0x55876a582)) d (leaf 0x573561dc5645cdc252b42bcac2c29023296938e)) d (Tree.b 0x8c3c8d493cf43c26c3487 (Tree.b 0x164dca502 (Tree.b 0x5cc601 d (leaf 0x558b62d29723a6f2b8fc2f08) (Tree.b 0x769301 (leaf 0x15c56538cdd1615c96d587) d (leaf 0x1161581))) d (leaf 0x56078a602)) d (leaf 0xba2dabc3727d473171d956d6079161182b4ae2c05725a9023a989315)))) (Plan.basic d))

private def sub11_2 : Plan :=
  (Plan.pair 0x11af93602 8 0 2 (Plan.pair 0x1180 5 1 2 (Plan.basic (leaf 0x691201)) (Plan.pair 0x4d2691202 2 0 2 (Plan.basic (leaf 0x4d5154482)) (Plan.pair 0x1bd1c935455121d05 4 0 1 sub11_0 (Plan.basic (Tree.b 0xd22f01 (Tree.b 0xac3c26f3c8f43424d3507 (Tree.b 0x8eac81 (Tree.b 0x15ca501 (Tree.b 0x3733c24c90ac4b51f06 d (leaf 0x4e4785633625b571597c1708) (leaf 0x6f0bacecfae6898d619cbf48c9b0a)) d (Tree.b 0x25a4f1597c24c90c705cb708 (leaf 0x1bc2eb1a1eafb4eb7aac4b42bcb6cd8b) (leaf 0x1561d81) d)) d (leaf 0x5707d372951b28c2486)) d (Tree.b 0x8e9b01 (leaf 0x1181e5382648c24c90c70dc9717ce755cd63362e2b215c4eab8b4a515) d (leaf 0x1172c319261592d87715936ce2b81647867490c72fc1f53c252b42c8aea488c9399))) d (Tree.b 0xae3c0d493cf43ca6c3407 (Tree.b 0x8cac81 (Tree.b 0x15ca501 (Tree.b 0x3f33c24c90ac4b51f06 d (leaf 0x4dc7655b38263591619c1708) (leaf 0x6f0bacecdade896d597cb748e9b8a)) d (Tree.b 0x2624d1619c24c90c705cbf08 (leaf 0x1bc2eb1a1eadb4eb9aac4b42b4b8ce0b) (leaf 0x1581e01) d)) d (leaf 0x5707d3f2951ba8e2486)) d (Tree.b 0x8c9b81 (leaf 0x1161dd3625c8e24c90c70fc9719cdf55cd5b382dab21644cab0b4a515) d (leaf 0x1192c317259572e07916138cdab615c765f490c72dc1f53c252b42c8aca488e9319))))) (Plan.basic (leaf 0x6f0bc2e82))) (Plan.basic (leaf 0x4d0741c82))) (Plan.basic d)) (Plan.pair 0x2280 3 1 2 (Plan.basic d) (Plan.pair 0x4d4489282 2 0 2 (Plan.basic (leaf 0x4d5154482)) (Plan.pair 0x1bc455341cd121d05 4 0 1 sub11_1 (Plan.basic (Tree.b 0xd02f01 (Tree.b 0xac3ca6f3c0f434a4d3507 (Tree.b 0x8eac01 (Tree.b 0x15ca501 (Tree.b 0x3731c24492accb51f06 d (leaf 0x464785631625b571597c1708) (leaf 0x6f0bac6cfae6898d619cbf48c9b0a)) d (Tree.b 0x25a4f1597c24492cf05cb708 (leaf 0x1bc2eb3a1eafb46b7aaccb42bcb6c58b) (leaf 0x1561d81) d)) d (leaf 0x5707d372951b28c2406)) d (Tree.b 0x8e9b01 (leaf 0x1381e5182648c24492cf0dc9717ce755cd63162e2b015c4eab8b4a515) d (leaf 0x1372cb39261592d87715916c62b81647867492cf2fc1f51c252b42c0aea408c9399))) d (Tree.b 0xae3c8d493cf43c26c3487 (Tree.b 0x8cac01 (Tree.b 0x15ca501 (Tree.b 0x3f31c24492accb51f06 d (leaf 0x45c7655b18263591619c1708) (leaf 0x6f0bac6cdade896d597cb748e9b8a)) d (Tree.b 0x2624d1619c24492cf05cbf08 (leaf 0x1bc2eb3a1eadb46b9aaccb42b4b8c60b) (leaf 0x1581e01) d)) d (leaf 0x5707d3f2951ba8e2406)) d (Tree.b 0x8c9b81 (leaf 0x1361dd1625c8e24492cf0fc9719cdf55cd5b182dab01644cab0b4a515) d (leaf 0x1392cb37259572e07916118c5ab615c765f492cf2dc1f51c252b42c0aca408e9319))))) (Plan.basic (leaf 0x6f0bc2e82))) (Plan.basic (leaf 0x4d0741c82))) (Plan.basic (leaf 0x4a9201))) (Plan.basic d))


theorem case11 : Absent [1, 1, 2, 2, 3, 3, 4, 4, 4, 6, 6, 8, 8] := by
  apply proved _ (Plan.pair 0x33b7933a8b1184 11 1 2 (Plan.basic (leaf 0xf93601)) sub11_2 (Plan.basic d))
  decide +kernel


theorem case1 : Absent [1, 2, 2, 3, 4, 4, 4, 4, 6, 6, 8, 8, 8] := by
  apply relabel _ _ 0x98765edcba24310 true case6
  decide +kernel


theorem case3 : Absent [1, 2, 2, 3, 3, 4, 4, 4, 6, 6, 8, 8, 8] := by
  apply relabel _ _ 0x9872edc4365ba01 true case10
  decide +kernel


theorem case4 : Absent [1, 2, 2, 3, 3, 4, 4, 4, 6, 6, 7, 8, 8] := by
  apply relabel _ _ 0xed43c9872ba6501 false case9
  decide +kernel


theorem case5 : Absent [1, 1, 2, 3, 4, 4, 4, 5, 6, 6, 8, 8, 8] := by
  apply relabel _ _ 0x87695edcba32410 true case2
  decide +kernel


theorem case7 : Absent [1, 1, 2, 3, 3, 4, 4, 4, 6, 6, 8, 8, 8] := by
  apply relabel _ _ 0xedc498732ba6501 false case10
  decide +kernel


theorem case8 : Absent [1, 1, 2, 2, 3, 4, 4, 4, 6, 6, 8, 8, 8] := by
  apply relabel _ _ 0x9876edcba325410 true case10
  decide +kernel

end Schur.TriangleTree.Exchange
end

/- NoPairBox -/
section
namespace Schur.TriangleTree

set_option maxHeartbeats 2500000 in
theorem allProfiles : AllCases := by
  intro a b c d e f g h fit
  obtain ⟨tot,⟨ha,hb,hc,he,hf,hg⟩,hd,⟨r,s,t⟩,⟨u,v,w⟩⟩ := fit
  have l : 3 ≤ a+b := by omega
  have n : 3 ≤ c+f := by omega
  rcases (by omega : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b=2)) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases (by omega : (c=1 ∧ f=2) ∨ (c=2 ∧ f=1) ∨ (c=2 ∧ f=2)) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · -- row 0 gives 1,2 and column 0 gives 1,2.
    rcases (by omega : (d=3 ∧ e=1 ∧ g=1 ∧ h=2) ∨ (d=4 ∧ e=0 ∧ g=0 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact Exchange.case0
    · exact Exchange.case1
  · -- row 0 gives 1,2 and column 0 gives 2,1.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=1 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact Exchange.case2
  · -- row 0 gives 1,2 and column 0 gives 2,2.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=3) ∨ (d=3 ∧ e=0 ∧ g=1 ∧ h=2)) with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact Exchange.case3
    · exact Exchange.case4
  · -- row 0 gives 2,1 and column 0 gives 1,2.
    rcases (by omega : (d=3 ∧ e=1 ∧ g=0 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact Exchange.case5
  · -- row 0 gives 2,1 and column 0 gives 2,1.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=4)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact Exchange.case6
  · -- row 0 gives 2,1 and column 0 gives 2,2.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact Exchange.case7
  · -- row 0 gives 2,2 and column 0 gives 1,2.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=3) ∨ (d=3 ∧ e=1 ∧ g=0 ∧ h=2)) with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact Exchange.case8
    · exact Exchange.case9
  · -- row 0 gives 2,2 and column 0 gives 2,1.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact Exchange.case10
  · -- row 0 gives 2,2 and column 0 gives 2,2.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=2)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact Exchange.case11
end Schur.TriangleTree
namespace Schur.Fan

theorem no23 : No23 := TriangleTree.reduction TriangleTree.allProfiles
end Schur.Fan
end

/- EightNear -/
section
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable (G : F59) {c i j k v r : Nat}

def fullException (c x : Nat) := if G.d x c = 16 then G.exc c x else 0

structure CommonPattern (G : F59) (c : Nat) : Prop where
  cp : c ∈ G.P
  hi : G.Common c
  no : ∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c
  off : ∀ i ∈ G.P, c ≠ i → ¬G.Active i

theorem exactRectangleSum (hc : G.CommonPattern c) (rv : r ∈ G.V) (s : G.Solo r c) :
    total (G.P.erase c) (fun i => G.acrossI c i r) +
      total (G.N r c) (G.exc c) =
      240 + total (G.N r c) (G.fullException c) := by
  let X := G.N r c
  let K := G.P.erase c
  have xl : X.length = 16 := (degree_list G.good c r rv).symm.trans s.1
  have one (x) (hx : x ∈ X) :
      total K (fun j => deg G.E (G.N r j) c x) + G.exc c x = 15 + G.fullException c x := by
    have xv := ((nbr_mem G.good).mp hx).1
    have n : (G.N x c).length = G.d x c := (degree_list G.good c x xv).symm
    have q : total K (fun j => deg G.E (G.N r j) c x) =
        total K (fun j => deg G.E (G.N x c) j r) :=
      total_eq fun j _ => Charge.interchange G.good rv xv j c
    have a : total K (fun j => deg G.E (G.N x c) j r) = (G.N x c).length - 1 :=
      sum_degrees (G.good.neighbors xv c) r (G.rev rv hx)
    rw [q,a,n]
    have low : 15 ≤ G.d x c := hc.hi x xv
    have high := G.cap xv hc.cp
    have em := G.excLe c x
    unfold fullException
    split
    · omega
    rename_i lt
    have ne : G.exc c x ≠ 0 := fun e => lt (G.zeroExc hc.cp xv e).1
    omega
  have z := total_eq (L:=X) (f:=fun x => total K (fun j => deg G.E (G.N r j) c x) + G.exc c x)
    (g:=fun x => 15 + G.fullException c x) one
  rw [total_add,total_add,total_const,xl,swap_sum] at z
  exact z
namespace CommonPattern
variable {G}

theorem noMore (hc : G.CommonPattern c) (vv : v ∈ G.V) :
    G.score (G.P.erase c) v ≤ 1 := by
  obtain ⟨i,j,k,t⟩ := G.takeThree hc.cp
  exact Nat.le_of_not_gt fun e => hc.no v vv (t.asMarked (G.inMore.mpr ⟨vv,e⟩))

theorem fromGroup (_hc : G.CommonPattern c) (h : v ∈ G.singleList c i) :
    G.Meets v i := by
  have a := (G.inSingle.mp h).2.2
  unfold flag at a
  split at a
  · assumption
  contradiction

theorem lowDegrees (hc : G.CommonPattern c) (vv : v ∈ G.V)
    (ip : i ∈ G.P.erase c) :
    13 ≤ G.d v i ∧ (G.fullException c v = 0 → 14 ≤ G.d v i) := by
  have ii := List.mem_of_mem_erase ip
  have ne : i ≠ c := fun e => G.good.colors.not_mem_erase (e ▸ ip)
  obtain ⟨j,k,t⟩ := G.chosenTriple hc.cp ii ne
  have jp := List.mem_of_mem_erase t.jp
  have kp := List.mem_of_mem_erase t.kp
  by_cases u : G.exc c v = 0
  · rw [(G.zeroExc hc.cp vv u).2 i ii ne];omega
  have a := hc.noMore vv
  have b := G.cap vv hc.cp
  have d := G.sum vv
  rw [total_erase hc.cp,t.eq] at d
  have lj : G.d v j ≠ 16 := fun h => hc.off j jp t.rotate.ci ⟨v,vv,h⟩
  have lk : G.d v k ≠ 16 := fun h => hc.off k kp t.rotate.rotate.ci ⟨v,vv,h⟩
  have hj := G.cap vv jp
  have hk := G.cap vv kp
  have l : G.d v j + G.d v k ≤ 29 := by
    rw [t.scores] at a
    unfold flag at a
    split at a <;> split at a <;> split at a <;> omega
  unfold fullException
  split <;> omega
end CommonPattern
end Schur.F59
end

/- EightGroups -/
section
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y r : Nat}

theorem Triple.reflect (t : G.Triple c i j k) : G.Triple c i k j :=
  ⟨t.cp,t.ip,t.kp,t.jp,t.ik,t.ij,Ne.symm t.jk,
   fun a ap => by rcases t.covers a ap with h|h|h|h <;> simp[h],
   fun f => by rw [t.eq];omega⟩

theorem singleV (G : F59) (c i) : G.singleList c i ⊆ G.V := List.filter_sublist.subset
theorem singleN (G : F59) (c i) : (G.singleList c i).Nodup := List.filter_sublist.nodup G.good.vertices
def soloSet (G : F59) (c : Nat) := G.V.filter (fun x => !(decide (G.exc c x = 1)))
theorem soloV (G : F59) (c) : G.soloSet c ⊆ G.V := List.filter_sublist.subset
theorem soloN (G : F59) (c) : (G.soloSet c).Nodup := List.filter_sublist.nodup G.good.vertices

def assigned (G : F59) (c i : Nat) :=
  around G.E c (G.soloSet c) (G.singleList c i)
def serves (G : F59) (c i : Nat) := ∃ p, p ∈ G.assigned c i
namespace Eight
end Eight
end Schur.F59
end

/- EightFlow -/
section
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y r : Nat} {L M : List Nat}

theorem hitToN (lv : L ⊆ G.V) : hit G.E c v L ⊆ G.N v c := by
  intro a h
  obtain ⟨s,d,e⟩ := mem_hit.mp h
  exact (nbr_mem G.good).mpr ⟨lv s,Ne.symm d,e⟩

theorem hitFree (vv : v ∈ G.V) (lv : L ⊆ G.V) : Clean G.E (hit G.E c v L) c :=
  inStar G.good vv ((show hit G.E c v L ⊆ L from List.filter_sublist.subset).trans lv)
    (fun _ h => (mem_hit.mp h).2)

theorem degCard (L) : deg G.E L i v ≤ L.length := by
  rw [← hit_len]
  exact List.length_filter_le _ _

theorem zeroBit (d : deg G.E L i v = 0) (hx : x ∈ L) (ne : v ≠ x) (e : G.E v x = i) : False := by
  rw [← hit_len,List.length_eq_zero_iff] at d
  have h := mem_hit.mpr ⟨hx,ne,e⟩
  rw [d] at h
  contradiction

theorem cleanCap (G : F59) (cp : c ∈ G.P) (nd : L.Nodup) (lv : L ⊆ G.V)
    (h : Clean G.E L c) : L.length ≤ 16 :=
  three (trim G.good nd (fun _ h => lv h) h) (by rw [List.length_erase_of_mem cp,G.p])

theorem twoCleanCap (cp : c ∈ G.P) (ln : L.Nodup) (lv : L ⊆ G.V)
    (mn : M.Nodup) (mv : M ⊆ G.V) (cl : Clean G.E L c) (cm : Clean G.E M c)
    (link : ∀ a ∈ L, ∀ b ∈ M, a ≠ b ∧ G.E a b ≠ c) : L.length + M.length ≤ 16 := by
  rw [← List.length_append]
  apply cleanCap G cp (List.nodup_append.mpr ⟨ln,mn,fun a ha b hb => (link a ha b hb).1⟩)
    (fun _ h => (List.mem_append.mp h).elim (fun t => lv t) (fun t => mv t))
  intro a ha b hb ne
  rcases List.mem_append.mp ha with h|h <;> rcases List.mem_append.mp hb with u|u
  · exact cl a h b u ne
  · exact (link a h b u).2
  · rw [G.good.symm a (mv h) b (lv u)]
    exact (link b u a h).2
  exact cm a h b u ne

theorem cleanReach (cp : c ∈ G.P) (kp : k ∈ G.P.erase c)
    (nd : L.Nodup) (lv : L ⊆ G.V) (cl : Clean G.E L c)
    (vv : v ∈ G.V) (link : ∀ x ∈ L, v ≠ x ∧ (G.E v x = c ∨ G.E v x = k)) :
    L.length ≤ deg G.E L c v + 5 := by
  have ne : c ≠ k := fun e => G.good.colors.not_mem_erase (e.symm ▸ kp)
  have cap := small G.good G.p cp (List.mem_of_mem_erase kp) ne
    (show (hit G.E k v L).Nodup from List.filter_sublist.nodup nd)
    (fun _ h => lv (mem_hit.mp h).1) (fun _ h _ u => cl _ (mem_hit.mp h).1 _ (mem_hit.mp u).1)
    (hitFree vv lv)
  rw [hit_len] at cap
  have e : total L (fun _ => 1) ≤ deg G.E L c v + deg G.E L k v := by
    unfold deg
    rw [← total_add]
    apply total_le
    intro a ha
    obtain ⟨d,h|h⟩ := link a ha <;> simp [bit,d,h]
  rw [total_const,Nat.mul_one] at e
  omega
namespace Eight
end Eight
end Schur.F59
end

/- ForkMass -/
section
namespace Schur.F59
open TwoAcross Reach DoubleHit
variable {G : F59} {i j k l x : Nat} {A : List Nat}

def incidence (G : F59) (i j : Nat) (A : List Nat) (x : Nat) : Nat :=
  deg G.E A i x + deg G.E A j x

theorem Sides.internal (t : G.Sides i j) (kp : k ∈ G.P) (ik : i ≠ k) (jk : j ≠ k)
    (cl : Clean G.E (G.lowSet j) k) (xa : x ∈ G.lowSet j) :
    G.incidence i j (G.lowSet j) x ≤ 10 := by
  have a := Dense.smallAt G.good G.p t.ip kp ik (G.lowNodup j) (G.lowSub j) cl xa
  have b := Dense.smallAt G.good G.p t.jp kp jk (G.lowNodup j) (G.lowSub j) cl xa
  unfold incidence
  omega

theorem Sides.external (t : G.Sides i j) (xa : x ∈ G.lowSet j) :
    G.incidence i j (G.lowSet i) x = 0 := by
  have xv := G.lowSub j xa
  have s := G.lowFork t.either xa
  have low := (G.inLowSet.mp xa).2
  by_cases h : 0 < deg G.E (G.lowSet i) i x
  · obtain ⟨y,hy,xy,e⟩ := deg_pos h
    obtain ⟨yv,yi⟩ := G.inLowSet.mp hy
    have hi : 15 ≤ G.d y i := t.full x xv i t.ip s.1 y
      ((nbr_mem G.good).mpr ⟨yv,Ne.symm xy,e⟩)
    omega
  by_cases q : 0 < deg G.E (G.lowSet i) j x
  · obtain ⟨y,hy,xy,e⟩ := deg_pos q
    have yv := G.lowSub i hy
    have hi : 15 ≤ G.d x j := t.full y yv j t.jp (G.lowFork t.swap.either hy).1 x
      ((nbr_mem G.good).mpr ⟨xv,xy,(G.good.symm y yv x xv).trans e⟩)
    omega
  unfold incidence
  omega

theorem Sides.incidenceTotal (t : G.Sides i j) :
    total G.V (G.incidence i j (G.lowSet j)) = (G.lowSet j).length * 30 := by
  unfold incidence
  rw [total_add,cross_sum G.good (List.Subset.refl _) (G.lowSub j),
    cross_sum G.good (List.Subset.refl _) (G.lowSub j),← total_add,← total_const]
  apply total_eq
  intro x hx
  have a := G.lowFork t.either hx
  change G.d x i + G.d x j = 30
  rw [a.1,a.2 _ t.jp (Ne.symm t.ij)]

def reserve (G : F59) (i j : Nat) (x : Nat) :=
  12 - G.incidence i j (G.lowSet j) x

theorem Sides.reserveTwo (t : G.Sides i j) (kp : k ∈ G.P) (ik : i ≠ k) (jk : j ≠ k)
    (cl : Clean G.E (G.lowSet j) k) :
    (G.lowSet j).length * 2 ≤ total (G.lowSet j) (G.reserve i j) := by
  rw [← total_const]
  apply total_le
  intro x hx
  have := t.internal kp ik jk cl hx
  unfold reserve
  omega

theorem Sides.reserveEleven (t : G.Sides i j) (kp : k ∈ G.P) (lp : l ∈ G.P)
    (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (cl : Clean G.E (G.lowSet j) k) (n : (G.lowSet j).length = 11) :
    28 ≤ total (G.lowSet j) (G.reserve i j) := by
  let A := G.lowSet j
  let p := fun v => decide (deg G.E A l v = 0)
  let H := A.filter p
  let L := A.filter (fun v => !p v)
  have hs : H ⊆ A := List.filter_sublist.subset
  have ls : L ⊆ A := List.filter_sublist.subset
  have clean : Clean G.E H l := by
    intro u h v hv ne e
    have z : deg G.E A l u = 0 := (mem_avoid.mp h).2
    exact zeroBit z (hs hv) ne e
  have smallH : H.length ≤ 5 :=
    small G.good G.p kp lp kl (List.filter_sublist.nodup (G.lowNodup j))
      (fun _ h => G.lowSub j (hs h)) (fun _ a _ b => cl _ (hs a) _ (hs b)) clean
  have boundH : H.length * 2 ≤ total H (G.reserve i j) := by
    rw [← total_const]
    apply total_le
    intro v hv
    have := t.internal kp ik jk cl (hs hv)
    unfold reserve
    omega
  have boundL : L.length * 3 ≤ total L (G.reserve i j) := by
    rw [← total_const]
    apply total_le
    intro v hv
    have pos : 0 < deg G.E A l v := by
      have h := (List.mem_filter.mp hv).2
      simp [p] at h
      omega
    have all := sum_degrees (trim G.good (G.lowNodup j) (fun _ h => G.lowSub j h) cl)
      v (ls hv)
    have i' : i ∈ G.P.erase k := (List.mem_erase_of_ne ik).mpr t.ip
    have j' : j ∈ (G.P.erase k).erase i := (List.mem_erase_of_ne (Ne.symm t.ij)).mpr
      ((List.mem_erase_of_ne jk).mpr t.jp)
    have l' : l ∈ ((G.P.erase k).erase i).erase j :=
      (List.mem_erase_of_ne (Ne.symm jl)).mpr ((List.mem_erase_of_ne (Ne.symm il)).mpr
        ((List.mem_erase_of_ne (Ne.symm kl)).mpr lp))
    rw [total_erase i', total_erase j', total_erase l',n] at all
    unfold reserve incidence
    dsimp [A] at pos
    omega
  have len : H.length + L.length = 11 := (splitLen A p).trans n
  have eq : total H (G.reserve i j) + total L (G.reserve i j) =
      total (G.lowSet j) (G.reserve i j) := splitSum A p _
  omega

def loadBoth (G : F59) (i j : Nat) (x : Nat) :=
  G.incidence i j (G.lowSet j) x + G.incidence j i (G.lowSet i) x

theorem Sides.mass (t : G.Sides i j) (kp : k ∈ G.P) (lp : l ∈ G.P)
    (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ca : Clean G.E (G.lowSet j) k) (cb : Clean G.E (G.lowSet i) k)
    (na : 11 ≤ (G.lowSet j).length) (nb : 11 ≤ (G.lowSet i).length) :
    ∃ x ∈ G.V, G.Meets x i ∧ G.Meets x j ∧ 13 ≤ G.loadBoth i j x := by
  apply Classical.byContradiction
  intro denied
  let pay := fun i j x => if !decide (G.Meets x j) then G.reserve i j x else 0
  have correct (i j) : total G.V (pay i j) = total (G.lowSet j) (G.reserve i j) :=
    (filteredTotal G.V (fun v => !decide (G.Meets v j)) (G.reserve i j)).symm
  have bound : total G.V (fun x => G.loadBoth i j x + pay i j x + pay j i x) ≤
      total G.V (fun _ => 12) := by
    apply total_le
    intro x hx
    by_cases h : G.Meets x i
    · by_cases q : G.Meets x j
      · have a : G.loadBoth i j x < 13 := by
          apply Nat.lt_of_not_ge
          intro ge
          exact denied ⟨x,hx,h,q,ge⟩
        simpa [pay,q,h] using (Nat.le_of_lt_succ a)
      have ax : x ∈ G.lowSet j := List.mem_filter.mpr ⟨hx,by simp [q]⟩
      have z := t.external ax
      have a := t.internal kp ik jk ca ax
      have b : G.incidence j i (G.lowSet i) x = 0 := by
        unfold incidence at *
        omega
      simp [loadBoth,pay,h,q,b,reserve]
      omega
    have ax : x ∈ G.lowSet i := List.mem_filter.mpr ⟨hx,by simp [h]⟩
    have q : G.Meets x j := by
      change 15 ≤ G.d x j
      rw [(G.lowFork t.swap.either ax).1]
      decide
    have z := t.swap.external ax
    have a := t.swap.internal kp jk ik cb ax
    have b : G.incidence i j (G.lowSet j) x = 0 := by
      unfold incidence at *
      omega
    simp [loadBoth,pay,h,q,b,reserve]
    omega
  unfold loadBoth at bound
  rw [total_add,total_add,total_add,t.incidenceTotal,t.swap.incidenceTotal,
    correct,correct,total_const,G.n] at bound
  have r := t.reserveTwo kp ik jk ca
  have s := t.swap.reserveTwo kp jk ik cb
  have n : (G.lowSet j).length = 11 := by omega
  have := t.reserveEleven kp lp ik jk il jl kl ca n
  omega

theorem Sides.heavy (t : G.Sides i j)
    (na : 11 ≤ (G.lowSet j).length) (nb : 11 ≤ (G.lowSet i).length) :
    ∃ k ∈ G.P, i ≠ k ∧ j ≠ k ∧ Clean G.E (G.lowSet j) k ∧
      Clean G.E (G.lowSet i) k ∧
      ∃ x ∈ G.V, G.Meets x i ∧ G.Meets x j ∧ 13 ≤ G.loadBoth i j x := by
  obtain ⟨k,l,p⟩ := G.chosenTriple t.ip t.jp (Ne.symm t.ij)
  have kp := List.mem_of_mem_erase p.jp
  have lp := List.mem_of_mem_erase p.kp
  have cut : Cut G.E G.V G.P (G.lowSet j) (G.lowSet i) k l := by
    refine ⟨G.good,G.p,kp,lp,p.jk,fun _ h => G.lowSub j h,fun _ h => G.lowSub i h,
      G.lowNodup j,G.lowNodup i,na,nb,?_,?_⟩
    · intro a ha b hb eq
      subst b
      have := (G.inLowSet.mp hb).2
      have := (G.lowFork t.either ha).1
      omega
    intro a ha b hb
    have low := (G.inLowSet.mp hb).2
    have ai := (G.lowFork t.either ha).1
    have ab : a ≠ b := by intro eq;subst b;omega
    have z := t.external ha
    unfold incidence at z
    rcases p.covers _ (G.good.uses a (G.lowSub j ha) b (G.lowSub i hb) ab) with e|e|e|e
    · exact (zeroBit (by omega : deg G.E (G.lowSet i) i a = 0) hb ab e).elim
    · exact (zeroBit (by omega : deg G.E (G.lowSet i) j a = 0) hb ab e).elim
    · exact Or.inl e
    exact Or.inr e
  rcases omitted cut with h|h
  · exact ⟨k,kp,p.rotate.ci,p.ij,h.1,h.2,
      t.mass kp lp p.rotate.ci p.ij p.rotate.rotate.ci p.ik p.jk h.1 h.2 na nb⟩
  exact ⟨l,lp,p.rotate.rotate.ci,p.ik,h.1,h.2,
    t.mass lp kp p.rotate.rotate.ci p.ik p.rotate.ci p.ij (Ne.symm p.jk) h.1 h.2 na nb⟩
end Schur.F59
end

/- SmallChoice -/
section
namespace Schur.Dense
open Reach DoubleHit TwoAcross
variable {E : Edges} {V P A B L : List Nat} {x y z w i j : Nat}

theorem coverHit (nd : L.Nodup) (dis : ∀ v ∈ hit E i x L, v ∉ hit E j y L)
    (big : L.length ≤ deg E L i x + deg E L j y) (za : z ∈ L) :
    z ∈ hit E i x L ∨ z ∈ hit E j y L := by
  by_cases h : z ∈ hit E i x L
  · exact Or.inl h
  by_cases k : z ∈ hit E j y L
  · exact Or.inr k
  have c : z :: hit E i x L ⊆ L := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|a
    · exact za
    exact (mem_hit.mp a).1
  have l := lengthSum (List.nodup_cons.mpr ⟨h,List.filter_sublist.nodup nd⟩)
    (B:=hit E j y L) (List.filter_sublist.nodup nd) c List.filter_sublist.subset (by
      intro u hu v hv eq
      subst v
      rcases List.mem_cons.mp hu with rfl|a
      · exact k hv
      exact dis u a hv)
  rw [List.length_cons,hit_len,hit_len] at l
  omega

theorem together (g : Good E V P) (sub : L ⊆ V) (xa : x ∈ L)
    (yhit : y ∈ hit E i x L) (za : z ∈ L) :
    z ∈ hit E i x L → z ∉ hit E i y L := by
  intro a b
  obtain ⟨ya,xy,e⟩ := mem_hit.mp yhit
  obtain ⟨_,xz,f⟩ := mem_hit.mp a
  obtain ⟨_,yz,h⟩ := mem_hit.mp b
  exact g.triangle x (sub xa) y (sub ya) z (sub za) xy xz yz
    (e.trans f.symm) (h.trans e.symm)

def FourOrTwo (E : Edges) (L : List Nat) (i j x : Nat) : Prop :=
  (deg E L i x ≤ 4 ∧ deg E L j x ≤ 4) ∨
  (deg E L i x = 5 ∧ deg E L j x ≤ 2) ∨
  (deg E L j x = 5 ∧ deg E L i x ≤ 2)

theorem FourOrTwo.flip (a : FourOrTwo E L i j x) : FourOrTwo E L j i x := by
  rcases a with h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  exact Or.inr (Or.inl h)

def BigEdge (E : Edges) (L : List Nat) (i : Nat) :=
  ∃ x ∈ L, ∃ y ∈ hit E i x L, 5 ≤ deg E L i x ∧ 5 ≤ deg E L i y

theorem bigDirected (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (n : L.length ≤ 10) (mark : ∀ v ∈ L, 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v)
    (hx : x ∈ L) (big : 5 ≤ deg E L i x) : BigEdge E L i ∨ BigEdge E L j := by
  by_cases a : BigEdge E L i
  · exact Or.inl a
  right
  apply Classical.byContradiction
  intro b
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (hit E i x L).length by rw [hit_len]; omega)
  have yl := (mem_hit.mp hy).1
  have marked (u) (hu : u ∈ hit E i x L) : 5 ≤ deg E L j u :=
    (mark u (mem_hit.mp hu).1).resolve_left (fun l => a ⟨x,hx,u,hu,big,l⟩)
  have ny := marked y hy
  have dis (u) (hu : u ∈ hit E i x L) (f : u ∈ hit E j y L) : False :=
    b ⟨y,yl,u,f,ny,marked u hu⟩
  rcases coverHit nd dis (by omega) hx with e|e
  · exact (mem_hit.mp e).2.1 rfl
  exact ij (((mem_hit.mp hy).2.2.symm.trans (g.symm x (sub hx) y (sub yl))).trans
    (mem_hit.mp e).2.2)

theorem bigEdge (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (pos : 0 < L.length) (n : L.length ≤ 10)
    (mark : ∀ v ∈ L, 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v) :
    BigEdge E L i ∨ BigEdge E L j := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  rcases mark x hx with h|h
  · exact bigDirected g nd sub ij n mark hx h
  exact (bigDirected g nd sub (Ne.symm ij) n (fun v hv => (mark v hv).symm) hx h).symm

/-- If x lies at one end of a large i-edge, a j-neighbour z cannot
itself have six j-neighbours: one of them must be in the opposite part
and must send i to the entire part containing z. -/
theorem thirdCap (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (n : L.length ≤ 10) (mark : ∀ v ∈ L, 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v)
    (hx : x ∈ L) (big : 5 ≤ deg E L i x) (zl : z ∈ L) (outside : z ∉ hit E i x L) :
    deg E L j z ≤ 5 := by
  apply Nat.le_of_not_gt
  intro h
  have cross : ∃ w ∈ hit E i x L, w ∈ hit E j z L := by
    apply Classical.byContradiction
    intro no
    have u := lengthSum (A:=hit E i x L) (B:=hit E j z L)
      (List.filter_sublist.nodup nd) (List.filter_sublist.nodup nd)
      (V:=L) List.filter_sublist.subset List.filter_sublist.subset
      (fun v hv w hw e => no ⟨v,hv,e.symm ▸ hw⟩)
    rw [hit_len,hit_len] at u
    omega
  obtain ⟨w,hw,f⟩ := cross
  obtain ⟨wl,zw,e⟩ := mem_hit.mp f
  have hi : 5 ≤ deg E L i w := (mark w wl).resolve_right (by
    have := degreeApart g sub (sub zl) (sub wl) zw e
    omega)
  have u := (coverHit nd (fun _ a => together g sub hx hw (mem_hit.mp a).1 a)
    (by omega) zl).resolve_left outside
  exact ij (((mem_hit.mp u).2.2.symm.trans (g.symm w (sub wl) z (sub zl))).trans e)

/-- A large i-edge yields a vertex of one of the three desired kinds. -/
theorem tenEdge (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (n : L.length ≤ 10) (mark : ∀ v ∈ L, 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v)
    (big : BigEdge E L i) : ∃ v ∈ L, FourOrTwo E L i j v := by
  obtain ⟨x,hx,y,hy,h1,h2⟩ := big
  obtain ⟨yl,xy,e⟩ := mem_hit.mp hy
  have cap := degreeApart g sub (sub hx) (sub yl) xy e
  by_cases small : deg E L j x ≤ 2
  · exact ⟨x,hx,Or.inr (Or.inl ⟨by omega,small⟩)⟩
  have part (u) (hu : u ∈ hit E j x L) : u ∈ hit E i y L := by
    have h := coverHit nd (fun _ a => together g sub hx hy (mem_hit.mp a).1 a)
      (by omega) (mem_hit.mp hu).1
    exact h.resolve_left (fun h' => ij ((mem_hit.mp h').2.2.symm.trans (mem_hit.mp hu).2.2))
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (hit E j x L).length by rw [hit_len];omega)
  have zl := (mem_hit.mp hz).1
  have yz := (mem_hit.mp (part _ hz)).2
  have z5i := degreeApart g sub (sub yl) (sub zl) yz.1 yz.2
  have z5 := thirdCap g nd sub ij n mark hx h1 zl (fun u =>
    ij ((mem_hit.mp u).2.2.symm.trans (mem_hit.mp hz).2.2))
  have u : (hit E i z L ++ hit E j z L).Nodup := List.nodup_append.mpr
    ⟨List.filter_sublist.nodup nd,List.filter_sublist.nodup nd,by
      intro v hv w hw eq
      subst w
      exact ij ((mem_hit.mp hv).2.2.symm.trans (mem_hit.mp hw).2.2)⟩
  have le := lengthSum (A:=hit E j x L) (List.filter_sublist.nodup nd) u
    (V:=L) List.filter_sublist.subset (by
      intro v hv
      rcases List.mem_append.mp hv with a|a <;> exact (mem_hit.mp a).1) (by
      intro v hv w hw eq
      subst w
      rcases List.mem_append.mp hw with a|a
      · exact together g sub yl (part _ hz) (mem_hit.mp hv).1 (part v hv) a
      exact together g sub hx hz (mem_hit.mp hv).1 hv a)
  rw [List.length_append,hit_len,hit_len,hit_len] at le
  have := mark z zl
  refine ⟨z,zl,?_⟩
  unfold FourOrTwo
  omega

theorem tenChoice (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (pos : 0 < L.length) (n : L.length ≤ 10) :
    ∃ x ∈ L, FourOrTwo E L i j x := by
  by_cases h : ∃ v ∈ L, deg E L i v ≤ 4 ∧ deg E L j v ≤ 4
  · obtain ⟨v,hv,p⟩ := h
    exact ⟨v,hv,Or.inl p⟩
  have m (v) (hv : v ∈ L) : 5 ≤ deg E L i v ∨ 5 ≤ deg E L j v := by
    by_cases a : 5 ≤ deg E L i v
    · exact Or.inl a
    right;apply Nat.le_of_not_gt
    exact fun b => h ⟨v,hv,by omega,by omega⟩
  rcases bigEdge g nd sub ij pos n m with b|b
  · exact tenEdge g nd sub ij n m b
  obtain ⟨v,hv,f⟩ := tenEdge g nd sub (Ne.symm ij) n (fun z hz => (m z hz).symm) b
  exact ⟨v,hv,f.flip⟩
end Schur.Dense
end

/- TinyChoice -/
section
namespace Schur.Dense
open TwoAcross DoubleHit Reach Price
variable {E : Edges} {V P L Q : List Nat} {i j x y : Nat}

def Seven (E : Edges) (L : List Nat) (i j x : Nat) : Prop :=
  deg E L i x ≤ 5 ∧ deg E L j x ≤ 5 ∧ deg E L i x + deg E L j x ≤ 7

theorem Seven.choice (s : Seven E L i j x) : FourOrTwo E L i j x := by
  unfold Seven at s
  unfold FourOrTwo
  omega

theorem gapBoth (nd : Q.Nodup) (sub : Q ⊆ L) (ij : i ≠ j)
    (cl : Clean E Q i) (hx : x ∈ Q) :
    deg E L i x + deg E L j x + Q.length ≤ L.length + deg E Q j x := by
  let f := fun a => 1 - (bit E i x a + bit E j x a)
  have eq (A) : deg E A i x + deg E A j x + total A f = A.length := by
    unfold deg
    rw [← total_add,← total_add]
    have h : total A (fun a => bit E i x a + bit E j x a + f a) =
        total A (fun _ => 1) := by
      apply total_eq; intro a _
      unfold f bit
      split <;> split <;> simp_all
    simpa using h
  have z : deg E Q i x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨u,hu,ne,e⟩ := deg_pos pos
    exact cl x hx u hu ne e
  have u := subsetSum nd sub f
  have a := eq L
  have b := eq Q
  omega

/-- A colour-i independent set on which the two-colour degree is
at least eight can have at most four members. -/
theorem eightCap (g : Good E V P) (sub : L ⊆ V) (ij : i ≠ j)
    (nd : Q.Nodup) (qs : Q ⊆ L) (cl : Clean E Q i)
    (big : ∀ x ∈ Q, 8 ≤ deg E L i x + deg E L j x) :
    Q.length + 16 ≤ 2 * L.length ∨ Q.length = 0 := by
  by_cases e : Q.length = 0
  · exact Or.inr e
  left
  have h (x) (hx : x ∈ Q) : 8 + Q.length ≤ L.length + deg E Q j x :=
    Nat.le_trans (Nat.add_le_add_right (big x hx) _) (gapBoth nd qs ij cl hx)
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < Q.length)
  have a := h x hx
  by_cases c : 0 < deg E Q j x
  · obtain ⟨y,hy,xy,f⟩ := deg_pos c
    have b := h y hy
    have m := degreeApart g (qs.trans sub) (sub (qs hx)) (sub (qs hy)) xy f
    omega
  omega

theorem capAbsent (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (n : L.length ≤ 10) (no : ¬∃ u ∈ L, Seven E L i j u) (hx : x ∈ L) :
    deg E L i x ≤ 5 := by
  apply Nat.le_of_not_gt
  intro six
  let Q := hit E i x L
  have qn : Q.Nodup := List.filter_sublist.nodup nd
  have qs : Q ⊆ L := List.filter_sublist.subset
  have q : Q.length = deg E L i x := hit_len
  have cl : Clean E Q i :=
    inStar g (sub hx) (qs.trans sub) (fun _ h => (mem_hit.mp h).2)
  have bound (u) (hu : u ∈ Q) : deg E L i u ≤ 4 := by
    have := independentGap (E:=E) nd qn qs cl hu
    omega
  have big (u) (hu : u ∈ Q) : 8 ≤ deg E L i u + deg E L j u := by
    apply Nat.le_of_not_gt
    intro small
    have h := bound u hu
    have hi : 6 ≤ deg E L j u := by
      by_cases e : deg E L j u ≤ 5
      · exact (no ⟨u,qs hu,Nat.le_trans h (by decide),e,by omega⟩).elim
      omega
    have m := gapBoth qn qs ij cl hu
    obtain ⟨w,hw,uw,e⟩ := deg_pos (by omega : 0 < deg E Q j u)
    have both (v) (hv : v ∈ Q) : deg E L j v = deg E (L.erase x) j v := by
      have a := (mem_hit.mp hv).2
      have b : E v x ≠ j := fun f => ij (a.2.symm.trans ((g.symm x (sub hx) v (sub (qs hv))).trans f))
      unfold deg
      rw [total_erase hx]
      simp [bit,b]
    have t := degreeApart g (List.Subset.trans (List.erase_subset (a:=x) (l:=L)) sub)
      (sub (qs hu)) (sub (qs hw)) uw e
    rw [← both u hu,← both w hw,List.length_erase_of_mem hx] at t
    have h' := bound w hw
    exact no ⟨w,qs hw,by omega,by omega,by omega⟩
  have := eightCap g sub ij qn qs cl big
  omega

theorem sevenOrFour (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (pos : 0 < L.length) (n : L.length ≤ 10) :
    (∃ x ∈ L, Seven E L i j x) ∨
      (L.length = 10 ∧ ∀ x ∈ L, deg E L i x = 4 ∧ deg E L j x = 4) := by
  by_cases s : ∃ x ∈ L, Seven E L i j x
  · exact Or.inl s
  right
  have s' : ¬∃ x ∈ L, Seven E L j i x := by
    rintro ⟨x,hx,a,b,c⟩
    exact s ⟨x,hx,b,a,by omega⟩
  have big (x) (hx : x ∈ L) : 8 ≤ deg E L i x + deg E L j x := by
    apply Nat.le_of_not_gt
    intro h
    exact s ⟨x,hx,capAbsent g nd sub ij n s hx,capAbsent g nd sub (Ne.symm ij) n s' hx,by omega⟩
  have bound (x) (hx : x ∈ L) (c d : Nat) (cd : c ≠ d)
      (b : ∀ v ∈ L, 8 ≤ deg E L c v + deg E L d v) :
      deg E L c x + 16 ≤ 2 * L.length ∨ deg E L c x = 0 := by
    let Q := hit E c x L
    have qs : Q ⊆ L := List.filter_sublist.subset
    have cl : Clean E Q c := inStar g (sub hx) (qs.trans sub) (fun _ h => (mem_hit.mp h).2)
    rw [← hit_len]
    exact eightCap g sub cd (List.filter_sublist.nodup nd) qs cl (fun v hv => b v (qs hv))
  have pair (x) (hx : x ∈ L) : L.length = 10 ∧ deg E L i x = 4 ∧ deg E L j x = 4 := by
    have a := bound x hx i j ij big
    have b := bound x hx j i (Ne.symm ij) (fun v hv => by have := big v hv; omega)
    have := big x hx
    omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  exact ⟨(pair x hx).1,fun y hy => (pair y hy).2⟩
end Schur.Dense
end

/- EightCapacity -/
section
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y : Nat}

theorem separateP (G : F59) (s : v ∈ G.soloSet c) (a : w ∈ G.singleList c i) : v ≠ w := by
  intro e
  have m := (G.inEx.mp (G.singleSub c i a)).2
  subst w
  have u : v ∈ G.soloSet c := s
  simp [soloSet,m] at u

theorem assignedSub (G : F59) (c i) : G.assigned c i ⊆ G.soloSet c :=
  List.filter_sublist.subset
theorem assignedNd (G : F59) (c i) : (G.assigned c i).Nodup :=
  List.filter_sublist.nodup (G.soloN c)
theorem assignedV (G : F59) (c i) : G.assigned c i ⊆ G.V :=
  (G.assignedSub c i).trans (G.soloV c)
namespace Eight
end Eight
end Schur.F59
end

/- EightEnd -/
section
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y z p q : Nat} {L : List Nat}

theorem oneColourTwo (g : Good G.E G.V G.P) (nd : L.Nodup) (lv : L ⊆ G.V)
    (h : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.E x y = k) : L.length ≤ 2 := by
  apply Nat.le_of_not_gt
  intro b
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < L.length)
  obtain ⟨x,hx,y,hy,ne⟩ := takeTwo (nd.erase v) (by rw [List.length_erase_of_mem hv];omega)
  have xiv := List.mem_of_mem_erase hx
  have yiv := List.mem_of_mem_erase hy
  have u : v ≠ x := fun e => nd.not_mem_erase (e.symm ▸ hx)
  have r : v ≠ y := fun e => nd.not_mem_erase (e.symm ▸ hy)
  exact g.triangle v (lv hv) x (lv xiv) y (lv yiv) u r ne
    ((h v hv x xiv u).trans (h v hv y yiv r).symm)
    ((h x xiv y yiv ne).trans (h v hv x xiv u).symm)
namespace Eight
namespace Last
end Last
end Eight
end Schur.F59
namespace Schur
end Schur
end

/- ThinFork -/
section
namespace Schur.F59
open TwoAcross Dense
variable {G : F59} {c i : Nat}

def HeavyFork (G : F59) : Prop :=
  ∃ c i, G.Sides c i ∧ ∃ k ∈ G.P, c ≠ k ∧ i ≠ k ∧
    Clean G.E (G.lowSet i) k ∧ Clean G.E (G.lowSet c) k ∧
    ∃ x ∈ G.V, G.Meets x c ∧ G.Meets x i ∧ 13 ≤ G.loadBoth c i x

def ThinFork (G : F59) : Prop :=
  ∃ c i, G.Sides c i ∧
    (∀ z ∈ G.V, ∀ k ∈ G.P, G.Meets z k → k=c ∨ k=i) ∧
    (G.lowSet i).length ≤ 10 ∧ (G.lowSet i).length ≤ (G.lowSet c).length ∧
    ∃ r ∈ G.V, G.Solo r c ∧
      (∀ x ∈ G.N r c, G.Meets x c) ∧
      (∀ y ∈ G.N r i, G.Meets y c ∧ (G.Solo y c ∨ G.d y i = 15)) ∧
      FourOrTwo G.E (G.lowSet i) c i r

theorem Sides.fewer (t : G.Sides c i) (side : OneSideForbidden)
    (pos : ∃ r ∈ G.V, G.Solo r c) (ord : (G.lowSet i).length ≤ (G.lowSet c).length) :
    G.HeavyFork ∨ G.ThinFork := by
  by_cases m : 11 ≤ (G.lowSet i).length
  · exact Or.inl ⟨c,i,t,t.heavy m (Nat.le_trans m ord)⟩
  obtain ⟨r,rv,s⟩ := pos
  have p := List.length_pos_iff_exists_mem.mpr
    ⟨r,G.inLowSet.mpr ⟨rv,Nat.le_of_eq (s.2 i t.jp (Ne.symm t.ij))⟩⟩
  obtain ⟨v,hv,good⟩ := tenChoice G.good (G.lowNodup i) (G.lowSub i) t.ij p (by omega)
  have vv := G.lowSub i hv
  have solo := G.lowFork t.either hv
  have vi := solo.2 i t.jp (Ne.symm t.ij)
  refine Or.inr ⟨c,i,t,fun _ h _ kp => t.twoOnly side h kp,by omega,ord,
    v,vv,solo,t.full v vv c t.ip solo.1,?_,good⟩
  intro y hy
  have yv := ((nbr_mem G.good).mp hy).1
  have nf : G.d y i ≠ 16 := by
    intro f
    have h : 15 ≤ G.d v i := t.full y yv i t.jp f v (G.rev vv hy)
    omega
  rcases t.either y yv with q|q|q
  · exact ⟨show 15 ≤ G.d y c by rw [q.1];decide,Or.inl q⟩
  · exact (nf q.1).elim
  have h : 15 ≤ G.d y i := q.2
  have := G.cap yv t.jp
  exact ⟨q.1,Or.inr (by omega)⟩

theorem twoForks (G : F59) (side : OneSideForbidden) (nm : NoMark 59 16)
    (full : G.NeighboursHigh) (buf : G.Buffered) (f : G.Fork) :
    G.HeavyFork ∨ G.ThinFork := by
  obtain ⟨c,cp,i,ip,ci,_,_,either,a,b⟩ := f
  have t : G.Sides c i := ⟨cp,ip,ci,either,nm,full,buf⟩
  rcases Nat.le_total (G.lowSet i).length (G.lowSet c).length with s|s
  · exact t.fewer side a s
  exact t.swap.fewer side b s
end Schur.F59
namespace Schur
end Schur
end

/- ForkWeight -/
section
namespace Schur.F59
open Dense Reach Charge DoubleHit
variable {G : F59} {i j r : Nat}

def lowTag (G : F59) (j v : Nat) : Nat := if G.Meets v j then 0 else 1

theorem countLow (G : F59) (rv : r ∈ G.V) (i j : Nat) :
    total (G.N r i) (G.lowTag j) = deg G.E (G.lowSet j) i r := by
  rw [weighted G.good rv]
  unfold deg lowSet
  rw [filteredTotal]
  apply total_eq
  intro x _
  unfold lowTag
  by_cases h : G.Meets x j <;> simp [h]

def StrongRow (G : F59) (i j r : Nat) : Prop :=
  ∃ x ∈ G.N r i, 4 + G.lowTag j x ≤ deg G.E (G.N r j) j x

theorem Sides.weight (t : G.Sides i j) (rv : r ∈ G.V) (s : G.Solo r i) :
    56 ≤ total (G.N r i) (deg G.E (G.N r j) j) + deg G.E (G.lowSet j) j r := by
  have h : total (G.N r j) (fun _ => 4) ≤ total (G.N r j)
      (fun y => deg G.E (G.N r i) j y + G.lowTag j y) := by
    apply total_le
    intro y hy
    have yv := ((nbr_mem G.good).mp hy).1
    have a := starLower G.good G.p yv t.jp t.ip t.ij (G.rev rv hy)
    have b := interchange G.good rv yv i j
    have mn : 14 ≤ G.d y j := by
      rcases t.either y yv with h|h|h
      · exact Nat.le_of_eq (h.2 j t.jp (Ne.symm t.ij)).symm
      · rw [h.1]; decide
      exact Nat.le_trans (by decide : 14 ≤ 15) h.2
    change G.d y j ≤ deg G.E (nbr G.E G.V y j) i r + 11 at a
    rw [b]
    unfold lowTag
    by_cases h : G.Meets y j
    · rw [ite_eq_left h]
      have : 15 ≤ G.d y j := h
      omega
    rw [ite_eq_right h]
    omega
  have size : (G.N r j).length = 14 :=
    (degree_list G.good j r rv).symm.trans (s.2 j t.jp (Ne.symm t.ij))
  rw [total_const,size,total_add,countLow G rv,cross_sum G.good
    (fun _ a => ((nbr_mem G.good).mp a).1) (fun _ a => ((nbr_mem G.good).mp a).1)] at h
  exact h

theorem Sides.sevenRow (t : G.Sides i j) (rv : r ∈ G.V) (s : G.Solo r i)
    (seven : deg G.E (G.lowSet j) i r + deg G.E (G.lowSet j) j r ≤ 7) :
    G.StrongRow i j r := by
  have b := t.weight rv s
  have n : (G.N r i).length = 16 := (degree_list G.good i r rv).symm.trans s.1
  apply Classical.byContradiction
  intro no
  have h : total (G.N r i) (deg G.E (G.N r j) j) ≤ total (G.N r i)
      (fun x => 3 + G.lowTag j x) := by
    apply total_le
    intro x hx
    have w : ¬4 + G.lowTag j x ≤ deg G.E (G.N r j) j x := fun a => no ⟨x,hx,a⟩
    omega
  rw [total_add,total_const,n,countLow G rv] at h
  omega
end Schur.F59
end

/- CountFork -/
section
namespace Schur.Dense
open Reach DoubleHit TwoAcross
variable {E : Edges} {V P A : List Nat} {i j : Nat}

def massAt (E : Edges) (A : List Nat) (i j y : Nat) :=
  let Q := hit E j y A
  total Q (deg E Q i)

theorem hitTotal (E : Edges) (A : List Nat) (i x : Nat) (f : Nat → Nat) :
    total (hit E i x A) f = total A (fun u => bit E i x u * f u) := by
  unfold hit
  rw [filteredTotal]
  apply total_eq
  intro u _
  by_cases h : x ≠ u ∧ E x u = i <;> simp [h,bit]

theorem massSwap (g : Good E V P) (sub : A ⊆ V) (i j : Nat) :
    total V (massAt E A i j) =
      total A (fun x => total (hit E i x A) (deg E (nbr E V x j) j)) := by
  let f := fun (y x z : Nat) => bit E i x z * (bit E j x y * bit E j z y)
  have openAt (y) (yv : y ∈ V) :
      massAt E A i j y = total A (fun x => total A (f y x)) := by
    unfold massAt
    dsimp only
    rw [hitTotal]
    apply total_eq
    intro x xa
    unfold deg
    rw [hitTotal, ← total_mul]
    apply total_eq
    intro z za
    unfold f
    rw [bit_symm g j y yv x (sub xa),bit_symm g j y yv z (sub za)]
    ac_rfl
  rw [total_eq openAt,swap_sum V A (fun y x => total A (f y x))]
  apply total_eq
  intro x xa
  rw [hitTotal,swap_sum V A (fun y => f y x)]
  apply total_eq
  intro z _
  unfold deg f
  rw [Charge.weighted g (sub xa),← total_mul]

theorem massLower (g : Good E V P) (nd : A.Nodup) (sub : A ⊆ V) (ij : i ≠ j)
    (n : A.length = 10) (big : ∀ x ∈ A, deg E A i x = 4 ∧ deg E A j x = 4)
    {y} (yv : y ∈ V) :
    4 * deg E A j y ≤ massAt E A i j y + 8 := by
  let Q := hit E j y A
  have qn : Q.Nodup := List.filter_sublist.nodup nd
  have qs : Q ⊆ A := List.filter_sublist.subset
  have qv := qs.trans sub
  have q : Q.length = deg E A j y := hit_len
  have cl : Clean E Q j := inStar g yv qv (fun _ h => (mem_hit.mp h).2)
  have d (x) (hx : x ∈ Q) : Q.length ≤ deg E Q i x + 2 := by
    have a := gapBoth qn qs (Ne.symm ij) cl hx
    obtain ⟨b,c⟩ := big x (qs hx)
    omega
  have a := total_le (L:=Q) (f:=fun _ => Q.length) (g:=fun x => deg E Q i x + 2) d
  rw [total_const,total_add,total_const] at a
  obtain ⟨m,h⟩ := handshake (X:=Q) (a:=bit E i)
    (fun x hx z hz => bit_symm g i x (qv hx) z (qv hz)) (fun x _ => by simp [bit])
  change total Q (deg E Q i) = 2*m at h
  change 4 * deg E A j y ≤ total Q (deg E Q i) + 8
  rw [← q]
  by_cases z : Q.length ≤ 3
  · by_cases e : Q.length = 3
    · rw [e] at a ⊢
      omega
    omega
  have c := Nat.mul_le_mul_right (Q.length - 4) (by omega : 2 ≤ Q.length)
  rw [Nat.mul_sub, Nat.mul_sub] at c
  have h4 := Nat.mul_le_mul_left 4 (by omega : 4 ≤ Q.length)
  have h5 := Nat.mul_le_mul_left Q.length (by omega : 4 ≤ Q.length)
  rw [Nat.mul_comm Q.length 4] at c h5
  omega
end Schur.Dense
namespace Schur.F59
open Dense Reach DoubleHit
variable {G : F59} {i j : Nat}

theorem tagsTotal (G : F59) (i : Nat) : total G.V (G.lowTag i) = (G.lowSet i).length := by
  have step : total (G.lowSet i) (fun _ => 1) = (G.lowSet i).length := by simp
  rw [← step]
  unfold lowSet
  rw [filteredTotal]
  apply total_eq
  intro v _
  by_cases h : G.Meets v i <;> simp [h,lowTag]

theorem Sides.fourFive (t : G.Sides i j) (n : (G.lowSet j).length = 10)
    (m : 10 ≤ (G.lowSet i).length)
    (reg : ∀ x ∈ G.lowSet j, deg G.E (G.lowSet j) i x = 4 ∧ deg G.E (G.lowSet j) j x = 4) :
    ∃ r ∈ G.lowSet j, ∃ x ∈ hit G.E i r (G.lowSet j), 5 ≤ deg G.E (G.N r j) j x := by
  let A := G.lowSet j
  have nd := G.lowNodup j
  have av := G.lowSub j
  have sink : total G.V (deg G.E A j) = 140 := by
    rw [cross_sum G.good (List.Subset.refl _) av]
    have eq : total A (deg G.E G.V j) = total A (fun _ => 14) :=
      total_eq fun x hx => (G.lowFork t.either hx).2 j t.jp (Ne.symm t.ij)
    rw [eq,total_const]
    change A.length = 10 at n
    omega
  have lower : total G.V (fun y => 4 * deg G.E A j y + 8 * G.lowTag i y) ≤
      total G.V (fun y => massAt G.E A i j y + 8) := by
    apply total_le
    intro y yv
    by_cases c : G.Meets y i
    · have h := massLower G.good nd av t.ij n reg yv
      simpa [lowTag,c,A] using h
    have hy : y ∈ G.lowSet i := G.inLowSet.mpr ⟨yv,by unfold Meets at c;omega⟩
    have f := t.swap.external hy
    unfold incidence at f
    have z : deg G.E A j y = 0 := Nat.eq_zero_of_add_eq_zero_right f
    simp [z,lowTag,c]
  rw [total_add,total_mul,total_mul,sink,tagsTotal,total_add,total_const,G.n,massSwap G.good av] at lower
  apply Classical.byContradiction
  intro no
  have upper : total A (fun r => total (hit G.E i r A) (deg G.E (nbr G.E G.V r j) j))
      ≤ total A (fun _ => 16) := by
    apply total_le
    intro r hr
    have h : total (hit G.E i r A) (deg G.E (nbr G.E G.V r j) j)
        ≤ total (hit G.E i r A) (fun _ => 4) := by
      apply total_le
      intro x hx
      exact Nat.le_of_not_gt fun f => no ⟨r,hr,x,hx,f⟩
    rw [total_const,hit_len,(reg r hr).1] at h
    exact h
  rw [total_const,n] at upper
  unfold A at upper
  omega

theorem Sides.strongCentre (t : G.Sides i j) (pos : 0 < (G.lowSet j).length)
    (n : (G.lowSet j).length ≤ 10) (m : (G.lowSet j).length ≤ (G.lowSet i).length) :
    ∃ r ∈ G.lowSet j, FourOrTwo G.E (G.lowSet j) i j r ∧ G.StrongRow i j r := by
  rcases sevenOrFour G.good (G.lowNodup j) (G.lowSub j) t.ij pos n with ⟨r,hr,a⟩|⟨len,reg⟩
  · exact ⟨r,hr,a.choice,t.sevenRow (G.lowSub j hr) (G.lowFork t.either hr) a.2.2⟩
  obtain ⟨r,hr,x,hx,e⟩ := t.fourFive len (by omega) reg
  obtain ⟨u,v⟩ := reg r hr
  have xr : x ∈ G.N r i := by
    obtain ⟨ha,ne,f⟩ := mem_hit.mp hx
    exact (nbr_mem G.good).mpr ⟨G.lowSub j ha,Ne.symm ne,f⟩
  refine ⟨r,hr,Or.inl ⟨Nat.le_of_eq u,Nat.le_of_eq v⟩,x,xr,?_⟩
  unfold lowTag
  split <;> omega
end Schur.F59
end

/- WeightedFork -/
section
namespace Schur.F59
open Dense
variable {G : F59}

def WeightedFork (G : F59) : Prop :=
  ∃ c ∈ G.P, ∃ i ∈ G.P, c ≠ i ∧ ∃ r ∈ G.V, G.Solo r c ∧
    (∀ x ∈ G.N r c, G.Meets x c ∧ (G.Solo x c ∨ G.Meets x i)) ∧
    (∀ y ∈ G.N r i, G.Meets y c ∧ (G.Solo y c ∨ G.d y i = 15)) ∧
    FourOrTwo G.E (G.lowSet i) c i r ∧ G.StrongRow c i r

theorem ThinFork.toWeighted (h : G.ThinFork) : G.WeightedFork := by
  obtain ⟨c,i,t,_,n,m,z,zv,sz,_⟩ := h
  have p := List.length_pos_iff_exists_mem.mpr
    ⟨z,G.inLowSet.mpr ⟨zv,Nat.le_of_eq (sz.2 i t.jp (Ne.symm t.ij))⟩⟩
  obtain ⟨r,hr,b,q⟩ := t.strongCentre p n m
  have rv := G.lowSub i hr
  have s := G.lowFork t.either hr
  refine ⟨c,t.ip,i,t.jp,t.ij,r,rv,s,?_,?_,b,q⟩
  · intro x hx
    have xv := ((nbr_mem G.good).mp hx).1
    refine ⟨t.full r rv c t.ip s.1 x hx,?_⟩
    by_cases a : G.Meets x i
    · exact Or.inr a
    exact Or.inl (G.lowFork t.either (G.inLowSet.mpr ⟨xv,by unfold Meets at a;omega⟩))
  intro y hy
  have yv := ((nbr_mem G.good).mp hy).1
  have nf : G.d y i ≠ 16 := by
    intro f
    have a : 15 ≤ G.d r i := t.full y yv i t.jp f r (G.rev rv hy)
    have := s.2 i t.jp (Ne.symm t.ij)
    omega
  rcases t.either y yv with a|a|a
  · exact ⟨show 15 ≤ G.d y c by rw [a.1]; decide,Or.inl a⟩
  · exact (nf a.1).elim
  have b : 15 ≤ G.d y i := a.2
  have := G.cap yv t.jp
  exact ⟨a.1,Or.inr (by omega)⟩
end Schur.F59
namespace Schur
end Schur
end

/- FlatRows -/
section
namespace Schur.F59
variable {G : F59} {c i j k s r : Nat}

theorem Triple.flipLast (t : G.Triple c i j k) : G.Triple c i k j :=
  ⟨t.cp,t.ip,t.kp,t.jp,t.ik,t.ij,Ne.symm t.jk,
    fun a ap => by rcases t.covers a ap with h|h|h|h <;> simp [h],
    fun f => by rw [t.eq]; omega⟩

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

def FourFlat (G : F59) : Prop :=
  ∃ s ∈ G.V, ∃ c ∈ G.P, G.d s c = 15 ∧ ∃ r ∈ G.N s c,
    ∃ i j k, G.Triple c i j k ∧ G.d r i = 15 ∧ G.d r j = 15 ∧
      G.d r c = 14 ∧ G.d r k = 14 ∧
      G.part s c r i = 4 ∧ G.part s c r j = 5 ∧ G.part s c r k = 5

theorem CrossAt.flatRows (h : G.CrossAt 15 G.Flat) : G.FiveFlat ∨ G.FourFlat := by
  obtain ⟨s,sv,c,cp,hc,r,rn,lo,m,_⟩ := h
  obtain ⟨i,j,k,t,a,b,d⟩ := splitAtFifteen sv cp hc rn
  have z := G.sum ((nbr_mem G.good).mp rn).1
  rw [total_erase cp,t.eq] at z
  have u := m i (List.mem_of_mem_erase t.ip)
  have v := m j (List.mem_of_mem_erase t.jp)
  have w := m k (List.mem_of_mem_erase t.kp)
  by_cases x : G.d r j = 15
  · by_cases y : G.d r k = 15
    · exact .inl ⟨s,sv,c,cp,hc,r,rn,j,k,i,t.rotate,x,y,lo,b,d,a⟩
    exact .inr ⟨s,sv,c,cp,hc,r,rn,i,j,k,t,by omega,x,by omega,by omega,a,b,d⟩
  exact .inr ⟨s,sv,c,cp,hc,r,rn,i,k,j,t.flipLast,by omega,by omega,by omega,by omega,a,d,b⟩
end Schur.F59
namespace Schur
end Schur
end

/- FifteenLift -/
section
namespace Schur.Lift15
open DoubleHit Charge
variable {E : Edges} {V P L : List Nat} {x y i : Nat}

/-- Equality in a pointwise bound after summation forces every equality. -/
theorem tight {f h : Nat → Nat} (ub : ∀ z ∈ L, f z ≤ h z)
    (eq : total L f = total L h) (hx : x ∈ L) : f x = h x := by
  have a := ub x hx
  have b : total (L.erase x) f ≤ total (L.erase x) h :=
    total_le fun z hz => ub z (List.mem_of_mem_erase hz)
  rw [total_erase hx,total_erase hx h] at eq
  omega

theorem common (g : Good E V P) (p : P.length = 3) (n : 15 ≤ V.length)
    (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y) (ip : i ∈ P) :
    deg E (nbr E V x i) i y ≤ 2 := by
  rw [← hit_len]
  apply Nat.le_of_not_gt
  intro h
  refine Fan.no23 g p n i ip _ [x,y]
    (List.filter_sublist.nodup (g.neighbors xv i).vertices) (by simp [ne])
    ?_ (by simp [xv,yv]) h (by simp) ?_
  · intro u hu
    exact ((nbr_mem g).mp (mem_hit.mp hu).1).1
  intro a ha b hb
  obtain ⟨ax,ya,c⟩ := mem_hit.mp ha
  obtain ⟨av,an,hx⟩ := (nbr_mem g).mp ax
  simp at hb
  rcases hb with rfl|rfl
  · exact ⟨an,(g.symm a av _ xv).trans hx⟩
  · exact ⟨Ne.symm ya,(g.symm a av _ yv).trans c⟩

theorem pairBound (g : Good E V P) (p : P.length = 3) (n : 15 ≤ V.length)
    (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y) (ip : i ∈ P) :
    deg E (nbr E V x i) i y + 2 * bit E i x y ≤ 2 := by
  by_cases e : E x y = i
  · have z : deg E (nbr E V x i) i y = total (nbr E V x i) (fun _ => 0) := by
      apply total_eq
      intro a ha
      obtain ⟨av,ax,c⟩ := (nbr_mem g).mp ha
      by_cases ya : y = a
      · simp [bit,ya]
      have t := g.triangle x xv y yv a av ne (Ne.symm ax) ya (e.trans c.symm)
      rw [e] at t
      simp [bit,t]
    simp [z,bit,e,ne]
  simpa [bit,e] using common g p n xv yv ne ip

theorem second (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (xv : x ∈ V) (ip : i ∈ P) (full : deg E V i x = 5) :
    total (nbr E V x i) (deg E V i) ≤ 23 := by
  let X := nbr E V x i
  have a : total (V.erase x) (fun y => deg E X i y + 2 * bit E i x y) ≤
      total (V.erase x) (fun _ => 2) := by
    apply total_le
    intro y hy
    have ne : x ≠ y := fun e => g.vertices.not_mem_erase (e.symm ▸ hy)
    exact pairBound g p (by omega) xv (List.mem_of_mem_erase hy) ne ip
  rw [total_const,List.length_erase_of_mem xv,n,total_add,total_mul] at a
  have b : total (V.erase x) (bit E i x) = 5 := by
    change total V (bit E i x) = 5 at full
    simpa [total_erase xv (bit E i x),bit] using full
  have d : deg E X i x = 5 := by
    have e : deg E X i x = total X (fun _ => 1) := by
      apply total_eq
      intro v hv
      obtain ⟨_,ne,z⟩ := (nbr_mem g).mp hv
      simp [bit,z,Ne.symm ne]
    rw [e,total_const,Nat.mul_one]
    exact (degree_list g i x xv).symm.trans full
  have eq : total X (deg E V i) = total V (deg E X i) := by
    unfold deg
    rw [swap_sum X V (bit E i)]
    exact total_eq fun y yv => total_eq fun z hz =>
      bit_symm g i z ((nbr_mem g).mp hz).1 y yv
  rw [eq,total_erase xv,d]
  omega

def missing (E : Edges) (V : List Nat) (i x : Nat) := 5 - deg E V i x

theorem missingEq (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (xv : x ∈ V) :
    (missing E V i x = 0 ∧ deg E V i x = 5) ∨
    (missing E V i x = 1 ∧ deg E V i x = 4) := by
  have a := threeDegree g p ip xv
  unfold missing
  omega

def received (E : Edges) (V : List Nat) (i x : Nat) :=
  total (nbr E V x i) (missing E V i) + 2 * missing E V i x

theorem each (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (xv : x ∈ V) : 2 ≤ received E V i x := by
  unfold received
  rcases missingEq g p n ip xv with ⟨_,a⟩ | ⟨e,_⟩
  · have s : total (nbr E V x i) (fun y => deg E V i y + missing E V i y) =
        total (nbr E V x i) (fun _ => 5) := by
      apply total_eq
      intro y hy
      have := missingEq g p n ip ((nbr_mem g).mp hy).1
      omega
    have len : (nbr E V x i).length = 5 := (degree_list g i x xv).symm.trans a
    rw [total_add,total_const,len] at s
    have := second g p n xv ip a
    omega
  omega

theorem receivedSum (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) :
    total V (received E V i) = 6 * total V (missing E V i) := by
  let f := missing E V i
  have m : total V (fun x => total (nbr E V x i) f) = 4 * total V f := by
    let b := fun x y => bit E i x y * f y
    calc
      _ = total V (fun x => total V (b x)) := total_eq fun x xv => weighted g xv i f
      _ = total V (fun y => total V (fun x => b x y)) := swap_sum V V b
      _ = total V (fun y => 4 * f y) := by
        apply total_eq
        intro y yv
        have eq : total V (fun x => b x y) = f y * deg E V i y := by
          unfold deg
          rw [← total_mul]
          exact total_eq fun x xv => by unfold b; rw [bit_symm g i x xv y yv,Nat.mul_comm]
        rw [eq]
        rcases missingEq g p n ip yv with ⟨e,a⟩ | ⟨e,a⟩ <;> simp [f,e,a]
      _ = _ := total_mul V 4 f
  unfold received
  rw [total_add,total_mul,m]
  unfold f
  omega

theorem oneMissing (g : Good E V P) (p : P.length = 3) (xv : x ∈ V)
    (n : V.length = 15) : total P (fun i => missing E V i x) = 1 := by
  have s : total P (fun i => deg E V i x + missing E V i x) = total P (fun _ => 5) :=
    total_eq fun i ip => by have := missingEq g p n ip xv; omega
  rw [total_add, sum_degrees g x xv, total_const,p,n] at s
  omega

theorem fiveMissing (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) : total V (missing E V i) = 5 := by
  have lo (j) (jp : j ∈ P) : 5 ≤ total V (missing E V j) := by
    have a : total V (fun _ => 2) ≤ total V (received E V j) :=
      total_le fun _ xv => each g p n jp xv
    rw [total_const,n,receivedSum g p n jp] at a
    omega
  have eq : total P (fun _ => 5) = total P (fun j => total V (missing E V j)) := by
    rw [swap_sum P V (missing E V), total_const,p,
      total_eq (L:=V) (g:=fun _ => 1) (fun _ h => oneMissing g p h n),total_const,n]
  exact (tight lo eq ip).symm

theorem receivedEq (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (xv : x ∈ V) : received E V i x = 2 := by
  have eq : total V (fun _ => 2) = total V (received E V i) := by
    rw [total_const,n,receivedSum g p n ip,fiveMissing g p n ip]
  exact (tight (fun _ h => each g p n ip h) eq xv).symm

theorem independent (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y)
    (a : missing E V i x = 1) (b : missing E V i y = 1) : E x y ≠ i := by
  intro col
  have mem : y ∈ nbr E V x i := (nbr_mem g).mpr ⟨yv,Ne.symm ne,col⟩
  have s := receivedEq g p n ip xv
  unfold received at s
  rw [total_erase mem,a,b] at s
  omega

theorem uniqueAt (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (xv : x ∈ V) : ∃ i ∈ P, missing E V i x = 1 ∧
    ∀ j ∈ P, missing E V j x = 1 → j = i := by
  have sum := oneMissing g p xv n
  have a : ∃ i ∈ P, missing E V i x = 1 := by
    apply Classical.byContradiction
    intro h
    have z : total P (fun i => missing E V i x) = total P (fun _ => 0) := by
      apply total_eq
      intro i ip
      have t : missing E V i x ≠ 1 := fun w => h ⟨i,ip,w⟩
      have := missingEq g p n ip xv
      omega
    rw [total_const] at z
    omega
  obtain ⟨i,ip,e⟩ := a
  refine ⟨i,ip,e,?_⟩
  intro j jp f
  apply Classical.byContradiction
  intro ne
  have mem := (List.mem_erase_of_ne ne).mpr jp
  rw [total_erase ip, total_erase mem] at sum
  omega
end Schur.Lift15
namespace Schur.Lift15
open Charge
variable {E F : Edges} {V P : List Nat} {a x y i : Nat}

def join (E : Edges) (a : Nat) (f : Nat → Nat) : Edges :=
  fun x y => if x = a then f y else if y = a then f x else E x y

theorem joinGood (g : Good E V P) (fresh : a ∉ V)
    {f : Nat → Nat} (inP : ∀ u ∈ V, f u ∈ P)
    (ok : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → f u = f v → E u v ≠ f u) :
    Good (join E a f) (a :: V) P := by
  have ne : ∀ u ∈ V, u ≠ a := fun _ hu q => fresh (q ▸ hu)
  have old : ∀ u ∈ V, ∀ v ∈ V, join E a f u v = E u v :=
    fun u hu v hv => by simp [join,ne u hu,ne v hv]
  have l (u : Nat) : join E a f a u = f u := by simp [join]
  have r (u : Nat) (hu : u ∈ V) : join E a f u a = f u := by simp [join,ne u hu]
  refine ⟨List.nodup_cons.mpr ⟨fresh,g.vertices⟩,g.colors,?_,?_,?_⟩
  · intro u hu v hv
    rcases List.mem_cons.mp hu with e|h
    · subst u
      rcases List.mem_cons.mp hv with d|j
      · subst v; rfl
      exact (l v).trans (r v j).symm
    rcases List.mem_cons.mp hv with d|j
    · subst v; exact (r u h).trans (l u).symm
    rw [old u h v j,old v j u h,g.symm u h v j]
  · intro u hu v hv uv
    rcases List.mem_cons.mp hu with e|h
    · subst u
      rcases List.mem_cons.mp hv with d|j
      · exact (uv d.symm).elim
      rw [l]; exact inP v j
    rcases List.mem_cons.mp hv with d|j
    · subst v; rw [r u h]; exact inP u h
    rw [old u h v j]; exact g.uses u h v j uv
  intro u hu v hv w hw uv uw vw eq bad
  by_cases e : u=a
  · subst u
    have j := (List.mem_cons.mp hv).resolve_left (Ne.symm uv)
    have k := (List.mem_cons.mp hw).resolve_left (Ne.symm uw)
    rw [l,l] at eq
    rw [old v j w k,l] at bad
    exact ok v j w k vw eq bad
  have h := (List.mem_cons.mp hu).resolve_left e
  by_cases d : v=a
  · subst v
    have k := (List.mem_cons.mp hw).resolve_left (Ne.symm vw)
    rw [r u h,old u h w k] at eq
    rw [l,r u h] at bad
    exact ok u h w k uw bad.symm eq.symm
  have j := (List.mem_cons.mp hv).resolve_left d
  by_cases b : w=a
  · subst w
    rw [old u h v j,r u h] at eq
    rw [r v j,old u h v j] at bad
    exact ok u h v j uv (bad.trans eq).symm eq
  have k := (List.mem_cons.mp hw).resolve_left b
  rw [old u h v j,old u h w k] at eq
  rw [old v j w k,old u h v j] at bad
  exact g.triangle u h v j w k uv uw vw eq bad

def Extension (E F : Edges) (a : Nat) (V P : List Nat) : Prop :=
  Good F (a :: V) P ∧ ∀ u ∈ V, ∀ v ∈ V, F u v = E u v

theorem forced (p : P.length = 3) (n : V.length = 15)
    (e : Extension E F a V P) (xv : x ∈ V) :
    F a x ∈ P ∧ missing E V (F a x) x = 1 := by
  have ax : a ≠ x := fun h => (List.nodup_cons.mp e.1.vertices).1 (h.symm ▸ xv)
  have av : a ∈ a::V := by simp
  have xx : x ∈ a::V := by simp [xv]
  have ip := e.1.uses _ av _ xx ax
  have q := threeDegree e.1 p ip xx
  have size : (a::V).length = 16 := by simp [n]
  have sum : deg F (a::V) (F a x) x = 5 := by omega
  have old : total V (bit F (F a x) x) = total V (bit E (F a x) x) :=
    total_eq fun y hy => by simp only [bit,e.2 x xv y hy]
  have first : bit F (F a x) x a = 1 := by simp [bit,Ne.symm ax,e.1.symm x xx a av]
  rw [deg,total_cons,old,first] at sum
  refine ⟨ip,?_⟩
  unfold missing deg
  omega

/-- Uniqueness on the new edges. Values outside the graph and loops
are immaterial and are not constrained. -/
theorem completion (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (fresh : a ∉ V) : ∃ F, Extension E F a V P ∧
      ∀ H, Extension E H a V P → ∀ x ∈ V, H a x = F a x := by
  let f : Nat → Nat := fun x =>
    if h : x ∈ V then Classical.choose (uniqueAt g p n h) else 0
  have b (x) (hx : x ∈ V) : f x ∈ P ∧ missing E V (f x) x = 1 ∧
      ∀ j ∈ P, missing E V j x = 1 → j = f x := by
    simp only [f,dite_eq_left hx]
    exact Classical.choose_spec (uniqueAt g p n hx)
  have c : Good (join E a f) (a :: V) P := by
    apply joinGood g fresh (fun x hx => (b x hx).1)
    intro x hx y hy ne e
    apply independent g p n (b x hx).1 hx hy ne (b x hx).2.1
    rw [e];exact (b y hy).2.1
  refine ⟨join E a f,⟨c,?_⟩,?_⟩
  · intro u hu v hv
    have ua : u ≠ a := fun e => fresh (e ▸ hu)
    have va : v ≠ a := fun e => fresh (e ▸ hv)
    simp [join,ua,va]
  intro H ext x hx
  obtain ⟨ip,q⟩ := forced p n ext hx
  simpa [join] using (b x hx).2.2 _ ip q
end Schur.Lift15
end

/- Clebsch -/
section
namespace Schur.Clebsch
open Charge DoubleHit Lift15
variable {E : Edges} {V P L : List Nat} {x y z r i : Nat}

theorem regular (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (xv : x ∈ V) (ip : i ∈ P) : deg E V i x = 5 := by
  have := threeDegree g p ip xv
  omega

theorem mu (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y) (ip : i ∈ P) (diff : E x y ≠ i) :
    deg E (nbr E V x i) i y = 2 := by
  let X := nbr E V x i
  have h := regular g p n xv ip
  have m : X.length = 5 := (degree_list g i x xv).symm.trans h
  have u : total V (deg E X i) = total X (deg E V i) := by
    unfold deg
    rw [swap_sum V X (bit E i)]
    exact total_eq fun t ht => total_eq fun z hz =>
      bit_symm g i z hz t ((nbr_mem g).mp ht).1
  have v : total X (deg E V i) = total X (fun _ => 5) :=
    total_eq fun w hw => regular g p n ((nbr_mem g).mp hw).1 ip
  have diag : deg E X i x = 5 := by
    have a : deg E X i x = total X (fun _ => 1) := by
      apply total_eq
      intro w hw
      obtain ⟨_,wx,e⟩ := (nbr_mem g).mp hw
      simp [bit,Ne.symm wx,e]
    rw [a,total_const,m]
  have ht : total (V.erase x) (bit E i x) = 5 := by
    change total V (bit E i x) = 5 at h
    simpa [total_erase xv (bit E i x),bit] using h
  rw [v,total_const,m,total_erase xv,diag] at u
  have eq : total (V.erase x) (fun t => deg E X i t + 2 * bit E i x t) =
      total (V.erase x) (fun _ => 2) := by
    rw [total_add,total_mul,ht,total_const,List.length_erase_of_mem xv,n]
    omega
  have edge := tight (fun t ht => pairBound g p (by omega) xv
      (List.mem_of_mem_erase ht) (fun h => g.vertices.not_mem_erase (h.symm ▸ ht)) ip)
    eq ((List.mem_erase_of_ne (Ne.symm ne)).mpr yv)
  simpa [bit,diff] using edge

/-- A pair inside the neighbourhood has exactly one common neighbour
apart from the root, and this second vertex sees precisely that pair. -/
theorem pairPoint (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (rv : r ∈ V) (ip : i ∈ P) (hx : x ∈ nbr E V r i) (hy : y ∈ nbr E V r i)
    (ne : x ≠ y) :
    ∃ w ∈ V, w ≠ r ∧ E r w ≠ i ∧
      ∀ z ∈ nbr E V r i, E z w = i ↔ z = x ∨ z = y := by
  obtain ⟨xv,xr,ex⟩ := (nbr_mem g).mp hx
  obtain ⟨yv,yr,ey⟩ := (nbr_mem g).mp hy
  have diff : E x y ≠ i := by
    rw [← ex]
    exact g.triangle r rv x xv y yv (Ne.symm xr) (Ne.symm yr) ne (ex.trans ey.symm)
  let S := hit E i y (nbr E V x i)
  have q : S.length = 2 := hit_len.trans (mu g p n xv yv ne ip diff)
  have nd : S.Nodup := List.filter_sublist.nodup (g.neighbors xv i).vertices
  obtain ⟨a,ha,b,hb,ab⟩ := takeTwo nd (by omega)
  obtain ⟨w,hw,wr⟩ : ∃ w ∈ S, w ≠ r := by
    by_cases ar : a = r
    · exact ⟨b,hb,by omega⟩
    exact ⟨a,ha,ar⟩
  obtain ⟨xw,_,yw⟩ := mem_hit.mp hw
  obtain ⟨wv,wx,c⟩ := (nbr_mem g).mp xw
  have rw' : E r w ≠ i := by
    intro e
    exact g.triangle r rv x xv w wv (Ne.symm xr) (Ne.symm wr) (Ne.symm wx)
      (ex.trans e.symm) (c.trans ex.symm)
  refine ⟨w,wv,wr,rw',?_⟩
  intro z hz
  have wm : ∀ u ∈ nbr E V r i, E u w = i → u ∈ hit E i w (nbr E V r i) := by
    intro u hu e
    obtain ⟨uv,_,eu⟩ := (nbr_mem g).mp hu
    have wu : w ≠ u := fun h => rw' (h.symm ▸ eu)
    exact mem_hit.mpr ⟨hu,wu,(g.symm w wv u uv).trans e⟩
  constructor
  · intro e
    apply Classical.byContradiction
    intro bad
    have zx : z ≠ x := fun a => bad (.inl a)
    have zy : z ≠ y := fun a => bad (.inr a)
    have bnd : [z,x,y].length ≤ (hit E i w (nbr E V r i)).length := by
      apply card_subset (by simp [zx,zy,ne])
      intro u hu
      simp at hu
      rcases hu with rfl|rfl|rfl
      · exact wm _ hz e
      · exact wm _ hx c
      · exact wm _ hy yw
    rw [hit_len,mu g p n rv wv (Ne.symm wr) ip rw'] at bnd
    simp at bnd
  rintro (rfl|rfl)
  · exact c
  · exact yw
end Schur.Clebsch
namespace Schur.Clebsch
open TriangleTree
variable {E : Edges} {V P : List Nat} {f : Nat → Nat} {r i a b : Nat}

/-- 0 is the root, 1,...,5 its neighbours. The other vertices are
indexed by the two neighbours which they have in common with 0. -/
def lo (t : Nat) : Nat := [1,1,1,1,2,2,2,3,3,4].getD (t-6) 0
def hi (t : Nat) : Nat := [2,3,4,5,3,4,5,4,5,5].getD (t-6) 0
def touches (t j : Nat) : Bool := j == lo t || j == hi t

theorem ends (a : Nat) (al : 6 ≤ a) (au : a < 16) :
    1 ≤ lo a ∧ lo a < hi a ∧ hi a ≤ 5 := by
  have t : ∀ k : Fin 16, 6 ≤ k.val → 1 ≤ lo k.val ∧ lo k.val < hi k.val ∧ hi k.val ≤ 5 :=
    by decide +kernel
  exact t ⟨a,au⟩ al

theorem separates (al : 6 ≤ a) (ab : a < b) (bu : b < 16) :
    lo a ≠ lo b ∨ hi a ≠ hi b := by
  have t : ∀ j k : Fin 16, 6 ≤ j.val → j.val < k.val →
      lo j.val ≠ lo k.val ∨ hi j.val ≠ hi k.val := by decide +kernel
  exact t ⟨a,by omega⟩ ⟨b,bu⟩ al ab

structure Layout (E : Edges) (V : List Nat) (r i : Nat) (f : Nat → Nat) : Prop where
  root : f 0 = r
  one : ∀ a, 1 ≤ a → a ≤ 5 → f a ∈ nbr E V r i
  apart : ∀ a b, 1 ≤ a → a < b → b ≤ 5 → f a ≠ f b
  pair : ∀ b, 6 ≤ b → b < 16 → f b ∈ V ∧ f b ≠ r ∧ E r (f b) ≠ i ∧
    ∀ a, 1 ≤ a → a ≤ 5 → (E (f a) (f b) = i ↔ touches b a)

theorem layout (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (rv : r ∈ V) (ip : i ∈ P) : ∃ f, Layout E V r i f := by
  let X := nbr E V r i
  have m : X.length = 5 := (degree_list g i r rv).symm.trans (regular g p n rv ip)
  let u := fun a => name X (a-1)
  have mem : ∀ a, 1 ≤ a → a ≤ 5 → u a ∈ X := by
    intro a al au
    unfold u
    rw [name_eq (by omega : a-1 < X.length)]
    exact List.getElem_mem _
  have inj : ∀ a b, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 → u a = u b → a = b := by
    intro a b al au bl bu h
    have am : a-1 < X.length := by omega
    have bm : b-1 < X.length := by omega
    have e : a-1 = b-1 := by
      apply (List.Nodup.getElem?_inj am (show X.Nodup from (g.neighbors rv i).vertices)).mp
      rw [List.getElem?_eq_getElem am,List.getElem?_eq_getElem bm,←name_eq am,←name_eq bm]
      exact congrArg some h
    omega
  have points (b : Nat) : ∃ w, 6 ≤ b → b < 16 →
      w ∈ V ∧ w ≠ r ∧ E r w ≠ i ∧
      ∀ a, 1 ≤ a → a ≤ 5 → (E (u a) w = i ↔ touches b a) := by
    by_cases k : 6 ≤ b ∧ b < 16
    · obtain ⟨bl,bu⟩ := k
      obtain ⟨l,h,v⟩ := ends b bl bu
      have neq : u (lo b) ≠ u (hi b) :=
        fun e => (Nat.ne_of_lt h) (inj _ _ l (by omega) (by omega) v e)
      obtain ⟨w,wv,wr,d,hits⟩ := pairPoint g p n rv ip
        (mem (lo b) l (by omega)) (mem (hi b) (by omega) v) neq
      refine ⟨w,fun _ _ => ⟨wv,wr,d,?_⟩⟩
      intro a al au
      rw [hits _ (mem a al au)]
      simp only [touches,Bool.or_eq_true,beq_iff_eq]
      exact or_congr ⟨inj _ _ al au l (by omega),congrArg u⟩
        ⟨inj _ _ al au (by omega) v,congrArg u⟩
    exact ⟨r,fun bl bu => (k ⟨bl,bu⟩).elim⟩
  let f (a : Nat) := if a = 0 then r else if a ≤ 5 then u a else Classical.choose (points a)
  have single (a : Nat) (al : 1 ≤ a) (au : a ≤ 5) : f a = u a :=
    by simp [f,au,show a ≠ 0 by omega]
  refine ⟨f,by simp [f],?_,?_,?_⟩
  · intro a al au
    rw [single a al au]
    exact mem a al au
  · intro a b al ab bu
    rw [single a al (by omega),single b (by omega) bu]
    exact fun e => (Nat.ne_of_lt ab) (inj _ _ al (by omega) (by omega) bu e)
  intro b bl bu
  have e : f b = Classical.choose (points b) := by
    simp [f,show b ≠ 0 by omega,show ¬ b ≤ 5 by omega]
  rw [e]
  obtain ⟨wv,wr,d,hits⟩ := Classical.choose_spec (points b) bl bu
  refine ⟨wv,wr,d,?_⟩
  intro a al au
  rw [single a al au]
  exact hits a al au
end Schur.Clebsch
namespace Schur.Clebsch
variable {E : Edges} {V P : List Nat} {f : Nat → Nat} {r i a b : Nat}

/-- Called with a < b. True means that the first colour is forbidden. -/
def blocked (a b : Nat) : Bool :=
  if b ≤ 5 then a != 0 else if a = 0 then true else
    if a ≤ 5 then !touches b a else touches b (lo a) || touches b (hi a)

theorem Layout.mem (h : Layout E V r i f) (g : Good E V P) (rv : r ∈ V)
    (au : a < 16) : f a ∈ V := by
  by_cases e : a = 0
  · rwa [e,h.root]
  by_cases s : a ≤ 5
  · exact ((nbr_mem g).mp (h.one a (by omega) s)).1
  exact (h.pair a (by omega) au).1

theorem Layout.distinct (h : Layout E V r i f) (g : Good E V P)
    (ab : a < b) (bu : b < 16) : f a ≠ f b := by
  by_cases bs : b ≤ 5
  · by_cases az : a = 0
    · rw [az,h.root]
      exact Ne.symm ((nbr_mem g).mp (h.one b (by omega) bs)).2.1
    exact h.apart a b (by omega) ab bs
  obtain ⟨_,br,d,pb⟩ := h.pair b (by omega) bu
  by_cases az : a = 0
  · rw [az,h.root]; exact Ne.symm br
  by_cases as' : a ≤ 5
  · have ca := ((nbr_mem g).mp (h.one a (by omega) as')).2.2
    exact fun e => d (e ▸ ca)
  have pa := (h.pair a (by omega) (by omega)).2.2.2
  obtain ⟨a1,a2,a3⟩ := ends a (by omega) (by omega)
  obtain ⟨b1,b2,b3⟩ := ends b (by omega) bu
  intro e
  have l := (pb (lo a) a1 (by omega)).mp
    (e ▸ (pa (lo a) a1 (by omega)).mpr (by simp [touches]))
  have u := (pb (hi a) (by omega) a3).mp
    (e ▸ (pa (hi a) (by omega) a3).mpr (by simp [touches]))
  simp only [touches,Bool.or_eq_true,beq_iff_eq] at l u
  have sep := separates (by omega) ab bu
  omega

theorem Layout.notEdge (h : Layout E V r i f) (g : Good E V P) (rv : r ∈ V)
    (ab : a < b) (bu : b < 16) (bad : blocked a b) : E (f a) (f b) ≠ i := by
  have av := h.mem g rv (a:=a) (by omega)
  have bv := h.mem g rv bu
  have ne := h.distinct g ab bu
  by_cases bs : b ≤ 5
  · have az : a ≠ 0 := by intro z; simp [blocked,bs,z] at bad
    obtain ⟨_,ar,ca⟩ := (nbr_mem g).mp (h.one a (by omega) (by omega))
    obtain ⟨_,br,cb⟩ := (nbr_mem g).mp (h.one b (by omega) bs)
    intro e
    exact g.triangle r rv _ av _ bv (Ne.symm ar) (Ne.symm br) ne
      (ca.trans cb.symm) (e.trans ca.symm)
  have pb := h.pair b (by omega) bu
  by_cases az : a = 0
  · rw [az,h.root];exact pb.2.2.1
  by_cases sa : a ≤ 5
  · intro col
    have := (pb.2.2.2 a (by omega) sa).mp col
    simp [blocked,bs,az,sa,this] at bad
  have pa := h.pair a (by omega) (by omega)
  obtain ⟨al,d,au⟩ := ends a (by omega) (by omega)
  have both : ∃ j, 1 ≤ j ∧ j ≤ 5 ∧ touches a j ∧ touches b j := by
    simp [blocked,bs,az,sa] at bad
    rcases bad with l|u
    · exact ⟨lo a,al,by omega,by simp[touches],l⟩
    · exact ⟨hi a,by omega,au,by simp[touches],u⟩
  obtain ⟨j,jl,ju,ta,tb⟩ := both
  have ca := (pa.2.2.2 j jl ju).mpr ta
  have cb := (pb.2.2.2 j jl ju).mpr tb
  intro e
  exact g.triangle _ (h.mem g rv (a:=j) (by omega)) _ av _ bv
    (h.distinct g (by omega) (by omega)) (h.distinct g (by omega) bu)
    ne (ca.trans cb.symm) (e.trans ca.symm)

theorem Layout.indexed (h : Layout E V r i f) (g : Good E V P) (rv : r ∈ V) :
    Good (fun j k => E (f j) (f k)) (List.range 16) P := by
  have mem (j) (hj : j ∈ List.range 16) := h.mem g rv (List.mem_range.mp hj)
  have ne (j) (hj : j ∈ List.range 16) (k) (hk : k ∈ List.range 16) (t : j ≠ k) :
      f j ≠ f k := by
    rcases Nat.lt_or_gt_of_ne t with a|b
    · exact h.distinct g a (List.mem_range.mp hk)
    exact Ne.symm (h.distinct g b (List.mem_range.mp hj))
  refine ⟨List.nodup_range,g.colors,?_,?_,?_⟩
  · exact fun j hj k hk => g.symm _ (mem j hj) _ (mem k hk)
  · exact fun j hj k hk q => g.uses _ (mem j hj) _ (mem k hk) (ne j hj k hk q)
  exact fun j hj k hk t ht a b d => g.triangle _ (mem j hj) _ (mem k hk) _ (mem t ht)
    (ne j hj k hk a) (ne j hj t ht b) (ne k hk t ht d)
end Schur.Clebsch
namespace Schur.Clebsch

def free (a b : Nat) : Bool := blocked (min a b) (max a b)
def allowed (a b : Nat) : Nat := if a = b ∨ free a b then 0 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem five : ∀ x : Fin 16, total (List.range 16) (allowed x.val) = 5 := by decide +kernel

/-- Labels are fixed, including the root. Exactly the 80 pairs with
'free' true remain to be coloured with 1 or 2. -/
structure Ordered (C : Edges) : Prop where
  good : Good C (List.range 16) [0,1,2]
  first : ∀ a b, a < 16 → b < 16 → a ≠ b → (C a b ≠ 0 ↔ free a b)
variable {C E : Edges} {V : List Nat} {r : Nat} {f : Nat → Nat}

theorem ordered (g : Good C (List.range 16) [0,1,2])
    (far : ∀ a b, a < b → b < 16 → blocked a b → C a b ≠ 0) : Ordered C := by
  refine ⟨g,?_⟩
  intro a b au bu ab
  have no (j) (ju : j < 16) (ne : a ≠ j) (e : free a j) : C a j ≠ 0 := by
    rcases Nat.lt_or_gt_of_ne ne with u|v
    · exact far a j u ju (by simpa [free,Nat.min_eq_left (Nat.le_of_lt u),Nat.max_eq_right (Nat.le_of_lt u)] using e)
    rw [g.symm _ (List.mem_range.mpr au) _ (List.mem_range.mpr ju)]
    exact far j a v au (by simpa [free,Nat.min_eq_right (Nat.le_of_lt v),Nat.max_eq_left (Nat.le_of_lt v)] using e)
  refine ⟨?_,no b bu ab⟩
  have top : ∀ j ∈ List.range 16, bit C 0 a j ≤ allowed a j := by
    intro j hj
    by_cases q : a = j
    · simp [bit,allowed,q]
    by_cases t : free a j
    · simp [bit,no j (List.mem_range.mp hj) q t]
    simp [bit,allowed,t,q]
    split <;> decide
  have eq : total (List.range 16) (bit C 0 a) = total (List.range 16) (allowed a) :=
    (regular g rfl (by simp) (List.mem_range.mpr au) (by simp)).trans (five ⟨a,au⟩).symm
  have z := Lift15.tight top eq (List.mem_range.mpr bu)
  intro t
  by_cases e : free a b
  · exact e
  simp [bit,allowed,t,ab,e] at z

theorem coordinates (g : Good E V [0,1,2]) (n : V.length = 16) (rv : r ∈ V) :
    ∃ f : Nat → Nat, f 0 = r ∧ (∀ a, a < 16 → f a ∈ V) ∧
      (∀ a b, a < b → b < 16 → f a ≠ f b) ∧ Ordered (fun a b => E (f a) (f b)) := by
  obtain ⟨f,h⟩ := layout g rfl n rv (show 0 ∈ [0,1,2] by simp)
  refine ⟨f,h.root,fun _ u => h.mem g rv u,fun _ _ a b => h.distinct g a b,?_⟩
  exact ordered (h.indexed g rv) fun _ _ a b => h.notEdge g rv a b
end Schur.Clebsch
end

/- SixteenTree -/
section
namespace Schur.Sixteen
open Clebsch

def U : Nat := 0xc525884a3156212a4c5894a25322528614c96a129638206558ae0419624b89058942e64125a0b19184864da4128197684a1069d828641a74a119069caa955003
def T : Nat := 0xc519884a3156212a4c6494a253225a0614c962925a38241994ae0065624b81858942e64125a0b91186106da412819768488649d828581a74a125069caa955003
def paint (t a b : Nat) : Nat := (t >>> (32*a+2*b)) % 4
def slot (p a : Nat) : Nat := (p >>> (4*a)) % 16
theorem slot_lt (p a : Nat) : slot p a < 16 := Nat.mod_lt _ (by decide)

def Fits (C : Edges) : Prop :=
  ∃ t p, (t=U ∨ t=T) ∧ slot p 0 = 0 ∧
    ∀ a b, a < 16 → b < 16 → a ≠ b →
      slot p a ≠ slot p b ∧ C (slot p a) (slot p b) = paint t a b

def pos (a c : Nat) := 48*a + 16*c
def put (s a b c : Nat) := s ||| 2^(pos a c + b) ||| 2^(pos b c + a)
def hit (s a b c : Nat) := (((s >>> pos a c) &&& (s >>> pos b c)) &&& 65535) != 0
def Known (C : Edges) (s : Nat) : Prop := ∀ a b c, a < 16 → b < 16 → c < 3 →
  s.testBit (pos a c + b) → a ≠ b ∧ C a b = c
def testPair (s p t a b : Nat) : Bool :=
  let x := slot p a
  let y := slot p b
  let c := paint t a b
  x != y && (if c = 0 then !free x y else c < 3 && s.testBit (pos x c + y))

def leaf (s p t : Nat) : Bool :=
  slot p 0 == 0 && decide (∀ a b : Fin 16, a ≠ b → testPair s p t a.val b.val = true)
def ok (a b : Nat) : Bool := a < b && b < 16 && free a b
variable {C : Edges} {s a b c : Nat}

theorem empty (C : Edges) : Known C 0 := by
  intro _ _ _ _ _ _ e
  simp at e

theorem Known.toFits (h : Known C s) (v : Ordered C) {p t : Nat}
    (typ : t=U ∨ t=T) (e : leaf s p t) : Fits C := by
  simp only [leaf,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  refine ⟨t,p,typ,e.1,?_⟩
  intro x y hx hy ne
  have r := e.2 ⟨x,hx⟩ ⟨y,hy⟩ (fun h => ne (congrArg Fin.val h))
  change testPair s p t x y at r
  simp only [testPair,Bool.and_eq_true,bne_iff_ne] at r
  refine ⟨r.1,?_⟩
  by_cases q : paint t x y = 0
  · rw [q]
    apply Classical.byContradiction
    intro bad
    have a := (v.first _ _ (slot_lt _ _) (slot_lt _ _) r.1).mp bad
    simp [q,a] at r
  have u := r.2
  simp only [q,ite_false,decide_eq_true_eq,Bool.and_eq_true] at u
  exact (h _ _ _ (slot_lt _ _) (slot_lt _ _) u.1 u.2).2

theorem Ordered.two (v : Ordered C) (q : ok a b) : C a b = 1 ∨ C a b = 2 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at q
  have u := Nat.lt_trans q.1.1 q.1.2
  have ne := Nat.ne_of_lt q.1.1
  have h := (v.first a b u q.1.2 ne).mpr q.2
  have w := v.good.uses a (List.mem_range.mpr u) b (List.mem_range.mpr q.1.2) ne
  simp at w
  omega

theorem Known.more (h : Known C s) (v : Ordered C) (q : ok a b) (e : C a b = c) :
    Known C (put s a b c) := by
  have t := Ordered.two v q
  have hc : c < 3 := by omega
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨ab,hb⟩,_⟩ := q
  have ha := Nat.lt_trans ab hb
  intro x y k hx hy hk hp
  simp only [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hp
  rcases hp with (hp|hp)|hp
  · exact h x y k hx hy hk hp
  · unfold pos at hp
    have : x = a := by omega
    have : y = b := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨Nat.ne_of_lt ab,e⟩
  · unfold pos at hp
    have : x = b := by omega
    have : y = a := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨Nat.ne_of_gt ab,(v.good.symm b (List.mem_range.mpr hb) a (List.mem_range.mpr ha)).trans e⟩

theorem Known.unblocked (h : Known C s) (v : Ordered C) (q : ok a b)
    (e : C a b = c) : hit s a b c = false := by
  have t := Ordered.two v q
  have hc : c < 3 := by omega
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨ab,hb⟩,_⟩ := q
  have ha := Nat.lt_trans ab hb
  suffices (((s >>> pos a c) &&& (s >>> pos b c)) &&& 65535) = 0 by simp [hit,this]
  apply Classical.byContradiction
  intro bad
  obtain ⟨d,hd⟩ := Nat.exists_testBit_of_ne_zero bad
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hd
  have u : d < 16 := by
    apply Classical.byContradiction
    intro t
    have w : (65535 : Nat) < 2^d := Nat.lt_of_lt_of_le (by decide : 65535 < 2^16)
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow w).symm.trans hd.2)
  obtain ⟨ad,x⟩ := h a d c ha u hc hd.1.1
  obtain ⟨bd,y⟩ := h b d c hb u hc hd.1.2
  exact v.good.triangle a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) d (List.mem_range.mpr u)
    (Nat.ne_of_lt ab) ad bd (e.trans x.symm) (y.trans e.symm)
end Schur.Sixteen
namespace Schur.Sixteen
open Clebsch
variable {C : Edges} {s a b : Nat}

/-- A run of forced changes followed either by a split or a proposed
permutation. Each forced change takes nine bits, including its colour. -/
def follow (done : Nat → Nat → Bool) (s w : Nat) : Nat → Bool
  | 0 => done s w
  | n+1 =>
    let a := w / 16 % 16
    let b := w % 16
    ok a b && (if w / 256 % 2 = 0
      then hit s a b 2 && follow done (put s a b 1) (w / 512) n
      else hit s a b 1 && follow done (put s a b 2) (w / 512) n)

theorem follow_sound {f : Nat → Nat → Bool} (v : Ordered C)
    (finish : ∀ t u, Known C t → f t u → Fits C)
    (w n : Nat) (h : Known C s) (e : follow f s w n) : Fits C := by
  induction n generalizing s w with
  | zero => exact finish _ _ h e
  | succ n ih =>
    simp only [follow,Bool.and_eq_true] at e
    obtain ⟨q,z⟩ := e
    split at z
    · have z' := Bool.and_eq_true_iff.mp z
      have one := (Ordered.two v q).resolve_right
        (fun d => Bool.false_ne_true ((h.unblocked v q d).symm.trans z'.1))
      exact ih _ (h.more v q one) z'.2
    have z' := Bool.and_eq_true_iff.mp z
    have two := (Ordered.two v q).resolve_left
      (fun d => Bool.false_ne_true ((h.unblocked v q d).symm.trans z'.1))
    exact ih _ (h.more v q two) z'.2

inductive Tree
 | stop
 | fork (w : Nat) (l r : Tree)
 | found (w : Nat) (which : Bool)
open Tree

def check : Tree → Nat → Bool
  | stop,_ => false
  | found w t,s => follow (fun z p => leaf z p (if t then T else U)) s (w/128) (w%128)
  | fork w l r,s =>
    follow (fun z a =>
      let x := a / 16
      let y := a % 16
      ok x y && (hit z x y 1 || check l (put z x y 1)) &&
        (hit z x y 2 || check r (put z x y 2))) s (w/128) (w%128)

theorem sound (v : Ordered C) (t : Tree) (h : Known C s) (e : check t s) : Fits C := by
  induction t generalizing s with
  | stop => simp [check] at e
  | found w t =>
    simp only [check] at e
    refine follow_sound v ?_ _ _ h e
    intro z p k l
    exact k.toFits v (by cases t <;> simp) l
  | fork w l r il ir =>
    simp only [check] at e
    refine follow_sound v ?_ _ _ h e
    intro z a k test
    simp only [Bool.and_eq_true] at test
    obtain ⟨⟨q,m⟩,n⟩ := test
    rcases Ordered.two v q with one|two
    · exact il (k.more v q one) (by simpa [k.unblocked v q one] using m)
    exact ir (k.more v q two) (by simpa [k.unblocked v q two] using n)
end Schur.Sixteen
end

/- SixteenPlace -/
section
namespace Schur.Sixteen
open Clebsch TriangleTree
variable {E : Edges} {V P : List Nat} {r k h t n : Nat} {f : Nat → Nat}

structure Placed (E : Edges) (V : List Nat) (k h t n : Nat) (f : Nat → Nat) : Prop where
  member : ∀ a, a < n → f a ∈ V
  distinct : ∀ a b, a < n → b < n → a ≠ b → f a ≠ f b
  covers : ∀ x ∈ V, ∃ a, a < n ∧ f a = x
  colour : ∀ a b, a < n → b < n → a ≠ b → relabel k h (E (f a) (f b)) = paint t a b

theorem covers (size : V.length = n)
    (mem : ∀ a, a < n → f a ∈ V)
    (inj : ∀ a b, a < n → b < n → a ≠ b → f a ≠ f b) :
    ∀ x ∈ V, ∃ a, a < n ∧ f a = x := by
  have m : ((List.range n).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp at hi hj
    simpa using inj i j hi hj (Nat.ne_of_lt lt)
  intro x xv
  by_cases inside : x ∈ (List.range n).map f
  · obtain ⟨a,ha,e⟩ := List.mem_map.mp inside
    exact ⟨a,List.mem_range.mp ha,e⟩
  have cnt : (x :: (List.range n).map f).length ≤ V.length := by
    apply card_subset (List.nodup_cons.mpr ⟨inside,m⟩)
    intro a ha
    rcases List.mem_cons.mp ha with e|v
    · rwa [e]
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp v
    exact mem _ (List.mem_range.mp hb)
  simp [size] at cnt
  omega

theorem place16 (classes : ∀ C, Ordered C → Fits C) (g : Good E V P)
    (p : P.length = 3) (len : V.length = 16) (kp : k ∈ P) (hp : h ∈ P)
    (kh : k ≠ h) (rv : r ∈ V) :
    ∃ t f, (t=U ∨ t=T) ∧ Placed E V k h t 16 f ∧ f 0 = r := by
  obtain ⟨w,root,mem,diff,ord⟩ := coordinates (recolor g p kp hp kh) len rv
  obtain ⟨t,q,typ,zero,edges⟩ := classes _ ord
  let f := fun i => w (slot q i)
  have m : ∀ a, a < 16 → f a ∈ V := fun a _ => mem _ (slot_lt q a)
  have i : ∀ a b, a < 16 → b < 16 → a ≠ b → f a ≠ f b := by
    intro a b au bu ab
    have e := (edges a b au bu ab).1
    rcases Nat.lt_or_gt_of_ne e with o|o
    · exact diff _ _ o (slot_lt q b)
    exact Ne.symm (diff _ _ o (slot_lt q a))
  refine ⟨t,f,typ,⟨m,i,covers len m i,?_⟩,?_⟩
  · exact fun a b au bu ab => (edges a b au bu ab).2
  simp [f,zero,root]

def rot (t : Nat) := if t = U then 0x4965e87d2f3a1cb else 0x27a36b9f5c184ed
def Moving (t : Nat) : Prop := slot (rot t) 15 = 0 ∧
  ∀ a b : Fin 16, a ≠ b → slot (rot t) a.val ≠ slot (rot t) b.val ∧
    paint t (slot (rot t) a.val) (slot (rot t) b.val) = paint t a.val b.val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6144 in
theorem move15 (typ : t=U ∨ t=T) : Moving t := by
  rcases typ with rfl|rfl <;> unfold Moving <;> decide +kernel

theorem place15 (classes : ∀ C, Ordered C → Fits C) (g : Good E V P)
    (p : P.length = 3) (len : V.length = 15) (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h) :
    ∃ t f, (t=U ∨ t=T) ∧ Placed E V k h t 15 f := by
  have nv : V ≠ [] := fun e => by simp [e] at len
  let r := V.max nv + 1
  have new : r ∉ V := by
    intro hr
    have h : r ≤ V.max nv := List.le_max_of_mem hr
    exact Nat.not_succ_le_self _ h
  obtain ⟨G,ext,_⟩ := Lift15.completion g p len new
  obtain ⟨t,w,typ,col,root⟩ := place16 classes ext.1 p (by simp [len]) kp hp kh
    (List.mem_cons_self ..)
  obtain ⟨last,good⟩ := move15 typ
  let f (a : Nat) := w (slot (rot t) a)
  have m : ∀ a, a < 15 → f a ∈ V := by
    intro a au
    have ne := (good ⟨a,by omega⟩ ⟨15,by decide⟩ (fun eq => (Nat.ne_of_lt au) (congrArg Fin.val eq))).1
    change slot (rot t) a ≠ slot (rot t) 15 at ne
    rw [last] at ne
    have e : f a ≠ r := root ▸ col.distinct _ _ (slot_lt _ _) (by decide) ne
    exact (List.mem_cons.mp (col.member _ (slot_lt _ _))).resolve_left e
  have inj : ∀ a b, a < 15 → b < 15 → a ≠ b → f a ≠ f b := by
    intro a b au bu ab
    have neq := (good ⟨a,by omega⟩ ⟨b,by omega⟩ (fun e => ab (congrArg Fin.val e))).1
    exact col.distinct _ _ (slot_lt _ _) (slot_lt _ _) neq
  refine ⟨t,f,typ,m,inj,covers len m inj,?_⟩
  intro a b au bu ab
  obtain ⟨ne,q⟩ := good ⟨a,by omega⟩ ⟨b,by omega⟩ (fun e => ab (congrArg Fin.val e))
  rw [←ext.2 (f a) (m a au) (f b) (m b bu)]
  exact (col.colour _ _ (slot_lt _ _) (slot_lt _ _) ne).trans q
end Schur.Sixteen
end

/- SixteenCases -/
section
namespace Schur.Sixteen
open Tree
set_option maxRecDepth 16384
set_option maxHeartbeats 480000000

private def cert : Tree :=
  (fork 0x300 (fork 0x380 (fork 0x8b381 (fork 0x78b401 stop stop) (fork 0x480 (fork 0x79b481 stop stop) (fork 0xa4481 (fork 0x7ab501 stop stop) (fork 0x580 (fork 0xcb581 (fork 0xbcb601 stop stop) (fork 0x1aac4e02 (fork 0x1dbdbe82 (fork 0xdebf01 stop stop) (fork 0xce4f01 stop stop)) (fork 0x1cad4682 (fork 0xfbf01 (fork 0x25efdf82 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0xdd6ab05da5524991d8e08 (fork 0x1222f1f2d6fb793d9f9e33f9dbd5e5f4f44ed75b0d45bd58bc4f2e0f47c7e369d9c (found 0x3366a3bed9cd50840f378b49a0af562351e70399a0d65228928f false) (found 0x26a3359fbecc49502f27834da0ad5723d1a72389a8d04b28148f true)) (fork 0x7f2f0f82 stop stop)) (fork 0x5a2501 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0x374c24ce25b2914494473422d6ab05da54e4791d8e12 (found 0x19b351df6ce8a6420df6f73f5ccedeaf31e9fcf22efa7a3cde2d86ab49a09c4613d1caf560fc785d2f1f8da765bd5a2 true) (fork 0x5b1dc785d2f0f85 stop stop)) (fork 0xdd14692312cb43b5d2d08 (fork 0xad461f8da765bde86 stop stop) (fork 0x1bf2f0f82 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0x130791d8e03 stop stop) (fork 0x6c394c2503 (found 0xc8a9d6bfe74215306fb799fcedeeb9579f4f63d177d1f87a3e2f13cb89d49918928b3c1d8d670399b11a8e7aad474ba5796ca45158345e0f36ab49b37856adb1 true) (fork 0x15c4e1dc785d2f0f86 stop stop))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0x1745b1d8e03 stop stop) (fork 0x6c3b5d2d03 (found 0xd9a8c7efb65314206ff799f9f4f63d167dbc1e6d268ac4f25b29144e073492673b7b1c5e2bb576ca51aaf45b2b91aac2e9391e9c35a2892462f0f47c7e369db1 true) (fork 0x5596c773f0f84 stop stop)))) (fork 0x151201 (fork 0x1a9a81 (fork 0x375d2c4f271291ccd0472522d6a9549264a05b1d8e12 (fork 0x5b9d81 stop stop) (found 0x1b91537fceca84621df6f33f9cbdd762efa7a3c9a2f0270f4b89d472bd588d691b5b0d45bd5af13c2fcfa3c773f0fa2 true)) (fork 0xdd144b231a4f0394c2508 (fork 0x5b9d81 stop stop) (fork 0x19f3f0f82 stop stop))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x16a95391e4a05b1d8e07 stop stop) (fork 0xd80 (fork 0x3856ad82 (fork 0xae8f1388d4725568f457ac1a2f079b55a4d9bca611 stop stop) (fork 0x3b391e02 (fork 0xbdae81 stop stop) (fork 0x3d281682 (fork 0x3e47a702 (fork 0x1200 (fork 0x69249187736928d6682e9389 stop stop) (fork 0xd336366f2bb4c1d8d26a2e128a stop stop)) (fork 0x3f1781 stop stop)) (fork 0x1bc2e0f82 stop stop)))) (fork 0xcf0e6f1563b0f85 stop stop))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop)))) (fork 0x9f4781 stop stop)) (fork 0xce4f01 stop stop)))) (fork 0x18ab4582 (fork 0xdb601 (fork 0xebe81 (fork 0xdebf01 stop stop) (fork 0x1eae4f02 (fork 0x25dfe782 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0xe56ab05ba55249d1e8d88 (fork 0x122733f2e77b7b9c8dc7ced7fbd5e5f8f45dd6dacd44cd60bc4f2d0ec7c7e369e1c (found 0x26a3addb3f484d500f378b49a0af562351e70399a0d65228928f true) (found 0x2fa2a77f19cd14842f27834da0ad5723d1a72389a8d04b28148f false)) (fork 0x7f2f0f82 stop stop)) (fork 0x5a2501 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0x16c771e8d83 stop stop) (fork 0x70375b2d03 (found 0xb9a8e6cfd752143077b7b9cbfdeeb5599f4e63d1b7e1f8763e2f13cb4bb58918968a3c9d8d272389b15aae7aa54789c47974a0534934de4f16ab41af7846a631 true) (fork 0x15a5d1e4745b2f0f86 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0x395b2c4e65d2814c90473522d6a9549274e0771e8d92 (found 0x17d153bf8cea86420ef6f73b7fad5eaf33e9c47e36fc7abc9e2d66a34da0ba5613d5c8f460fc745b2f1f8da784cd622 true) (fork 0x4c1e4745b2f0f85 stop stop)) (fork 0xdd146b23124b83d4e2508 (fork 0x1cad81 (fork 0x7ea39e8d3793c5aad06bde09 stop stop) (fork 0x1df2f0f82 stop stop)) (fork 0x72b7491cca451381d87 (fork 0xad461f8da784ce706 stop stop) (fork 0x1df2f0f82 stop stop)))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0x394e24cee73281c4d4472422d6ab05ba54a45d1e8d92 (fork 0x4c9e01 stop stop) (found 0x1d73519faec8a4621ef6f3397fbdd6e72fc7a34de4f0270ecb4bb5723d18ad681b5acd44cd62f11a2fc7a7c793f0fa2 true)) (fork 0xe51449231acec375b2d08 (fork 0x4c9e01 stop stop) (fork 0x17f3f0f82 stop stop)))) (fork 0x151201 (fork 0x1a9a81 (fork 0x1385d1e8d83 stop stop) (fork 0x6c3d4e2503 (fork 0x5b9d81 stop stop) (fork 0xe00 (found 0x7454dbefe3218a903bfbdce5fe7d398f469faf27834da2933b974a053391c560b7bd5e2b7596bad1aaf457ae958982d9391e8c34a2896462f0ec7c7e369e30 true) (fork 0x56130793f0f84 stop stop)))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x16a95381dca45d1e8d87 stop stop) (fork 0xd80 (fork 0x1cad81 (fork 0x15b1d2e95aae5aa51e88f4934de4f16ab41af7846a612 stop stop) (fork 0x5fef1583c0f84 stop stop)) (fork 0x39381d82 (fork 0x3a46a602 (fork 0x3c57ae82 (fork 0xcea701 stop stop) (fork 0x3f291702 (fork 0x1200 (fork 0xd13635ef2b74e1e0b64a359a0a stop stop) (fork 0x792491c79361a4d45b271289 stop stop)) (fork 0x3f1781 stop stop))) (fork 0x2f55a2d0f83 stop stop)) (fork 0x1783c0f82 stop stop)))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop)))) (fork 0x9f4781 stop stop))) (fork 0xbd4681 stop stop)) (fork 0x178ac4e02 stop stop)))))) (fork 0x400 (fork 0x9b401 (fork 0x89b481 stop stop) (fork 0xa3c81 (fork 0xbb501 (fork 0x8bb581 stop stop) (fork 0x600 (fork 0xacb601 stop stop) (fork 0x1abc4e02 (fork 0x1dadc682 (fork 0xded701 stop stop) (fork 0x9e3f01 stop stop)) (fork 0x1cbd3e82 (fork 0xfd701 (fork 0x25efc782 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0xd80 (found 0x66cdbff5341aa10837dbdbf67f3b5aaccfdf93d8d45a24f578b61aed2671f8d851382c5583d1f17cb89c46a516b57479e0e65b2913c9449341ad6eae5da4932771d8e34 true) (fork 0x569b11a945ad6cd4692412cb43b5d2d8d stop stop)) (fork 0x5a2547c5f2e0f05 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0xd8b8512f0fc789c46a508 (fork 0x11b7cf57e96b7b9e9fcf5319d8d458ff7fad565b0d65ad5d6eae5d9dce4791d8e1c (found 0x3366dffa9a114c8411378b499cb156a39248b341b4e25227928f false) (found 0x26df35a3fa90494c3127834d9cad58a491e8a389b0d04b27148f true)) (fork 0x5b1d81 stop stop)) (fork 0x9d2e0f02 stop stop))) (fork 0x151a01 (fork 0x1a9281 (fork 0x3656ad02 (fork 0x130791d8e03 stop stop) (found 0x18f73ad5df0642a80df6f73d9dbfd6aad3f9ec6df89d4c2551e7249a31143f1e170a25e3f9208e6a369c22cf55b8e974b12d9489eae67bc226d769366b0393c1db2 true)) (fork 0x364a125146b231fc7c5f2e0f0a (fork 0x130791d8e03 stop stop) (fork 0xbf1d81 stop stop))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0x365a2c0daac4517ca0713f9a88e482e0fc789c46a512 (fork 0x1745b1d8e03 stop stop) (found 0x1b36f91fd4ca82641df6f73d3f9e46de1137e3d5a4cf5796ca44f4724ce4794c672ff5b1c566aed93b35e2c3b5d2da2 true)) (fork 0xd8924635a2968954e0f08 (fork 0x1745b1d8e03 stop stop) (fork 0xab2d81 stop stop)))) (fork 0x151201 (fork 0x1a9a81 (fork 0x3656ad02 (fork 0x5b9dc9c5b1d8e05 stop stop) (fork 0xe00 (fork 0x17f1f1f8da703bada2cf458ab99ef089b5da4d9ac9e12 stop stop) (fork 0x3b492602 (fork 0xadae81 stop stop) (fork 0x3d271682 (fork 0xf80 (fork 0x46389f82 (fork 0x89948e6682f9405 stop stop) (fork 0xd346366b2ba4a9e0d28a2f128a stop stop)) (fork 0xdf1781 stop stop)) (fork 0x9c2e0f82 stop stop))))) (fork 0x364a0f02 (fork 0x5b9dc9c5b1d8e05 stop stop) (fork 0x33839ac5583 stop stop))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa501 stop stop) (fork 0x6c954e0f03 (found 0xdc7b9aef865324106ff7b9ecedfab71a8b44de8cf781407e5e3f9c162ac36b491ad86b2d6ad589f17678fd5d2bd328f2924cd049251ad6e77391e49c5b1d8e31 true) (fork 0x67530393c1d84 stop stop))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop)))) (fork 0xcf4f81 stop stop)) (fork 0x9e3f01 stop stop))))) (fork 0xb3d01 (fork 0x8bb581 stop stop) (fork 0xc5581 (fork 0xdb601 (fork 0xec681 (fork 0x1fdee702 (fork 0xdfc781 stop stop) (fork 0x24bf4f82 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0x72b45b8d83 (found 0xb9af7c68de12543077b7f9fbd5e2bb5b9e4e63efc7d270763c2e144b4bb572652a9247a30d248259a95ab08b9dc7c7e3897c9c533934e24f16bb39ab58369e31 true) (fork 0x17a5d264745b2e0f06 stop stop)) (fork 0x5a2501 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0xb63b8d82 stop stop) (fork 0xe4ee723f8f86eb7572d08 (fork 0x11a733d2f77b7f9f8f459777b6a358f379ad561f6fd4a570b8512d0ec789c46a61c (found 0x26dfea1b3b48514c11378b499cb156a39248b341b4e25227928f true) (found 0x2bdee77b1a10d4843127834d9cad58a491e8a389b0d04b27148f false)) (fork 0x9d2e0f02 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0x395a9a91648239787e7e3b8d8a (fork 0x8f9c22cd3893c5aece6ad609 stop stop) (fork 0x1df2e0f02 stop stop)) (fork 0x37472502 (fork 0x72b457a4cbe4e29918928a35adcee723f8f8f (found 0x15ef73bd8d0a68420ef6ff3f7bae56ab33c9cc7a2f127ebe9e0d76a34d9cba56145603d1d16cb89c389b11a983cde22 true) (fork 0x4c1e4745b2e0f05 stop stop)) (fork 0x1cad4e4933522ca44f2411cbc3f3f1d8d (fork 0x569b11a983ce785 stop stop) (fork 0x1df2e0f02 stop stop)))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0xe4d4472422d68b74a8d88 (fork 0x4c9e01 stop stop) (fork 0x15d4e0f02 stop stop)) (fork 0x394aa4c9c8f459f8e449231acee522f8f86eb7572d12 (fork 0x4c9e01 stop stop) (found 0x1f536f9db0c6a4821ef6fb3f7b9cc7a2cd3893c0a25a5dac0e26c56b391ad46b1e6f15c1dd6ab0fa2ebf278994e0f22 true)))) (fork 0x151201 (fork 0x1a9a81 (fork 0x395a8d82 (fork 0x17b1d2e95ab05b9da2c713934e24f16bb39ab58369e12 stop stop) (fork 0x5e2b35c4c0f04 stop stop)) (fork 0x37472502 (fork 0x2dcee522f8f84 stop stop) (fork 0xe00 (fork 0x3a369e02 (fork 0x3c58ae82 (fork 0xf80 (fork 0xcf9f81 stop stop) (fork 0x47291782 (fork 0xcf46356b2b44c16c948b3f9a0a stop stop) (fork 0x891c8e05b281285 stop stop))) (fork 0x4e1701 stop stop)) (fork 0x2f55a2d0f03 stop stop)) (fork 0x1584c0f02 stop stop)))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa507e7e3b8d85 stop stop) (fork 0xd80 (fork 0x7e2f8f82 stop stop) (fork 0x703f3f1d83 (found 0x7bdcd46f631a0a903bfbfcf5eef35b9e4e23f137e3e9e0d3679ccbe4e29a491eae5aa52b9596aad9af1658ae958782d940e26c349a896482e0ec789c46a630 true) (fork 0x1783c0f02 stop stop)))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop))))) (fork 0x9e3f01 stop stop)) (fork 0xad3e81 stop stop)) (fork 0x178ac4e02 stop stop))))) (fork 0x93c01 (fork 0xab481 (fork 0xbb501 (fork 0xabb581 stop stop) (fork 0xc4581 (fork 0x9cb601 stop stop) (fork 0xd5e01 (fork 0xed681 (fork 0x1bdaecf02 stop stop) (fork 0x1ece3f02 (fork 0x25dfcf82 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0xd80 (fork 0x27a929c33de5136cb41af57341ac94492e0f538993b8e13 stop stop) (fork 0x39582d82 (found 0xbe8c7fda6934521077b7b9ebfdeeb9579e4e63efa8d449eaf26cb5da0ce5d17cb43b1f1f8d8533924d18ad5a256b2af3b1c4ba5027920966a34a651c9d3c8f31 true) (fork 0x8d362b56895aea395e77341ac9c5125124b83d4e2612 stop stop))) (fork 0x5a2547c5f2d0e85 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0x3646a502 (found 0x18f7d14d3fa246a80ef6f73f7ebdd72b33c8fc6df4bb5b2d55e7058ab1143f1d168a65e3f9288e68369ca70f54c8f138932e9409e8e67bca26d96835eae763c8e32 true) (fork 0x5b1d81 stop stop)) (fork 0x365a12d1469231fc7c5f2d0e8a (fork 0x19e3c8e02 stop stop) (fork 0x5b1d81 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0xd8b4532f0fc74ba56ad08 (fork 0x983c8e02 stop stop) (fork 0x11bbcf57d9737b3c9c1ff3f7e8fc6d6d7bae55dacd84ad65328e4e8f07279381d9c (found 0x2fa31ff69a550c8411379b419eae5824d188b351b4e65027920f false) (found 0x231ef9a7f694490c312793459eb057235268a399b0d44927140f true))) (fork 0xbb2d0e82 stop stop)) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0x3646a502 (fork 0x33e3e3f1b4e4794c4e1e8934733de5136cb41af573b8e13 stop stop) (fork 0x39582d82 (fork 0x264f24e2e8f04 stop stop) (fork 0xe80 (fork 0xf00 (fork 0xaea701 stop stop) (fork 0x3f271702 (fork 0x46399f82 (fork 0x89940e26a2f9485 stop stop) (fork 0xd15635eacb54e9d8d68a2f120a stop stop)) (fork 0xef1781 stop stop))) (fork 0xba2d0f82 stop stop)))) (fork 0x365a0e82 (fork 0x5eead593b8e04 stop stop) (fork 0xab2d81 stop stop)))) (fork 0x151201 (fork 0x1a9a81 (fork 0x364a248da8c4517ca4733f9a08e4a2d0fc74ba56ad12 (fork 0xb73b8e02 stop stop) (found 0x1d18f73fb4c8a2641ef6f33f7faed62ad3c6cce23f1b7944df4f56bb419e8f2e9409eae588e07a9c4c9e4e0775b5ea2 true)) (fork 0xd8964634a296aba4a0e88 (fork 0xb73b8e02 stop stop) (fork 0x58144e0775b5585 stop stop))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa501 stop stop) (fork 0x6cb55d0e83 (fork 0x5ed6e763c8e04 stop stop) (found 0xeb7c8adf9643251077f7b9fbf5eabb3c9c44de8cf791487e5e3f9c9268c36b415ad66c256b1568f16e34fb5babca0b14e23cd44b241a5324e2e8f07279381db1 true))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop)))) (fork 0xbf4781 stop stop))) (fork 0x8d3e81 stop stop)))) (fork 0xb3d01 (fork 0xcb581 (fork 0x9cb601 stop stop) (fork 0xd5601 (fork 0xede81 (fork 0x1fdecf02 (fork 0xefcf81 stop stop) (fork 0x24cf4782 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0x6e944c8e03 (found 0xc8af7b69ed12453077b7f9dbf5e6b95b9fc69fafa5d2dd6ab1472bd583d1d168a65c4e1ac94493423525388b9e47c7e3997c9c513834624f36cb39ab56369db1 true) (fork 0xce274785d2d0e85 stop stop)) (fork 0x5a2501 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0x374a9a1164a239787e7e3c8e0a (fork 0x9f9ca70d1893cdb2ce6ad589 stop stop) (fork 0x1bf2d0e82 stop stop)) (fork 0x37572d02 (fork 0xe00 (found 0xaf7c8edb6943521077b7f9dbf576b5579f4e6351789bf1f4f26cb51a2ce5d174b43b1e2711853491ccd8ad5b1def2b14a23cbe4e28918968a34a64f2703f8fb1 true) (fork 0x8d362b56c77bf9c162953422ca04f2511cbc3f3f1e12 stop stop)) (fork 0x5b1dc785d2d0e85 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0x983c8e02 stop stop) (fork 0xdcf2703f8f87299472508 (fork 0x11bbd178d97b7f3e9c2773b7f6a360ef79ae559fafb5a568b4532e0f474ba56ad9c (found 0x231fea5af788550c11379b419eae5824d188b351b4e65027920f true) (found 0x2bdf23b6da54d084312793459eb057235268a399b0d44927140f false)) (fork 0xbb2d0e82 stop stop))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0x374a8e02 (fork 0x33a3c4e23524993c4e22c733834624f36cb39ab56369d93 stop stop) (fork 0x5e2af5a5b0e84 stop stop)) (fork 0x37572d02 (fork 0x38369d82 (fork 0x264f2502f8f84 stop stop) (fork 0xe80 (fork 0xf00 (fork 0x3e49a702 (fork 0xbf9f81 stop stop) (fork 0x47281782 (fork 0xcf56356acb74a174908b3f9a8a stop stop) (fork 0x891c8e05d291205 stop stop))) (fork 0x19cae1702 stop stop)) (fork 0xba2d0f02 stop stop))) (fork 0x1565b0e82 stop stop)))) (fork 0x151201 (fork 0x1a9a81 (fork 0xdcd0472522d6a944c8e08 (fork 0x5b9d81 stop stop) (fork 0x15b5d0e82 stop stop)) (fork 0x375aac49caf459f8e04b231a4f2502f8f87299472512 (fork 0x5b9d81 stop stop) (found 0x1f518f7bd2c684a20efeff397f9f4e62cd1893c8a65c4ea48e66c46b395ad46c1def03dae56aacfc2dbea34b75d0ea2 true))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa507e7e3c8e05 stop stop) (fork 0xd80 (found 0x7be454f6db1a8a107bdbecedfef35cab4f9b3398d45e24fd7d3cda8d1679c4be4e28ac15e381f9f8f29947255695a49a7118762e948e66c359a0924a2d0f474ba56adb4 true) (fork 0x5713d1c955a5589648349a96eba3b0e8d stop stop))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop))))) (fork 0xae3f01 stop stop)) (fork 0x8d3e81 stop stop))) (fork 0x18ab4582 (fork 0x9cb601 stop stop) (fork 0xbc5601 stop stop)))) (fork 0x893c81 stop stop)))) (fork 0x380 (fork 0x400 (fork 0x9bc01 (fork 0x89bc81 stop stop) (fork 0xa3481 (fork 0xbbd01 (fork 0x19abc582 (fork 0xbcd601 stop stop) (fork 0x9c3601 stop stop)) (fork 0xc3581 (fork 0xdd601 (fork 0x8dbe81 stop stop) (fork 0xe5e81 (fork 0xaebf01 stop stop) (fork 0x1ede4f02 (fork 0x25cfc782 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0xd80 (fork 0x579391e945ad5c9449341ad6cbb3b8e8d stop stop) (found 0x75ceb7e53c12a1883bfbfce5faf15dabcfdb1388dc5a26fc7dbc9aad0671c0bc4f282c55c391f1fcf09847a516b5b492751a772e14ce46d351a4904b2d8f076bb562db4 true)) (fork 0x5a2547c7f3c0e05 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0x365a2c09eae451fce24a239a0f0512f0fc709847a512 (found 0x1b37cdf0f5828a641ef6fb3b7e9fce22ed089bcca45d4e24ce46d4633d58d56c9daf23caed6eaefd2d3ee36b65d8ea2 true) (fork 0x5b1d81 stop stop)) (fork 0xd8d24625a2968954c0e08 (fork 0x15a5d8e82 stop stop) (fork 0x5b1d81 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0x3657ad02 (fork 0x1575b8e82 stop stop) (fork 0x39361d82 (fork 0xe80 (fork 0xbb2d8f02 stop stop) (fork 0xf00 (fork 0x19dae9702 stop stop) (fork 0x3f492702 (fork 0x46289782 (fork 0x899cce25c299205 stop stop) (fork 0xce56b52aeb64a970928a3f1a8a stop stop)) (fork 0xbf1f81 stop stop)))) (fork 0x260f0512f0f84 stop stop))) (fork 0x364a0e02 (fork 0x5e6ad5b5b8e84 stop stop) (fork 0x3383d4ea3126983cce62e7238b4226f26c33da957361d93 stop stop))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0xd8f0713f0fc709847a508 (fork 0xba2d8e82 stop stop) (fork 0x11fbf168d17f7d3f9ca73397e6ab64ed78aed5df8fa5ad6cb6522e8f076bb562d9c (found 0x3ae75bf29e1148c411379b419cb157a31248b391b4d64827940f false) (found 0x275bade3f2904d48312793459caf58a491a8a359b0e45127120f true))) (fork 0x993c0e02 stop stop))) (fork 0x151201 (fork 0x1a9a81 (fork 0x3657ad02 (fork 0x5b9d87a5c2d8e85 stop stop) (fork 0xe00 (fork 0x8c36ab16e76bf1c5609434a28a24e25918be3e3f9e12 stop stop) (found 0xe6d9b7acf8231540f7f7d9cbfd72b7569fce23716893f5f6f36c355a0cf5d970b63a1ea751a52499c8daac5b9daf0b04aa38bc4f2811c948b34260f0713f0fb1 true))) (fork 0x364a1a5144b2317c7c7f3c0e0a (fork 0x1be2d8e82 stop stop) (fork 0x9f1ce72d089bc9b0cf6a5589 stop stop))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa501 stop stop) (fork 0x6c954c0e03 (fork 0xcea707a5c2d8e85 stop stop) (found 0xbe6d9acf87523410f7f7d9cbfde2bb5a9f46df8fb5dad968b047ab95a3c1d96ca45d4e9a8964834a3127398b1e07e7f391789e5038b4226f26c33da957361db1 true))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop)))) (fork 0xef4f81 stop stop)))) (fork 0x9c3601 stop stop))) (fork 0xb3501 (fork 0xcc581 (fork 0xdde01 (fork 0x8dbe81 stop stop) (fork 0xe5681 (fork 0x1fcebf02 (fork 0xbfc781 stop stop) (fork 0x24df4f82 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0x6eb45d8e83 (found 0xd9af6e78bc135420f7b799ebfdeeb93d9cc49eace7994c7c5f3f1cd248d3634558d76ca52b3578f96a36fa5b2b8a2b04ea38d64a249a1304f2e0f47078389db1 true) (fork 0x5e96c773c0e04 stop stop)) (fork 0x5a2501 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0xdc94473422d68bb4a8e88 (fork 0x58940e2765bd585 stop stop) (fork 0xb63b0e02 stop stop)) (fork 0x374aa4cd88d45978a6723f1a48c4b2d8f876bb562d12 (found 0x1f53add970e4a6820efef73d7eae566af3d6c4e63d1a79c49f6f46b3459c8e2e1449caf580e4789d4c1e0e2765bdea2 true) (fork 0xb63b0e02 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0x375a8e82 (fork 0xabad81 stop stop) (fork 0x5eaaf583b0e04 stop stop)) (fork 0x37462502 (fork 0x3858ad82 (fork 0xe80 (fork 0xbb2d8f82 stop stop) (fork 0xf00 (fork 0x3e279702 (fork 0xef9781 stop stop) (fork 0x47391f82 (fork 0xd056b5aaeb44e1dcd48b2f920a stop stop) (fork 0x89144e06b2f1485 stop stop))) (fork 0xae2701 stop stop))) (fork 0x260f04f2e0f04 stop stop)) (fork 0x33c3f3f9b0e6784cce5ea9247b39e7126c345ad563b0e13 stop stop))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0xba2d8e82 stop stop) (fork 0xdcb6522f8f876bb562d08 (fork 0x11fbef47d177793d9c9fb3d7f8f4696f7aaed59aed94a561308f4e0f47078389d9c (found 0x275bea1fb2cc514811379b419cb157a31248b391b4d64827940f true) (found 0x2bdb66f39e1094c4312793459caf58a491a8a359b0e45127120f false)) (fork 0x993c0e02 stop stop)))) (fork 0x151201 (fork 0x1a9a81 (fork 0x375a9291668239f87e5e2d8e8a (fork 0x5b9d81 stop stop) (fork 0x19f3c0e02 stop stop)) (fork 0x37462502 (fork 0x5b9d81 stop stop) (found 0x15edb379cf0a48621efef33d7fbd576b13d8f469f6ba5bad15c71582b5163e1d96ca45f3f12c8c69361ce72f44c0f53a922e1449c8f673ce24d868b5aac773c0e32 true))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa507e5e2d8e85 stop stop) (fork 0xd80 (fork 0x3858ad82 (fork 0x8c36ab16a94ae23d5c76349a89e5025920ba3c4ea612 stop stop) (found 0xf6d9a8bce7241530f7f799fbf5eabb569ece23cfb8dc4de8f36c359a2cf5d978b63a1f9fcda5239a491aac5aa52b0ae3b9c0b85127124946b342611e9c3c0f31 true)) (fork 0x278939cb39e7126c345ad56349a896482e8f13a983b0e13 stop stop))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop))))) (fork 0x1bcae4f02 stop stop))) (fork 0x9c3601 stop stop)) (fork 0xab3581 stop stop)))) (fork 0x93401 (fork 0xabc81 (fork 0xbbd01 (fork 0xcd581 (fork 0x179acce02 stop stop) (fork 0xd3601 (fork 0xadbe81 stop stop) (fork 0xe4681 (fork 0x9ebf01 stop stop) (fork 0x1ede6702 (fork 0x25bfcf82 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0xd80 (fork 0x723e3f9d83 (fork 0x1793c8f02 stop stop) (found 0x6e4737dd3c9229887bdbecfdeaf15a9ece63d127ebede2d2671c8bc4f2924d1caf5a256bb586a2ddad17582ed5a792d144e06d341ac94492e8e87a9d462630 true)) (fork 0x7f2f0f82 stop stop)) (fork 0x5a2547c7f3b0d85 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0x3647a502 (fork 0xe00 (fork 0x1594c8f02 stop stop) (fork 0x3b361e02 (fork 0x2f75b2d8f03 stop stop) (fork 0x3d582e82 (fork 0x4e9701 stop stop) (fork 0xf80 (fork 0x46299782 (fork 0x899cce25a289285 stop stop) (fork 0xce46b52b0b54c968968a3f1a0a stop stop)) (fork 0xcf1f81 stop stop))))) (fork 0x2d8ec532f0f84 stop stop)) (fork 0x385a0d82 (fork 0x5e6b15d4c8f04 stop stop) (fork 0x17a1daed58b15b1de2e7039b4a26f06b33da959361e12 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0x384a2489e8e451fce648239a8ec532f0fc6cb657ad12 (found 0x1d19adf2f562a8640efeff3d7a9c47e2ed289bc4a05b5d2c4e06d5633d18d56b9e2f35d1d56eb2fb2e3f67a984e8f22 true) (fork 0x4c1e01 stop stop)) (fork 0xe0d64624a296ab64a0d88 (fork 0x15c4e8f02 stop stop) (fork 0x4c1e01 stop stop))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0x3647a502 (fork 0x1c2d0e69235a28a64e24918be3e3f9d8d (fork 0x1de2e8f02 stop stop) (fork 0x561b518993c6785 stop stop)) (fork 0x70b557248bc4f2911c908b352d8ec733f0f8f (fork 0x4c9e0765a2e8f05 stop stop) (found 0x1cdb914f3f6264a81efefb3d7aaed6eb13d9c47e2d137e3ede2d66ab499ebb56941623c1d968ba9d381b518993c5e22 true))) (fork 0x385a1ad14492317c7c7f3b0d8a (fork 0x1de2e8f02 stop stop) (fork 0x8f1c62ed289bc1accf6a5609 stop stop)))) (fork 0x151201 (fork 0x1a9a81 (fork 0xe0ec733f0fc6cb657ad08 (fork 0x9c2e8f02 stop stop) (fork 0x11e713c2ff7f7d9e8fc5d757a6ab5cf178add65f4fc4ad74ba502d8e87a9d46261c (found 0x37239bee9e5508c411378b499eac5824d1c8b381b4d24a27948f false) (found 0x239b71e7ee944d083127834d9eb05623d268a349b0e05327128f true))) (fork 0xb73b0d82 stop stop)) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa501 stop stop) (fork 0x70b55b0d83 (fork 0x17b5da60765a2e8f06 stop stop) (found 0xcd6e8abf97423510f7f7d9ebdde6b95a9ece23cfd7da74743d2e940b6ba57a61289347234d049251ad58b18b1d87e7f381789e5239b4a26f06b33da959361e31 true))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop)))) (fork 0xdf4781 stop stop))))) (fork 0x8b3581 stop stop)) (fork 0xb3501 (fork 0x600 (fork 0x1bbcce02 (fork 0x1dbdbe82 (fork 0x9ebf01 stop stop) (fork 0xf5701 (fork 0xcfcf81 stop stop) (fork 0x24ef4782 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0x6e944e8f03 (fork 0x67132383c9d84 stop stop) (found 0xe8af6d79cb134520efb799fce5feb51b8bc49eace789447c5f3f1c560ad3634d18d96bad2af599f9727afc5dab9308e29a48d248259a96c76399e09e5a1d0e31 true)) (fork 0x5a2501 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0x374a8f02 (fork 0x33a38acd583 stop stop) (fork 0x5b1d89e5a1d0e05 stop stop)) (fork 0x37562d02 (fork 0xe00 (fork 0x3a49a602 (fork 0x3c279682 (fork 0x9d2e8f82 stop stop) (fork 0xf80 (fork 0xdf9781 stop stop) (fork 0x47381f82 (fork 0xd246b62b0bb4a1e4d08b2f928a stop stop) (fork 0x8914ce4692f1405 stop stop)))) (fork 0xad2e81 stop stop)) (fork 0x17e1f9fcd8713b2de2ef5582bd9cf189359a6d8ac1e12 stop stop)) (fork 0x5b1d89e5a1d0e05 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0xdc90473522d6a944e8f08 (fork 0xabad81 stop stop) (fork 0x1765a1d0e03 stop stop)) (fork 0x375aac4d8ad45978a2703f1ac8c492e8f87a9d462512 (found 0x1f51cdb792e486a20dfef33f3e9ec69e3127ebd1a6ce57168a64e47a48e6784ce76fd5a1cd62acd83bb5a2e3a5dada2 true) (fork 0x1765a1d0e03 stop stop))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0x374a921166a239f87e5e2e8f0a (fork 0xbf9d81 stop stop) (fork 0x132781d0e03 stop stop)) (fork 0x37562d02 (found 0x15edd197af284a621dfef33f9cbf56eaf3e9e469fa9c4ca511c7349235163e1e974a05f3f1248c6b361c62ef45b0ed76b02d14c9caf673c624d669b62b2383c9db2 true) (fork 0x132781d0e03 stop stop)))) (fork 0x151201 (fork 0x1a9a81 (fork 0x9c2e8f02 stop stop) (fork 0xdcba502f8f87a9d462508 (fork 0x5b9d81 stop stop) (fork 0x11f7ef47e16f799f9f4f1339c8dc5cfd7eadd61b2d75a5596caf5d1d8e6781d0e1c (found 0x239bea5f6f0c550811378b499eac5824d1c8b381b4d24a27948f true) (found 0x2bdba32f5e5490c43127834d9eb05623d268a349b0e05327128f false)))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa507e5e2e8f05 stop stop) (fork 0xd80 (fork 0x561b518955a568d66824928b63a5dad8d stop stop) (found 0x7b7454e5eb928a1877fbcbfe7b395bac4f9fb3c8dc5e26f478365acd3679fcda5038ac15a3c1f978ba9d462556956471e4e45a299389648349a96caf5d24d30761d0e34 true))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop)))))) (fork 0x1cad4682 (fork 0x9ebf01 stop stop) (fork 0xde5701 stop stop))) (fork 0xac3601 stop stop)) (fork 0x8b3581 stop stop))) (fork 0x893481 stop stop))) (fork 0x83381 (fork 0x480 (fork 0xac481 (fork 0x580 (fork 0x19abc582 (fork 0x179acce02 stop stop) (fork 0xd3601 (fork 0xbdc681 stop stop) (fork 0xe3e81 (fork 0x1faecf02 (fork 0x9fc781 stop stop) (fork 0x24df6782 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0xd80 (fork 0x38389d82 (fork 0x1793c8f82 stop stop) (fork 0x3b462602 (fork 0x2f75b2d8f83 stop stop) (fork 0x3d572e82 (fork 0x3e299702 (fork 0x3f9781 stop stop) (fork 0x1200 (fork 0x79a4d1e78369a0d65a279289 stop stop) (fork 0xd036b5af0b64e9e4b44b351a0a stop stop))) (fork 0xce2701 stop stop)))) (fork 0x1c2d81 (fork 0x5faf3593c8f84 stop stop) (fork 0x15a1daed58af5a255ea8e49b49e6f06a345ad79462612 stop stop))) (fork 0x16894389d8a65c1e0d87 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0x6e3c4ea503 (fork 0xe00 (fork 0x56532783f8f84 stop stop) (found 0x6e3fb755c491aa087bdbccedfa7f388fc6df8f378b49a0923b170a252399c162b6bdde6b5586b2d5a8f5572ed5a992d13d1c8d3422c94472f8e87e7f361e30 true)) (fork 0x5b1d81 stop stop)) (fork 0x13a5c1e0d83 stop stop))) (fork 0x151a01 (fork 0x1a9281 (fork 0xe11648239a8ee365bad08 (fork 0x17e3f8f82 stop stop) (fork 0x4c1e01 stop stop)) (fork 0x384ea48ec72289c0d64624a2968b15b250a65c1e0d92 (found 0x1ef9add31742a6840efef73b7ebd56a70fd7ab49e6f1278e8b6ba57a391aac689b1aed54c566f31b2f47e7e783f8fa2 true) (fork 0x4c1e01 stop stop))) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0xd9166a23920ba3c4ea508 (fork 0x70b6499c8a650389d87 (fork 0x1de2f8f82 stop stop) (fork 0xac469fcd8794c6706 stop stop)) (fork 0x1c2d81 (fork 0x1de2f8f82 stop stop) (fork 0x7e23dead279bc1a8d16b5e09 stop stop))) (fork 0x385bac0e45c28948924635a29689449a70e2761e0d92 (fork 0x4c9e0765a2f8f85 stop stop) (found 0x1edb8f713d4284a61efef3397eaddeef13f9cc7a34fd7a3cde0d76ab49a2bb569395e8e468f8765a2f9fcd8794c5622 true)))) (fork 0x151201 (fork 0x1a9a81 (fork 0x72365bad03 (fork 0x15b5d9e0765a2f8f86 stop stop) (found 0xcd6f7bae98324510f7f799dbf5eab7589fce23f1a7e9fc743f2f938b6ba5811c948b3c1dcd073381b558af7a2507a9d47170a25249b49e6f06a345ad79462631 true)) (fork 0x16e761e0d83 stop stop)) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa501 stop stop) (fork 0xe168b15b251269c1e0d88 (fork 0x7e2f8f82 stop stop) (fork 0x126713e2ef7f799d8d478ef7ebdde1faf55d569aed54c564be4e2d8e87e7f361e1c (found 0x371fdbaae254c9040f378b49a2ac57a391873381acd24a28948f false) (found 0x1fdb7227aad450c82f27834da2ae56a311c71391a4d45328128f true)))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop))))) (fork 0xde3f01 stop stop)))) (fork 0xc3581 (fork 0x1bacce02 (fork 0x1dadc682 (fork 0xcecf01 stop stop) (fork 0xf3f01 (fork 0x9fc781 stop stop) (fork 0x24ef5f82 (fork 0x980 (fork 0x149181 (fork 0x349201 stop stop) (fork 0xa80 (fork 0x359281 stop stop) (fork 0x1a2281 (fork 0xd80 (fork 0xcf8e2f3573b8f85 stop stop) (fork 0x39562d82 (fork 0x3a399e02 (fork 0x3c289682 (fork 0x1bd2e8f82 stop stop) (fork 0x3f472702 (fork 0x3f9781 stop stop) (fork 0x1200 (fork 0xd236b62f0ba4c9dcd06b2e928a stop stop) (fork 0x69a4d1a763612cd4692e1389 stop stop)))) (fork 0xbd2e81 stop stop)) (fork 0xae0f53a8c47a516af5572c5a0f179351a6d8bc2611 stop stop))) (fork 0x16894399e0a25a1d0e07 stop stop)))) (fork 0xa00 (fork 0x159201 (fork 0x459281 stop stop) (fork 0x1a1a81 (fork 0xd9164a239a0f2384ca508 (fork 0x19e3f8f82 stop stop) (fork 0x5b1d81 stop stop)) (fork 0x365dac0f070299c8d24625a29689449a60a25a1d0e12 (found 0x1ef7cdb1394286a40dfef73d9dbd5722cfb7abcda0f1278f0ba9c47ab95a8c699b1b2d55b55ef33d2f4fe3e763f8fa2 true) (fork 0x5b1d81 stop stop)))) (fork 0x151a01 (fork 0x1a9281 (fork 0x6e3a5dad03 (fork 0x55d6e763f8f84 stop stop) (found 0xeb7f6dac98234510efb7b9e9fcf23f177d3c5e4d3682c0f05a29940e27249a63397a1cde6b9566c255a8f55babd18ad2e13d1c9d3522c90472f8f07e7f361db1 true)) (fork 0x1765a1d0e03 stop stop)) (fork 0x451a81 stop stop)))) (fork 0x980 (fork 0xa00 (fork 0x159a01 (fork 0x459a81 stop stop) (fork 0x1a1281 (fork 0x6e384ca503 (fork 0x15d4e9d87a5c2f8f86 stop stop) (found 0xbe6f7cad89325410eff7b9ece5eabb569fcf23f167d9fc783f2f938ba9c4911c908a3c9dcd471391b5188f7a2d076bb57168a65058b41e2f26a34db179562db1 true)) (fork 0x132781d0e03 stop stop))) (fork 0x151201 (fork 0x1a9a81 (fork 0xd9166823928b63a5dad08 (fork 0x1be2f8f82 stop stop) (fork 0xac469fcd8775b5e86 stop stop)) (fork 0x364ca48e05a29940964634a2968b15d250e6781d0e12 (fork 0x5b9d87a5c2f8f85 stop stop) (found 0x1edd6f931b42a4861dfef33d5dce5eef11f9f4f62cfb7abc9e0d96a34da29d469391eae568f87a5c2f9fcd8775b55a2 true))) (fork 0x451281 stop stop))) (fork 0x141181 (fork 0xa80 (fork 0x1aa281 (fork 0x5aa501 stop stop) (fork 0xd968b15d25126981d0e08 (fork 0x7e2f8f82 stop stop) (fork 0x1262d1e2deff7b3c9f1e73d9cbdde1f6f54e571b2d55b55cbe4e2e8f07e7f361d9c (found 0x1fdbae636b1054c80f378b49a2ac57a391873381acd24a28948f true) (found 0x2f9bdf2b62548d042f27834da2ae56a311c71391a4d45328128f false)))) (fork 0x351281 stop stop)) (fork 0x341201 stop stop)))))) (fork 0x1cbd3e82 (fork 0xcecf01 stop stop) (fork 0xde3f01 stop stop))) (fork 0xbc3601 stop stop))) (fork 0x7a3501 stop stop)) (fork 0x793481 stop stop)) (fork 0x783401 stop stop))))

private theorem accepted : check cert 0 = true := by decide +kernel

theorem classify (C : Edges) (h : Clebsch.Ordered C) : Fits C :=
  sound h cert (empty C) accepted
end Schur.Sixteen
end

/- ChartClass -/
section
namespace Schur.Sixteen
variable {E : Edges} {V P : List Nat} {k h r t : Nat}

theorem chart15 (g : Good E V P) (p : P.length = 3) (len : V.length = 15)
    (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h) :
    ∃ t f, (t=U ∨ t=T) ∧ Placed E V k h t 15 f :=
  place15 classify g p len kp hp kh
end Schur.Sixteen
end

/- JoinSlots -/
section
namespace Schur.Join
open Sixteen TriangleTree
variable {E : Edges} {V P : List Nat} {f w : Nat → Nat}
variable {n p q t a b d u x y : Nat}

theorem labelsNodup (h : Placed E V p q t n f) {L : List Nat}
    (nd : L.Nodup) (small : ∀ v ∈ L, v < n) : (L.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map,List.pairwise_iff_getElem]
  rw [List.pairwise_iff_getElem] at nd
  intro i j hi hj lt
  exact h.distinct _ _ (small _ (List.getElem_mem hi)) (small _ (List.getElem_mem hj))
    (nd i j hi hj lt)
variable {G : F59} {c i j k s r : Nat}
variable {m : Tables} {g : Nat → Nat}
end Schur.Join
end

/- NarrowRows -/
section
namespace Schur.F59
open Charge
variable {G : F59} {c i r x : Nat}
namespace RowCounts
variable {L : List Nat} {f : Nat → Nat}

theorem full (top : ∀ x ∈ L, f x ≤ 5) (amt : L.length * 5 ≤ total L f) :
    ∀ x ∈ L, f x = 5 := by
  intro x hx
  have cap := top x hx
  have z : total (L.erase x) f ≤ total (L.erase x) (fun _ => 5) :=
    total_le fun _ hu => top _ (List.mem_of_mem_erase hu)
  rw [total_const,List.length_erase_of_mem hx] at z
  rw [total_erase hx] at amt
  have p := List.length_pos_iff_exists_mem.mpr ⟨x,hx⟩
  omega

theorem short (ok : ∀ x ∈ L, f x = 4 ∨ f x = 5) (amt : total L f < L.length * 5) :
    ∃ x ∈ L, f x = 4 := by
  apply Classical.byContradiction
  intro h
  have all : total L f = total L (fun _ => 5) :=
    total_eq fun y hy => (ok y hy).resolve_left fun eq => h ⟨y,hy,eq⟩
  rw [all,total_const] at amt
  omega

theorem one (size : L.length = 16) (ok : ∀ x ∈ L, f x = 4 ∨ f x = 5)
    (amt : 79 ≤ total L f) : ∃ h ∈ L, ∀ x ∈ L.erase h, f x = 5 := by
  have top : ∀ x ∈ L, f x ≤ 5 := fun x hx => by have := ok x hx; omega
  by_cases a : L.length * 5 ≤ total L f
  · obtain ⟨h,hh⟩ := List.length_pos_iff_exists_mem.mp (show 0 < L.length by omega)
    exact ⟨h,hh,fun x hx => full top a x (List.mem_of_mem_erase hx)⟩
  obtain ⟨h,hh,e⟩ := short ok (Nat.lt_of_not_ge a)
  rw [total_erase hh] at amt
  refine ⟨h,hh,full (fun x hx => top x (List.mem_of_mem_erase hx)) ?_⟩
  rw [List.length_erase_of_mem hh]
  omega

theorem two (size : L.length = 16) (ok : ∀ x ∈ L, f x = 4 ∨ f x = 5)
    (amt : total L f = 78) : ∃ h ∈ L, ∃ k ∈ L.erase h,
    f h = 4 ∧ f k = 4 ∧ ∀ x ∈ (L.erase h).erase k, f x = 5 := by
  obtain ⟨h,hh,a⟩ := short ok (by omega)
  rw [total_erase hh] at amt
  have n := List.length_erase_of_mem hh
  have rest : ∀ x ∈ L.erase h, f x = 4 ∨ f x = 5 := fun _ hx => ok _ (List.mem_of_mem_erase hx)
  obtain ⟨k,hk,b⟩ := short rest (by omega)
  rw [total_erase hk] at amt
  refine ⟨h,hh,k,hk,a,b,full ?_ ?_⟩
  · intro x hx
    have := rest x (List.mem_of_mem_erase hx)
    omega
  rw [List.length_erase_of_mem hk]
  omega
end RowCounts

abbrev width (G : F59) (c i r x : Nat) := deg G.E (G.N r i) c x
def OtherFourteen (G : F59) (c x : Nat) : Prop :=
  ∀ j ∈ G.P.erase c, 14 ≤ G.d x j

theorem oppositeDegree (rv : r ∈ G.V) (cp : c ∈ G.P) (ip : i ∈ G.P.erase c)
    (hx : x ∈ G.N r c) :
    G.width c i r x ≤ 5 ∧ G.d x c ≤ 11 + G.width c i r x := by
  have xv := ((nbr_mem G.good).mp hx).1
  have a := threeDegree (G.good.neighbors xv c)
    (by rw [List.length_erase_of_mem cp,G.p]) ip (G.rev rv hx)
  unfold width d N
  rw [interchange G.good rv xv,degree_list G.good c x xv]
  exact a

structure HighBox (G : F59) (c i r : Nat) : Prop where
  cp : c ∈ G.P
  ip : i ∈ G.P.erase c
  rv : r ∈ G.V
  solo : G.Solo r c
  rows : ∀ x ∈ G.N r c, G.Meets x c ∧ (G.width c i r x = 4 ∨ G.width c i r x = 5)
  cols : ∀ y ∈ G.N r i, G.Meets y c ∧ 2 ≤ G.width i c r y ∧ G.width i c r y ≤ 5

theorem CommonPattern.box (hp : G.CommonPattern c) (rv : r ∈ G.V)
    (s : G.Solo r c) (ip : i ∈ G.P.erase c) : G.HighBox c i r := by
  refine ⟨hp.cp,ip,rv,s,?_,?_⟩
  · intro x hx
    have a := oppositeDegree rv hp.cp ip hx
    have b : 15 ≤ G.d x c := hp.hi x ((nbr_mem G.good).mp hx).1
    exact ⟨b,by omega⟩
  intro y hy
  have yv := ((nbr_mem G.good).mp hy).1
  have ne : c ≠ i := fun e => G.good.colors.not_mem_erase (e.symm ▸ ip)
  have a := oppositeDegree rv (List.mem_of_mem_erase ip) ((List.mem_erase_of_ne ne).mpr hp.cp) hy
  have b := (hp.lowDegrees yv ip).1
  exact ⟨hp.hi y yv,by omega,a.1⟩

def OneGap (G : F59) : Prop :=
  ∃ c i r, G.HighBox c i r ∧
    (∃ h ∈ G.N r c, ∀ x ∈ (G.N r c).erase h, G.width c i r x = 5) ∧
    ∃ e : Nat → Nat, total (G.N r c) e ≤ 7 ∧
      ∀ x ∈ G.N r c, e x = 0 → G.width c i r x = 5 ∧ G.OtherFourteen c x
end Schur.F59
namespace Schur
end Schur
end

/- WideOne -/
section
namespace Schur.F59
open Charge
variable {G : F59}

def WideOne (G : F59) : Prop :=
  ∃ c ∈ G.P, ∃ i ∈ G.P.erase c, ∃ r ∈ G.V, G.Solo r c ∧
    (∀ x ∈ G.N r c, G.Meets x c ∧ (G.width c i r x = 4 ∨ G.width c i r x = 5)) ∧
    (∀ y ∈ G.N r i, G.Meets y c) ∧
    (∃ h ∈ G.N r c, ∀ x ∈ (G.N r c).erase h, G.width c i r x = 5) ∧
    ∃ e : Nat → Nat, total (G.N r c) e ≤ 7 ∧
      ∀ x ∈ G.N r c, e x = 0 → G.width c i r x = 5 ∧ G.OtherFourteen c x

theorem OneGap.wide (a : G.OneGap) : G.WideOne := by
  obtain ⟨c,i,r,b,rest⟩ := a
  exact ⟨c,b.cp,i,b.ip,r,b.rv,b.solo,b.rows,fun y hy => (b.cols y hy).1,rest⟩

theorem LocalRows.wide (a : G.LocalRows) : G.WideOne := by
  obtain ⟨c,cp,common,r,rv,s,i,ip,h,hh,few,long⟩ := a
  refine ⟨c,cp,i,ip,r,rv,s,?_,fun y hy => common y ((nbr_mem G.good).mp hy).1,
    ⟨h,hh,long⟩,G.exc c,?_,?_⟩
  · intro x hx
    have z := common x ((nbr_mem G.good).mp hx).1
    have u := oppositeDegree rv cp ip hx
    have t : 15 ≤ G.d x c := z
    exact ⟨z,by omega⟩
  · rw [total_erase hh]
    have := G.excLe c h
    omega
  intro x hx e
  have t := G.zeroExc cp ((nbr_mem G.good).mp hx).1 e
  have u := oppositeDegree rv cp ip hx
  have tr := t.1
  refine ⟨by omega,?_⟩
  intro j jp
  have ne : j ≠ c := fun a => G.good.colors.not_mem_erase (a ▸ jp)
  exact Nat.le_of_eq (t.2 j (List.mem_of_mem_erase jp) ne).symm
end Schur.F59
namespace Schur
end Schur
end

/- AfterFiftyNine -/
section
namespace Schur

theorem stepParity {k M : Nat} (h : Bound k M)
    (even : (k+1) % 2 = 0) (odd : M % 2 = 1) :
    Bound (k+1) ((k+1)*M) := by
  intro E X P g size
  have cap := step h g size
  apply Classical.byContradiction
  intro large
  have eq : X.length = 1 + (k+1)*M := by omega
  obtain ⟨i,ip⟩ := List.length_pos_iff_exists_mem.mp (show 0 < P.length by omega)
  have reg (x) (hx : x ∈ X) : deg E X i x = M := by
    have upper (j) (jp : j ∈ P) : deg E X j x ≤ M := by
      rw [degree_list g j x hx]
      exact h (g.neighbors hx j) (by rw [List.length_erase_of_mem jp,size]; omega)
    have a := upper i ip
    have b : total (P.erase i) (fun j => deg E X j x) ≤ total (P.erase i) (fun _ => M) :=
      total_le fun j jp => upper j (List.mem_of_mem_erase jp)
    rw [total_const, List.length_erase_of_mem ip, size, Nat.add_sub_cancel] at b
    have c := sum_degrees g x hx
    rw [total_erase ip,eq,Nat.succ_mul] at c
    omega
  obtain ⟨m,em⟩ := Reach.regular_even g (List.Subset.refl X) reg
  have t : X.length % 2 = 1 := by
    rw [eq,Nat.add_mod,Nat.mul_mod,even]
    simp
  have a : (X.length * M) % 2 = 1 := by rw [Nat.mul_mod,t,odd]
  rw [em] at a
  omega

theorem sixAfter59 (h : Bound 4 58) : Bound 6 1746 :=
  stepParity (step h) (by decide) (by decide)

theorem sevenAfter59 (h : Bound 4 58) : Bound 7 12223 :=
  step (sixAfter59 h)

theorem schurAfter59 (h : Bound 4 58) {c : Nat → Nat} {N : Nat}
    (ok : Valid c 7 N) : N ≤ 12222 := by
  have u := sevenAfter59 h (toGraph ok) (by simp)
  rw [List.length_range] at u
  omega
end Schur
end

/- MixedOnly -/
section
namespace Schur

theorem mixedImpliesSide (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16) :
    OneSideForbidden := by
  intro E V P g hp r rv c cp i ip ne a b rows cols
  have cap := deg_le16 g hp ip rv
  have use : MixedSideForbidden (deg E V i r) := by
    rcases (show deg E V i r = 15 ∨ deg E V i r = 16 by omega) with eq|eq
    · exact eq.symm ▸ m15
    · exact eq.symm ▸ m16
  let X := nbr E V r c
  have nd : X.Nodup := List.filter_sublist.nodup (g.vertices.erase r)
  have size : 15 ≤ X.length := Nat.le_trans a (Nat.le_of_eq (degree_list g c r rv))
  have sub := List.take_sublist 15 X
  exact use g hp r rv c cp i ip ne a rfl (X.take 15) (sub.nodup nd) sub.subset
    (by rw [List.length_take,Nat.min_eq_left size])
    (fun x hx => Or.inl (rows x (sub.subset hx))) cols
end Schur
end

/- SevenWeight -/
section
namespace Schur.SevenWeight
open Lift15 Reach DoubleHit TwoAcross Price
variable {E : Edges} {V P S L : List Nat} {v i y : Nat}

theorem reverseSub (nd : S.Nodup) (sub : S ⊆ L) (size : L.length ≤ S.length) :
    L ⊆ S := by
  intro x hx
  apply Classical.byContradiction
  intro ns
  have a : S.length ≤ (L.erase x).length := by
    apply card_subset nd
    intro y hy
    exact (List.mem_erase_of_ne (by intro e; exact ns (e ▸ hy))).mpr (sub hy)
  have l := List.length_pos_iff_exists_mem.mpr ⟨x,hx⟩
  rw [List.length_erase_of_mem hx] at a
  omega

theorem pairExact (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (vv : v ∈ V) (full : deg E V i v = 5)
    (yv : y ∈ V) (ne : v ≠ y) (off : E v y ≠ i) : deg E (nbr E V v i) i y = 2 := by
  let X := nbr E V v i
  have len : X.length = 5 := (degree_list g i v vv).symm.trans full
  have ub : ∀ z ∈ V.erase v, deg E X i z + 2 * bit E i v z ≤ 2 := by
    intro z hz
    exact pairBound g p (by omega) vv (List.mem_of_mem_erase hz)
      (fun e => g.vertices.not_mem_erase (e.symm ▸ hz)) ip
  have dv : deg E X i v = 5 := by
    have h : deg E X i v = total X (fun _ => 1) := by
      apply total_eq
      intro a ha
      obtain ⟨_,an,col⟩ := (nbr_mem g).mp ha
      simp [bit,col,Ne.symm an]
    rw [h,total_const,len]
  have all : total V (deg E X i) = 23 := by
    have eq : total X (deg E V i) = total V (deg E X i) := by
      unfold deg
      rw [swap_sum X V (bit E i)]
      exact total_eq fun u uv => total_eq fun z hz =>
        bit_symm g i z ((nbr_mem g).mp hz).1 u uv
    have add : total X (fun z => deg E V i z + missing E V i z) =
        total X (fun _ => 5) := by
      apply total_eq
      intro a ha
      have := missingEq g p n ip ((nbr_mem g).mp ha).1
      omega
    have count := receivedEq g p n ip vv
    change total X (missing E V i) + 2 * (5 - deg E V i v) = 2 at count
    rw [total_add,total_const,len] at add
    omega
  have bitEq : total (V.erase v) (bit E i v) = 5 := by
    change total V (bit E i v) = 5 at full
    simpa [total_erase vv (bit E i v),bit] using full
  have eq : total (V.erase v) (fun z => deg E X i z + 2 * bit E i v z) =
      total (V.erase v) (fun _ => 2) := by
    rw [total_add,total_mul,bitEq,total_const,List.length_erase_of_mem vv,n]
    rw [total_erase vv,dv] at all
    omega
  have b := tight ub eq ((List.mem_erase_of_ne (Ne.symm ne)).mpr yv)
  simpa [bit,off] using b

theorem largeHit (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (vv : v ∈ V) (full : deg E V i v = 5)
    (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) (sz : S.length = 5)
    (many : 3 ≤ deg E S i v) : S ⊆ nbr E V v i := by
  let N := nbr E V v i
  have nd := (g.neighbors vv i).vertices
  have nl : N.length = 5 := (degree_list g i v vv).symm.trans full
  have out : v ∉ S := by
    intro vs
    obtain ⟨u,a,b,c⟩ := deg_pos (by omega : 0 < deg E S i v)
    exact cl v vs u a b c
  let H := hit E i v S
  let W := S.filter (fun x => !(decide (v ≠ x ∧ E v x = i)))
  let R := N.filter (fun x => !(decide (x ∈ S)))
  have hn : H.Nodup := List.filter_sublist.nodup sn
  have rn : R.Nodup := List.filter_sublist.nodup nd
  have wn : W.Nodup := List.filter_sublist.nodup sn
  have wsub : W ⊆ S := List.filter_sublist.subset
  have rsub : R ⊆ N := List.filter_sublist.subset
  have hsub : H ⊆ N := by
    intro x hx
    obtain ⟨m,b,e⟩ := mem_hit.mp hx
    exact (nbr_mem g).mpr ⟨sv m,Ne.symm b,e⟩
  have rs : H.length + R.length ≤ N.length := by
    apply lengthSum hn rn hsub rsub
    intro x hx y hy e
    have yn : y ∉ S := by simpa using (List.mem_filter.mp hy).2
    exact yn (e ▸ (mem_hit.mp hx).1)
  have lh : H.length = deg E S i v := hit_len
  have lw : H.length + W.length = 5 := (splitLen S _).trans sz
  have pair (x) (hx : x ∈ W) :
      2 ≤ R.length ∧ ∀ z ∈ R, x ≠ z ∧ E x z = i := by
    have xm := wsub hx
    have vx : v ≠ x := by intro e;exact out (e ▸ xm)
    have e : E v x ≠ i := by simpa [vx] using (List.mem_filter.mp hx).2
    let B := hit E i x N
    have bsub : B ⊆ R := by
      intro z hz
      obtain ⟨a,b,c⟩ := mem_hit.mp hz
      exact List.mem_filter.mpr ⟨a,by simpa using (show z ∉ S from fun h => cl x xm z h b c)⟩
    have bn : B.Nodup := List.filter_sublist.nodup nd
    have bl : B.length = 2 := hit_len.trans (pairExact g p n ip vv full (sv xm) vx e)
    have cap := card_subset bn bsub
    have cover := reverseSub bn bsub (by omega)
    exact ⟨by omega,fun z hz => (mem_hit.mp (cover hz)).2⟩
  intro x hx
  apply Classical.byContradiction
  intro ns
  have xw : x ∈ W := List.mem_filter.mpr ⟨hx,by
    have u : ¬(v ≠ x ∧ E v x = i) := fun q => ns ((nbr_mem g).mpr ⟨sv hx,Ne.symm q.1,q.2⟩)
    by_cases ne : v = x
    · simp [ne]
    simp [ne,show E v x ≠ i from fun e => u ⟨ne,e⟩]⟩
  have low := (pair x xw).1
  refine Fan.no23 g p (by omega) i ip (v::W) R
    (List.nodup_cons.mpr ⟨fun h => out (wsub h),wn⟩) rn ?_ ?_
    (by rw [List.length_cons];omega) low ?_
  · intro u hu
    exact (List.mem_cons.mp hu).elim (by intro e;exact e.symm ▸ vv) (fun h => sv (wsub h))
  · intro u hu;exact ((nbr_mem g).mp (rsub hu)).1
  intro a ha z hz
  rcases List.mem_cons.mp ha with eq|aw
  · subst a
    obtain ⟨_,b,e⟩ := (nbr_mem g).mp (rsub hz)
    exact ⟨Ne.symm b,e⟩
  exact (pair a aw).2 z hz

theorem bothSums {A B : List Nat} (g : Good E V P) (a : A ⊆ V) (b : B ⊆ V)
    (i : Nat) (f : Nat → Nat) :
    total A (fun x => total (hit E i x B) f) =
    total B (fun y => f y * deg E A i y) := by
  have eq : total A (fun x => total (hit E i x B) f) =
      total A (fun x => total B (fun y => bit E i x y * f y)) :=
    total_eq (fun x _ => Dense.hitTotal E B i x f)
  rw [eq,swap_sum A B (fun x y => bit E i x y * f y)]
  apply total_eq
  intro y hy
  unfold deg
  rw [←total_mul]
  apply total_eq
  intro x hx
  rw [bit_symm g i x (a hx) y (b hy),Nat.mul_comm]

theorem sumWithin (sn : S.Nodup) (sv : S ⊆ V) (f : Nat → Nat) :
    total S f ≤ total V (fun y => if y ∈ S then f y else 0) := by
  have e : total S f = total S (fun y => if y ∈ S then f y else 0) :=
    total_eq fun y h => by simp [h]
  rw [e]
  exact subsetSum sn sv _

theorem independentFive (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) (sz : S.length = 5) :
    2 ≤ total S (missing E V i) := by
  apply Nat.le_of_not_gt
  intro few
  let f (v) := 1 - missing E V i v
  have weighted {L : List Nat} (sub : L ⊆ V) :
      total L f + total L (missing E V i) = L.length := by
    have h : total L (fun y => f y + missing E V i y) = total L (fun _ => 1) := by
      apply total_eq
      intro y hy
      have := missingEq g p n ip (sub hy)
      unfold f
      omega
    rw [total_add,total_const,Nat.mul_one] at h
    exact h
  have cap : total V (fun v => f v * deg E S i v + 2 * (if v ∈ S then f v else 0)) ≤
      total V (fun v => 2 * f v) := by
    apply total_le
    intro x hx
    by_cases a : x ∈ S
    · have z : deg E S i x = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro b
        obtain ⟨y,h,ne,e⟩ := deg_pos b
        exact cl x a y h ne e
      simp [z,a]
    rw [ite_eq_right a,Nat.add_zero]
    rcases missingEq g p n ip hx with ⟨h,full⟩|⟨h,_⟩
    · have lim : deg E S i x ≤ 2 := by
        apply Nat.le_of_not_gt
        intro big
        have sub := largeHit g p n ip hx full sn sv cl sz big
        have xl : (nbr E V x i).length = 5 := (degree_list g i x hx).symm.trans full
        have back := reverseSub sn sub (by omega)
        have u : total (nbr E V x i) (missing E V i) ≤ total S (missing E V i) :=
          subsetSum (g.neighbors hx i).vertices back _
        have z := receivedEq g p n ip hx
        change total (nbr E V x i) (missing E V i) + 2 * missing E V i x = 2 at z
        omega
      simpa [f,h] using lim
    simp [f,h]
  have lower : total S (fun _ => 3) ≤ total S (fun x => total (hit E i x V) f) := by
    apply total_le
    intro x hx
    have xv := sv hx
    have sub : hit E i x V ⊆ nbr E V x i := by
      intro u hu
      obtain ⟨b,d,e⟩ := mem_hit.mp hu
      exact (nbr_mem g).mpr ⟨b,Ne.symm d,e⟩
    have u : total (hit E i x V) (missing E V i) ≤ total (nbr E V x i) (missing E V i) :=
      subsetSum (List.filter_sublist.nodup g.vertices) sub _
    have z := receivedEq g p n ip xv
    change total (nbr E V x i) (missing E V i) + 2 * missing E V i x = 2 at z
    have d := missingEq g p n ip xv
    have r := weighted (L:=hit E i x V) List.filter_sublist.subset
    rw [hit_len] at r
    omega
  have h := weighted (List.Subset.refl V)
  rw [fiveMissing g p n ip,n] at h
  have b := weighted sv
  have c := sumWithin sn sv f
  rw [total_const,sz,bothSums g sv (List.Subset.refl V)] at lower
  rw [total_add,total_mul,total_mul] at cap
  omega

def price (E : Edges) (V : List Nat) (i v : Nat) := 2 - missing E V i v

theorem weightSum (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (sub : S ⊆ V) :
    total S (price E V i) + total S (missing E V i) = S.length * 2 := by
  rw [←total_add,←total_const]
  apply total_eq
  intro x hx
  have := missingEq g p n ip (sub hx)
  unfold price
  omega

theorem weightCap (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) :
    total S (price E V i) ≤ 8 := by
  have cap : S.length ≤ 5 := step (step zero) (trim g sn (fun _ h => sv h) cl)
    (by rw [List.length_erase_of_mem ip,p])
  have eq := weightSum g p n ip sv
  by_cases a : S.length = 5
  · have := independentFive g p n ip sn sv cl a
    omega
  omega
end Schur.SevenWeight
end

/- SevenGroups -/
section
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y r : Nat}

structure Seven (G : F59) (c : Nat) : Prop extends CommonPattern G c where
  buf : G.Buffered
  near : ∀ v ∈ G.V, G.Solo v c → 7 ≤ deg G.E (G.exList c) c v
  mixed : MixedSideForbidden 15
  has : ∃ v ∈ G.V, G.Solo v c
namespace Seven

theorem soloMem (n : G.Seven c) : v ∈ G.soloSet c ↔ v ∈ G.V ∧ G.Solo v c := by
  have cap := G.excLe c v
  simp only [soloSet,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨vv,h⟩
    exact ⟨vv,G.zeroExc n.cp vv (by omega)⟩
  rintro ⟨vv,s⟩
  have q := (G.excCommon n.cp vv).mpr s
  exact ⟨vv,by omega⟩

theorem noBig (n : G.Seven c) : G.moreList c = [] := by
  cases h : G.moreList c with
  | nil => rfl
  | cons a L =>
    have v : a ∈ G.moreList c := by rw [h];simp
    obtain ⟨vv,t⟩ := G.inMore.mp v
    have := n.noMore vv
    omega

theorem parts (n : G.Seven c) (t : G.Triple c i j k) (f : Nat → Nat) :
    total G.V f = total (G.soloSet c) f + total (G.singleList c i) f +
      total (G.singleList c j) f + total (G.singleList c k) f := by
  have e : total (G.exList c) f + total (G.soloSet c) f = total G.V f :=
    splitSum G.V (fun v => decide (G.exc c v=1)) f
  rw [t.splitSum,n.noBig,total_nil] at e
  omega

theorem degrees (n : G.Seven c) (t : G.Triple c i j k) (v) :
    deg G.E (G.exList c) c v = deg G.E (G.singleList c i) c v +
      deg G.E (G.singleList c j) c v + deg G.E (G.singleList c k) c v := by
  unfold deg;rw [t.splitSum,n.noBig,total_nil,Nat.add_zero]

theorem route (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (atLeast : 3 ≤ deg G.E (G.singleList c i) c v)
    (other : 0 < deg G.E (G.singleList c j) c v) :
    deg G.E (G.singleList c i) c v ≤ 5 ∧ deg G.E (G.singleList c j) c v ≤ 1 := by
  let A := hit G.E c v (G.singleList c i)
  let B := hit G.E c v (G.singleList c j)
  have an : A.Nodup := List.filter_sublist.nodup (G.singleN c i)
  have bn : B.Nodup := List.filter_sublist.nodup (G.singleN c j)
  have ae : A.length = _ := hit_len
  have be : B.length = _ := hit_len
  have sub {u} (a) (h : u ∈ hit G.E c v (G.singleList c a)) : u ∈ G.N v c := by
    obtain ⟨s,d,e⟩ := mem_hit.mp h
    exact (nbr_mem G.good).mpr ⟨G.singleV c a s,Ne.symm d,e⟩
  have av : A ⊆ G.N v c := fun _ h => sub i h
  have bv : B ⊆ G.N v c := fun _ h => sub j h
  have l : 15 ≤ (G.N v c).length := Nat.le_trans (n.hi v vv)
    (Nat.le_of_eq (degree_list G.good c v vv))
  have g := G.good.neighbors vv c
  have p : (G.P.erase c).length=3 := by rw [List.length_erase_of_mem n.cp,G.p]
  have cl : Clean G.E (G.N v c) c :=
    inStar G.good vv (fun _ h => ((nbr_mem G.good).mp h).1)
      (fun _ h => ⟨Ne.symm ((nbr_mem G.good).mp h).2.1,((nbr_mem G.good).mp h).2.2⟩)
  have link : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ G.E a b = k := by
    intro a ha b hb
    obtain ⟨ne,e⟩ := t.singleLinks n.buf n.hi a (mem_hit.mp ha).1 b (mem_hit.mp hb).1
    exact ⟨ne,e.resolve_left (cl a (av ha) b (bv hb) ne)⟩
  rw [← ae,← be]
  constructor
  · obtain ⟨b,hb⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < B.length)
    apply Nat.le_trans _ (Charge.threeDegree g p t.kp (bv hb)).1
    rw [← hit_len]
    apply card_subset an
    intro a ha
    have d := link a ha b hb
    exact mem_hit.mpr ⟨av ha,Ne.symm d.1,(g.symm b (bv hb) a (av ha)).trans d.2⟩
  exact Nat.le_of_not_gt fun sz => Fan.no23 g p l k t.kp A B an bn av bv (by omega) sz link

theorem sharedClean (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (other : 0 < deg G.E (G.singleList c j) c v) :
    Clean G.E (hit G.E c v (G.singleList c i)) k := by
  obtain ⟨x,hx,ne,ex⟩ := deg_pos other
  have xv := G.singleV c j hx
  apply inStar G.good xv (List.filter_sublist.subset.trans (G.singleV c i))
  intro y hy
  obtain ⟨a,b,e⟩ := mem_hit.mp hy
  obtain ⟨xy,col⟩ := t.rotate.reflect.singleLinks n.buf n.hi x hx y a
  have no := G.good.triangle v vv x xv y (G.singleV c i a) ne b xy (ex.trans e.symm)
  rw [ex] at no
  exact ⟨xy,col.resolve_left no⟩

theorem allSmall (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (b : 0 < deg G.E (G.singleList c j) c v)
    (d : 0 < deg G.E (G.singleList c k) c v) :
    deg G.E (G.singleList c i) c v ≤ 2 := by
  let A := hit G.E c v (G.singleList c i)
  have nd : A.Nodup := List.filter_sublist.nodup (G.singleN c i)
  have sub : A ⊆ G.V := List.filter_sublist.subset.trans (G.singleV c i)
  have a := trim G.good nd (fun _ h => sub h) (hitFree vv (G.singleV c i))
  have u := trim a nd (fun _ h => h) (n.sharedClean t vv b)
  have w := trim u nd (fun _ h => h) (n.sharedClean t.reflect vv d)
  rw [←hit_len]
  exact step zero w (by
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne t.jk).mpr t.jp),
      List.length_erase_of_mem t.kp,List.length_erase_of_mem t.cp,G.p])

theorem choose (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (h : 7 ≤ deg G.E (G.exList c) c v)
    (a : 3 ≤ deg G.E (G.singleList c i) c v) :
    7 ≤ deg G.E (G.singleList c i) c v ∧
    deg G.E (G.singleList c j) c v = 0 ∧ deg G.E (G.singleList c k) c v = 0 := by
  rw [n.degrees t] at h
  have q := n.allSmall t vv
  have l := n.route t vv a
  have r := n.route t.reflect vv a
  omega

theorem pick (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (h : 7 ≤ deg G.E (G.exList c) c v) :
    7 ≤ deg G.E (G.singleList c i) c v ∨ 7 ≤ deg G.E (G.singleList c j) c v ∨
    7 ≤ deg G.E (G.singleList c k) c v := by
  have e := n.degrees t v
  have a := n.choose t vv h
  have b := n.choose t.rotate vv h
  have d := n.choose t.rotate.rotate vv h
  omega

theorem only (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (h : 7 ≤ deg G.E (G.exList c) c v)
    (a : 0 < deg G.E (G.singleList c i) c v) :
    deg G.E (G.singleList c i) c v = deg G.E (G.exList c) c v ∧
    deg G.E (G.singleList c j) c v = 0 ∧ deg G.E (G.singleList c k) c v = 0 := by
  have e := n.degrees t v
  rcases n.pick t vv h with b|b|b
  · have q := n.choose t vv h (by omega); omega
  · have q := n.choose t.rotate vv h (by omega); omega
  have q := n.choose t.rotate.rotate vv h (by omega); omega

theorem asg (n : G.Seven c) (t : G.Triple c i j k) (h : v ∈ G.assigned c i) :
    7 ≤ deg G.E (G.singleList c i) c v ∧ deg G.E (G.singleList c j) c v = 0 ∧
      deg G.E (G.singleList c k) c v = 0 := by
  obtain ⟨p,s⟩ := mem_around.mp h
  obtain ⟨vv,u⟩ := n.soloMem.mp p
  have a := n.near v vv u
  have b := n.only t vv a s
  omega

theorem existsFirst (n : G.Seven c) : ∃ i j k, G.Triple c i j k ∧ G.serves c i := by
  obtain ⟨v,vv,s⟩ := n.has
  obtain ⟨i,j,k,t⟩ := G.takeThree n.cp
  have p := n.soloMem.mpr ⟨vv,s⟩
  rcases n.pick t vv (n.near v vv s) with h|h|h
  · exact ⟨i,j,k,t,v,mem_around.mpr ⟨p,by omega⟩⟩
  · exact ⟨j,k,i,t.rotate,v,mem_around.mpr ⟨p,by omega⟩⟩
  exact ⟨k,i,j,t.rotate.rotate,v,mem_around.mpr ⟨p,by omega⟩⟩
theorem witness (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i) :
    ∃ L : List Nat, L.Nodup ∧ L ⊆ G.singleList c i ∧ 7 ≤ L.length ∧ Clean G.E L c := by
  obtain ⟨v,h⟩ := w
  exact ⟨hit G.E c v (G.singleList c i),List.filter_sublist.nodup (G.singleN c i),
    List.filter_sublist.subset,by rw [hit_len];exact (n.asg t h).1,
    hitFree (G.soloV c (mem_around.mp h).1) (G.singleV c i)⟩

theorem sends (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (a : v ∈ G.singleList c j) : 2 ≤ deg G.E (G.singleList c i) c v := by
  obtain ⟨L,nd,sub,len,cl⟩ := n.witness t w
  have l := (t.singleLinks n.buf n.hi).flip G.good (G.singleV c i) (G.singleV c j)
  have b := cleanReach t.cp t.kp nd (sub.trans (G.singleV c i)) cl (G.singleV c j a)
    (fun x h => l v a x (sub h))
  have h := subsetSum nd sub (bit G.E c v)
  change deg G.E L c v ≤ deg G.E (G.singleList c i) c v at h
  omega

theorem notSent (_n : G.Seven c) (_t : G.Triple c i j k) (w : ¬G.serves c i)
    (a : v ∈ G.singleList c i) : deg G.E (G.soloSet c) c v = 0 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,h,nu,e⟩ := deg_pos (Nat.pos_of_ne_zero ne)
  exact w ⟨u,link G.good (G.singleV c i a) (G.soloV c h) nu e a h⟩

theorem entire (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (b : ¬G.serves c j) (a : v ∈ G.singleList c j) :
    G.N v c ⊆ G.singleList c i := by
  have vv := G.singleV c j a
  have z := n.notSent t.rotate b a
  have e : G.d v c = deg G.E (G.soloSet c) c v + deg G.E (G.singleList c i) c v +
      deg G.E (G.singleList c j) c v + deg G.E (G.singleList c k) c v := n.parts t (bit G.E c v)
  have ex := n.degrees t v
  have h : 15 ≤ G.d v c := n.hi v vv
  have r := n.only t vv (by omega) (by have := n.sends t w a;omega)
  have sz := degree_list G.good c v vv
  intro x hx
  apply Classical.byContradiction
  intro miss
  have s : (hit G.E c v (G.singleList c i)).length ≤ ((G.N v c).erase x).length := by
    apply card_subset (List.filter_sublist.nodup (G.singleN c i))
    intro y hy
    have ne : y ≠ x := fun eq => miss (eq ▸ (mem_hit.mp hy).1)
    exact (List.mem_erase_of_ne ne).mpr (hitToN (G.singleV c i) hy)
  rw [hit_len,List.length_erase_of_mem hx] at s
  change G.d v c = (G.N v c).length at sz
  omega

theorem witnessesToward (n : G.Seven c) (ip : i ∈ G.P.erase c)
    (vv : v ∈ G.V) (xv : x ∈ G.V) (vx : v ≠ x) (e : G.E v x = i) :
    2 ≤ deg G.E (G.N x c) i v := by
  have ne : c ≠ i := fun q => G.good.colors.not_mem_erase (q.symm ▸ ip)
  have s := starLower G.good G.p vv (List.mem_of_mem_erase ip) n.cp ne
    ((nbr_mem G.good).mpr ⟨xv,Ne.symm vx,e⟩)
  have d := (n.lowDegrees vv ip).1
  rw [Charge.interchange G.good xv vv]
  change G.d v i ≤ deg G.E (G.N v i) c x + 11 at s
  change 2 ≤ deg G.E (G.N v i) c x
  omega

theorem thirdGone (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (b : ¬G.serves c j) (a : v ∈ G.singleList c j) (u : x ∈ G.singleList c k) : False := by
  have f := n.entire t w b a
  obtain ⟨ne,h|h⟩ := t.rotate.singleLinks n.buf n.hi v a x u
  · exact t.reflect.distinct (f ((nbr_mem G.good).mpr ⟨G.singleV c k u,Ne.symm ne,h⟩))
      (by exact u) rfl
  have xv := G.singleV c k u
  have vv := G.singleV c j a
  have z := n.witnessesToward t.ip xv vv (Ne.symm ne) ((G.good.symm x xv v vv).trans h)
  obtain ⟨y,hy,_,ey⟩ := deg_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) z)
  rcases (t.rotate.rotate.singleLinks n.buf n.hi x u y (f hy)).2 with d|d
  · exact t.ci (d.symm.trans ey)
  exact t.ij (ey.symm.trans d)

theorem avoid (n : G.Seven c) (t : G.Triple c i j k) (s : v ∈ G.assigned c i)
    (a : w ∈ G.singleList c j) : v ≠ w ∧ G.E v w ≠ c := by
  have z := G.separateP (G.assignedSub c i s) a
  exact ⟨z,fun e => zeroBit (n.asg t s).2.1 a z e⟩

theorem incoming (_n : G.Seven c) (_t : G.Triple c i j k) (a : v ∈ G.singleList c i) :
    hit G.E c v (G.soloSet c) ⊆ G.assigned c i := by
  intro x h
  obtain ⟨s,ne,e⟩ := mem_hit.mp h
  exact link G.good (G.singleV c i a) (G.soloV c s) ne e a s

theorem localCap (n : G.Seven c) (t : G.Triple c i j k)
    (a : v ∈ G.singleList c i) :
    deg G.E (G.soloSet c) c v + deg G.E (G.singleList c i) c v ≤ 14 := by
  let S := hit G.E c v (G.soloSet c)
  let T := hit G.E c v (G.singleList c i)
  have sn : S.Nodup := List.filter_sublist.nodup (G.soloN c)
  have tn : T.Nodup := List.filter_sublist.nodup (G.singleN c i)
  have st : ∀ x ∈ S, ∀ y ∈ T, x ≠ y := fun _ h _ u => G.separateP (mem_hit.mp h).1 (mem_hit.mp u).1
  have sub : S ++ T ⊆ G.N v c := by
    intro x h
    exact (List.mem_append.mp h).elim (fun z => hitToN (G.soloV c) z) (fun z => hitToN (G.singleV c i) z)
  have vv := G.singleV c i a
  have ip := List.mem_of_mem_erase t.ip
  have d := (G.secondProfile t.cp ip t.ci n.hi n.no (n.off i ip t.ci) vv (n.fromGroup a)).1
  apply Nat.le_of_not_gt
  intro big
  apply G.mixedSideNot n.mixed t.cp ip t.ci n.hi vv d (S++T)
    (List.nodup_append.mpr ⟨sn,tn,st⟩) sub
  · rw [List.length_append]
    unfold S T
    rw [hit_len,hit_len]
    exact big
  intro z h
  rcases List.mem_append.mp h with h|h
  · exact Or.inl ⟨c,n.cp,(n.soloMem.mp (mem_hit.mp h).1).2⟩
  exact Or.inr (n.fromGroup (mem_hit.mp h).1)

theorem sizes (n : G.Seven c) (t : G.Triple c i j k) (d : G.singleList c k = []) :
    (G.soloSet c).length + (G.singleList c i).length + (G.singleList c j).length = 59 := by
  have q := n.parts t (fun _ => 1)
  simp only [total_const,Nat.mul_one,G.n,d,List.length_nil,Nat.add_zero] at q
  exact q.symm

theorem flow (n : G.Seven c) (t : G.Triple c i j k) (d : G.singleList c k = []) :
    (G.soloSet c).length * 7 ≤ total (G.singleList c i) (deg G.E (G.soloSet c) c) +
      total (G.singleList c j) (deg G.E (G.soloSet c) c) := by
  rw [cross_sum G.good (G.singleV c i) (G.soloV c),
      cross_sum G.good (G.singleV c j) (G.soloV c),← total_add,← total_const]
  apply total_le
  intro v h
  have z := n.near v (G.soloV c h) (n.soloMem.mp h).2
  rw [n.degrees t,d] at z
  simpa [deg] using z

theorem boundedByOther (n : G.Seven c) (t : G.Triple c i j k)
    (cl : Clean G.E (G.singleList c j) c) (a : v ∈ G.singleList c i) :
    deg G.E (G.soloSet c) c v + (G.singleList c j).length ≤ 16 := by
  rw [← hit_len]
  exact twoCleanCap n.cp (List.filter_sublist.nodup (G.soloN c))
    (List.filter_sublist.subset.trans (G.soloV c))
    (G.singleN c j) (G.singleV c j)
    (hitFree (G.singleV c i a) (G.soloV c)) cl
    (fun _ h _ b => n.avoid t (n.incoming t a h) b)

theorem notLarge (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (d : G.singleList c k = []) (a : 11 ≤ (G.singleList c i).length)
    (b : 11 ≤ (G.singleList c j).length) : False := by
  have l := t.singleLinks n.buf n.hi
  have cut : Cut G.E G.V G.P (G.singleList c i) (G.singleList c j) c k :=
    ⟨G.good,G.p,n.cp,List.mem_of_mem_erase t.kp,t.rotate.rotate.ci,
      fun _ h => G.singleV c i h,fun _ h => G.singleV c j h,G.singleN c i,G.singleN c j,
      a,b,fun x h y e => (l x h y e).1,fun x h y e => (l x h y e).2⟩
  have u := TwoAcross.sizes cut
  rcases omitted cut with h|h
  · have p := n.flow t d
    have count := n.sizes t d
    have xi := total_le (L:=G.singleList c i) (f:=deg G.E (G.soloSet c) c)
      (g:=fun _ => 5) (fun v av => by have := n.boundedByOther t h.2 av;omega)
    have xj := total_le (L:=G.singleList c j) (f:=deg G.E (G.soloSet c) c)
      (g:=fun _ => 5) (fun v av => by have := n.boundedByOther t.rotate.reflect h.1 av;omega)
    rw [total_const] at xi xj
    omega
  obtain ⟨L,nd,sub,h8,cl⟩ := n.witness t w
  have q := small G.good G.p n.cp (List.mem_of_mem_erase t.kp) t.rotate.rotate.ci nd
    (fun _ q => G.singleV c i (sub q)) cl (fun a ha b hb => h.1 a (sub ha) b (sub hb))
  omega

theorem towardTwo (n : G.Seven c) (t : G.Triple c i j k)
    (a : G.serves c i) (b : G.serves c j) (u : x ∈ G.singleList c k) :
    deg G.E (G.singleList c i) c x = 2 := by
  have r := n.sends t.reflect a u
  have s := n.sends t.rotate b u
  have h := n.route t (G.singleV c k u)
  omega

theorem allInWitness (n : G.Seven c) (t : G.Triple c i j k)
    (a : G.serves c i) (b : G.serves c j) (d : G.serves c k) :
    Clean G.E (G.singleList c i) c := by
  obtain ⟨L,nd,sub,len,cl⟩ := n.witness t a
  have allIn : G.singleList c i ⊆ L := by
    intro z hz
    apply Classical.byContradiction
    intro miss
    have seen := n.sends t.rotate.reflect b hz
    obtain ⟨u,hu,ne,e⟩ := deg_pos (by omega : 0 < deg G.E (G.singleList c j) c z)
    have pair := n.towardTwo t.reflect a d hu
    have l := (t.singleLinks n.buf n.hi).flip G.good (G.singleV c i) (G.singleV c j)
    have r := cleanReach t.cp t.kp nd (sub.trans (G.singleV c i)) cl
      (G.singleV c j hu) (fun x h => l u hu x (sub h))
    have small : L ⊆ (G.singleList c i).erase z := by
      intro x hx
      exact (List.mem_erase_of_ne (by intro f; exact miss (f ▸ hx))).mpr (sub hx)
    have s := subsetSum nd small (bit G.E c u)
    change total (G.singleList c i) (bit G.E c u) = 2 at pair
    have ed := (G.good.symm u (G.singleV c j hu) z (G.singleV c i hz)).trans e
    have edge : bit G.E c u z = 1 := by simp [bit,Ne.symm ne,ed]
    rw [total_erase hz,edge] at pair
    unfold deg at r
    omega
  exact fun v hv w hw => cl v (allIn hv) w (allIn hw)

theorem notThree (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (a : v ∈ G.singleList c j) (u : x ∈ G.singleList c k) : False := by
  by_cases b : G.serves c j
  · by_cases d : G.serves c k
    · have cl := n.allInWitness t w b d
      have cj := n.allInWitness t.rotate b d w
      obtain ⟨p,hp⟩ := w
      obtain ⟨z,hz,_,_⟩ := deg_pos (mem_around.mp hp).2
      have low := n.towardTwo t.rotate b d hz
      have other := n.towardTwo t.rotate.rotate.reflect d b hz
      have count := n.boundedByOther t cj hz
      obtain ⟨q,hq⟩ := b
      have many := Nat.le_trans (n.asg t.rotate hq).1 (degCard (G:=G) (i:=c) (v:=q) _)
      have no : deg G.E (G.singleList c i) c z = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        obtain ⟨y,hy,r,e⟩ := deg_pos h
        exact cl z hz y hy r e
      have e : G.d z c = deg G.E (G.soloSet c) c z + deg G.E (G.singleList c i) c z +
        deg G.E (G.singleList c j) c z + deg G.E (G.singleList c k) c z := n.parts t (bit G.E c z)
      have hi : 15 ≤ G.d z c := n.hi z (G.singleV c i hz)
      omega
    exact n.thirdGone t.reflect w d u a
  exact n.thirdGone t w b a u
theorem otherPresent (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i) :
    G.singleList c j ≠ [] ∨ G.singleList c k ≠ [] := by
  obtain ⟨p,hp⟩ := w
  obtain ⟨x,h,_,_⟩ := deg_pos (mem_around.mp hp).2
  have l := n.localCap t h
  have hi : 15 ≤ G.d x c := n.hi x (G.singleV c i h)
  have e : G.d x c = deg G.E (G.soloSet c) c x + deg G.E (G.singleList c i) c x +
      deg G.E (G.singleList c j) c x + deg G.E (G.singleList c k) c x := n.parts t (bit G.E c x)
  by_cases a : G.singleList c j = []
  · refine Or.inr ?_
    intro b
    rw [a,b,show deg G.E [] c x=0 from rfl] at e
    omega
  exact Or.inl a

theorem twoGroups (n : G.Seven c) :
    ∃ i j k, G.Triple c i j k ∧ G.serves c i ∧ G.singleList c j ≠ [] ∧ G.singleList c k = [] := by
  obtain ⟨i,j,k,t,w⟩ := n.existsFirst
  have clear {u v} (z : G.Triple c i u v) (b : G.singleList c u ≠ []) : G.singleList c v = [] := by
    obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil _ b
    apply Classical.byContradiction
    intro e
    obtain ⟨y,a⟩ := List.exists_mem_of_ne_nil _ e
    exact n.notThree z w h a
  rcases n.otherPresent t w with d|d
  · exact ⟨i,j,k,t,w,d,clear t d⟩
  exact ⟨i,k,j,t.reflect,w,d,clear t.reflect d⟩
end Seven
end Schur.F59
end

/- SevenTwo -/
section
namespace Schur.F59.Seven
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y p q : Nat}

theorem smallAssigned (n : G.Seven c) (t : G.Triple c i j k) (a : G.serves c i)
    (l : (G.singleList c j).length ≤ 10) : (G.assigned c j).length ≤ 9 := by
  have cl : Clean G.E (G.assigned c j) c := by
    intro p hp q hq ne e
    let A := G.singleList c j
    have av := G.singleV c j
    have pv := G.assignedV c j hp
    have qv := G.assignedV c j hq
    have d : ∀ x ∈ hit G.E c p A, ∀ y ∈ hit G.E c q A, x ≠ y := by
      intro x hx y hy u
      subst y
      obtain ⟨xa,xp,ex⟩ := mem_hit.mp hx
      obtain ⟨_,xq,ey⟩ := mem_hit.mp hy
      exact G.good.triangle p pv q qv x (av xa) ne xp xq
        (e.trans ex.symm) (ey.trans e.symm)
    have len := lengthSum (List.filter_sublist.nodup (G.singleN c j))
      (List.filter_sublist.nodup (G.singleN c j))
      (show hit G.E c p A ⊆ A from List.filter_sublist.subset)
      (show hit G.E c q A ⊆ A from List.filter_sublist.subset) d
    change (hit G.E c p A).length + (hit G.E c q A).length ≤ A.length at len
    unfold A at len
    rw [hit_len,hit_len] at len
    have x := (n.asg t.rotate hp).1
    have y := (n.asg t.rotate hq).1
    omega
  obtain ⟨L,nd,sub,len,h⟩ := n.witness t a
  have e := twoCleanCap n.cp (G.assignedNd c j) (G.assignedV c j) nd
    (sub.trans (G.singleV c i)) cl h (fun _ h _ r => n.avoid t.rotate.reflect h (sub r))
  omega

theorem smallClean (n : G.Seven c) (t : G.Triple c i j k) (a : G.serves c i)
    (d : G.singleList c k = []) (l : (G.singleList c j).length ≤ 10) :
    Clean G.E (G.singleList c j) c := by
  intro v hv w hw ne e
  have z := n.smallAssigned t a l

  have lower {p q : Nat} (ph : p ∈ G.singleList c j) (qh : q ∈ G.singleList c j)
      (neq : p ≠ q) (edge : G.E p q = c) : 9 ≤ deg G.E (G.soloSet c) c p := by
    have pos : 0 < deg G.E (G.singleList c j) c p := by
      rw [← hit_len,List.length_pos_iff_exists_mem]
      exact ⟨q,mem_hit.mpr ⟨qh,neq,edge⟩⟩
    have pv := G.singleV c j ph
    have hi : 15 ≤ G.d p c := n.hi p pv
    have f : G.d p c = deg G.E (G.soloSet c) c p + deg G.E (G.singleList c i) c p +
        deg G.E (G.singleList c j) c p + deg G.E (G.singleList c k) c p := n.parts t (bit G.E c p)
    rw [d, show deg G.E [] c p = 0 from rfl] at f
    have two := n.sends t a ph
    by_cases big : 3 ≤ deg G.E (G.singleList c i) c p
    · have := n.route t pv big pos;omega
    have := n.route t.rotate.reflect pv
    omega
  have u := lower hv hw ne e
  have r := lower hw hv (Ne.symm ne) ((G.good.symm _ (G.singleV c j hw) _ (G.singleV c j hv)).trans e)
  have dis : ∀ x ∈ hit G.E c v (G.soloSet c), ∀ y ∈ hit G.E c w (G.soloSet c), x ≠ y := by
    intro x hx y hy h
    subst y
    obtain ⟨sx,vx,b⟩ := mem_hit.mp hx
    obtain ⟨_,wx,k⟩ := mem_hit.mp hy
    exact G.good.triangle _ (G.singleV c j hv) _ (G.singleV c j hw) _ (G.soloV c sx)
      ne vx wx (e.trans b.symm) (k.trans e.symm)
  have len := lengthSum (List.filter_sublist.nodup (G.soloN c))
    (List.filter_sublist.nodup (G.soloN c)) (n.incoming t.rotate hv) (n.incoming t.rotate hw) dis
  change (hit G.E c v (G.soloSet c)).length + (hit G.E c w (G.soloSet c)).length ≤ _ at len
  rw [hit_len,hit_len] at len
  omega

theorem edgeFromSmall (n : G.Seven c) (t : G.Triple c i j k)
    (cl : Clean G.E (G.singleList c j) c) (l : 7 ≤ (G.singleList c j).length)
    (h : v ∈ G.singleList c j) :
    ∃ w ∈ G.singleList c j, v ≠ w ∧ (G.E v w = i ∨ G.E v w = j) := by
  apply Classical.byContradiction
  intro no
  have u := trim G.good (G.singleN c j) (fun _ b => G.singleV c j b) cl
  have cap := (Charge.threeDegree u (by rw [List.length_erase_of_mem n.cp,G.p]) t.kp h).1
  have many : total (G.singleList c j) (fun _ => 1) ≤
      deg G.E (G.singleList c j) k v + 1 := by
    rw [total_erase h,deg,total_erase h]
    have r : total ((G.singleList c j).erase v) (fun _ => 1) ≤
        total ((G.singleList c j).erase v) (bit G.E k v) := by
      apply total_le
      intro w hw
      have ne : v ≠ w := fun e => (G.singleN c j).not_mem_erase (e.symm ▸ hw)
      have a := List.mem_of_mem_erase hw
      have e : G.E v w = k := by
        rcases t.covers _ (G.good.uses _ (G.singleV c j h) _ (G.singleV c j a) ne) with e|e|e|e
        · exact (cl _ h _ a ne e).elim
        · exact (no ⟨w,a,ne,Or.inl e⟩).elim
        · exact (no ⟨w,a,ne,Or.inr e⟩).elim
        exact e
      simp [bit,ne,e]
    omega
  rw [total_const,Nat.mul_one] at many
  omega

theorem edgeMisses (n : G.Seven c) (t : G.Triple c i j k)
    (cl : Clean G.E (G.singleList c j) c) (d : G.singleList c k = [])
    (h : v ∈ G.singleList c j) (hw : w ∈ G.singleList c j) (ne : v ≠ w)
    (e : G.E v w = i ∨ G.E v w = j) :
    deg G.E (G.assigned c j) c v + G.d v (G.E v w) ≤ (G.assigned c j).length + 11 := by
  have vv := G.singleV c j h
  have wv := G.singleV c j hw
  have ep : G.E v w ∈ G.P.erase c := e.elim (fun p => p.symm ▸ t.ip) (fun p => p.symm ▸ t.jp)
  have dif : c ≠ G.E v w := fun q => G.good.colors.not_mem_erase (q.symm ▸ ep)
  have z : G.d v (G.E v w) ≤ deg G.E (G.N w c) (G.E v w) v + 11 := by
    rw [Charge.interchange G.good wv vv]
    exact starLower G.good G.p vv (List.mem_of_mem_erase ep) n.cp dif
      ((nbr_mem G.good).mpr ⟨wv,Ne.symm ne,rfl⟩)
  let U := hit G.E (G.E v w) v (G.N w c)
  have un : U.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (G.good.vertices.erase w))
  have us : U ⊆ G.assigned c j := by
    intro x hx
    obtain ⟨xw,_,ex⟩ := mem_hit.mp hx
    obtain ⟨xv,nw,ew⟩ := (nbr_mem G.good).mp xw
    apply n.incoming t.rotate hw
    apply mem_hit.mpr
    refine ⟨n.soloMem.mpr ⟨xv,?_⟩,Ne.symm nw,ew⟩
    apply G.zeroExc n.cp xv
    have z := n.noMore xv
    rw [t.scores] at z
    have h0 := G.flagCap x i
    have hj := G.flagCap x j
    have hk := G.flagCap x k
    have i0 : G.flag x i ≠ 1 := by
      intro a
      have b : x ∈ G.singleList c i := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
      have r := (t.singleLinks n.buf n.hi x b v h).2
      rw [G.good.symm x xv v vv,ex] at r
      have := t.ci
      have := t.rotate.ci
      have := t.ik
      have := t.jk
      omega
    have j0 : G.flag x j ≠ 1 := by
      intro a
      exact cl w hw x (G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩) (Ne.symm nw) ew
    have k0 : G.flag x k ≠ 1 := by
      intro a
      have b : x ∈ G.singleList c k := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
      rw [d] at b
      contradiction
    unfold exc;rw [t.scores];omega
  have dis : ∀ x ∈ hit G.E c v (G.assigned c j), ∀ y ∈ U, x ≠ y := by
    intro x hx y hy eq
    subst y
    exact cl v h w hw ne ((mem_hit.mp hy).2.2.symm.trans (mem_hit.mp hx).2.2)
  have r := lengthSum (List.filter_sublist.nodup (G.assignedNd c j)) un
    List.filter_sublist.subset us dis
  change (hit G.E c v (G.assigned c j)).length + U.length ≤ (G.assigned c j).length at r
  unfold U at r
  rw [hit_len,hit_len] at r
  omega

theorem notSmall (n : G.Seven c) (t : G.Triple c i j k)
    (a : G.serves c i) (b : G.serves c j) (d : G.singleList c k = [])
    (l : (G.singleList c j).length ≤ 10) : False := by
  obtain ⟨p,hp⟩ := b
  have u := (n.asg t.rotate hp).1
  have m := degCard (G:=G) (i:=c) (v:=p) (G.singleList c j)
  have len := Nat.le_trans u m
  have cl := n.smallClean t a d l
  have cap := n.smallAssigned t a l

  let J := G.singleList c j
  let small (v : Nat) := decide (deg G.E J j v = 0)
  have clean : Clean G.E (J.filter small) j := by
    intro v hv w hw ne e
    have q : deg G.E J j v = 0 := of_decide_eq_true (List.mem_filter.mp hv).2
    exact zeroBit q (List.mem_filter.mp hw).1 ne e
  have few : (J.filter small).length ≤ 5 :=
    TwoAcross.small G.good G.p n.cp (List.mem_of_mem_erase t.jp) t.rotate.ci
      (List.filter_sublist.nodup (G.singleN c j))
      (fun _ h => G.singleV c j (List.mem_filter.mp h).1)
      (fun v hv w hw => cl v (List.mem_filter.mp hv).1 w (List.mem_filter.mp hw).1) clean
  have high : total J (fun v => deg G.E (G.assigned c j) c v + 4) ≤
      total J (fun v => (G.assigned c j).length + if small v then 2 else 0) := by
    apply total_le
    intro v h
    split
    · obtain ⟨w,hw,ne,e⟩ := n.edgeFromSmall t cl len h
      have ub := n.edgeMisses t cl d h hw ne e
      have q : G.E v w ∈ G.P.erase c := e.elim (fun h => h.symm ▸ t.ip) (fun h => h.symm ▸ t.jp)
      have := (n.lowDegrees (G.singleV c j h) q).1
      omega
    next he =>
      have pos : 0 < deg G.E J j v := Nat.pos_of_ne_zero (by simpa [small] using he)
      obtain ⟨w,hw,ne,e⟩ := deg_pos pos
      have ub := n.edgeMisses t cl d h hw ne (.inr e)
      rw [e] at ub
      have hi : 15 ≤ G.d v j := n.fromGroup h
      omega
  have low := total_le (L:=G.assigned c j)
    (f:=fun _ => 7) (g:=deg G.E (G.singleList c j) c) (fun _ h => (n.asg t.rotate h).1)
  have bonus := filteredTotal J small (fun _ => 2)
  rw [total_add,total_add,←bonus,total_const,total_const,total_const] at high
  unfold J at high few
  rw [cross_sum G.good (G.singleV c j) (G.assignedV c j)] at high
  rw [total_const] at low
  have bnd := Nat.mul_le_mul_left ((G.singleList c j).length - 7) cap
  rw [Nat.sub_mul,Nat.sub_mul] at bnd
  omega

theorem onlyFirst (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (d : G.singleList c k = []) : ¬G.serves c j := by
  intro b
  by_cases small : (G.singleList c j).length ≤ 10
  · exact n.notSmall t w b d small
  by_cases smallI : (G.singleList c i).length ≤ 10
  · exact n.notSmall t.rotate.reflect b w d smallI
  exact n.notLarge t w d (by omega) (by omega)
end Schur.F59.Seven
end

/- SevenEnd -/
section
namespace Schur.F59
open Price Reach DoubleHit TwoAcross SevenWeight
variable {G : F59} {c i j k v w x y z p q : Nat} {L : List Nat}
namespace Seven

structure Last (G : F59) (c i j k : Nat) : Prop extends G.Seven c where
  t : G.Triple c i j k
  aim : G.serves c i
  ext : G.singleList c j ≠ []
  empty : G.singleList c k = []
namespace Last

theorem unused (n : Last G c i j k) : ¬G.serves c j :=
  n.onlyFirst n.t n.aim n.empty
theorem allA (n : Last G c i j k) (h : v ∈ G.singleList c j) :
    G.N v c ⊆ G.singleList c i := n.entire n.t n.aim n.unused h
theorem otherEdge (n : Last G c i j k) (h : v ∈ G.singleList c j)
    (u : w ∈ G.singleList c j) (d : v ≠ w) : G.E v w = k := by
  have t := n.t
  have vv := G.singleV c j h
  have wv := G.singleV c j u
  by_cases e : G.E v w = c
  · exact (t.distinct (n.allA h ((nbr_mem G.good).mpr ⟨wv,Ne.symm d,e⟩)) u rfl).elim
  have pos : G.E v w ∈ G.P.erase c := (List.mem_erase_of_ne e).mpr (G.good.uses v vv w wv d)
  have a := n.witnessesToward pos vv wv d rfl
  obtain ⟨x,hx,_,ex⟩ := deg_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) a)
  have l := (t.singleLinks n.buf n.hi).flip G.good (G.singleV c i) (G.singleV c j)
  have b := (l v h x (n.allA u hx)).2
  rw [ex] at b
  exact b.resolve_left e

theorem tiny (n : Last G c i j k) : (G.singleList c j).length ≤ 2 :=
  oneColourTwo (k:=k) G.good (G.singleN c j) (G.singleV c j) (fun _ h _ u => n.otherEdge h u)

theorem leaves (n : Last G c i j k) (a : v ∈ G.singleList c i) :
    0 < deg G.E (G.singleList c j) c v := by
  have all : G.d v c = deg G.E (G.soloSet c) c v + deg G.E (G.singleList c i) c v +
      deg G.E (G.singleList c j) c v + deg G.E (G.singleList c k) c v := n.parts n.t (bit G.E c v)
  rw [n.empty,show deg G.E [] c v = 0 from rfl] at all
  have cap := n.localCap n.t a
  have hi : 15 ≤ G.d v c := n.hi v (G.singleV c i a)
  omega

theorem soleOther (n : Last G c i j k) (h : v ∈ G.singleList c j)
    (a : x ∈ G.singleList c i) (e : G.E v x = k) :
    ∃ u ∈ (G.singleList c j).erase v, x ≠ u ∧ G.E x u = c := by
  obtain ⟨u,hu,ne,d⟩ := deg_pos (n.leaves a)
  have q : u ≠ v := by
    intro eq
    subst u
    exact n.t.rotate.rotate.ci (d.symm.trans
      ((G.good.symm x (G.singleV c i a) v (G.singleV c j h)).trans e))
  exact ⟨u,(List.mem_erase_of_ne q).mpr hu,ne,d⟩

theorem misses (n : Last G c i j k) (h : v ∈ G.singleList c j) :
    Clean G.E (hit G.E k v (G.singleList c i)) c := by
  intro x hx y hy ne e
  obtain ⟨ax,_,ex⟩ := mem_hit.mp hx
  obtain ⟨ay,_,ey⟩ := mem_hit.mp hy
  obtain ⟨u,hu,xu,eu⟩ := n.soleOther h ax ex
  obtain ⟨w,hw,yw,ew⟩ := n.soleOther h ay ey
  have l : ((G.singleList c j).erase v).length ≤ 1 := by
    have t := n.tiny
    rw [List.length_erase_of_mem h];omega
  have eq : u = w := by
    apply Classical.byContradiction
    intro d
    have pos : 0 < (((G.singleList c j).erase v).erase u).length := List.length_pos_iff_exists_mem.mpr
      ⟨w,(List.mem_erase_of_ne (Ne.symm d)).mpr hw⟩
    rw [List.length_erase_of_mem hu] at pos
    omega
  subst w
  exact G.good.triangle x (G.singleV c i ax) y (G.singleV c i ay)
    u (G.singleV c j (List.mem_of_mem_erase hu)) ne xu yw (e.trans eu.symm) (ew.trans e.symm)

theorem sizeCap (n : Last G c i j k) (h : v ∈ G.singleList c j) :
    (G.singleList c i).length ≤ 21 := by
  have l := (n.t.singleLinks n.buf n.hi).flip G.good (G.singleV c i) (G.singleV c j)
  have vv := G.singleV c j h
  have u := small G.good G.p n.cp (List.mem_of_mem_erase n.t.kp) n.t.rotate.rotate.ci
    (show (hit G.E k v (G.singleList c i)).Nodup from List.filter_sublist.nodup (G.singleN c i))
    (fun _ q => G.singleV c i (mem_hit.mp q).1) (n.misses h) (hitFree vv (G.singleV c i))
  rw [hit_len] at u
  have q : total (G.singleList c i) (fun _ => 1) ≤
      deg G.E (G.singleList c i) c v + deg G.E (G.singleList c i) k v := by
    unfold deg;rw [← total_add]
    apply total_le
    intro x hx
    obtain ⟨d,e|e⟩ := l v h x hx <;> simp [bit,d,e]
  rw [total_const,Nat.mul_one] at q
  have cap := G.cap vv n.cp
  have a := subsetSum (G.singleN c i) (G.singleV c i) (bit G.E c v)
  change deg G.E (G.singleList c i) c v ≤ G.d v c at a
  have e : G.d v c = (G.N v c).length := degree_list G.good c v vv
  omega

theorem pure (n : Last G c i j k) (h : v ∈ G.singleList c j) :
    G.N v j ⊆ G.soloSet c := by
  intro x hx
  have t := n.t
  have vv := G.singleV c j h
  obtain ⟨xv,ne,e⟩ := (nbr_mem G.good).mp hx
  refine n.soloMem.mpr ⟨xv,G.zeroExc n.cp xv ?_⟩
  have z := n.noMore xv
  rw [t.scores] at z
  have hi := G.flagCap x i
  have hj := G.flagCap x j
  have hk := G.flagCap x k
  have i0 : G.flag x i ≠ 1 := by
    intro a
    have b : x ∈ G.singleList c i := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
    have r := (t.singleLinks n.buf n.hi x b v h).2
    rw [G.good.symm x xv v vv,e] at r
    exact t.jk (r.resolve_left (Ne.symm t.rotate.ci))
  have j0 : G.flag x j ≠ 1 := by
    intro a
    have b : x ∈ G.singleList c j := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
    exact t.jk (e.symm.trans (n.otherEdge h b (Ne.symm ne)))
  have k0 : G.flag x k ≠ 1 := by
    intro a
    have b : x ∈ G.singleList c k := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
    rw [n.empty] at b
    contradiction
  unfold exc;rw [t.scores];omega

theorem forced (n : Last G c i j k) (h : y ∈ G.soloSet c) :
    7 ≤ deg G.E (G.singleList c i) c y := by
  obtain ⟨yv,py⟩ := n.soloMem.mp h
  have a := n.near y yv py
  rw [n.degrees n.t,n.empty,show deg G.E [] c y = 0 from rfl] at a
  have b : ¬0 < deg G.E (G.singleList c j) c y :=
    fun d => n.unused ⟨y,mem_around.mpr ⟨h,d⟩⟩
  omega
end Last

/-- A 15-vertex three-colour neighbourhood with seven incident edges of
one of its colours at each vertex requires at least 22 target vertices. -/
theorem needTwentyTwo {A Y : List Nat} (a : A ⊆ G.V) (y : Y ⊆ G.V)
    (g : Good G.E Y (G.P.erase j)) (jp : j ∈ G.P) (cp : c ∈ G.P.erase j)
    (l : Y.length = 15) (d : ∀ v ∈ Y, 7 ≤ deg G.E A c v) : 22 ≤ A.length := by
  have p : (G.P.erase j).length = 3 := by rw [List.length_erase_of_mem jp,G.p]
  let f := SevenWeight.price G.E Y c
  have tot : total Y f = 25 := by
    have u := weightSum g p l cp (List.Subset.refl Y)
    have v := Lift15.fiveMissing g p l cp
    unfold f
    omega
  have upper := total_le (L:=A) (f:=fun x => total (hit G.E c x Y) f)
    (g:=fun _ => 8) (fun _ h => weightCap g p l cp (List.filter_sublist.nodup g.vertices)
      List.filter_sublist.subset (hitFree (a h) y))
  have lower := total_le (L:=Y) (f:=fun v => 7 * f v)
    (g:=fun v => f v * deg G.E A c v)
    (fun v h => by rw [Nat.mul_comm 7];exact Nat.mul_le_mul_left _ (d v h))
  rw [total_const,bothSums G.good a y] at upper
  rw [total_mul,tot] at lower
  omega

theorem Last.impossible (n : Last G c i j k) : False := by
  obtain ⟨v,h⟩ := List.exists_mem_of_ne_nil _ n.ext
  have vv := G.singleV c j h
  have jp := List.mem_of_mem_erase n.t.jp
  have l : (G.N v j).length = 15 := by
    have a : 15 ≤ G.d v j := n.fromGroup h
    have b := G.cap vv jp
    have e : G.d v j ≠ 16 := fun q => n.off j jp n.t.rotate.ci ⟨v,vv,q⟩
    have f : G.d v j = (G.N v j).length := degree_list G.good j v vv
    omega
  have u := needTwentyTwo (G.singleV c i) ((n.pure h).trans (G.soloV c)) (G.good.neighbors vv j)
    jp ((List.mem_erase_of_ne n.t.rotate.ci).mpr n.cp) l (fun _ hy => n.forced (n.pure h hy))
  have b := n.sizeCap h
  omega

theorem impossible (n : G.Seven c) : False := by
  obtain ⟨i,j,k,t,w,a,b⟩ := n.twoGroups
  exact Last.impossible ⟨n,t,w,a,b⟩
end Seven

theorem CommonPattern.smallSix (hc : G.CommonPattern c) (buf : G.Buffered)
    (mixed : MixedSideForbidden 15) (has : ∃ v ∈ G.V, G.Solo v c) :
    ∃ v ∈ G.V, G.Solo v c ∧ deg G.E (G.exList c) c v ≤ 6 := by
  apply Classical.byContradiction
  intro no
  refine Seven.impossible (G:=G) (c:=c) ⟨hc,buf,?_,mixed,has⟩
  exact fun v hv s => Nat.lt_of_not_ge (fun le => no ⟨v,hv,s,le⟩)
end Schur.F59
end

/- SevenWindow -/
section
namespace Schur.F59
variable {G : F59} {c i r : Nat}

def ExactTwo (G : F59) : Prop :=
  ∃ c i r, G.HighBox c i r ∧
    (∃ h ∈ G.N r c, ∃ k ∈ (G.N r c).erase h,
      G.width c i r h = 4 ∧ G.width c i r k = 4 ∧
      ∀ x ∈ ((G.N r c).erase h).erase k, G.width c i r x = 5) ∧
    ∀ x ∈ G.N r c, G.OtherFourteen c x

theorem CommonPattern.balanced (h : G.CommonPattern c) (rv : r ∈ G.V)
    (s : G.Solo r c) (few : total (G.N r c) (G.exc c) ≤ 6) (one : ¬G.WideOne) :
    total (G.N r c) (G.exc c) = 6 ∧
    (∀ x ∈ G.N r c, G.fullException c x = 0 ∧ G.OtherFourteen c x) ∧
    (∀ i ∈ G.P.erase c, G.acrossI c i r = 78) := by
  have size : (G.P.erase c).length = 3 := by rw [List.length_erase_of_mem h.cp,G.p]
  have e := G.exactRectangleSum h rv s
  have top (i) (ip : i ∈ G.P.erase c) : G.acrossI c i r ≤ 78 := by
    apply Nat.le_of_not_gt
    intro a
    have b := h.box rv s ip
    have sz : (G.N r c).length = 16 := (degree_list G.good c r rv).symm.trans s.1
    have ok := fun x hx => (b.rows x hx).2
    apply one
    apply OneGap.wide
    refine ⟨c,i,r,b,RowCounts.one sz ok a,G.exc c,by omega,?_⟩
    intro x hx eq
    have xv := ((nbr_mem G.good).mp hx).1
    have solo := G.zeroExc h.cp xv eq
    have q := (oppositeDegree rv h.cp ip hx).2
    have p := (oppositeDegree rv h.cp ip hx).1
    refine ⟨by have := solo.1;omega,?_⟩
    intro j jp
    have ne : j ≠ c := fun a => G.good.colors.not_mem_erase (a ▸ jp)
    exact Nat.le_of_eq (solo.2 j (List.mem_of_mem_erase jp) ne).symm
  have cap := total_le (L:=G.P.erase c) (f:=fun i => G.acrossI c i r)
    (g:=fun _ => 78) top
  rw [total_const,size] at cap
  refine ⟨by omega,?_,?_⟩
  · intro x hx
    have a := total_erase hx (G.fullException c)
    have z : G.fullException c x = 0 := by omega
    exact ⟨z,fun _ jp => (h.lowDegrees ((nbr_mem G.good).mp hx).1 jp).2 z⟩
  intro i ip
  have q := total_le (L:=(G.P.erase c).erase i) (f:=fun j => G.acrossI c j r)
    (g:=fun _ => 78) (fun _ a => top _ (List.mem_of_mem_erase a))
  rw [total_const,List.length_erase_of_mem ip,size] at q
  rw [total_erase ip] at e
  have := top i ip
  omega

theorem regularExact (G : F59) (mixed : MixedSideForbidden 15)
    (buf : G.Buffered) (one : ¬G.WideOne) (reg : G.RegularCommon) : G.ExactTwo := by
  obtain ⟨c,cp,hi,no,off,i,_,j,jp,_,u,uv,q,_⟩ := reg
  have hc : G.CommonPattern c := ⟨cp,hi,no,off⟩
  obtain ⟨r,rv,s,le⟩ := hc.smallSix buf mixed ⟨u,uv,G.monoInCommon cp hi uv ⟨j,jp,q⟩⟩
  rw [← G.touchEx rv] at le
  obtain ⟨_,all,eq⟩ := hc.balanced rv s le one
  have size : (G.P.erase c).length = 3 := by rw [List.length_erase_of_mem cp,G.p]
  obtain ⟨k,kp⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (G.P.erase c).length)
  have b := hc.box rv s kp
  have sz : (G.N r c).length = 16 := (degree_list G.good c r rv).symm.trans s.1
  exact ⟨c,k,r,b,RowCounts.two sz (fun _ h => (b.rows _ h).2) (eq k kp),fun _ h => (all _ h).2⟩
end Schur.F59
namespace Schur
end Schur
end

/- MixedTables -/
section
namespace Schur.Join.Mixed
open Sixteen
variable {E : Edges} {V P X : List Nat} {c i j r n a b : Nat}

theorem subset (g : Good E V P) (nd : X.Nodup) (sub : X ⊆ V) : Good E X P :=
  ⟨nd,g.colors,fun _ h _ q => g.symm _ (sub h) _ (sub q),
    fun _ h _ q => g.uses _ (sub h) _ (sub q),
    fun _ h _ q _ v => g.triangle _ (sub h) _ (sub q) _ (sub v)⟩
end Schur.Join.Mixed
end

/- ClanTools -/
section
namespace Schur.Clan
open DoubleHit Dense TwoAcross Join
variable {E : Edges} {A B L P : List Nat} {x y i j l : Nat}

theorem restrictDeg (nd : B.Nodup) (sub : B ⊆ A) (i x : Nat) :
    deg E B i x ≤ deg E A i x := Price.subsetSum nd sub _

theorem joinDeg (E : Edges) (A B : List Nat) (i x : Nat) :
    deg E (A++B) i x = deg E A i x + deg E B i x := by simp [deg,total]

def rest (A B : List Nat) := A.filter fun v => !B.contains v

theorem diff (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A) : (B ++ rest A B).Perm A := by
  have d : ∀ u ∈ B, ∀ v ∈ rest A B, u ≠ v := by
    intro u h v k eq
    subst v
    simp [rest,h] at k
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
    ⟨nb,List.filter_sublist.nodup nd,d⟩) nd).mpr
  intro v
  by_cases h : v ∈ B
  · simp [h,sub h]
  simp [h]

theorem pieces (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A) (f : Nat → Nat) :
    total B f + total (rest A B) f = total A f := by
  simpa only [total,List.map_append,List.sum_append] using ((diff nd nb sub).map f).sum_nat

theorem restLen (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A) :
    B.length + (rest A B).length = A.length := by
  simpa only [List.length_append] using (diff nd nb sub).length_eq

theorem restDeg (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A) (i x : Nat) :
    deg E B i x + deg E (rest A B) i x = deg E A i x := pieces nd nb sub _

@[simp] theorem inRest : x ∈ rest A B ↔ x ∈ A ∧ x ∉ B := by simp [rest]

theorem bounded {f : Nat → Nat} {b} (h : ∀ x ∈ L, f x ≤ b) : total L f ≤ L.length * b := by
  rw [← total_const]
  exact total_le h

theorem fixed {f : Nat → Nat} {b} (h : ∀ x ∈ L, f x = b) : total L f = L.length * b := by
  rw [← total_const]
  exact total_eq h

theorem constant {f : Nat → Nat} {b} (h : ∀ x ∈ L, f x ≤ b) (m : L.length * b ≤ total L f)
    (hx : x ∈ L) : f x = b := by
  have l := bounded (L:=L.erase x) (fun y hy => h y (List.mem_of_mem_erase hy))
  rw [List.length_erase_of_mem hx] at l
  rw [total_erase hx] at m
  have e : L.length * b = (L.length-1)*b + b := by
    have z := List.length_pos_of_mem hx
    rw [← Nat.succ_mul,show (L.length-1).succ=L.length by omega]
  have := h x hx
  omega

theorem cleanZero (c : Clean E L i) (hx : x ∈ L) : deg E L i x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨y,hy,ne,e⟩ := Reach.deg_pos h
  exact c x hx y hy ne e

theorem crossed (g : Good E A [i,j,l]) (b : B ⊆ A) (hx : x ∈ A) (out : x ∉ B) :
    deg E B i x + deg E B j x + deg E B l x = B.length := by
  have nd := g.colors
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
    and_true,not_or,not_false_eq_true] at nd
  have e : total B (fun z => bit E i x z + bit E j x z + bit E l x z) = total B (fun _ => 1) := by
    apply total_eq
    intro z hz
    have ne : x≠z := by intro d;exact out (d.symm ▸ hz)
    have h := g.uses x hx _ (b hz) ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> simp [bit,ne,h,nd.1.1,nd.1.2,nd.2,Ne.symm nd.1.1,
      Ne.symm nd.1.2,Ne.symm nd.2]
  simpa only [total_add,total_const,Nat.mul_one,deg] using e

theorem twoDeg (g : Good E B [i,j]) (hx : x ∈ B) : deg E B i x ≤ 2 := by
  rw [degree_list g i x hx]
  exact (show Bound 1 2 from step zero) (g.neighbors hx i) (by simp)

theorem atTwo (g : Good E B [i,j]) (n : B.length = 5) (hx : x ∈ B) :
    deg E B j x = 2 := by
  have b := twoDeg g hx
  have t := Reach.lower g hx (show i ∈ [i,j] by simp) (m:=1) rfl (show Bound 1 2 from step zero)
  have s := sum_degrees g x hx
  simp only [total_cons,total_nil,n] at s
  omega

theorem starClean (g : Good E A P) (hx : x ∈ A) (b : B ⊆ A) (i : Nat) :
    Clean E (hit E i x B) i :=
  inStar g hx (List.Subset.trans List.filter_sublist.subset b) (fun _ h => (mem_hit.mp h).2)

theorem noFirst (g : Good E A [i,j,l]) (nb : B.Nodup) (sub : B ⊆ A)
    (cl : Clean E B i) : Good E B [j,l] := by
  simpa using trim g nb (fun _ h => sub h) cl

theorem atMostTwo (g : Good E B [i,j]) (xA : x ∈ A) (gA : Good E A P) (sub : B ⊆ A) :
    deg E B i x ≤ 2 := by
  rw [← hit_len]
  have s : hit E i x B ⊆ B := List.filter_sublist.subset
  have h := trim g (List.filter_sublist.nodup g.vertices) (fun _ e => s e) (starClean gA xA sub i)
  exact (show Bound 1 2 from step zero) h (by simp)
end Schur.Clan
end

/- ClanThick -/
section
namespace Schur.Clan
open DoubleHit Dense TwoAcross Join Reach
variable {E : Edges} {A B W : List Nat} {x y i j l : Nat}

structure Thick (E : Edges) (A : List Nat) (i j l : Nat) : Prop where
  g : Good E A [i,j,l]
  floor : ∀ x ∈ A, 8 ≤ deg E A i x + deg E A j x
namespace Thick
variable (h : Thick E A i j l)
include h

theorem ne : (i ≠ j ∧ i ≠ l) ∧ j ≠ l := by
  simpa using h.g.colors

theorem swap : Thick E A j i l := by
  have r := h.g
  refine ⟨⟨r.vertices,?_,r.symm,?_,r.triangle⟩,?_⟩
  · simp [(h.ne).2,Ne.symm h.ne.1.1,h.ne.1.2]
  · intro u hu v hv d
    simpa [or_left_comm] using r.uses u hu v hv d
  intro u hu
  rw [Nat.add_comm]
  exact h.floor u hu

theorem sum (hx : x ∈ A) :
    deg E A i x + deg E A j x + deg E A l x + 1 = A.length := by
  have e := sum_degrees h.g x hx
  simp only [total_cons,total_nil] at e
  have := List.length_pos_of_mem hx
  omega

theorem five (hx : x ∈ A) : deg E A i x ≤ 5 := by
  rw [degree_list h.g i x hx]
  exact (show Bound 2 5 from step (step zero)) (h.g.neighbors hx i) (by simp)

theorem third (hx : x ∈ A) : deg E A l x + 9 ≤ A.length := by
  have := h.sum hx
  have := h.floor x hx
  omega

theorem colours (nb : B.Nodup) (sub : B ⊆ A) (cl : Clean E B i) : Good E B [j,l] :=
  noFirst h.g nb sub cl

theorem circle (hx : x ∈ A) : Good E (hit E i x A) [j,l] :=
  h.colours (List.filter_sublist.nodup h.g.vertices) List.filter_sublist.subset
    (starClean h.g hx (List.Subset.refl _) i)

theorem internal (nb : B.Nodup) (sub : B ⊆ A) (hx : x ∈ B) :
    deg E B i x + deg E B j x + deg E B l x + 1 = B.length := by
  have e := sum_degrees (Mixed.subset h.g nb sub) x hx
  simp only [total_cons,total_nil] at e
  have := List.length_pos_of_mem hx
  omega

theorem freeOf (nb : B.Nodup) (sub : B ⊆ A) (cl : Clean E B i) : B.length ≤ 5 :=
  (show Bound 2 5 from step (step zero)) (h.colours nb sub cl) rfl

theorem outsideTwo (nb : B.Nodup) (sub : B ⊆ A) (cl : Clean E B i) (xa : x ∈ A) :
    deg E B j x ≤ 2 := atMostTwo (h.colours nb sub cl) xa h.g sub

theorem aloneEleven (n : A.length = 11) (nb : B.Nodup) (sub : B ⊆ A) (cl : Clean E B i) :
    B.length ≤ 4 := by
  apply Nat.le_of_not_gt
  intro gt
  have len : B.length = 5 := Nat.le_antisymm (h.freeOf nb sub cl) gt
  have clean : ∀ z ∈ rest A B, deg E B l z = 0 := by
    intro z hz
    obtain ⟨za,zb⟩ := inRest.mp hz
    apply Nat.eq_zero_of_not_pos
    intro t
    obtain ⟨v,hv,d,e⟩ := deg_pos t
    have g := atTwo (h.colours nb sub cl) len hv
    have f := h.third (sub hv)
    have b := restDeg (E:=E) h.g.vertices nb sub l v
    have p : 0 < deg E (rest A B) l v := by
      rw [← hit_len]
      exact List.length_pos_iff_exists_mem.mpr ⟨z,mem_hit.mpr
        ⟨hz,Ne.symm d,(h.g.symm v (sub hv) z za).trans e⟩⟩
    omega
  have big (z) (hz : z ∈ rest A B) : 3 ≤ deg E B i z := by
    obtain ⟨za,zb⟩ := inRest.mp hz
    have := h.outsideTwo nb sub cl za
    have := crossed h.g sub za zb
    have := clean z hz
    omega
  have c : Clean E (rest A B) i := by
    intro u hu v hv d e
    have r := degreeApart h.g sub (inRest.mp hu).1 (inRest.mp hv).1 d e
    have := big u hu
    have := big v hv
    omega
  have := h.freeOf (B:=rest A B) (List.filter_sublist.nodup h.g.vertices)
    List.filter_sublist.subset c
  have := restLen h.g.vertices nb sub
  omega

theorem eleven (n : A.length = 11) (hx : x ∈ A) : deg E A i x = 4 := by
  have b (d e) (s : Thick E A d e l) : deg E A d x ≤ 4 := by
    rw [← hit_len]
    exact s.aloneEleven n (List.filter_sublist.nodup h.g.vertices)
      List.filter_sublist.subset (starClean h.g hx (List.Subset.refl _) d)
  have := b _ _ h
  have := b _ _ h.swap
  have := h.floor x hx
  omega

theorem fiveAdjacent (hx : x ∈ A) (e : deg E A i x = 5)
    (hy : y ∈ hit E i x A) : 2 ≤ deg E A l y := by
  have g := h.circle hx
  have b := atTwo g (hit_len.trans e) hy
  exact b ▸ restrictDeg g.vertices (show hit E i x A ⊆ A from List.filter_sublist.subset) l y
end Thick
end Schur.Clan
end

/- ClanSeal -/
section
namespace Schur.Clan
open DoubleHit Dense TwoAcross Reach
variable {E : Edges} {A B D : List Nat} {x y i j l : Nat}

def Sealed (E : Edges) (A B : List Nat) (l : Nat) : Prop :=
  ∀ v ∈ B, ∀ w ∈ A, v ≠ w → E v w = l → w ∈ B

theorem closedBy (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A)
    (eq : ∀ v ∈ B, deg E A l v ≤ deg E B l v) : Sealed E A B l := by
  intro v hv w hw ne e
  apply Classical.byContradiction
  intro out
  have r := restDeg (E:=E) nd nb sub l v
  have b : 0 < deg E (rest A B) l v := by
    rw [← hit_len]
    exact List.length_pos_iff_exists_mem.mpr ⟨w,mem_hit.mpr ⟨inRest.mpr ⟨hw,out⟩,ne,e⟩⟩
  have := eq v hv
  omega
namespace Thick
variable (h : Thick E A i j l)
include h

theorem opposite (s : Sealed E A B l) : Sealed E A (rest A B) l := by
  intro v hv w hw ne e
  obtain ⟨ha,hb⟩ := inRest.mp hv
  exact inRest.mpr ⟨hw,fun wb => hb (s w wb v ha (Ne.symm ne)
    ((h.g.symm w hw v ha).trans e))⟩

theorem fewBeyond (hx : x ∈ A) (s : Sealed E A B l) (sub : B ⊆ A)
    (touch : 0 < deg E B i x) : deg E A i x ≤ deg E B i x + 2 := by
  obtain ⟨y,yb,ne,e⟩ := deg_pos touch
  let T := hit E i x A
  have g : Good E T [j,l] := h.circle hx
  have yt : y ∈ T := mem_hit.mpr ⟨sub yb,ne,e⟩
  have a := Reach.lower g yt (show l ∈ [j,l] by simp) (m:=1) rfl
    (show Bound 1 2 from step zero)
  have out : y ∉ hit E l y T := by simp
  have sz : (y :: hit E l y T).length ≤ (hit E i x B).length := by
    apply card_subset (List.nodup_cons.mpr ⟨out,List.filter_sublist.nodup g.vertices⟩)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|v
    · exact mem_hit.mpr ⟨yb,ne,e⟩
    obtain ⟨zt,d,col⟩ := mem_hit.mp v
    obtain ⟨za,p,q⟩ := mem_hit.mp zt
    exact mem_hit.mpr ⟨s y yb z za d col,p,q⟩
  have length : T.length = deg E A i x := hit_len
  rw [List.length_cons,hit_len,hit_len] at sz
  omega

theorem separated (hx : x ∈ A) (nb : B.Nodup) (sub : B ⊆ A) (s : Sealed E A B l)
    (touch : 0 < deg E B i x) (few : deg E B i x ≤ 3) : deg E A i x ≤ 4 := by
  have e := restDeg (E:=E) h.g.vertices nb sub i x
  by_cases d : 0 < deg E (rest A B) i x
  · have := h.fewBeyond hx s sub touch
    have := h.fewBeyond hx (h.opposite s) List.filter_sublist.subset d
    omega
  omega

theorem noFourEleven (n : A.length = 11) (nb : B.Nodup) (sub : B ⊆ A)
    (cl : Clean E B i) (len : B.length = 4) (one : ∀ x ∈ B, deg E B j x = 1) : False := by
  have s : Sealed E A B l := by
    apply closedBy h.g.vertices nb sub
    intro v hv
    have := h.internal nb sub hv
    have := h.third (sub hv)
    have := cleanZero cl hv
    have := one v hv
    omega
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < B.length by omega)
  have jv := one v hv
  have := h.swap.fewBeyond (sub hv) s sub (by omega)
  have := h.swap.eleven n (sub hv)
  omega

theorem tightTwelve (n : A.length = 12) :
    total A (fun x => deg E A i x + deg E A j x) ≤ 110 := by
  let f := fun x => deg E A i x + deg E A j x
  by_cases z : ∃ x ∈ A, 10 ≤ f x
  · obtain ⟨x,hx,b⟩ := z
    have eq : deg E A i x = 5 ∧ deg E A j x = 5 := by
      have := h.five hx
      have := h.swap.five hx
      unfold f at b
      omega
    let R := hit E i x A ++ hit E j x A
    have nr : R.Nodup := by
      refine List.nodup_append.mpr ⟨List.filter_sublist.nodup h.g.vertices,
        List.filter_sublist.nodup h.g.vertices,?_⟩
      intro u hu v hv e
      subst v
      exact h.ne.1.1 ((mem_hit.mp hu).2.2.symm.trans (mem_hit.mp hv).2.2)
    have sr : R ⊆ A := by
      intro v hv
      rcases List.mem_append.mp hv with a|a <;> exact (mem_hit.mp a).1
    have mr : R.length = 10 := by simp [R,hit_len,eq.1,eq.2]
    have low : total R f ≤ R.length * 9 := by
      apply bounded
      intro y hy
      have t : 2 ≤ deg E A l y := by
        rcases List.mem_append.mp hy with a|a
        · exact h.fiveAdjacent hx eq.1 a
        exact h.swap.fiveAdjacent hx eq.2 a
      have := h.sum (sr hy)
      unfold f
      omega
    have high : total (rest A R) f ≤ (rest A R).length * 10 := by
      apply bounded
      intro y hy
      have := h.five (inRest.mp hy).1
      have := h.swap.five (inRest.mp hy).1
      unfold f
      omega
    have := restLen h.g.vertices nr sr
    rw [← pieces h.g.vertices nr sr]
    change total R f + total (rest A R) f ≤ 110
    omega
  have t : total A f ≤ A.length * 9 :=
    bounded (fun x hx => Nat.le_of_not_gt (fun a => z ⟨x,hx,a⟩))
  change total A f ≤ 110
  omega
end Thick
end Schur.Clan
end

/- ClanSquares -/
section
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
end

/- LayerFrame -/
section
namespace Schur.Join.Layer
open Sixteen TwoAcross F59
variable {G : F59} {c i k r a u b : Nat} {L : List Nat} {f : Nat → Nat}

structure Base (G : F59) (c i k r : Nat) : Prop where
  sides : G.Sides c i
  kp : k ∈ G.P
  ck : c ≠ k
  ik : i ≠ k
  left : Clean G.E (G.lowSet i) k
  right : Clean G.E (G.lowSet c) k
  rv : r ∈ G.V
  high : G.Meets r c
  high' : G.Meets r i

theorem Base.swap (p : Base G c i k r) : Base G i c k r :=
  ⟨p.sides.swap,p.kp,p.ik,p.ck,p.right,p.left,p.rv,p.high',p.high⟩

def Retains (G : F59) (c i r : Nat) (L : List Nat) : Prop :=
  L = G.N r c ∨ ∃ z ∈ G.N r c, G.Meets z c ∧ G.Meets z i ∧ L = (G.N r c).erase z

structure Frame (G : F59) (c i k r a : Nat) (L : List Nat) (f : Nat → Nat)
    : Prop extends Base G c i k r where
  chart : a = U ∨ a = T
  keep : Retains G c i r L
  len : L.length = 15
  nd : L.Nodup
  sub : L ⊆ G.N r c
  place : Placed G.E L i k a 15 f

theorem Base.take15 (p : Base G c i k r) :
    ∃ L, Retains G c i r L ∧ L.length = 15 ∧ L.Nodup ∧ L ⊆ G.N r c := by
  have eq : (G.N r c).length = G.d r c := (degree_list G.good c r p.rv).symm
  have g := G.good.neighbors p.rv c
  have nd : (G.N r c).Nodup := g.vertices
  by_cases e : G.d r c = 15
  · exact ⟨_,Or.inl rfl,eq.trans e,nd,List.Subset.refl _⟩
  have full : G.d r c = 16 := by
    have h : 15 ≤ G.d r c := p.high
    have := G.cap p.rv p.sides.ip
    omega
  have hi := p.sides.full r p.rv c p.sides.ip full
  have pick : ∃ z ∈ G.N r c, G.Meets z i := by
    apply Classical.byContradiction
    intro no
    have sub : G.N r c ⊆ G.lowSet i := by
      intro z hz
      have n : ¬G.Meets z i := fun h => no ⟨z,hz,h⟩
      exact G.inLowSet.mpr ⟨((nbr_mem G.good).mp hz).1,by unfold Meets at n;omega⟩
    have cl : Clean G.E (G.N r c) c :=
      DoubleHit.inStar G.good p.rv (fun _ h => ((nbr_mem G.good).mp h).1)
        (fun _ h => ⟨Ne.symm ((nbr_mem G.good).mp h).2.1,((nbr_mem G.good).mp h).2.2⟩)
    have lim := small G.good G.p p.sides.ip p.kp p.ck nd
      (fun _ h => ((nbr_mem G.good).mp h).1) cl (fun _ x _ y => p.left _ (sub x) _ (sub y))
    omega
  obtain ⟨z,hz,h⟩ := pick
  exact ⟨_,Or.inr ⟨z,hz,hi z hz,h,rfl⟩,by rw [List.length_erase_of_mem hz,eq,full],nd.erase z,
    fun _ h => List.mem_of_mem_erase h⟩

theorem Base.frame (p : Base G c i k r) : ∃ a L f, Frame G c i k r a L f := by
  obtain ⟨L,h,len,nd,sub⟩ := p.take15
  have good := Mixed.subset (G.good.neighbors p.rv c) nd sub
  obtain ⟨a,f,name,chart⟩ := chart15 good (by rw [List.length_erase_of_mem p.sides.ip,G.p])
    len ((List.mem_erase_of_ne (Ne.symm p.sides.ij)).mpr p.sides.jp)
      ((List.mem_erase_of_ne (Ne.symm p.ck)).mpr p.kp) p.ik
  exact ⟨a,L,f,p,name,h,len,nd,sub,chart⟩

theorem Frame.perm (p : Frame G c i k r a L f) : ((List.range 15).map f).Perm L := by
  apply (List.perm_ext_iff_of_nodup (labelsNodup p.place List.nodup_range
    (fun _ h => List.mem_range.mp h)) p.nd).mpr
  intro v
  rw [List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact p.place.member x (List.mem_range.mp h)
  intro h
  obtain ⟨x,t,e⟩ := p.place.covers v h
  exact ⟨x,List.mem_range.mpr t,e⟩
end Schur.Join.Layer
end

/- LayerWords -/
section
namespace Schur.Join.Layer
open Sixteen TriangleTree F59
variable {G : F59} {c i k r a u b n : Nat} {L : List Nat} {f : Nat → Nat}

structure Tags where
  own : List Nat
  away : List Nat
  deriving DecidableEq, Repr

def Tags.flip (w : Tags) : Tags := ⟨w.away,w.own⟩
def Tags.more (w : Tags) (n : Nat) : Tags := ⟨w.own ++ [n],w.away⟩
def Tags.room (w : Tags) (a n : Nat) :=
  (w.own.all fun b => paint a n b != 1) && (w.away.all fun b => paint a n b != 0)
def extend (a n : Nat) (w : Tags) : List Tags :=
  w :: (if w.room a n then [w.more n] else []) ++
    (if w.flip.room a n then [(w.flip.more n).flip] else [])
def words (a : Nat) : Nat → List Tags
  | 0 => [⟨[],[]⟩]
  | n+1 => (words a n).flatMap (extend a n)

def slots (G : F59) (f : Nat → Nat) (i n : Nat) : List Nat :=
  (List.range n).filter fun b => !decide (G.Meets (f b) i)
def tags (G : F59) (f : Nat → Nat) (c i n : Nat) : Tags :=
  ⟨slots G f i n,slots G f c n⟩

theorem slots_next (G : F59) (f : Nat → Nat) (i n : Nat) :
    slots G f i (n+1) = if G.Meets (f n) i then slots G f i n else slots G f i n ++ [n] := by
  by_cases h : G.Meets (f n) i <;> simp [slots,List.range_succ,List.filter_append,h]

theorem Frame.low (p : Frame G c i k r a L f) {j : Nat}
    (hn : n < 15) (h : ¬ G.Meets (f n) j) : f n ∈ G.lowSet j := by
  exact G.inLowSet.mpr ⟨((nbr_mem G.good).mp (p.sub (p.place.member _ hn))).1,
    by unfold Meets at h;omega⟩

theorem Frame.was (p : Frame G c i k r a L f) {j : Nat}
    (hn : n ≤ 15) (h : b ∈ slots G f j n) : b < n ∧ f b ∈ G.lowSet j := by
  simp [slots] at h
  exact ⟨h.1,p.low (by omega) h.2⟩

theorem Frame.same (p : Frame G c i k r a L f) {j : Nat} (hn : n < 15)
    (clean : TwoAcross.Clean G.E (G.lowSet j) k) (v : f n ∈ G.lowSet j)
    (past : b ∈ slots G f j n) : paint a n b ≠ 1 := by
  obtain ⟨lt,q⟩ := p.was (by omega) past
  have hb : b < 15 := by omega
  have ne := Nat.ne_of_gt lt
  have miss := clean _ v _ q (p.place.distinct _ _ hn hb ne)
  rw [← p.place.colour _ _ hn hb ne]
  simp [relabel,miss]
  split <;> decide

theorem Frame.other (p : Frame G c i k r a L f) (hn : n < 15) (lt : b < n)
    (v : (f n ∈ G.lowSet i ∧ f b ∈ G.lowSet c) ∨
      (f n ∈ G.lowSet c ∧ f b ∈ G.lowSet i)) : paint a n b ≠ 0 := by
  have hb : b < 15 := by omega
  have ne := Nat.ne_of_gt lt
  have d := p.place.distinct _ _ hn hb ne
  have miss : G.E (f n) (f b) ≠ i := by
    intro e
    rcases v with ⟨x,y⟩|⟨x,y⟩
    · have z := p.sides.external x
      unfold incidence at z
      exact zeroBit (by omega : deg G.E (G.lowSet c) i (f n) = 0) y d e
    have z := p.sides.swap.external x
    unfold incidence at z
    exact zeroBit (by omega : deg G.E (G.lowSet i) i (f n) = 0) y d e
  rw [← p.place.colour _ _ hn hb ne]
  simp [relabel,miss]
  split <;> decide

theorem Frame.ordered (p : Frame G c i k r a L f) (hn : n ≤ 15) :
    tags G f c i n ∈ words a n := by
  induction n with
  | zero => simp [tags,slots,words]
  | succ n ih =>
    have h : n < 15 := hn
    rw [words]
    apply List.mem_flatMap.mpr
    refine ⟨_,ih (by omega),?_⟩
    by_cases v : G.Meets (f n) i
    · by_cases w : G.Meets (f n) c
      · simp [tags,slots_next,v,w,extend]
      have q := p.low h w
      have fits : (tags G f c i n).flip.room a n = true := by
        apply Bool.and_eq_true_iff.mpr
        constructor
        · apply List.all_eq_true.mpr
          intro b hb
          simpa using p.same h p.right q hb
        apply List.all_eq_true.mpr
        intro b hb
        obtain ⟨lt,y⟩ := p.was (j:=i) (Nat.le_of_lt h) hb
        simpa using p.other h lt (Or.inr ⟨q,y⟩)
      simp only [extend,fits,ite_true]
      simp [tags,slots_next,v,w,Tags.flip,Tags.more]
    have q := p.low h v
    have w : G.Meets (f n) c := Nat.le_trans (by decide : 15 ≤ 16)
      (Nat.le_of_eq (G.lowFork p.sides.either q).1.symm)
    have fits : (tags G f c i n).room a n = true := by
      apply Bool.and_eq_true_iff.mpr
      constructor
      · apply List.all_eq_true.mpr
        intro b hb
        simpa using p.same h p.left q hb
      apply List.all_eq_true.mpr
      intro b hb
      obtain ⟨lt,y⟩ := p.was (j:=c) (Nat.le_of_lt h) hb
      simpa using p.other h lt (Or.inl ⟨q,y⟩)
    simp only [extend,fits,ite_true]
    simp [tags,slots_next,v,w,Tags.more]
end Schur.Join.Layer
end

/- LayerList -/
section
namespace Schur.Join.Layer
open Sixteen F59
variable {G : F59} {c i k r a b : Nat} {L M : List Nat} {f g : Nat → Nat}

theorem Frame.trim (p : Frame G c i k r a L f) :
    L = G.N r c ∨ ((tags G f c i 15).away = [] ∧
      ∃ z ∈ G.N r c, G.Meets z c ∧ G.Meets z i ∧ L = (G.N r c).erase z) := by
  rcases p.keep with h|⟨z,hz,zc,zi,h⟩
  · exact Or.inl h
  refine Or.inr ⟨?_,z,hz,zc,zi,h⟩
  have n := p.len
  rw [h,List.length_erase_of_mem hz] at n
  have full : G.d r c = 16 := by
    have sz : (G.N r c).length = G.d r c := (degree_list G.good c r p.rv).symm
    omega
  change slots G f c 15 = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u hu
  obtain ⟨lt,t⟩ := p.was (Nat.le_refl 15) hu
  have low := (G.inLowSet.mp t).2
  have hi : 15 ≤ G.d (f u) c :=
    p.sides.full r p.rv c p.sides.ip full _ (p.sub (p.place.member u lt))
  omega
end Schur.Join.Layer
end

/- LayerCaps -/
section
namespace Schur.Join.Layer
open Sixteen
variable {t n : Nat} {u v : List Nat} {w : Tags}

def bare (t : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (bare t n).flatMap fun a =>
    a :: if a.all (fun j => paint t n j != 0) then [a ++ [n]] else []

def rings (t : Nat) := (bare t 15).filter (fun a => a.length == 5)

def sideLimits (t : Nat) (u v : List Nat) : Bool :=
  decide (u.length ≤ 5 ∧ 3*u.length+v.length ≤ 16) &&
  if 4 ≤ u.length ∧ 3 ≤ v.length then
    u.all fun x => deg (paint t) u 0 x == 1
  else true

def clips (t : Nat) (u v : List Nat) : Bool :=
  if u.length=4 ∧ 3 ≤ v.length then (rings t).all fun Q =>
    if v.all (fun x => !Q.contains x) then
      decide ((u.filter fun x => Q.contains x).length ≤ 1)
    else true
  else true

def singleCheck (t : Nat) := (words t 15).all fun w =>
    (sideLimits t w.own w.away && sideLimits t w.away w.own) && clips t w.away w.own
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000

theorem singleU : singleCheck U := by decide +kernel
theorem singleT : singleCheck T := by decide +kernel

theorem singleResult (h : t=U ∨ t=T) (hw : w ∈ words t 15) :
    (sideLimits t w.own w.away ∧ sideLimits t w.away w.own) ∧ clips t w.away w.own := by
  have H : singleCheck t := h.elim (fun e => e.symm ▸ singleU) (fun e => e.symm ▸ singleT)
  simpa only [Bool.and_eq_true] using List.all_eq_true.mp H w hw

theorem inBare (t : Nat) (p : Nat → Bool) (n : Nat)
    (h : ∀ i, i < n → p i → ∀ j, j < i → p j → paint t i j ≠ 0) :
    (List.range n).filter p ∈ bare t n := by
  induction n with
  | zero => simp [bare]
  | succ n ih =>
    have p' := ih (fun i hi => h i (by omega))
    rw [List.range_succ,List.filter_append,bare]
    apply List.mem_flatMap.mpr
    refine ⟨_,p',?_⟩
    by_cases u : p n
    · have ok : ((List.range n).filter p).all (fun j => paint t n j != 0) := by
        apply List.all_eq_true.mpr
        intro j hj
        obtain ⟨hj,e⟩ := List.mem_filter.mp hj
        simpa using h n (by omega) u j (List.mem_range.mp hj) e
      simp [u,ok]
    simp [u]

theorem limited (r : sideLimits t u v) :
    u.length ≤ 5 ∧ 3*u.length+v.length ≤ 16 ∧
    (4 ≤ u.length → 3 ≤ v.length → ∀ x ∈ u, deg (paint t) u 0 x = 1) := by
  simp only [sideLimits,Bool.and_eq_true] at r
  obtain ⟨a,b⟩ := r
  obtain ⟨c,d⟩ := of_decide_eq_true a
  refine ⟨c,d,?_⟩
  intro h k
  simpa [h,k,List.all_eq_true] using b

theorem clipped (r : clips t u v) (a : u.length = 4) (b : 3 ≤ v.length)
    (Q : List Nat) (hq : Q ∈ rings t) (clear : ∀ x ∈ v, x ∉ Q) :
    (u.filter fun x => Q.contains x).length ≤ 1 := by
  have clean : v.all (fun x => !Q.contains x) := by simpa [List.all_eq_true] using clear
  simp only [clips,a,b,and_self,ite_true] at r
  have z := List.all_eq_true.mp r Q hq
  rw [ite_eq_left clean] at z
  exact of_decide_eq_true z
end Schur.Join.Layer
end

/- LayerSlice -/
section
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
end

/- LayerClip -/
section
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
end

/- RectTint -/
section
namespace Schur.Join.Rect
open Sixteen
variable {P V : List Nat} {E : Edges} {c i j k x y r a b : Nat}

structure Palette (P : List Nat) (c i j : Nat) : Prop where
  nd : P.Nodup
  len : P.length=4
  cp : c ∈ P
  ip : i ∈ P
  jp : j ∈ P
  ci : c ≠ i
  cj : c ≠ j
  ij : i ≠ j

theorem Palette.fourth (p : Palette P c i j) :
    ∃ k ∈ P, k ≠ c ∧ k ≠ i ∧ k ≠ j ∧ ∀ x ∈ P, x=c ∨ x=i ∨ x=j ∨ x=k := by
  have v := (List.mem_erase_of_ne (Ne.symm p.ci)).mpr p.ip
  have w := (List.mem_erase_of_ne (Ne.symm p.ij)).mpr
    ((List.mem_erase_of_ne (Ne.symm p.cj)).mpr p.jp)
  have s : (((P.erase c).erase i).erase j).length = 1 := by
    rw [List.length_erase_of_mem w,List.length_erase_of_mem v,List.length_erase_of_mem p.cp,p.len]
  obtain ⟨k,e⟩ := List.length_eq_one_iff.mp s
  have t : k ∈ ((P.erase c).erase i).erase j := by rw [e];simp
  have l := List.mem_of_mem_erase t
  have a := List.mem_of_mem_erase l
  refine ⟨k,List.mem_of_mem_erase a,fun q => p.nd.not_mem_erase (q ▸ a),
    fun q => (p.nd.erase c).not_mem_erase (q ▸ l),fun q => ((p.nd.erase c).erase i).not_mem_erase
      (q ▸ t),?_⟩
  intro x hx
  by_cases h : x=c
  · exact .inl h
  by_cases u : x=i
  · exact .inr (.inl u)
  by_cases z : x=j
  · exact .inr (.inr (.inl z))
  have r := (List.mem_erase_of_ne z).mpr ((List.mem_erase_of_ne u).mpr
    ((List.mem_erase_of_ne h).mpr hx))
  rw [e] at r
  exact .inr (.inr (.inr (by simpa using r)))
end Schur.Join.Rect
end

/- ClanBase -/
section
namespace Schur.F59
open Dense TwoAcross Join Join.Layer Clan
variable {G : F59} {i j k l r : Nat}

theorem Sides.withCentre (t : G.Sides i j) (hr : r ∈ G.lowSet j)
    (choice : FourOrTwo G.E (G.lowSet j) i j r) (strong : G.StrongRow i j r) : G.WeightedFork := by
  have rv := G.lowSub j hr
  have s := G.lowFork t.either hr
  refine ⟨i,t.ip,j,t.jp,t.ij,r,rv,s,?_,?_,choice,strong⟩
  · intro x hx
    have xv := ((nbr_mem G.good).mp hx).1
    refine ⟨t.full r rv i t.ip s.1 x hx,?_⟩
    by_cases a : G.Meets x j
    · exact Or.inr a
    exact Or.inl (G.lowFork t.either (G.inLowSet.mpr ⟨xv,by unfold Meets at a;omega⟩))
  intro y hy
  have yv := ((nbr_mem G.good).mp hy).1
  have nf : G.d y j ≠ 16 := by
    intro f
    have a : 15 ≤ G.d r j := t.full y yv j t.jp f r (G.rev rv hy)
    have := s.2 j t.jp (Ne.symm t.ij)
    omega
  rcases t.either y yv with a|a|a
  · exact ⟨show 15 ≤ G.d y i by rw [a.1]; decide,Or.inl a⟩
  · exact (nf a.1).elim
  have b : 15 ≤ G.d y j := a.2
  have := G.cap yv t.jp
  exact ⟨a.1,Or.inr (by omega)⟩

theorem Sides.smallCentre (t : G.Sides i j) (hr : r ∈ G.lowSet j)
    (seven : Dense.Seven G.E (G.lowSet j) i j r) : G.WeightedFork :=
  t.withCentre hr seven.choice (t.sevenRow (G.lowSub j hr) (G.lowFork t.either hr) seven.2.2)

theorem Sides.denseClass (t : G.Sides i j) (kp : k ∈ G.P) (ik : i ≠ k) (jk : j ≠ k)
    (cl : Clean G.E (G.lowSet j) k) (il : l ≠ i) (jl : l ≠ j)
    (all : ∀ v ∈ G.P, v=i ∨ v=j ∨ v=k ∨ v=l) (w : ¬G.WeightedFork) :
    Thick G.E (G.lowSet j) i j l := by
  have g := Mixed.subset G.good (G.lowNodup j) (G.lowSub j)
  refine ⟨⟨g.vertices,by simp [t.ij,Ne.symm il,Ne.symm jl],g.symm,?_,g.triangle⟩,?_⟩
  · intro u hu v hv d
    rcases all _ (g.uses u hu v hv d) with e|e|e|e
    · simp [e]
    · simp [e]
    · exact (cl u hu v hv d e).elim
    simp [e]
  intro x hx
  apply Nat.le_of_not_gt
  intro low
  exact w (t.smallCentre hx
    ⟨smallAt G.good G.p t.ip kp ik (G.lowNodup j) (G.lowSub j) cl hx,
      smallAt G.good G.p t.jp kp jk (G.lowNodup j) (G.lowSub j) cl hx,by omega⟩)

structure DoubleClass (G : F59) (i j k l : Nat) : Prop where
  t : G.Sides i j
  kp : k ∈ G.P
  ik : i ≠ k
  jk : j ≠ k
  ca : Clean G.E (G.lowSet j) k
  cb : Clean G.E (G.lowSet i) k
  a : Thick G.E (G.lowSet j) i j l
  b : Thick G.E (G.lowSet i) j i l

theorem Sides.doubleClass (t : G.Sides i j) (kp : k ∈ G.P) (ik : i ≠ k) (jk : j ≠ k)
    (ca : Clean G.E (G.lowSet j) k) (cb : Clean G.E (G.lowSet i) k) (w : ¬G.WeightedFork) :
    ∃ l, DoubleClass G i j k l := by
  have p : Rect.Palette G.P i j k := ⟨G.good.colors,G.p,t.ip,t.jp,kp,t.ij,ik,jk⟩
  obtain ⟨l,_,il,jl,_,all⟩ := p.fourth
  exact ⟨l,t,kp,ik,jk,ca,cb,t.denseClass kp ik jk ca il jl all w,
    t.swap.denseClass kp jk ik cb jl il (fun v hv => by simpa [or_left_comm] using all v hv) w⟩
namespace DoubleClass
variable (b : DoubleClass G i j k l)
include b

theorem swap : DoubleClass G j i k l :=
  ⟨b.t.swap,b.kp,b.jk,b.ik,b.cb,b.ca,b.b,b.a⟩

theorem base (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j) : Base G i j k r :=
  ⟨b.t,b.kp,b.ik,b.jk,b.ca,b.cb,rv,ri,rj⟩

theorem fourAt (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j)
    {u v} (uv : (u=j ∧ v=i) ∨ (u=i ∧ v=j))
    (d : deg G.E (G.lowSet u) i r = 4) (e : 3 ≤ deg G.E (G.lowSet v) i r) :
    Clan.Four G.E (G.lowSet u) (slice G r i u) i j := by
  have h := (b.base rv ri rj).limitsAt
  have q : limits G r i j u v := by
    rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.1
    exact h.2
  exact ⟨List.filter_sublist.nodup (G.lowNodup u),List.filter_sublist.subset,
    sliceLen.trans d,hitFree rv (G.lowSub u),q.2.2 (by omega) e⟩

theorem noPair (n : (G.lowSet j).length = 12)
    (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j)
    (d : deg G.E (G.lowSet j) i r = 4) (f : deg G.E (G.lowSet j) j r = 4)
    (s : 3 ≤ deg G.E (G.lowSet i) i r) (t : 3 ≤ deg G.E (G.lowSet i) j r) : False := by
  have a := b.fourAt rv ri rj (Or.inl ⟨rfl,rfl⟩) d s
  have c := b.swap.fourAt rv rj ri (Or.inr ⟨rfl,rfl⟩) f t
  refine b.a.block n a c ?_ (fun _ hx => (b.swap.base rv rj ri).clipOut f t hx)
  intro x hx y hy eq
  subst y
  exact b.t.ij ((DoubleHit.mem_hit.mp hx).2.2.symm.trans (DoubleHit.mem_hit.mp hy).2.2)
end DoubleClass
end Schur.F59
end

/- ClanSum -/
section
namespace Schur.F59
open Reach DoubleHit Clan
variable {G : F59} {i j k l x : Nat} {B : List Nat}

structure BothList (G : F59) (i j : Nat) (B : List Nat) : Prop where
  split : (G.lowSet j ++ G.lowSet i ++ B).Perm G.V
  meets : ∀ r ∈ B, r ∈ G.V ∧ G.Meets r i ∧ G.Meets r j

theorem Sides.bothList (t : G.Sides i j) : ∃ B, BothList G i j B := by
  let R := G.lowSet j ++ G.lowSet i
  have nd : R.Nodup := by
    refine List.nodup_append.mpr ⟨G.lowNodup j,G.lowNodup i,?_⟩
    intro x hx y hy d
    subst y
    have := (G.lowFork t.either hx).1
    have := (G.inLowSet.mp hy).2
    omega
  have sub : R ⊆ G.V := by
    intro x hx
    rcases List.mem_append.mp hx with a|a <;> exact G.lowSub _ a
  refine ⟨Clan.rest G.V R,diff G.good.vertices nd sub,?_⟩
  intro r hr
  obtain ⟨rv,out⟩ := inRest.mp hr
  simp only [R,List.mem_append,inLowSet,rv,true_and,not_or] at out
  exact ⟨rv,by unfold Meets;omega,by unfold Meets;omega⟩

theorem BothList.swap (u : BothList G i j B) : BothList G j i B :=
  ⟨(List.perm_append_comm.append_right B).trans u.split,
    fun _ h => ⟨(u.meets _ h).1,(u.meets _ h).2.symm⟩⟩

theorem BothList.size (u : BothList G i j B) :
    (G.lowSet j).length + (G.lowSet i).length + B.length = 59 := by
  simpa only [List.length_append,G.n] using u.split.length_eq

theorem BothList.add (u : BothList G i j B) (f : Nat → Nat) :
    total (G.lowSet j) f + total (G.lowSet i) f + total B f = total G.V f := by
  simpa only [total,List.map_append,List.sum_append] using (u.split.map f).sum_nat

def received (G : F59) (i j : Nat) (B : List Nat) := total B (G.incidence i j (G.lowSet j))
namespace DoubleClass
variable (b : DoubleClass G i j k l)
include b

theorem own (u : BothList G i j B) :
    (G.lowSet j).length * 11 ≤ total B (deg G.E (G.lowSet j) i) := by
  let f := deg G.E (G.lowSet j) i
  have all : total G.V f = (G.lowSet j).length * 16 := by
    rw [cross_sum G.good (List.Subset.refl _) (G.lowSub j)]
    exact fixed (fun _ hv => (G.lowFork b.t.either hv).1)
  have z : total (G.lowSet i) f = (G.lowSet i).length * 0 := by
    apply fixed
    intro x hx
    have a := b.t.swap.external hx
    unfold incidence at a
    unfold f
    omega
  have a : total (G.lowSet j) f ≤ (G.lowSet j).length * 5 :=
    bounded (fun _ hx => b.a.five hx)
  have := u.add f
  change (G.lowSet j).length * 11 ≤ total B f
  omega

theorem count (u : BothList G i j B) :
    total (G.lowSet j) (G.incidence i j (G.lowSet j)) + G.received i j B =
      (G.lowSet j).length * 30 := by
  have h := u.add (G.incidence i j (G.lowSet j))
  have z : total (G.lowSet i) (G.incidence i j (G.lowSet j)) = (G.lowSet i).length * 0 := by
    apply fixed
    intro x hx
    have a := b.t.swap.external hx
    unfold incidence at *
    omega
  rw [z,Nat.mul_zero,Nat.add_zero,b.t.incidenceTotal] at h
  exact h

theorem twenty (u : BothList G i j B) :
    (G.lowSet j).length * 20 ≤ G.received i j B := by
  have a : total (G.lowSet j) (G.incidence i j (G.lowSet j)) ≤ (G.lowSet j).length * 10 := by
    apply bounded
    intro x hx
    have := b.a.five hx
    have := b.a.swap.five hx
    unfold incidence
    omega
  have := b.count u
  omega

theorem amount11 (u : BothList G i j B) (n : (G.lowSet j).length = 11) :
    G.received i j B = 242 := by
  have a : total (G.lowSet j) (G.incidence i j (G.lowSet j)) = (G.lowSet j).length * 8 := by
    apply fixed
    intro x hx
    rw [incidence,b.a.eleven n hx,b.a.swap.eleven n hx]
  have := b.count u
  omega

theorem amount12 (u : BothList G i j B) (n : (G.lowSet j).length = 12) :
    250 ≤ G.received i j B := by
  have a : total (G.lowSet j) (G.incidence i j (G.lowSet j)) ≤ 110 := b.a.tightTwelve n
  have := b.count u
  omega

theorem totalLimit (u : BothList G i j B) :
    (G.lowSet j).length + (G.lowSet i).length ≤ 25 := by
  have h : total B (fun r => G.incidence i j (G.lowSet j) r +
      G.incidence j i (G.lowSet i) r + 2 * deg G.E (G.lowSet j) i r +
      2 * deg G.E (G.lowSet i) j r) ≤ B.length * 32 := by
    apply bounded
    intro r hr
    obtain ⟨rv,ri,rj⟩ := u.meets r hr
    have := ((b.base rv ri rj).limitsAt).1.2.1
    have := ((b.swap.base rv rj ri).limitsAt).1.2.1
    unfold incidence
    omega
  rw [total_add,total_add,total_add,total_mul,total_mul] at h
  have a := b.twenty u
  have c := b.swap.twenty u.swap
  unfold received at a c
  have := b.own u
  have := b.swap.own u.swap
  have := u.size
  omega
end DoubleClass
end Schur.F59
end

/- ClanEnds -/
section
namespace Schur.F59.DoubleClass
open Join.Layer Clan
variable {G : F59} {i j k l r : Nat} {B : List Nat}
variable (b : DoubleClass G i j k l)
include b

theorem smallSide (n : (G.lowSet j).length = 11)
    (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j) :
    2 * G.incidence i j (G.lowSet j) r + G.incidence j i (G.lowSet i) r ≤ 20 ∧
    (deg G.E (G.lowSet j) i r ≤ 4 ∧ deg G.E (G.lowSet j) j r ≤ 4) ∧
    (4 ≤ deg G.E (G.lowSet j) i r → deg G.E (G.lowSet i) i r ≤ 2) ∧
    (4 ≤ deg G.E (G.lowSet j) j r → deg G.E (G.lowSet i) j r ≤ 2) := by
  have a : deg G.E (G.lowSet j) i r ≤ 4 := by
    rw [← sliceLen]
    exact b.a.aloneEleven n (List.filter_sublist.nodup (G.lowNodup j))
      List.filter_sublist.subset (hitFree rv (G.lowSub j))
  have e : deg G.E (G.lowSet j) j r ≤ 4 := by
    rw [← sliceLen]
    exact b.a.swap.aloneEleven n (List.filter_sublist.nodup (G.lowNodup j))
      List.filter_sublist.subset (hitFree rv (G.lowSub j))
  have c (p : 4 ≤ deg G.E (G.lowSet j) i r) : deg G.E (G.lowSet i) i r ≤ 2 := by
    apply Nat.le_of_not_gt
    intro t
    have d := b.fourAt rv ri rj (Or.inl ⟨rfl,rfl⟩) (Nat.le_antisymm a p) t
    exact b.a.noFourEleven n d.nd d.sub d.clear d.len d.one
  have f (p : 4 ≤ deg G.E (G.lowSet j) j r) : deg G.E (G.lowSet i) j r ≤ 2 := by
    apply Nat.le_of_not_gt
    intro t
    have d := b.swap.fourAt rv rj ri (Or.inr ⟨rfl,rfl⟩) (Nat.le_antisymm e p) t
    exact b.a.swap.noFourEleven n d.nd d.sub d.clear d.len d.one
  refine ⟨?_,⟨a,e⟩,c,f⟩
  have := (b.base rv ri rj).limitsAt.2.2.1
  have := (b.swap.base rv rj ri).limitsAt.1.2.1
  have := (b.base rv ri rj).limitsAt.2.1
  have := (b.swap.base rv rj ri).limitsAt.1.1
  unfold incidence
  omega

theorem noEleven (u : BothList G i j B) (n : (G.lowSet j).length = 11)
    (m : 11 ≤ (G.lowSet i).length)
    (busy : ∃ r ∈ G.V, G.Meets r i ∧ G.Meets r j ∧ 13 ≤ G.loadBoth i j r) : False := by
  by_cases q : (G.lowSet i).length = 11
  · obtain ⟨r,rv,ri,rj,t⟩ := busy
    obtain ⟨_,⟨e,f⟩,g,h⟩ := b.smallSide n rv ri rj
    obtain ⟨_,⟨w,x⟩,y,z⟩ := b.swap.smallSide q rv rj ri
    unfold loadBoth incidence at t
    omega
  have s : total B (fun r => 2 * G.incidence i j (G.lowSet j) r +
      G.incidence j i (G.lowSet i) r) ≤ B.length * 20 := by
    apply bounded
    intro r hr
    obtain ⟨rv,ri,rj⟩ := u.meets r hr
    exact (b.smallSide n rv ri rj).1
  rw [total_add,total_mul] at s
  change 2 * G.received i j B + G.received j i B ≤ B.length * 20 at s
  have := u.size
  have := b.amount11 u n
  have := b.swap.twenty u.swap
  omega

theorem local12 (n : (G.lowSet j).length = 12)
    (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j) :
    G.loadBoth i j r ≤ 15 ∧ (15 ≤ G.loadBoth i j r →
      G.incidence i j (G.lowSet j) r = 7 ∧ G.incidence j i (G.lowSet i) r = 8) ∧
    3 * G.loadBoth i j r + G.incidence i j (G.lowSet j) r ≤ 52 := by
  obtain ⟨⟨a,c,_⟩,⟨d,e,_⟩⟩ := (b.base rv ri rj).limitsAt
  obtain ⟨⟨f,g,_⟩,⟨m,p,_⟩⟩ := (b.swap.base rv rj ri).limitsAt
  have left : deg G.E (G.lowSet j) i r + deg G.E (G.lowSet i) i r ≤ 8 := by omega
  have right : deg G.E (G.lowSet i) j r + deg G.E (G.lowSet j) j r ≤ 8 := by omega
  by_cases h : 15 ≤ G.loadBoth i j r
  · unfold loadBoth incidence at h ⊢
    have li : 3 ≤ deg G.E (G.lowSet i) i r := by omega
    have lj : 3 ≤ deg G.E (G.lowSet i) j r := by omega
    have l1 : deg G.E (G.lowSet j) i r ≤ 4 := by omega
    have l2 : deg G.E (G.lowSet j) j r ≤ 4 := by omega
    have l3 : deg G.E (G.lowSet i) i r ≤ 4 := by omega
    have l4 : deg G.E (G.lowSet i) j r ≤ 4 := by omega
    have ban : deg G.E (G.lowSet j) i r ≠ 4 ∨ deg G.E (G.lowSet j) j r ≠ 4 := by
      by_cases q : deg G.E (G.lowSet j) i r = 4
      · exact Or.inr (fun z => b.noPair n rv ri rj q z li lj)
      exact Or.inl q
    have cnt : deg G.E (G.lowSet j) i r + deg G.E (G.lowSet j) j r ≤ 7 := by omega
    omega
  unfold incidence
  omega

theorem noTwelve (u : BothList G i j B) (n : (G.lowSet j).length = 12)
    (m : 12 ≤ (G.lowSet i).length) : False := by
  have a := b.amount12 u n
  have z := b.totalLimit u
  have q := u.size
  by_cases v : (G.lowSet i).length = 12
  · have d : total B (G.loadBoth i j) ≤ B.length * 14 := by
      apply bounded
      intro r hr
      obtain ⟨rv,ri,rj⟩ := u.meets r hr
      have s := (b.local12 n rv ri rj).2.1
      have t := (b.swap.local12 v rv rj ri).2.1
      unfold loadBoth at *
      omega
    unfold loadBoth at d
    rw [total_add] at d
    change G.received i j B + G.received j i B ≤ B.length * 14 at d
    have := b.swap.amount12 u.swap v
    omega
  have d : total B (fun r => 3 * G.loadBoth i j r + G.incidence i j (G.lowSet j) r)
      ≤ B.length * 52 := by
    apply bounded
    intro r hr
    obtain ⟨rv,ri,rj⟩ := u.meets r hr
    exact (b.local12 n rv ri rj).2.2
  rw [total_add,total_mul] at d
  unfold loadBoth at d
  rw [total_add] at d
  change 3 * (G.received i j B + G.received j i B) + G.received i j B ≤ B.length * 52 at d
  have := b.swap.twenty u.swap
  omega

theorem impossible (n : 11 ≤ (G.lowSet j).length) (m : 11 ≤ (G.lowSet i).length)
    (busy : ∃ r ∈ G.V, G.Meets r i ∧ G.Meets r j ∧ 13 ≤ G.loadBoth i j r) : False := by
  obtain ⟨B,u⟩ := b.t.bothList
  have busy' : ∃ r ∈ G.V, G.Meets r j ∧ G.Meets r i ∧ 13 ≤ G.loadBoth j i r := by
    obtain ⟨r,rv,ri,rj,s⟩ := busy
    exact ⟨r,rv,rj,ri,by simpa only [loadBoth,Nat.add_comm] using s⟩
  have a : (G.lowSet j).length ≠ 11 := fun q => b.noEleven u q m busy
  have c : (G.lowSet i).length ≠ 11 := fun q => b.swap.noEleven u.swap q n busy'
  have := b.totalLimit u
  by_cases h : (G.lowSet j).length = 12
  · exact b.noTwelve u h (by omega)
  exact b.swap.noTwelve u.swap (by omega) (by omega)
end Schur.F59.DoubleClass
end

/- ClanFinal -/
section
namespace Schur.F59
open Join.Layer
variable {G : F59}

theorem HeavyFork.weighted (q : G.HeavyFork) : G.WeightedFork := by
  obtain ⟨i,j,t,k,kp,ik,jk,ca,cb,r,rv,ri,rj,h⟩ := q
  have p : Base G i j k r := ⟨t,kp,ik,jk,ca,cb,rv,ri,rj⟩
  have pos : 0 < (G.lowSet i).length ∧ 0 < (G.lowSet j).length := by
    have := p.limitsAt.1.1
    have := p.limitsAt.2.1
    have := p.swap.limitsAt.1.1
    have := p.swap.limitsAt.2.1
    have := degCard (G:=G) (v:=r) (i:=i) (G.lowSet i)
    have := degCard (G:=G) (v:=r) (i:=j) (G.lowSet i)
    have := degCard (G:=G) (v:=r) (i:=i) (G.lowSet j)
    have := degCard (G:=G) (v:=r) (i:=j) (G.lowSet j)
    unfold loadBoth incidence at h
    omega
  by_cases big : 11 ≤ (G.lowSet j).length ∧ 11 ≤ (G.lowSet i).length
  · apply Classical.byContradiction
    intro w
    obtain ⟨l,b⟩ := t.doubleClass kp ik jk ca cb w
    exact b.impossible big.1 big.2 ⟨r,rv,ri,rj,h⟩
  rcases Nat.le_total (G.lowSet j).length (G.lowSet i).length with v|v
  · obtain ⟨x,hx,a,b⟩ := t.strongCentre pos.2 (by omega) v
    exact t.withCentre hx a b
  obtain ⟨x,hx,a,b⟩ := t.swap.strongCentre pos.1 (by omega) v
  exact t.swap.withCentre hx a b
end Schur.F59
namespace Schur
end Schur
end

/- CrossFloor -/
section
namespace Schur.F59.CrossFloor
variable {G : F59} {s r c : Nat}

structure Laws (G : F59) : Prop where
  noMark : NoMark 59 16
  rich : ¬G.CrossAt 15 G.Rich
  five : ¬G.FiveFlat
end Schur.F59.CrossFloor
end

/- TenPatterns -/
section
namespace Schur.F59.CrossFloor
variable {G : F59}

theorem split (p : Laws G) (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (P : ¬G.CrossAt 16 G.One) (Q : ¬G.FourFlat) :
    ((∃ c ∈ G.P, G.Common c) ∧ (G.WideOne ∨ G.ExactTwo)) ∨
      (G.Fork ∧ G.WeightedFork) := by
  have side : OneSideForbidden := mixedImpliesSide m15 m16
  have full := G.fullOfOnly p.noMark P
  have buf := G.bufferedOfCuts full p.rich (fun h => h.flatRows.elim p.five Q)
  rcases G.commonOrFork full buf p.noMark with ⟨c,cp,h⟩|f
  · left
    refine ⟨⟨c,cp,h⟩,?_⟩
    by_cases one : G.WideOne
    · exact .inl one
    have grid : ¬ G.LocalRows := fun h => one h.wide
    have k : G.ClearCommon :=
      ⟨c,cp,h,G.commonNoMark p.noMark buf cp h grid side,
       G.getWindows side.large grid full buf p.noMark⟩
    exact .inr (G.regularExact m15 buf one (G.regularCommon m16 full buf k))
  exact .inr ⟨f,(G.twoForks side p.noMark full buf f).elim HeavyFork.weighted ThinFork.toWeighted⟩

structure EightChecks (G : F59) extends Laws G where
  m15 : MixedSideForbidden 15
  m16 : MixedSideForbidden 16
  one : ¬G.WideOne
  two : ¬G.ExactTwo
  weight : ¬G.WeightedFork

theorem residual (e : EightChecks G) : G.CrossAt 16 G.One ∨ G.FourFlat := by
  by_cases P : G.CrossAt 16 G.One
  · exact .inl P
  right
  apply Classical.byContradiction
  intro Q
  rcases split e.toLaws e.m15 e.m16 P Q with ⟨_,h⟩|⟨_,h⟩
  · exact h.elim e.one e.two
  exact e.weight h
end Schur.F59.CrossFloor
namespace Schur
open F59.CrossFloor

theorem boundFrom59 (bad : F59 → False) : Bound 4 58 := by
  intro E L C g hp
  by_cases ok : L.length ≤ 58
  · exact ok
  let V := L.take 59
  have size : V.length = 59 := by simp only [V,List.length_take]; omega
  have sub : ∀ z ∈ V, z ∈ L := fun _ hz => List.mem_of_mem_take hz
  have v : Good E V C :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  exact False.elim (bad ⟨E,V,C,v,size,hp⟩)

theorem fromTenLocal (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (P : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (X : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (weight : ∀ G : F59, ¬G.WeightedFork) : Bound 4 58 := by
  apply boundFrom59
  intro G
  have e : EightChecks G := ⟨⟨nm,X G,five G⟩,m15,m16,one G,two G,weight G⟩
  exact (residual e).elim (P G) (four G)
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

theorem upperOfTenLocal (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (P : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (X : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (weight : ∀ G : F59, ¬G.WeightedFork) (χ : Fin 59 → Fin 59 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ χ a b = χ a d ∧ χ a b = χ b d :=
  toFiniteRamsey (fromTenLocal m15 m16 nm P X five four one two weight) χ

theorem schurOfTenLocal (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (P : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (X : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (weight : ∀ G : F59, ¬G.WeightedFork)
    {w : Nat → Nat} {N : Nat} (ok : Valid w 7 N) : N ≤ 12222 :=
  schurAfter59 (fromTenLocal m15 m16 nm P X five four one two weight) ok
end Schur
end

#check Schur.upperOfTenLocal
#print axioms Schur.upperOfTenLocal
#check Schur.schurOfTenLocal
#print axioms Schur.schurOfTenLocal
