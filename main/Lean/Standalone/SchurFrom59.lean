import Std

/-! In standard Lean, R(3,3,3,3) ≤ 59 implies S(7) ≤ 12222.
The Ramsey statement is the sole hypothesis of the final theorem.
The two differences may coincide. No table or solver is used. -/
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

namespace Reach
variable {E : Edges} {V P L : List Nat} {i : Nat}
theorem regular_even (g : Good E V P) (sub : L ⊆ V) {d : Nat}
    (reg : ∀ x ∈ L, deg E L i x = d) : ∃ m, L.length*d = 2*m := by
  obtain ⟨m,h⟩ := handshake (X:=L) (a:=bit E i)
    (fun a ha b hb => bit_symm g i a (sub ha) b (sub hb)) (fun a _ => by simp [bit])
  have e : total L (deg E L i) = total L (fun _ => d) := total_eq reg
  rw [total_const] at e
  exact ⟨m,e.symm.trans h⟩

end Reach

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

theorem fromFiniteRamsey {M k : Nat} (pos : 0 < k)
    (h : ∀ c : Fin (M+1) → Fin (M+1) → Fin k,
      ∃ a b d, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d) :
    Bound k M := by
  intro E X P g hk
  apply Classical.byContradiction
  intro small
  have size : M + 1 ≤ X.length := by omega
  let pt (i : Fin (M+1)) := X[i.val]'(Nat.lt_of_lt_of_le i.isLt size)
  have xv (i) : pt i ∈ X := List.getElem_mem _
  have diff {i j : Fin (M+1)} (lt : i < j) : pt i ≠ pt j := by
    intro eq
    have same : i.val = j.val := g.vertices.getElem_inj.mp eq
    exact Nat.ne_of_lt lt same
  let rank (v : Nat) : Fin k :=
    if hv : v ∈ P then ⟨P.idxOf v,by rw [←hk];exact List.idxOf_lt_length_iff.mpr hv⟩
    else ⟨0,pos⟩
  have restore {v : Nat} (hv : v ∈ P) :
      P[(rank v).val]'(by rw [hk];exact (rank v).isLt) = v := by
    dsimp [rank]
    split
    · exact List.getElem_idxOf _
    · contradiction
  have inj {u v : Nat} (hu : u ∈ P) (hv : v ∈ P) (eq : rank u = rank v) :
      u = v :=
    (restore hu).symm.trans ((getElem_congr rfl (congrArg Fin.val eq) _).trans (restore hv))
  obtain ⟨a,b,d,ab,bd,e,f⟩ := h (fun i j => rank (E (pt i) (pt j)))
  have ad : a < d := Nat.lt_trans ab bd
  have mem {i j : Fin (M+1)} (u : i < j) := g.uses _ (xv i) _ (xv j) (diff u)
  exact g.triangle _ (xv a) _ (xv b) _ (xv d) (diff ab) (diff ad) (diff bd)
    (inj (mem ab) (mem ad) e) (inj (mem ab) (mem bd) f).symm

theorem schur7_of_ramsey59
    (ramsey : ∀ c : Fin 59 → Fin 59 → Fin 4,
      ∃ a b d, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d) :
    ∀ χ : Nat → Fin 7, ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a+b ≤ 12223 ∧
      χ a = χ b ∧ χ (a+b) = χ a := by
  intro χ
  apply Classical.byContradiction
  intro contra
  have good : Valid (fun i => (χ i).val) 7 12223 := by
    refine ⟨fun i _ _ => (χ i).isLt, ?_⟩
    intro a b ha hb hab e f
    exact contra ⟨a,b,ha,hb,hab,Fin.ext e,Fin.ext f⟩
  have small := schurAfter59 (fromFiniteRamsey (M:=58) (by decide) ramsey) good
  omega

end Schur

#print axioms Schur.schur7_of_ramsey59
#check Schur.schur7_of_ramsey59
