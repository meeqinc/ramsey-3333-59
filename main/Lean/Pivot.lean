import Schur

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

/-- A color with at least 458 edges. The strict improvement over
    61*15 in the sum of degrees is essential. -/
theorem dense {E : Edges} {X P : List Nat} (g : Good E X P) (hp : P.length = 4)
    (hx : X.length = 61) : ∃ i ∈ P, 916 ≤ total X (deg E X i) := by
  apply Classical.byContradiction
  intro bad
  have small : ∀ i ∈ P, total X (deg E X i) ≤ 914 := by
    intro i hi
    obtain ⟨m,hm⟩ := handshake (bit_symm g i) (fun x _ => by simp [bit])
    have h : ¬916 ≤ total X (deg E X i) := fun a => bad ⟨i, hi, a⟩
    change total X (deg E X i) = _ at hm
    omega
  have s := total_le (L:=P) (f:=fun i => total X (deg E X i)) (g:=fun _ => 914) small
  rw [total_const,swap_sum P X (deg E X),total_eq (sum_degrees g),total_const,hp,hx] at s
  omega

def high (E : Edges) (X : List Nat) (i x : Nat) :=
  total X (fun y => if 15 ≤ deg E X i y then bit E i x y else 0)

def flux (E : Edges) (X : List Nat) (i x y : Nat) :=
  if deg E X i x = 16 ∧ deg E X i y < 15 then bit E i x y else 0

/-- Count directed edges from degree 16 to degree at most 14. -/
theorem pivot {E : Edges} {X P : List Nat} (g : Good E X P) (hp : P.length = 4)
    (hx : X.length = 61) :
    ∃ i ∈ P, 916 ≤ total X (deg E X i) ∧ ∃ x ∈ X, deg E X i x = 16 ∧ 3 ≤ high E X i x := by
  obtain ⟨i, hi, plenty⟩ := dense g hp hx
  refine ⟨i,hi,plenty,?_⟩
  apply Classical.byContradiction
  intro bad
  let F := flux E X i
  have per : ∀ x ∈ X, 14 * deg E X i x + total X (fun y => F y x) ≤ 210 + total X (F x) := by
    intro x xmem
    have bound := deg_le16 g hp hi xmem
    by_cases full : deg E X i x = 16
    · have few : ¬ 3 ≤ high E X i x := fun t => bad ⟨x,xmem,full,t⟩
      have partition : high E X i x + total X (F x) = deg E X i x := by
        unfold high
        rw [← total_add]
        apply total_eq
        intro y _
        by_cases k : 15 ≤ deg E X i y
        · simp [F,flux,k,full,show ¬deg E X i y < 15 by omega]
        · simp [F,flux,k,full,show deg E X i y < 15 by omega]
      have noIn : total X (fun y => F y x) = 0 := by simp [F,flux,full]
      omega
    · by_cases small : deg E X i x < 15
      · have inbox : total X (fun y => F y x) ≤ deg E X i x := by
          apply total_le
          intro y hy
          unfold F flux
          rw [bit_symm g i y hy x xmem]
          split <;> omega
        omega
      · have noIn : total X (fun y => F y x) = 0 := by simp [F,flux,small]
        omega
  have result := total_le (L:=X)
    (f:=fun x => 14 * deg E X i x + total X (fun y => F y x))
    (g:=fun x => 210 + total X (F x)) per
  rw [total_add,total_add,total_const,hx,total_mul,← swap_sum X X F] at result
  omega

/-- The finite statement still needed for this particular route. -/
def NoPivot : Prop :=
  ∀ {E : Edges} {X P : List Nat}, Good E X P → P.length = 4 → X.length = 61 →
  ∀ i ∈ P, 916 ≤ total X (deg E X i) → ∀ x ∈ X, deg E X i x = 16 → high E X i x ≤ 2

theorem reduction (localBound : NoPivot) : Bound 4 60 := by
  intro E X P g hp
  by_cases h : X.length ≤ 60
  · exact h
  let Z := X.take 61
  have size : Z.length = 61 := by simp only [Z,List.length_take]; omega
  have sub : ∀ z ∈ Z, z ∈ X := fun _ hz => List.mem_of_mem_take hz
  have gg : Good E Z P :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  obtain ⟨i,hi,pl,x,hx,full,marks⟩ := pivot gg hp size
  have := localBound gg hp size i hi pl x hx full
  omega

theorem ifNoPivot (h0 : NoPivot) {c : Nat → Nat} {N : Nat} (h : Valid c 7 N) :
    N ≤ 12643 := middle h (step (step (reduction h0)))

end Schur
