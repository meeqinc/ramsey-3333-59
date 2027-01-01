import FourteenMask

/-! Local permutations and minimisation. Each new order of the pairs
may assume a least member among all colourings with the current seed.
Every later permutation must still preserve the seed and have a strictly
smaller first differing entry. -/
namespace Schur.Fourteen
open Sixteen

structure Emb (n : Nat) (f : Nat → Nat) : Prop where
  lt : ∀ i, i < n → f i < n
  ne : ∀ i j, i < n → j < n → i ≠ j → f i ≠ f j

variable {n : Nat} {f g : Nat → Nat} {C D E : Edges}

theorem Emb.comp (a : Emb n f) (b : Emb n g) : Emb n (f ∘ g) :=
  ⟨fun i hi => a.lt _ (b.lt i hi),fun i j hi hj h =>
    a.ne _ _ (b.lt i hi) (b.lt j hj) (b.ne i j hi hj h)⟩

def Moves (C D : Edges) : Prop :=
  ∃ f g, Emb 14 f ∧ Emb 3 g ∧ ∀ a b, a < 14 → b < 14 → a ≠ b → D a b = g (C (f a) (f b))

theorem Moves.trans (x : Moves C D) (y : Moves D E) : Moves C E := by
  obtain ⟨a,b,ha,hb,ab⟩ := x
  obtain ⟨i,j,hi,hj,ij⟩ := y
  refine ⟨a ∘ i,j ∘ b,ha.comp hi,hj.comp hb,?_⟩
  intro u v hu hv ne
  rw [ij u v hu hv ne,ab _ _ (hi.lt u hu) (hi.lt v hv) (hi.ne u v hu hv ne)]
  rfl

def Fits (T : Nat → Nat) (C : Edges) : Prop :=
  ∃ i, i < 115 ∧ Moves C (paint (T i))

theorem Moves.fits {T : Nat → Nat} (x : Moves C D) (y : Fits T D) : Fits T C := by
  obtain ⟨i,h,z⟩ := y
  exact ⟨i,h,x.trans z⟩

def turn (f g : Nat → Nat) (C : Edges) : Edges := fun x y => g (C (f x) (f y))

theorem turn_good (v : Valid C) (a : Emb 14 f) (b : Emb 3 g) : Valid (turn f g C) := by
  have vf : ∀ i ∈ V, f i ∈ V := fun i hi => List.mem_range.mpr (a.lt i (List.mem_range.mp hi))
  have neq : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → f i ≠ f j :=
    fun i hi j hj => a.ne _ _ (List.mem_range.mp hi) (List.mem_range.mp hj)
  have col : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → C (f i) (f j) < 3 :=
    fun i hi j hj ij => List.mem_range.mp (v.uses _ (vf i hi) _ (vf j hj) (neq i hi j hj ij))
  refine ⟨v.vertices,v.colors,?_,?_,?_⟩
  · intro i hi j hj
    exact congrArg g (v.symm _ (vf i hi) _ (vf j hj))
  · intro i hi j hj ij
    exact List.mem_range.mpr (b.lt _ (col i hi j hj ij))
  intro i hi j hj k hk ij ik jk e d
  apply v.triangle _ (vf i hi) _ (vf j hj) _ (vf k hk)
    (neq i hi j hj ij) (neq i hi k hk ik) (neq j hj k hk jk)
  · exact Classical.byContradiction (fun no =>
      b.ne _ _ (col i hi j hj ij) (col i hi k hk ik) no e)
  · exact Classical.byContradiction (fun no =>
      b.ne _ _ (col j hj k hk jk) (col i hi j hj ij) no d)

def label (p i : Nat) := slot p (14+i)
def permTest (n : Nat) (f : Nat → Nat) :=
  decide (∀ i : Fin n, f i.val < n ∧ ∀ j : Fin n, i.val < j.val → f i.val ≠ f j.val)
def perm (p : Nat) := permTest 14 (slot p) && permTest 3 (label p)
def moved (p : Nat) (C : Edges) : Edges := turn (slot p) (label p) C

theorem permTest_ok (t : permTest n f) : Emb n f := by
  simp only [permTest,decide_eq_true_eq] at t
  refine ⟨fun i hi => (t ⟨i,hi⟩).1,?_⟩
  intro i j hi hj ne
  by_cases lt : i < j
  · exact (t ⟨i,hi⟩).2 ⟨j,hj⟩ lt
  exact Ne.symm ((t ⟨j,hj⟩).2 ⟨i,hi⟩ (by change j < i; omega))

theorem perm_ok {p : Nat} (t : perm p) : Emb 14 (slot p) ∧ Emb 3 (label p) :=
  let u := Bool.and_eq_true_iff.mp t
  ⟨permTest_ok u.1,permTest_ok u.2⟩

def score (C : Edges) : List Nat → Nat
  | [] => 0
  | x::xs => C (x/16) (x%16) % 4 * 4^xs.length + score C xs

theorem score_lt (C : Edges) (xs : List Nat) : score C xs < 4^xs.length := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    have h := Nat.mul_le_mul_right (4^xs.length)
      (show C (x/16) (x%16) % 4 ≤ 3 by omega)
    rw [score,List.length_cons,Nat.pow_succ]
    omega

def Minimal (C : Edges) (s : Nat) (order : List Nat) : Prop :=
  ∀ D, Moves C D → Valid D → Known D s → score C order ≤ score D order

def Proves (T : Nat → Nat) (base : Nat) (order : List Nat) (s : Nat) : Prop :=
  ∀ C, Valid C → Known C base → Minimal C base order → Known C s → Fits T C

def ExtendsToTable (T : Nat → Nat) (s : Nat) : Prop :=
  ∀ C, Valid C → Known C s → Fits T C

theorem minimise {T : Nat → Nat} {s : Nat} {order : List Nat}
    (q : Proves T s order s) : ExtendsToTable T s := by
  intro C v h
  generalize hn : score C order = k
  induction k using Nat.strongRecOn generalizing C with
  | ind k ih =>
    by_cases z : Minimal C s order
    · exact q C v h z h
    unfold Minimal at z
    simp only [Classical.not_forall,Nat.not_le] at z
    obtain ⟨D,m,w,j,lt⟩ := z
    rw [hn] at lt
    exact m.fits (ih _ lt D w j rfl)

end Schur.Fourteen
