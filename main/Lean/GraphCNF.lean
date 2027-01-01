import Schur
import Std.Tactic.BVDecide.LRAT
/-!
Checking a local four-colour exclusion against its *original* domains.
Numbers in the SAT encoding are zero based (DIMACS adds one).  All steps
between the given edge domains and Std's LRAT checker are proved here.
-/
open Std.Sat Std.Tactic.BVDecide
namespace Schur.Encoding

abbrev Domains := Nat → Nat → List Nat
abbrev Mat := Array (Array (List Nat))
def domains (M : Mat) : Domains := fun x y => ((M[x]?).getD #[])[y]?.getD []
def table (n : Nat) (D : Domains) : Mat :=
  Array.ofFn (fun x : Fin n => Array.ofFn (fun y : Fin n => D x y))

theorem lookup {n x y : Nat} {D : Domains} (xlt : x < n) (ylt : y < n) :
    domains (table n D) x y = D x y := by
  simp [domains, table, xlt, ylt]

def Fits (n : Nat) (E : Edges) (D : Domains) : Prop :=
  ∀ x, x < n → ∀ y, y < x → E x y ∈ D x y

def get (D : Domains) (x y : Nat) := if y < x then D x y else D y x

def narrow (n : Nat) (D : Domains) : Domains := fun x y =>
  if y < x then
    (D x y).filter fun c => ! (List.range n).any fun z =>
      z != x && z != y && get D x z == [c] && get D y z == [c]
  else []

variable {n : Nat} {E : Edges} {D : Domains}
abbrev OK (n : Nat) (E : Edges) := Good E (List.range n) (List.range 4)

theorem fits_get (g : OK n E) (h : Fits n E D) {x y : Nat}
    (a : x < n) (b : y < n) (ne : x ≠ y) : E x y ∈ get D x y := by
  unfold get
  split
  · exact h x a y (by omega)
  · rw [g.symm x (List.mem_range.mpr a) y (List.mem_range.mpr b)]
    exact h y b x (by omega)

theorem narrow_sound (g : OK n E) (h : Fits n E D) : Fits n E (narrow n D) := by
  intro x a y b
  simp only [narrow, ite_eq_left b, List.mem_filter, h x a y b, true_and, Bool.not_eq_true',
    Bool.eq_false_iff]
  intro m0
  obtain ⟨z, hz, c⟩ := List.any_eq_true.mp m0
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at c
  obtain ⟨⟨⟨zx,zy⟩,p⟩,q⟩ := c
  have l := List.mem_range.mp hz
  have m := fits_get g h a l (Ne.symm zx)
  have u := fits_get g h (x:=y) (by omega) l (Ne.symm zy)
  rw [p, List.mem_singleton] at m
  rw [q, List.mem_singleton] at u
  exact g.triangle x (List.mem_range.mpr a) y (List.mem_range.mpr (by omega)) z hz
    (by omega) (Ne.symm zx) (Ne.symm zy) m.symm u

def reduce (n : Nat) : Nat → Mat → Mat
  | 0, M => M
  | fuel+1, M =>
    let M' := table n (narrow n (domains M))
    if M' == M then M else reduce n fuel M'

theorem reduce_sound (g : OK n E) (fuel : Nat) (M : Mat) (h : Fits n E (domains M)) :
    Fits n E (domains (reduce n fuel M)) := by
  induction fuel generalizing M with
  | zero => exact h
  | succ _ ih =>
    simp only [reduce]
    split
    · exact h
    apply ih
    intro x a y b
    rw [lookup a (by omega)]
    exact narrow_sound g h x a y b

def startRow (x : Nat) := x * (x-1) / 2
def atom (x y c : Nat) := 4*(startRow x + y) + c
theorem start_succ (x : Nat) : startRow (x+1) = startRow x + x := by
  cases x with
  | zero => decide
  | succ x =>
    unfold startRow
    simp only [Nat.add_sub_cancel]
    rw [show (x+1+1)*(x+1) = (x+1)*x+2*(x+1) by
      rw [Nat.add_mul (x+1) 1, Nat.mul_add (x+1) x 1, Nat.one_mul, Nat.mul_one, Nat.two_mul, Nat.add_assoc]]
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem start_mono {x u : Nat} (a : x ≤ u) : startRow x ≤ startRow u := by
  induction a with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [start_succ]; omega

theorem atom_inj {x y c u v d : Nat} (xy : y < x) (uv : v < u) (hc : c < 4) (hd : d < 4)
    (he : atom x y c = atom u v d) : x = u ∧ y = v ∧ c = d := by
  unfold atom at he
  have eq : x = u := by
    by_cases h : x < u
    · have h' := start_mono (x:=x+1) (u:=u) h
      rw [start_succ] at h'
      omega
    by_cases h' : u < x
    · have l := start_mono (x:=u+1) (u:=x) h'
      rw [start_succ] at l
      omega
    omega
  subst u
  omega

noncomputable def assign (n : Nat) (E : Edges) (a : Nat) : Bool := by
  classical
  exact decide (∃ x, x < n ∧ ∃ y, y < x ∧ atom x y (E x y) = a)

theorem assign_iff (g : OK n E) {x y c : Nat} (a : x < n) (b : y < x) (d : c < 4) :
    assign n E (atom x y c) = true ↔ E x y = c := by
  simp only [assign, decide_eq_true_eq]
  constructor
  · rintro ⟨u,hu,v,hv,he⟩
    have hh := List.mem_range.mp (g.uses u (List.mem_range.mpr hu) v
      (List.mem_range.mpr (by omega)) (by omega))
    obtain ⟨rfl,rfl,rfl⟩ := atom_inj hv b hh d he
    rfl
  · intro e
    exact ⟨x,a,y,b,by rw [e]⟩

abbrev C := CNF.Clause Nat
abbrev L := Literal Nat

def positive (D : Domains) (x y : Nat) : List C :=
  if (D x y).length > 1 then
    [.ofLiterals ((D x y).map fun c => (atom x y c, true))]
  else []

def neg (D : Domains) (x y c : Nat) : List L :=
  if D x y == [c] then [] else [(atom x y c, false)]

def triangles (D : Domains) (x y z : Nat) : List C :=
  ((List.range 4).filter (fun c =>
    (D x y).contains c && (D x z).contains c && (D y z).contains c)).map fun c =>
      .ofLiterals (neg D x y c ++ neg D x z c ++ neg D y z c)

def rows (n : Nat) (D : Domains) : List C :=
  (List.range n).flatMap fun x => (List.range x).flatMap fun y =>
    positive D x y ++ (List.range y).flatMap (triangles D x y)

def formula (n : Nat) (D : Domains) : CNF Nat := ⟨(rows n D).toArray⟩

theorem lit_sat {f : Nat → Bool} {l : List L} {a : Nat} {b : Bool} (h : (a,b) ∈ l)
    (w : f a = b) : CNF.Clause.Sat f (.ofLiterals l) := by
  rw [CNF.Clause.sat_def, CNF.Clause.eval, CNF.Clause.literals_ofLiterals, List.any_eq_true]
  exact ⟨(a,b),h,by simp [w]⟩

theorem pos_sat (g : OK n E) (h : Fits n E D) {x y : Nat} (a : x < n) (b : y < x)
    {q : C} (u : q ∈ positive D x y) : CNF.Clause.Sat (assign n E) q := by
  unfold positive at u
  split at u
  · rw [List.mem_singleton] at u
    subst q
    have hh := List.mem_range.mp (g.uses x (List.mem_range.mpr a) y
      (List.mem_range.mpr (by omega)) (by omega))
    apply lit_sat (a:=atom x y (E x y)) (b:=true)
    · exact List.mem_map.mpr ⟨_,h x a y b,rfl⟩
    · exact (assign_iff g a b hh).mpr rfl
  · contradiction

theorem other_edge (g : OK n E) (h : Fits n E D) {x y c : Nat} (a : x < n) (b : y < x)
    (d : c < 4) (e : E x y ≠ c) :
    (atom x y c,false) ∈ neg D x y c ∧ assign n E (atom x y c) = false := by
  have ne : D x y ≠ [c] := by
    intro p
    have q := h x a y b
    rw [p,List.mem_singleton] at q
    exact e q
  exact ⟨by simp [neg,ne],Bool.eq_false_iff.mpr (fun t => e ((assign_iff g a b d).mp t))⟩

theorem tri_sat (g : OK n E) (h : Fits n E D) {x y z : Nat}
    (a : x < n) (b : y < x) (k : z < y) {q : C} (u : q ∈ triangles D x y z) :
    CNF.Clause.Sat (assign n E) q := by
  obtain ⟨c, cm, rfl⟩ := List.mem_map.mp u
  have d := List.mem_range.mp (List.mem_filter.mp cm).1
  by_cases e : E x y = c
  · by_cases f : E x z = c
    · have t := g.triangle x (List.mem_range.mpr a) y (List.mem_range.mpr (by omega))
        z (List.mem_range.mpr (by omega)) (by omega) (by omega) (by omega) (e.trans f.symm)
      rw [e] at t
      obtain ⟨m, w⟩ := other_edge g h (x:=y) (by omega) k d t
      exact lit_sat (List.mem_append.mpr (Or.inr m)) w
    · obtain ⟨m, w⟩ := other_edge g h a (by omega) d f
      exact lit_sat (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr m)))) w
  · obtain ⟨m, w⟩ := other_edge g h a b d e
    exact lit_sat (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl m)))) w

theorem encode_sound (g : OK n E) (h : Fits n E D) : CNF.Sat (assign n E) (formula n D) := by
  apply CNF.sat_of_all_mem_sat
  intro q hq
  change q ∈ (rows n D).toArray at hq
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_toArray.mp hq)
  obtain ⟨y,hy,hq⟩ := List.mem_flatMap.mp hq
  have a := List.mem_range.mp hx
  have b := List.mem_range.mp hy
  rcases List.mem_append.mp hq with p | t
  · exact pos_sat g h a b p
  · obtain ⟨z,hz,t⟩ := List.mem_flatMap.mp t
    exact tri_sat g h a b (List.mem_range.mp hz) t

def check (n fuel : Nat) (M : Mat) (p : Array LRAT.IntAction) :=
  LRAT.check p (formula n (domains (reduce n fuel M)))

theorem check_sound {fuel : Nat} {M : Mat} {p : Array LRAT.IntAction}
    (success : check n fuel M p = true) (g : OK n E) : ¬Fits n E (domains M) := by
  intro h
  have a := encode_sound g (reduce_sound g fuel M h)
  have b := LRAT.check_sound _ _ success (assign n E)
  rw [CNF.sat_def,b] at a
  contradiction

end Schur.Encoding
