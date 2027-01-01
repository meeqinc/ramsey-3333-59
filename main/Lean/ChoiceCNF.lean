import GraphCNF
/-!
Additional disjunctions of partial colourings. Selector and padding numbers
are data, with freshness and distinctness checked for the selectors. Padding
requires no side condition. The theorem is about the initial edge domains
and the disjunctions, independently of how the cases were enumerated.
-/
open Std.Sat Std.Tactic.BVDecide
namespace Schur.Encoding.Augmented

structure Fact where
  x : Nat
  y : Nat
  c : Nat
  pad : Nat
  deriving Repr

structure OptionRow where
  tag : Nat
  edges : List Fact
  deriving Repr

structure Choice where
  options : List OptionRow
  pad : Nat
  deriving Repr

def Fact.Holds (n : Nat) (E : Edges) (z : Fact) : Prop :=
  z.x < n ∧ z.y < z.x ∧ z.c < 4 ∧ E z.x z.y = z.c

def OptionRow.Holds (n : Nat) (E : Edges) (p : OptionRow) : Prop :=
  ∀ z ∈ p.edges, z.Holds n E

def Compatible (n : Nat) (E : Edges) (B : List Choice) : Prop :=
  ∀ b ∈ B, ∃ p ∈ b.options, p.Holds n E

def pool (B : List Choice) := B.flatMap Choice.options
def bound (n : Nat) := 4 * startRow n
def goodNames (n : Nat) (B : List Choice) : Bool :=
  (pool B).all (fun w => decide (bound n ≤ w.tag)) &&
    decide (((pool B).map OptionRow.tag).Nodup)

def padded (p : L) (m : Nat) : List C :=
  [.ofLiterals [p,(m,true)], .ofLiterals [p,(m,false)]]

def imply (D : Domains) (sel : Nat) (z : Fact) : List C :=
  if (D z.x z.y).contains z.c then
    if D z.x z.y == [z.c] then []
    else [.ofLiterals [(sel,false),(atom z.x z.y z.c,true)]]
  else padded (sel,false) z.pad

def disj (b : Choice) : List C :=
  match b.options with
  | [p] => padded (p.tag,true) b.pad
  | _ => [.ofLiterals (b.options.map fun p => (p.tag,true))]

def block (D : Domains) (b : Choice) : List C :=
  b.options.flatMap (fun p => p.edges.flatMap (imply D p.tag)) ++ disj b

def compiled (n : Nat) (D : Domains) (B : List Choice) : CNF Nat :=
  ⟨(rows n D ++ B.flatMap (block D)).toArray⟩

def verify (n fuel : Nat) (M : Mat) (B : List Choice) (proof : Array LRAT.IntAction) : Bool :=
  goodNames n B && LRAT.check proof (compiled n (domains (reduce n fuel M)) B)

variable {n : Nat} {E : Edges} {B : List Choice} {D : Domains}

theorem below {x y c : Nat} (a : x < n) (b : y < x) (h : c < 4) :
    atom x y c < bound n := by
  have w := start_mono (x:=x+1) (u:=n) a
  rw [start_succ] at w
  unfold atom bound
  omega

noncomputable def val (n : Nat) (E : Edges) (B : List Choice) (v : Nat) : Bool := by
  classical
  exact if v < bound n then assign n E v
        else decide (∃ p ∈ pool B, p.tag = v ∧ p.Holds n E)

theorem val_atom {x y c : Nat} (a : x < n) (b : y < x) (h : c < 4) :
    val n E B (atom x y c) = assign n E (atom x y c) := by
  simp [val, below a b h]

theorem unique {A : List OptionRow} (hu : (A.map OptionRow.tag).Nodup)
    {p q : OptionRow} (hp : p ∈ A) (hq : q ∈ A) (e : p.tag = q.tag) : p = q := by
  induction A with
  | nil => contradiction
  | cons b L ih =>
    rw [List.map_cons,List.nodup_cons] at hu
    rcases List.mem_cons.mp hp with ep | hp1 <;> rcases List.mem_cons.mp hq with eq | hq1
    · exact ep.trans eq.symm
    · subst p
      exact False.elim (hu.1 (List.mem_map.mpr ⟨_,hq1,e.symm⟩))
    · subst q
      exact False.elim (hu.1 (List.mem_map.mpr ⟨_,hp1,e⟩))
    · exact ih hu.2 hp1 hq1

theorem val_tag (u : goodNames n B = true) {p : OptionRow} (hp : p ∈ pool B) :
    val n E B p.tag = true ↔ p.Holds n E := by
  simp only [goodNames, Bool.and_eq_true] at u
  obtain ⟨h,t⟩ := u
  have hn := of_decide_eq_true (List.all_eq_true.mp h p hp)
  simp only [val,ite_eq_right (Nat.not_lt.mpr hn),decide_eq_true_eq]
  constructor
  · rintro ⟨q,hq,e,g⟩
    exact (unique (of_decide_eq_true t) hq hp e) ▸ g
  · intro h
    exact ⟨p,hp,rfl,h⟩

theorem base_clause (g : OK n E) (fit : Fits n E D) {q : C} (u : q ∈ rows n D) :
    CNF.Clause.Sat (val n E B) q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp u
  obtain ⟨y,hy,hq⟩ := List.mem_flatMap.mp hq
  have a := List.mem_range.mp hx
  have b := List.mem_range.mp hy
  rcases List.mem_append.mp hq with p | t
  · unfold positive at p
    split at p
    · rw [List.mem_singleton] at p
      subst q
      have hh := List.mem_range.mp (g.uses x hx y (List.mem_range.mpr (by omega)) (by omega))
      apply lit_sat (a:=atom x y (E x y)) (b:=true)
      · exact List.mem_map.mpr ⟨_,fit x a y b,rfl⟩
      · rw [val_atom a b hh]
        exact (assign_iff g a b hh).mpr rfl
    · contradiction
  · obtain ⟨z,hz,t⟩ := List.mem_flatMap.mp t
    have k := List.mem_range.mp hz
    obtain ⟨c,cm,rfl⟩ := List.mem_map.mp t
    have d := List.mem_range.mp (List.mem_filter.mp cm).1
    by_cases e : E x y = c
    · by_cases f : E x z = c
      · have v := g.triangle x hx y (List.mem_range.mpr (by omega))
          z (List.mem_range.mpr (by omega)) (by omega) (by omega) (by omega) (e.trans f.symm)
        rw [e] at v
        obtain ⟨m,w⟩ := other_edge g fit (x:=y) (by omega) k d v
        exact lit_sat (List.mem_append.mpr (Or.inr m)) ((val_atom (by omega) k d).trans w)
      · obtain ⟨m,w⟩ := other_edge g fit a (by omega) d f
        exact lit_sat (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr m))))
          ((val_atom a (by omega) d).trans w)
    · obtain ⟨m,w⟩ := other_edge g fit a b d e
      exact lit_sat (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl m))))
        ((val_atom a b d).trans w)

theorem pad_sat {f : Nat → Bool} {a m : Nat} {b : Bool} {q : C}
    (u : q ∈ padded (a,b) m) (v : f a = b) : CNF.Clause.Sat f q := by
  simp only [padded,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl | rfl <;> exact lit_sat (by simp) v

theorem imply_sat (g : OK n E) (fit : Fits n E D) (u : goodNames n B = true)
    {p : OptionRow} (hp : p ∈ pool B) {z : Fact} (hz : z ∈ p.edges)
    {q : C} (hq : q ∈ imply D p.tag z) : CNF.Clause.Sat (val n E B) q := by
  by_cases s : val n E B p.tag = true
  · obtain ⟨a,b,d,e⟩ := (val_tag u hp).mp s z hz
    have m := fit z.x a z.y b
    rw [e] at m
    simp only [imply,List.contains_iff_mem.mpr m,ite_true] at hq
    split at hq
    · contradiction
    · rw [List.mem_singleton] at hq
      subst q
      exact lit_sat (by simp) ((val_atom a b d).trans ((assign_iff g a b d).mpr e))
  · have v := Bool.eq_false_iff.mpr s
    unfold imply at hq
    split at hq
    · split at hq
      · contradiction
      · rw [List.mem_singleton] at hq
        subst q
        exact lit_sat (by simp) v
    · exact pad_sat hq v

theorem disj_sat {b : Choice} {p : OptionRow} {q : C} {f : Nat → Bool}
    (hp : p ∈ b.options) (v : f p.tag = true) (hq : q ∈ disj b) :
    CNF.Clause.Sat f q := by
  unfold disj at hq
  split at hq
  · rename_i w e
    rw [e,List.mem_singleton] at hp
    subst p
    exact pad_sat hq v
  · rw [List.mem_singleton] at hq
    subst q
    exact lit_sat (List.mem_map.mpr ⟨_,hp,rfl⟩) v

theorem compiled_sat (g : OK n E) (fit : Fits n E D) (u : goodNames n B = true)
    (h : Compatible n E B) : CNF.Sat (val n E B) (compiled n D B) := by
  apply CNF.sat_of_all_mem_sat
  intro q hq
  change q ∈ (rows n D ++ B.flatMap (block D)).toArray at hq
  rcases List.mem_append.mp (List.mem_toArray.mp hq) with a | b
  · exact base_clause g fit a
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp b
  rcases List.mem_append.mp mem with d | k
  · obtain ⟨p,hp,t⟩ := List.mem_flatMap.mp d
    obtain ⟨z,hz,l⟩ := List.mem_flatMap.mp t
    exact imply_sat g fit u (List.mem_flatMap.mpr ⟨_,hb,hp⟩) hz l
  · obtain ⟨p,hp,w⟩ := h b hb
    have v := (val_tag (E:=E) u (p:=p) (List.mem_flatMap.mpr ⟨_,hb,hp⟩)).mpr w
    exact disj_sat hp v k

theorem verify_sound {fuel : Nat} {M : Mat} {p : Array LRAT.IntAction}
    (ok : verify n fuel M B p = true) (g : OK n E) (h : Fits n E (domains M)) :
    ¬ Compatible n E B := by
  intro compat
  simp only [verify, Bool.and_eq_true] at ok
  obtain ⟨v,u⟩ := ok
  have a := compiled_sat g (reduce_sound g fuel M h) v compat
  have b := LRAT.check_sound _ _ u (val n E B)
  rw [CNF.sat_def,b] at a
  contradiction

end Schur.Encoding.Augmented
