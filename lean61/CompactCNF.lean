import ChoiceCNF

/-! A checked change of variables. Two alternatives for one edge may be
represented by opposite signs of one SAT variable. The map need not be
trusted: every occurrence that uses an identification must have a domain
witness. Clauses can be omitted, and all retained clauses are proved true
under the valuation induced by a putative colouring. -/
open Std.Sat Std.Tactic.BVDecide
namespace Schur.Encoding.Compact
open Augmented

structure Code where
  slot : Nat
  flip : Bool
  x : Nat := 0
  y : Nat := 0
  a : Nat := 0
  b : Nat := 0
  deriving Inhabited

structure Map where
  fwd : Array Code
  back : Array Nat

def Map.code (R : Map) (v : Nat) : Code :=
  R.fwd[v]?.getD {slot := R.back.size + (v - R.fwd.size), flip := false}

def Map.origin (R : Map) (v : Nat) : Nat :=
  R.back[v]?.getD (R.fwd.size + (v - R.back.size))

def Map.accept (R : Map) (n : Nat) (D : Domains) (v : Nat) : Bool :=
  let c := R.code v
  let u := R.origin c.slot
  if c.flip then decide (c.x < n ∧ c.y < c.x ∧ c.a < 4 ∧ c.b < 4 ∧ c.a ≠ c.b ∧
    u = atom c.x c.y c.a ∧ v = atom c.x c.y c.b ∧ D c.x c.y = [c.a,c.b])
  else u == v

def Map.image (R : Map) (l : L) : L :=
  let c := R.code l.1
  (c.slot, if c.flip then !l.2 else l.2)

def Map.rename (R : Map) (q : C) : C := .ofLiterals (q.literals.map R.image)

def simple (n : Nat) (D : Domains) (B : List Choice) : List C :=
  let edges := (List.range n).flatMap fun x => (List.range x).flatMap fun y =>
    if (D x y).length > 2 then positive D x y else []
  let tri := (List.range n).flatMap fun x => (List.range x).flatMap fun y =>
    (List.range y).flatMap (triangles D x y)
  edges ++ tri ++ B.flatMap (block D)

def auditMap (n : Nat) (D : Domains) (R : Map) (L : List C) : Bool :=
  L.all (fun q => q.literals.all (fun z => R.accept n D z.1))

def cnf (R : Map) (L : List C) : CNF Nat := ⟨(L.map R.rename).toArray⟩

def verify (n fuel : Nat) (M : Mat) (B : List Choice) (R : Map) (p : Array LRAT.IntAction) : Bool :=
  let D := domains (reduce n fuel M)
  let L := simple n D B
  goodNames n B && auditMap n D R L && LRAT.check p (cnf R L)

variable {n : Nat} {E : Edges} {D : Domains} {B : List Choice} {R : Map}

theorem survives {q : C} (hq : q ∈ simple n D B) :
    q ∈ (compiled n D B).clauses := by
  unfold simple at hq
  change q ∈ (rows n D ++ B.flatMap (block D)).toArray
  apply List.mem_toArray.mpr
  rcases List.mem_append.mp hq with edge | opt
  · apply List.mem_append.mpr
    left
    rcases List.mem_append.mp edge with e|t
    · obtain ⟨x,hx,a⟩ := List.mem_flatMap.mp e
      obtain ⟨y,hy,b⟩ := List.mem_flatMap.mp a
      unfold rows
      apply List.mem_flatMap.mpr
      refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_append.mpr (Or.inl ?_)⟩⟩
      split at b
      · exact b
      · contradiction
    obtain ⟨x,hx,a⟩ := List.mem_flatMap.mp t
    obtain ⟨y,hy,b⟩ := List.mem_flatMap.mp a
    unfold rows
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_append.mpr (Or.inr b)⟩⟩
  exact List.mem_append.mpr (Or.inr opt)

theorem opposite (g : OK n E) (fit : Fits n E D) {x y a b : Nat}
    (hx : x < n) (hy : y < x) (ha : a < 4) (hb : b < 4) (ne : a ≠ b)
    (dom : D x y = [a,b]) :
    val n E B (atom x y a) = !val n E B (atom x y b) := by
  rw [val_atom hx hy ha,val_atom hx hy hb]
  have h := fit x hx y hy
  rw [dom,List.mem_cons,List.mem_singleton] at h
  have eq1 := assign_iff g hx hy ha
  have eq2 := assign_iff g hx hy hb
  rcases h with p|p
  · rw [eq1.mpr p,Bool.eq_false_iff.mpr (fun t => ne (p.symm.trans (eq2.mp t)))]
    rfl
  rw [eq2.mpr p,Bool.eq_false_iff.mpr (fun t => ne ((eq1.mp t).symm.trans p))]
  rfl

theorem image_true (g : OK n E) (fit : Fits n E D) {i : Nat} {b : Bool}
    (good : R.accept n D i = true) (truth : val n E B i = b) :
    (val n E B ∘ R.origin) (R.image (i,b)).1 = (R.image (i,b)).2 := by
  simp only [Map.image, Function.comp_apply]
  simp only [Map.accept] at good
  split at good
  · rename_i f
    obtain ⟨hx,hy,ha,hb,ne,u,v,w⟩ := of_decide_eq_true good
    rw [ite_eq_left f,u,opposite g fit hx hy ha hb ne w,← v,truth]
  · rename_i f
    rw [ite_eq_right f,beq_iff_eq.mp good,truth]

theorem compact_sat (g : OK n E) (fit : Fits n E D) (names : goodNames n B = true)
    (ok : auditMap n D R (simple n D B) = true) (h : Compatible n E B) :
    CNF.Sat (val n E B ∘ R.origin) (cnf R (simple n D B)) := by
  have hc := compiled_sat g fit names h
  rw [CNF.sat_def,CNF.eval,Array.all_eq_true_iff_forall_mem] at hc
  apply CNF.sat_of_all_mem_sat
  intro q hq
  change q ∈ ((simple n D B).map R.rename).toArray at hq
  obtain ⟨c,cm,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hq)
  have tc := hc c (survives cm)
  rw [CNF.Clause.eval,List.any_eq_true] at tc
  obtain ⟨⟨i,b⟩,mem,v⟩ := tc
  have ok' := List.all_eq_true.mp (List.all_eq_true.mp ok c cm) (i,b) mem
  have e : val n E B i = b := beq_iff_eq.mp v
  have tt := image_true g fit (R:=R) (i:=i) ok' e
  apply lit_sat _ tt
  exact List.mem_map.mpr ⟨_,mem,rfl⟩

theorem verify_sound {M : Mat} {fuel : Nat} {p : Array LRAT.IntAction}
    (success : verify n fuel M B R p = true) (g : OK n E) (fit : Fits n E (domains M)) :
    ¬ Compatible n E B := by
  intro h
  simp only [verify,Bool.and_eq_true] at success
  obtain ⟨⟨names,mapping⟩,pass⟩ := success
  have ok := compact_sat g (reduce_sound g fuel M fit) names mapping h
  have bad := LRAT.check_sound _ _ pass (val n E B ∘ R.origin)
  rw [CNF.sat_def,bad] at ok
  contradiction

/-- Concrete numbering for the solver. No part of the proof depends on this
implementation; auditMap also accepts other certified signed renamings. -/
def number (n : Nat) (D : Domains) : Map := Id.run do
  let mut f := Array.replicate (bound n) (default : Code)
  let mut b := #[]
  for x in [:n] do
    for y in [:x] do
      match D x y with
      | [] | [_] => pure ()
      | [a,c] =>
        f := f.set! (atom x y a) {slot := b.size, flip := false}
        f := f.set! (atom x y c) {slot := b.size, flip := true, x, y, a, b := c}
        b := b.push (atom x y a)
      | ds =>
        for c in ds do
          f := f.set! (atom x y c) {slot := b.size, flip := false}
          b := b.push (atom x y c)
  return ⟨f,b⟩
end Schur.Encoding.Compact
