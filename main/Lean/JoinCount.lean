import JoinShape

/-! Counts before reducing by any symmetry.  The product of the two
lists is used in the statement.  Its length is reduced by a lemma
before the numerical certificate is checked. -/
namespace Schur.Join
open Sixteen Walk Fourteen
variable {m : Tables} {b t n : Nat} {u v : Nat → Nat}

def cuts (b : Nat) (m : Tables) : Bool :=
  (m.left.length == b && m.right.length == 5 || m.left.length == 5 && m.right.length == b) &&
  m.rest.length+b == 9

def layouts (b : Nat) : List Tables :=
  ([U,T].flatMap fun x => [U,T].flatMap fun y => [U,T].flatMap fun t =>
    (List.range 15).map fun r => Tables.mk 15 15 15 x y t r).filter (cuts b)

theorem which : m ∈ layouts b ↔ FlatKind b m ∧ m.root < m.nt ∧
    (m.X = U ∨ m.X = T) ∧ (m.Y = U ∨ m.Y = T) ∧ (m.T = U ∨ m.T = T) := by
  cases m with
  | mk a d n x y t r =>
    simp only [layouts,List.mem_filter,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
      or_false,List.mem_map,List.mem_range,Tables.mk.injEq,cuts,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,FlatKind]
    constructor
    · rintro ⟨⟨x',hx,y',hy,t',ht,r',hr,h1,h2,h3,h4,h5,h6,h7⟩,h8,h9⟩
      subst a d n x y t r
      exact ⟨⟨rfl,rfl,rfl,h8,h9⟩,hr,hx,hy,ht⟩
    rintro ⟨⟨rfl,rfl,rfl,h8,h9⟩,hr,hx,hy,ht⟩
    exact ⟨⟨x,hx,y,hy,t,ht,r,hr,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h8,h9⟩

theorem highType (h : Listed n t) (s : n = 15) : t=U ∨ t=T :=
  (h.resolve_left (fun a => by have := a.1;omega)).2

theorem Compatible.inLayouts (p : Compatible m u v) (h : FlatKind b m) : m ∈ layouts b :=
  which.mpr ⟨h,p.root,highType p.shapes.1 h.1,highType p.shapes.2.1 h.2.1,
    highType p.shapes.2.2 h.2.2.1⟩

def leftOrd (m : Tables) := order m.T m.nt 0 m.root
def rightOrd (m : Tables) := order m.T m.nt 1 m.root

theorem Compatible.both (p : Compatible m u v) (h : FlatKind b m) :
    (leftOrd m).map u ∈ walks m.X m.left.length ∧
    (rightOrd m).map v ∈ walks m.Y m.right.length := by
  have t := highType p.shapes.2.2 h.2.2.1
  have a := Or.inl (b:=m.nt=16) h.2.2.1
  exact ⟨receiver t a (by decide : 0 < 2) p.root p.agreeX (fun _ e => h.1 ▸ p.left.1 _ e),
    receiver t a (by decide : 1 < 2) p.root p.agreeY (fun _ e => h.2.1 ▸ p.right.1 _ e)⟩

def lookup (L W : List Nat) (a : Nat) := (W[L.idxOf a]?).getD 0

theorem lookup_map {L Q : List Nat} (f : FixedOn Q n u) (p : L.Perm Q) :
    lookup L (L.map u) = u := by
  funext a
  unfold lookup
  rw [List.getElem?_map]
  by_cases h : a ∈ L
  · have l := List.idxOf_lt_length_iff.mpr h
    rw [List.getElem?_eq_getElem l,List.getElem_idxOf l]
    rfl
  have b : L.length ≤ L.idxOf a := Nat.le_of_not_gt (fun q => h (List.idxOf_lt_length_iff.mp q))
  rw [List.getElem?_eq_none b,f.2.2 a (fun z => h (p.mem_iff.mpr z))]
  rfl

abbrev Key := Tables × List Nat × List Nat
def allKeys (b : Nat) : List Key :=
  (layouts b).flatMap fun m => (walks m.X m.left.length).flatMap fun q =>
    (walks m.Y m.right.length).map fun z => (m,q,z)

theorem Compatible.key (p : Compatible m u v) (h : FlatKind b m) :
    ∃ q z, (m,q,z) ∈ allKeys b ∧ lookup (leftOrd m) q = u ∧ lookup (rightOrd m) z = v := by
  have t := highType p.shapes.2.2 h.2.2.1
  have q := orderOK t (.inl h.2.2.1) ⟨m.root,by have := h.2.2.1;have := p.root;omega⟩
  obtain ⟨a,d⟩ := p.both h
  refine ⟨_,_,List.mem_flatMap.mpr ⟨m,p.inLayouts h,List.mem_flatMap.mpr
    ⟨_,a,List.mem_map.mpr ⟨_,d,rfl⟩⟩⟩,?_,?_⟩
  · exact lookup_map p.left (q ⟨0,by decide⟩).1
  exact lookup_map p.right (q ⟨1,by decide⟩).1

def number (t n : Nat) : Nat := if n=5 then 110 else if t=U then 120 else 144

theorem count (a : t = U ∨ t = T) (e : n = 4 ∨ n = 5) :
    (walks t n).length = number t n := by
  rcases a with rfl|rfl <;> rcases e with rfl|rfl
  · exact U4
  · exact U5
  · exact T4
  exact T5

theorem constantSum {α : Type} (L : List α) (n : Nat) :
    (L.map (fun _ => n)).sum = L.length*n := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih,Nat.succ_mul,Nat.add_comm]

def sumOfProducts (b : Nat) :=
  ((layouts b).map (fun m => number m.X m.left.length * number m.Y m.right.length)).sum

theorem size (e : b=4 ∨ b=5) : (allKeys b).length = sumOfProducts b := by
  unfold allKeys sumOfProducts
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro m hm
  obtain ⟨h,_,x,y,_⟩ := which.mp hm
  have p := h.2.2.2.1
  simp only [List.length_flatMap,List.length_map,constantSum]
  rw [count x (by omega),count y (by omega)]

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
theorem boundFive : (layouts 5).length = 40 ∧ (allKeys 5).length = 484000 := by
  rw [size (.inr rfl)]
  decide +kernel

theorem boundFour : (layouts 4).length = 80 ∧ (allKeys 4).length = 1161600 := by
  rw [size (.inl rfl)]
  decide +kernel
end Schur.Join
