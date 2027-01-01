import HoleEnd

/-! Search inside one of the 651 labelled 14-vertex charts. The keys
store only the observed colours and forget vertex names. We ask only
for completeness on true partial configurations, so early acceptance
on fewer than six vertices is harmless. -/
namespace Schur.Join.Rect.Finish
open Board Sixteen Fourteen Slots Pentagon
variable {F : Edges} {t x y c : Nat} {A : List Nat} {g m : Nat → Nat}

def stripe (t x c : Nat) :=
  bits ((List.range 14).filter fun i => i != x && paint t i x == c)

def tape (F : Edges) : List Nat → List (List Nat)
  | [] => []
  | x :: L => (L.map fun y => F y x) :: tape F L

def trim (t x : Nat) (D T : List Nat) :=
  List.zipWith (fun d c => d &&& stripe t x c) D T

def dfs (t : Nat) : List (List Nat) → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | T :: q, d :: ds => (List.range 14).any fun x =>
      d.testBit x && (let s := trim t x ds T
                      s.all (fun v => v != 0) && dfs t q s)

theorem trimEq (m : Nat → Nat) (A : List Nat) :
    trim t x (A.map m) (A.map fun y => F y c) =
      A.map fun y => m y &&& stripe t x (F y c) := by
  induction A with
  | nil => rfl
  | cons i A ih => simp [trim] at ih ⊢

theorem found (h : Placing F A t g) (nd : A.Nodup)
    (ok : ∀ i ∈ A, (m i).testBit (g i) = true) :
    dfs t (tape F A) (A.map m) = true := by
  induction A generalizing m with
  | nil => rfl
  | cons i A ih =>
    have ni := List.nodup_cons.mp nd
    have b : i∈i::A := List.mem_cons_self
    have mem (j) (hj : j∈A) := List.mem_cons_of_mem i hj
    have sub : Placing F A t g :=
      ⟨fun _ k => h.low _ (mem _ k),fun _ k _ l => h.single _ (mem _ k) _ (mem _ l),
        fun _ k _ l => h.dots _ (mem _ k) _ (mem _ l)⟩
    let z := fun y => m y &&& stripe t (g i) (F y i)
    have valid : ∀ j∈A, (z j).testBit (g j) = true := by
      intro j hj
      have ne : j≠i := fun e => ni.1 (e ▸ hj)
      have r := mem _ hj
      rw [show z j = m j &&& stripe t (g i) (F j i) from rfl,
        Nat.testBit_and,ok _ r,Bool.true_and]
      exact marked (List.mem_filter.mpr ⟨List.mem_range.mpr (h.low j r),
        by simp [h.single _ r _ b ne,h.dots _ r _ b ne]⟩)
    rw [tape,List.map_cons,dfs]
    apply List.any_eq_true.mpr
    refine ⟨g i,List.mem_range.mpr (h.low _ b),?_⟩
    simp only [ok _ b,Bool.true_and,trimEq]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr ?_,ih sub ni.2 valid⟩
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    have q := valid _ hj
    apply bne_iff_ne.mpr
    intro e
    change z j = 0 at e
    simp [e] at q

def lowTest (T : List (List Nat)) :=
  T.length ≤ 14 && (T.length < 6 || (List.range 651).any fun y =>
    dfs (named y) T (List.replicate T.length 16383))

theorem sizeTape (F : Edges) (A : List Nat) : (tape F A).length = A.length := by
  induction A <;> simp [tape, *]

theorem lowAccept {n a : Nat} (h : Medium F n a c)
    (nd : A.Nodup) (sub : A ⊆ nbr F (List.range n) a c) (size : A.length ≤ 14) :
    lowTest (tape (localColors F c) A) = true := by
  obtain ⟨i,hi,f⟩ := h _ nd sub size
  obtain ⟨g,j⟩ := getMap f
  simp only [lowTest,sizeTape,decide_eq_true size,Bool.true_and]
  apply Bool.or_eq_true_iff.mpr
  refine .inr (List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,?_⟩)
  have big : (List.range 14).all (fun x => (16383:Nat).testBit x) = true := by decide
  have b := found (m:=fun _ => 16383) j nd
    (fun x hx => List.all_eq_true.mp big (g x) (List.mem_range.mpr (j.low _ hx)))
  have r (K : List Nat) : K.map (fun _ => 16383) = List.replicate K.length (16383:Nat) := by
    induction K with
    | nil => rfl
    | cons x K ih => simp [List.replicate_succ,ih]
  rwa [r] at b

end Schur.Join.Rect.Finish
