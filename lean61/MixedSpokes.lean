import MixedPath

/-! In a 15-row chart the colour-1 neighbours of a row form an
ordered path or an ordered cycle. Roles 0 and 1 are the endpoints
and the interior of the path; role 2 means a full cycle. -/
namespace Schur.Join.Rect.Half
open Board Sixteen Fourteen Pentagon Slots Reorder
variable {F : Edges} {a b t u n : Nat} {S : List Nat}

def chain (t a : Nat) :=
  let q := wheel t a 1
  if q.contains 15 then (q.drop (q.idxOf 15 + 1)) ++ q.take (q.idxOf 15) else q

def spoke (t a : Nat) := (List.range 15).filter fun b => b != a && xInk t a b == 1
def role (t a b : Nat) :=
  let h := spoke t a
  if h.length = 5 then 2 else ((h.filter fun v => v != b && xInk t b v == 2).length-1)
def namedRole (k j : Nat) := if k=5 then 2 else if j=0 ∨ j=3 then 0 else 1

def fourBool (E : Edges) : List Nat → Bool
  | [i,j,k,l] => E i j==1 && E i k==2 && E i l==2 && E j k==1 && E j l==2 && E k l==1
  | _ => false

def spokes (t a : Nat) :=
  let h := chain t a
  let q := spoke t a
  let v := localColors (xInk t) 1
  decide h.Nodup && h.all q.contains && q.all h.contains &&
    (fourBool v h || circuit v h) &&
    ((List.range h.length).all fun i => role t a (nth h i) == namedRole h.length i) &&
    q.all fun b => role t a b == 2 || role t b a == 2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 14000 in
theorem rowsOk (x : t=U ∨ t=T) : (List.range 15).all (spokes t) = true := by
  rcases x with rfl|rfl <;> decide +kernel

theorem fourSpec {E} (h : fourBool E S = true) : Four E S := by
  match S with
  | [x,y,z,v] => exact ⟨x,y,z,v,rfl,by simpa [fourBool,and_assoc] using h⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => contradiction

structure Info (t a : Nat) : Prop where
  nd : (chain t a).Nodup
  edge : ∀ b ∈ chain t a, b<15 ∧ b≠a ∧ xInk t a b = 1
  covers : ∀ b ∈ spoke t a, b ∈ chain t a
  type : Four (localColors (xInk t) 1) (chain t a) ∨
    Cycle (localColors (xInk t) 1) 1 2 (chain t a)
  roles : ∀ i<(chain t a).length,
    role t a (nth (chain t a) i) = namedRole (chain t a).length i
  full : ∀ b ∈ spoke t a, role t a b = 2 ∨ role t b a = 2

theorem classify (x : t=U ∨ t=T) (ha : a<15) : Info t a := by
  have h := List.all_eq_true.mp (rowsOk x) a (List.mem_range.mpr ha)
  simp only [spokes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true,beq_iff_eq,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨nd,inside⟩,v⟩,s⟩,j⟩,k⟩ := h
  refine ⟨nd,?_,v,s.imp fourSpec circuitSpec,j,k⟩
  intro b hb
  simpa [spoke] using inside b hb

theorem onRows (q : Grid F n t u) (x : t=U ∨ t=T) (ha : a<15) :
    let S := (chain t a).map row
    let E := localColors F 1
    S.Nodup ∧ (∀ i∈S, i<16) ∧ S ⊆ nbr F (List.range (size 15 n)) (row a) 1 ∧
    (Four E S ∨ Cycle E 1 2 S) := by
  have h := classify x ha
  have e (i) (hi : i ∈ chain t a) (j) (hj : j ∈ chain t a) (d : i≠j) :
      localColors (xInk t) 1 i j = localColors F 1 (row i) (row j) := by
    rw [localColors,localColors,q.chart.rows _ _ (h.edge i hi).1 (h.edge j hj).1 d]
    rfl
  refine ⟨h.nd.map row (fun _ _ r => different r),?_,?_,
    h.type.imp (fun l => transfer l h.nd e) (fun l => routed l h.nd e)⟩
  · intro i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact rowLt (h.edge _ hb).1 0
  intro i hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  obtain ⟨r,s,v⟩ := h.edge _ hb
  exact (nbr_mem q.chart.good).mpr ⟨List.mem_range.mpr (rowLt r n),different s,
    (q.chart.rows _ _ ha r (Ne.symm s)).trans v⟩

end Schur.Join.Rect.Half
