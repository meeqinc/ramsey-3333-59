import PentCodes
import RectTwin

/-! Read the five neighbours in a row chart in the cyclic order used
by the projections.  No permutation of the labels of the columns. -/
namespace Schur.Join.Rect.Pentagon
open Sixteen Board Fourteen Slots

def around (t a c : Nat) := (List.range 16).filter fun b => b != a && xInk t a b == c

def follow (E : Edges) (b : Nat) (s : List Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let d := ((s.filter fun x => E b x == 1).head?).getD 16
    d :: follow E d (s.erase d) k

def wheel (t a c : Nat) :=
  let s := around t a c
  let b := s.head?.getD 16
  b :: follow (localColors (xInk t) c) b (s.erase b) 4

def circuit (E : Edges) : List Nat → Bool
  | [x,y,z,p,q] =>
    E x y == 1 && E x z == 2 && E x p == 2 && E x q == 1 &&
    E y z == 1 && E y p == 2 && E y q == 2 && E z p == 1 && E z q == 2 && E p q == 1
  | _ => false

def valid (t a c : Nat) :=
  let w := wheel t a c
  let s := around t a c
  s.length == 5 && decide w.Nodup && w.all (s.contains ·) && circuit (localColors (xInk t) c) w

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem scan : ([U,T].all fun t => (List.range 16).all fun a =>
    [1,2,3].all fun c => valid t a c) = true := by
  decide +kernel

variable {F E : Edges} {t u a c m n : Nat} {S J : List Nat} {f : Nat → Nat}

theorem circuitSpec (h : circuit E S = true) : Cycle E 1 2 S := by
  match S with
  | [x,y,z,p,q] =>
    simp only [circuit,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨x,y,z,p,q,rfl,by unfold CycleEdges; grind⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => contradiction

theorem info (t0 : t=U ∨ t=T) (ha : a<16) (hc : c ∈ [1,2,3]) :
    (wheel t a c).Nodup ∧ (∀ i ∈ wheel t a c, i<16 ∧ i≠a ∧ xInk t a i=c) ∧
     Cycle (localColors (xInk t) c) 1 2 (wheel t a c) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp scan t (by simp [t0])) a (List.mem_range.mpr ha)) c hc
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h
  refine ⟨h.1.1.2,?_,circuitSpec h.2⟩
  intro i hi
  simpa [around] using (h.1.2 i hi)

theorem routed (cy : Cycle E 1 2 S) (nd : S.Nodup)
    (eq : ∀ i ∈ S, ∀ j ∈ S, i≠j → E i j = F (f i) (f j)) :
    Cycle F 1 2 (S.map f) := by
  obtain ⟨i,j,k,l,r,rfl,edges⟩ := cy
  refine ⟨f i,f j,f k,f l,f r,rfl,?_⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
  unfold CycleEdges at *
  grind

theorem rows (p : Base F 16 m t u) (t0 : t=U ∨ t=T) (ha : a<16) (hc : c ∈ [1,2,3]) :
    let S := (wheel t a c).map row
    S.Nodup ∧ (∀ i ∈ S, i < 17) ∧ S ⊆ nbr F (List.range (size 16 m)) (row a) c ∧
      Cycle (localColors F c) 1 2 S := by
  obtain ⟨nd,all,cy⟩ := info t0 ha hc
  refine ⟨nd.map row (fun _ _ e => different e),?_,?_,routed cy nd ?_⟩
  · intro i h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact rowLt (all j hj).1 0
  · intro i h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    obtain ⟨low,ne,val⟩ := all j hj
    refine (nbr_mem p.good).mpr ⟨List.mem_range.mpr (rowLt low m),different ne,?_⟩
    exact (p.rows _ _ ha low (Ne.symm ne)).trans val
  intro i hi j hj ne
  exact congrArg (lower c) (p.rows _ _ (all i hi).1 (all j hj).1 ne).symm

theorem applied (p : Base F 16 m t u) (t0 : t=U ∨ t=T) (ha : a<16)
    (hc : c ∈ [1,2,3]) (mid : Medium F (size 16 m) (row a) c)
    (nd : J.Nodup) (inside : ∀ j ∈ J, j<m ∧ F (row a) (col 16 j)=c) (small : J.length≤3) :
    ∃ y < 651, ∃ s ∈ circles (named y), ∀ mask,
      ticket (localColors F c) (trim mask ((wheel t a c).map row)) (J.map (col 16))
        ∈ choices (named y) J.length mask s := by
  obtain ⟨nd₀,under,sub,r⟩ := rows p t0 ha hc
  have l : (J.map (col 16)).length = J.length := by simp
  rw [← l]
  refine necessary mid r (List.nodup_append.mpr ⟨nd₀,?_,?_⟩) ?_ (l ▸ small)
  · exact nd.map (col 16) (by intro i j ij;unfold col;omega)
  · intro i hi j hj e
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    have z := under _ hi
    unfold col at e
    omega
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact sub h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  obtain ⟨low,z⟩ := inside _ hk
  exact (nbr_mem p.good).mpr ⟨List.mem_range.mpr (colLt low _),Ne.symm (outsideRow ha k),z⟩

end Schur.Join.Rect.Pentagon
