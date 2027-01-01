import SourceCheck

/-! If the already named vertices of a star have determined colours,
compute the forced edges of each full ray. Only off-diagonal values
are read from the input grid. -/
namespace Schur.Join.Source
open Board Encoding
variable {E D : Edges} {A B : List Nat} {d x y s a b c : Nat} {K : Grid}

def predicted (K : Grid) (s x y : Nat) := (colors K (s+x) (s+y)).headD 4

def known (K : Grid) (s d : Nat) :=
  decide (s+d ≤ 59) && (List.range d).all fun x => (List.range d).all fun y =>
    x==y || colors K (s+x) (s+y) == [predicted K s x y]

def Agrees (E D : Edges) (d : Nat) :=
  ∀ x y, x<d → y<d → x ≠ y → E x y = D x y

theorem knownSound (g : OK 59 E) (h : Fits 59 E (colors K)) (k : known K s d = true) :
    Agrees (part E s) (predicted K s) d := by
  obtain ⟨t,l⟩ := Bool.and_eq_true_iff.mp k
  have lim := of_decide_eq_true t
  intro x y p q ne
  have eq := List.all_eq_true.mp (List.all_eq_true.mp l x
    (List.mem_range.mpr p)) y (List.mem_range.mpr q)
  have single := beq_iff_eq.mp ((Bool.or_eq_true_iff.mp eq).resolve_left (mt beq_iff_eq.mp ne))
  have yes := Source.read g h (x:=s+x) (y:=s+y) (by omega) (by omega) (by omega)
  rw [single,List.mem_singleton] at yes
  exact yes

def ring (a b : Nat) : List Nat → List Cell
  | [u,v,w,t,q] => [eqCell u v a, eqCell u w b, eqCell u t b, eqCell u q a,
      eqCell v w a, eqCell v t b, eqCell v q b, eqCell w t a, eqCell w q b, eqCell t q a]
  | _ => []

theorem ringTrue (h : Cycle E a b A) : TrueOf (ring a b A) E := by
  obtain ⟨u,v,w,t,q,rfl,z⟩ := h
  simpa [ring,TrueOf,eq_iff,CycleEdges] using z

def orient (D : Edges) (a b : Nat) (A B : List Nat) :=
  if A.length = 2 ∧ D (Board.read A 0) (Board.read A 1) = b
    then ring b a (A++B) else ring a b (A++B)

theorem orientTrue (e : Agrees E D d) (nd : A.Nodup) (sub : A ⊆ List.range d)
    (h : Oriented E a b A B) : TrueOf (orient D a b A B) E := by
  have same (p : A.length=2) :
      E (Board.read A 0) (Board.read A 1) = D (Board.read A 0) (Board.read A 1) := by
    match A with
    | [u,v] =>
      simp only [List.nodup_cons,List.mem_singleton] at nd
      exact e u v (List.mem_range.mp (sub (by simp))) (List.mem_range.mp (sub (by simp))) nd.1
    | [] | [_] | _::_::_::_ => simp at p
  have t : (A.length=2 ∧ E (Board.read A 0) (Board.read A 1) = b) ↔
      (A.length=2 ∧ D (Board.read A 0) (Board.read A 1) = b) :=
    ⟨fun ⟨p,q⟩ => ⟨p,(same p).symm.trans q⟩,fun ⟨p,q⟩ => ⟨p,(same p).trans q⟩⟩
  unfold Oriented at h
  unfold orient
  split <;> rename_i l
  · rw [ite_eq_left (t.mpr l)] at h
    exact ringTrue h
  rw [ite_eq_right (mt t.mp l)] at h
  exact ringTrue h

def ray (D : Edges) (x a b c : Nat) (A B : List Nat) :=
  let P := fiber (D x) a A
  B.map (fun u => eqCell x u a) ++
    if P.length+B.length=5 then orient D b c P B else []

theorem sameFiber (e : Agrees E D d) (hx : x<d) :
    fiber (D x) a (old d x) = fiber (E x) a (old d x) := by
  apply List.filter_congr
  intro y hy
  have ne : x ≠ y := fun h => List.nodup_range.not_mem_erase (h.symm ▸ hy)
  rw [e x y hx (List.mem_range.mp (List.mem_of_mem_erase hy)) ne]

theorem rayTrue (e : Agrees E D d) (hx : x<d) (h : Ray E x a b c (old d x) B) :
    TrueOf (ray D x a b c (old d x) B) E := by
  unfold ray
  rw [sameFiber e hx]
  apply both.mpr
  constructor
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact eq_iff.mpr (h.1 u hu)
  split
  · apply orientTrue e _ _ (h.2.2 (by assumption))
    · exact List.filter_sublist.nodup (List.nodup_range.erase _)
    exact fun _ p => List.mem_of_mem_erase (inFiber.mp p).1
  simp [TrueOf]

end Schur.Join.Source
