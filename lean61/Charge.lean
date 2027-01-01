import Threshold59
/-!
Double count a colour-j edge with an i,j two-edge path attached to it.
The comparison at the selected root is a consequence, without a local
regularity assumption and without any external computation.
-/
namespace Schur
namespace Charge
variable {E : Edges} {V P : List Nat} {r x y i j : Nat}

theorem weighted (g : Good E V P) (rv : r ∈ V) (j : Nat) (f : Nat → Nat) :
    total (nbr E V r j) f = total V (fun x => bit E j r x * f x) := by
  have removal (L) (u : Nat → Nat) (a : r ∈ L) (b : u r = 0) :
      total L u = total (L.erase r) u := by
    induction L with
    | nil => simp at a
    | cons z L ih =>
      by_cases h : z=r
      · subst z; simp [b]
      · rw [List.erase_cons_tail (by simpa using h),total_cons,total_cons,ih (by simpa [Ne.symm h] using a)]
  rw [removal V _ rv (by simp [bit])]
  have miss : r ∉ V.erase r := g.vertices.not_mem_erase
  unfold nbr
  generalize V.erase r = L at *
  clear g rv
  induction L with
  | nil => simp [fiber]
  | cons z L ih =>
    simp at miss
    rw [total_cons,← ih miss.2]
    by_cases h : E r z = j <;> simp [fiber,h,bit,miss.1]

theorem interchange (g : Good E V P) (rv : r ∈ V) (yv : y ∈ V) (i j : Nat) :
    deg E (nbr E V r i) j y = deg E (nbr E V y j) i r := by
  unfold deg
  rw [weighted g rv,weighted g yv]
  exact total_eq (fun _ _ => Nat.mul_comm _ _)

def across (E : Edges) (V : List Nat) (i j r : Nat) :=
  total (nbr E V r j) (fun y => deg E (nbr E V r i) j y)

def inside (E : Edges) (V : List Nat) (i j r : Nat) :=
  total (nbr E V r j) (fun y => deg E (nbr E V r j) i y)

theorem cancellation (g : Good E V P) (i j : Nat) :
    total V (across E V i j) = total V (inside E V i j) := by
  let f := fun r y => bit E j r y * deg E (nbr E V y j) i r
  calc
    _ = total V (fun r => total V (f r)) := by
      apply total_eq
      intro r rv
      unfold across
      rw [weighted g rv]
      exact total_eq (fun y yv => congrArg (bit E j r y * ·) (interchange g rv yv i j))
    _ = total V (fun y => total V (fun r => f r y)) := swap_sum V V f
    _ = _ := by
      apply total_eq
      intro y yv
      unfold inside
      rw [weighted g yv]
      apply total_eq
      intro r rv
      unfold f
      rw [bit_symm g j r rv y yv]

theorem pickRoot (g : Good E V P) (pos : 0 < V.length) (i j : Nat) :
    ∃ r ∈ V, across E V i j r ≤ inside E V i j r := by
  apply Classical.byContradiction
  intro bad
  have each : ∀ r ∈ V, inside E V i j r + 1 ≤ across E V i j r :=
    fun r rv => Nat.lt_of_not_ge (fun h => bad ⟨r,rv,h⟩)
  have t := total_le (f:=fun r => inside E V i j r + 1) (g:=across E V i j) each
  rw [total_add,total_const,cancellation g] at t
  omega

/-- Count the ordered triple r,x,z, distinguished by a unique witness y. -/
def spoke (E : Edges) (V : List Nat) (i j r x z : Nat) :=
  bit E i r x * bit E i r z * bit E j x z *
    (if total V (fun y => bit E j r y * bit E i x y * bit E i z y) = 1 then 1 else 0)

def innerSpoke (E : Edges) (V : List Nat) (i j r : Nat) :=
  total V (fun x => total V (spoke E V i j r x))

def outerSpoke (E : Edges) (V : List Nat) (i j r : Nat) :=
  total V (fun x => total V (spoke E V i j x r))

theorem spokeSwap (E : Edges) (V : List Nat) (i j : Nat) :
    total V (innerSpoke E V i j) = total V (outerSpoke E V i j) :=
  swap_sum V V (fun r x => total V (spoke E V i j r x))

theorem weakAllEqual {f h : Nat → Nat} (ge : ∀ r ∈ V, h r ≤ f r)
    (eq : total V f = total V h) : ∀ r ∈ V, f r = h r := by
  intro r rv
  have t := total_le (L:=V.erase r) (f:=h) (g:=f)
    (fun s hs => ge s (List.mem_of_mem_erase hs))
  rw [total_erase rv,total_erase (f:=h) rv] at eq
  have a := ge r rv
  omega

def smallRoot (E : Edges) (V : List Nat) (i j r : Nat) : Prop :=
  across E V i j r < inside E V i j r ∨
  (across E V i j r = inside E V i j r ∧ outerSpoke E V i j r ≤ innerSpoke E V i j r)

theorem pickRoot2 (g : Good E V P) (pos : 0 < V.length) (i j : Nat) :
    ∃ r ∈ V, smallRoot E V i j r := by
  by_cases h : ∃ r ∈ V, across E V i j r < inside E V i j r
  · obtain ⟨r,rv,lt⟩ := h
    exact ⟨r,rv,Or.inl lt⟩
  have eq := weakAllEqual (fun r rv => Nat.le_of_not_lt
    (fun lt => h ⟨r,rv,lt⟩)) (cancellation g i j)
  apply Classical.byContradiction
  intro bad
  have each : ∀ r ∈ V, innerSpoke E V i j r + 1 ≤ outerSpoke E V i j r :=
    fun r rv => Nat.lt_of_not_ge (fun le => bad ⟨r,rv,Or.inr ⟨eq r rv,le⟩⟩)
  have t := total_le (f:=fun r => innerSpoke E V i j r + 1) (g:=outerSpoke E V i j) each
  rw [total_add,total_const,spokeSwap] at t
  omega

theorem threeDegree (g : Good E V P) (hp : P.length = 3)
    (ip : i ∈ P) (rv : r ∈ V) :
    deg E V i r ≤ 5 ∧ V.length ≤ 11 + deg E V i r := by
  have upper : ∀ k ∈ P, deg E V k r ≤ 5 := by
    intro k kp
    rw [degree_list g k r rv]
    exact (show Bound 2 5 from step (step zero)) (g.neighbors rv k)
      (by rw [List.length_erase_of_mem kp,hp])
  have b := sum_degrees g r rv
  rw [total_erase ip] at b
  have t := total_le (L:=P.erase i) (f:=fun k => deg E V k r) (g:=fun _ => 5)
    (fun k h => upper k (List.mem_of_mem_erase h))
  rw [total_const,List.length_erase_of_mem ip,hp] at t
  exact ⟨upper i ip,by omega⟩

theorem reverseNbr (g : Good E V P) (rv : r ∈ V) (h : y ∈ nbr E V r j) :
    r ∈ nbr E V y j := by
  obtain ⟨yv,ne,e⟩ := (nbr_mem g).mp h
  exact (nbr_mem g).mpr ⟨rv,Ne.symm ne,(g.symm y yv r rv).trans e⟩

theorem column (g : Good E V P) (hp : P.length = 4) (ip : i ∈ P) (jp : j ∈ P)
    (diff : i ≠ j) (rv : r ∈ V) (h : y ∈ nbr E V r j) (big : 14 ≤ deg E V j y) :
    3 ≤ deg E (nbr E V r i) j y ∧ deg E (nbr E V r i) j y ≤ 5 := by
  have yv := ((nbr_mem g).mp h).1
  have rev := reverseNbr g rv h
  have a := threeDegree (g.neighbors yv j) (by rw [List.length_erase_of_mem jp,hp])
    ((List.mem_erase_of_ne diff).mpr ip) rev
  rw [interchange g rv yv]
  have len : (nbr E V y j).length = deg E V j y := (degree_list g j y yv).symm
  unfold nbr at len ⊢
  omega

theorem row (g : Good E V P) (hp : P.length = 4) (ip : i ∈ P) (jp : j ∈ P)
    (diff : i ≠ j) (rv : r ∈ V) (h : x ∈ nbr E V r i) (full : deg E V i x = 16) :
    deg E (nbr E V r j) i x = 5 := by
  have xv := ((nbr_mem g).mp h).1
  have a := threeDegree (g.neighbors xv i) (by rw [List.length_erase_of_mem ip,hp])
    ((List.mem_erase_of_ne (Ne.symm diff)).mpr jp) (reverseNbr g rv h)
  rw [interchange g rv xv]
  have len : (nbr E V x i).length = deg E V i x := (degree_list g i x xv).symm
  unfold nbr at len ⊢
  omega

def Grid14 : Prop :=
  ∀ {E : Edges} {V P : List Nat}, Good E V P → P.length = 4 →
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ r ∈ V, deg E V i r = 16 → deg E V j r = 14 →
  (∀ x ∈ nbr E V r i, deg E (nbr E V r j) i x = 5) →
  (∀ y ∈ nbr E V r j, deg E V i y = 16 ∧ 3 ≤ deg E (nbr E V r i) j y ∧
      deg E (nbr E V r i) j y ≤ 5) →
  smallRoot E V i j r → False

theorem noUniform (test : Grid14) (g : Good E V P) (hp : P.length = 4)
    (pos : 0 < V.length) (ip : i ∈ P) (jp : j ∈ P) (diff : i ≠ j)
    (full : ∀ x ∈ V, deg E V i x = 16) (allj : ∀ x ∈ V, deg E V j x = 14) : False := by
  obtain ⟨r,rv,small⟩ := pickRoot2 g pos i j
  refine test g hp i ip j jp diff r rv (full r rv) (allj r rv) ?_ ?_ small
  · exact fun x hx => row g hp ip jp diff rv hx (full x ((nbr_mem g).mp hx).1)
  intro y hy
  have yv := ((nbr_mem g).mp hy).1
  exact ⟨full y yv,column g hp ip jp diff rv hy (Nat.le_of_eq (allj y yv).symm)⟩

theorem noAllSolo (test : Grid14) (G : F59) : ¬G.AllSolo := by
  rintro ⟨i,ip,all⟩
  have size : (G.P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,G.p]
  obtain ⟨j,je⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (G.P.erase i).length by omega)
  have ji : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ je)
  have jp := List.mem_of_mem_erase je
  exact noUniform test G.good G.p (by rw [G.n];decide) ip jp (Ne.symm ji)
    (fun x hx => (all x hx).1) (fun x hx => (all x hx).2 j jp ji)

theorem crossingOnly (test : Grid14) (pair : HighPairForbidden)
    (cross : ∀ G : F59, ¬G.Crossing) : Bound 4 58 :=
  fromThreshold59 pair cross (noAllSolo test)
end Charge
end Schur
