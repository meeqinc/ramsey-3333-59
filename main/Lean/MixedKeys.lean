import MixedProject

/-! A role and a base-three row signature are recorded together.
The table is the union over all ordered paths and pentagons after
normalisation. No extension of a path in the new chart is required. -/
namespace Schur.Join.Rect.Half
open Sixteen Fourteen Board Slots Pentagon Profile Reorder
variable {F : Edges} {s A J : List Nat} {t u v a b n : Nat} {g : Nat → Nat}

def report (v i : Nat) (p : Map) :=
  p.foldl (fun acc e => 3*acc + paint v i e.2) 0

def seen (s : List Nat) (w : Nat → Nat) := s.foldl (fun acc j => 3*acc + Pentagon.lower 1 (w j)) 0

def fields (v : Nat) (s : List Nat) (p : Map) :=
  (List.range s.length).map fun i => (namedRole s.length i,report v (nth s i) p)

def roles (u : Nat) (J : List Nat) :=
  [U,T].flatMap fun v => (allBases v).flatMap fun s =>
    (extensions v u s J).flatMap (fields v s)

def charts := [U,T].flatMap fun t => (allBases t).map fun b =>
  Plan.mk t b (palette t) (starts b)

def cached (u : Nat) (J : List Nat) :=
  charts.flatMap fun p => (putAll p.table u p.start J).flatMap (fields p.t p.b)

theorem cache (u : Nat) (J : List Nat) : cached u J = roles u J := by
  simp only [cached,charts,List.flatMap_assoc,List.flatMap_map,extensions,roles]

theorem recorded (h : High F A v g) (r : b<15) (inB : row b ∈ A)
    (cols : ∀ i ∈ J, col 15 i ∈ A) :
    report v (g (row b)) (fill J (g ∘ col 15)) = seen J (Slots.word F 15 b) := by
  unfold report fill seen
  rw [List.foldl_map]
  suffices ∀ K ⊆ J, ∀ start,
      K.foldl (fun x i => 3*x + paint v (g (row b)) (g (col 15 i))) start =
      K.foldl (fun x i => 3*x + Pentagon.lower 1 (Slots.word F 15 b i)) start from this J (List.Subset.refl _) _
  intro K
  induction K with
  | nil => intros; rfl
  | cons i K ih =>
    intro s m
    obtain ⟨p,q⟩ := List.cons_subset.mp s
    rw [List.foldl_cons,List.foldl_cons,Slots.word,h.ink _ inB _ (cols _ p) (outsideRow r i),
      yInk,skipLower]
    exact ih q _

theorem listedRole (p : Grid F n t u) (ht : t=U ∨ t=T) (ha : a<15)
    (hb : b<15) (d : b≠a) (e : xInk t a b=1) (zero : acrossRow F 15 n a 0=4) :
    (role t a b,seen (ones F n a) (Slots.word F 15 b)) ∈ cached u (ones F n a) := by
  obtain ⟨k,v,g,h,basis,entry⟩ := short p ht ha zero
  have c := classify ht ha
  have ib := c.covers b (by simp [spoke,d,hb,e])
  have r := (onRows p ht ha).2.2.1 (List.mem_map_of_mem (f:=row) ib)
  have z := recorded h hb r (fun i hi => (onColumns p ha i hi).2)
  let w := chain t a
  let i := w.idxOf b
  have l : i < w.length := List.idxOf_lt_length_iff.mpr ib
  have j : nth w i=b := by rw [nth,List.getElem?_eq_getElem l,List.getElem_idxOf l]; rfl
  have a1 : nth ((w.map row).map g) i = g (row b) := by
    have snap : w[i] = b := List.getElem_idxOf l
    simp only [nth,List.getElem?_map,List.getElem?_eq_getElem l,snap]
    rfl
  have rl := c.roles i l
  change role t a (nth w i) = namedRole w.length i at rl
  rw [j] at rl
  rw [cache]
  refine List.mem_flatMap.mpr ⟨k,v,List.mem_flatMap.mpr ⟨_,basis,List.mem_flatMap.mpr
    ⟨_,entry,List.mem_map.mpr ⟨i,List.mem_range.mpr (by simpa using l),?_⟩⟩⟩⟩
  simp only [List.length_map]
  exact Prod.ext rl.symm ((congrArg (fun j => report k j _) a1).trans z)

end Schur.Join.Rect.Half
