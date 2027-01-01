import MixedFinal

/-! Seven directed tests suffice for any pair of mixed rows. For a
colour-1 edge at least one end uses the full five-cycle. The direction
of the two non-full roles matters. -/
namespace Schur.Join.Rect.Half
open Sixteen Fourteen Board Slots
variable {F : Edges} {n t u a b i j x y : Nat}

def pack (f : Nat → Bool) :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0)

theorem small (f : Nat → Bool) : pack f < 8 := by
  unfold pack
  split <;> split <;> split <;> decide

theorem read (f : Nat → Bool) (h : i<3) : (pack f).testBit i = f i := by
  have q : i=0 ∨ i=1 ∨ i=2 := by omega
  unfold pack
  rcases q with rfl|rfl|rfl <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> decide

def value (F : Edges) (n u a b : Nat) : Nat :=
  if acrossRow F 15 n a 0 = 5 then 7 else pack (fun i =>
    (cached u (ones F n a)).contains (i,seen (ones F n a) (Slots.word F 15 b)))

def mask (x y : Nat) :=
  (if (x &&& 4) != 0 then (y &&& 7) <<< 2 else 0) |||
  (if (y &&& 4) != 0 then (x &&& 3) <<< 5 else 0)

def kind (i j : Nat) := if i=2 then 2+j else 5+i

theorem gate (hx : x<8) (hy : y<8) (hi : i<3) (hj : j<3) (full : i=2 ∨ j=2)
    (p : x.testBit i = true) (q : y.testBit j = true) :
    kind i j < 7 ∧ (mask x y).testBit (kind i j) = true := by
  have tab : ((List.range 8).all fun a => (List.range 8).all fun b =>
      (List.range 3).all fun c => (List.range 3).all fun d =>
        decide ((c=2 ∨ d=2) → a.testBit c = true → b.testBit d = true →
          kind c d < 7 ∧ (mask a b).testBit (kind c d) = true)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tab
  exact tab _ hx _ hy _ hi _ hj full p q

theorem roleSmall (x : t=U ∨ t=T) (ha : a<15) (k : b∈spoke t a) :
    role t a b < 3 := by
  let w := chain t a
  have m : b∈w := (classify x ha).covers _ k
  have h := List.idxOf_lt_length_iff.mpr m
  have l : Reorder.nth w (w.idxOf b) = b := by
    rw [Reorder.nth,List.getElem?_eq_getElem h,List.getElem_idxOf h];rfl
  have e := (classify x ha).roles _ h
  rw [show Reorder.nth (chain t a) (w.idxOf b) = b from l] at e
  rw [e]
  unfold namedRole
  split <;> try split
  all_goals omega

theorem included (p : Grid F n t u) (x : t=U ∨ t=T) (ha : a<15)
    (hb : b<15) (d : b≠a) (e : xInk t a b = 1) :
    value F n u a b < 8 ∧ role t a b < 3 ∧
    (value F n u a b).testBit (role t a b) = true := by
  have k := roleSmall x ha (b:=b) (by simp [spoke,hb,d,e])
  refine ⟨by unfold value;split;decide;apply small,k,?_⟩
  unfold value
  split
  · have h : role t a b=0 ∨ role t a b=1 ∨ role t a b=2 := by omega
    rcases h with h|h|h <;> rw [h] <;> decide
  next h =>
    rw [read _ k]
    exact List.contains_iff_mem.mpr (listedRole p x ha hb d e ((p.lines a ha).1.resolve_right h))

theorem seven (p : Grid F n t u) (x : t=U ∨ t=T) (ha : a<15)
    (hb : b<15) (d : b≠a) (e : xInk t a b = 1) :
    let j := kind (role t a b) (role t b a)
    j < 7 ∧ (mask (value F n u a b) (value F n u b a)).testBit j = true := by
  have back : xInk t b a=1 := by
    exact (p.chart.rows _ _ hb ha d).symm.trans ((p.chart.good.symm _
      (List.mem_range.mpr (rowLt hb n)) _ (List.mem_range.mpr (rowLt ha n))).trans
      ((p.chart.rows _ _ ha hb (Ne.symm d)).trans e))
  obtain ⟨q,i,m⟩ := included p x ha hb d e
  obtain ⟨r,j,v⟩ := included p x hb ha (Ne.symm d) back
  exact gate q r i j ((classify x ha).full _ (by simp [spoke,hb,d,e])) m v

end Schur.Join.Rect.Half
