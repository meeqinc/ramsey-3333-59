import RectInput
import DenseLinks

/-! For the 15-row tests one prescribed row may be restricted to
a representative for the column action. The numbering of the rows
does not have to be transitive. -/
namespace Schur.Join.Rect.Half
open Reorder Board Sixteen Fourteen
variable {F : Edges} {n t u a b : Nat} {f g : Nat → Nat}

structure Grid (F : Edges) (n t u : Nat) : Prop where
  chart : Base F 15 n t u
  lines : ∀ a < 15, MixedRow F n a
  columns : ∀ b < n, Big F (size 15 n) (col 15 b) 0

theorem Grid.move (p : Grid F n t u) (q : Auto n u g) :
    Grid (moved F 15 id g) n t u := by
  have h := stay 15 t
  refine ⟨base p.chart h q,fun i hi => mixedLine p.chart h.points q.points hi (p.lines _ hi),?_⟩
  intro j hj
  apply retainsBig p.chart.good (valid h.points q.points) (colLt hj _)
  rw [atCol]
  exact p.columns _ (q.points.lt _ hj)

def readRow (F : Edges) (n i : Nat) := (List.range n).map (Slots.word F 15 i)
def Least (r : Ranking) (F : Edges) (n u a : Nat) :=
  ∀ g, Auto n u g → r (readRow F n a) ≤ r ((List.range n).map (Slots.word F 15 a ∘ g))

theorem reduce (p : Grid F n t u) (r : Ranking) (ha : a<15) :
    ∃ E, Grid E n t u ∧ Least r E n u a := by
  obtain ⟨E,_,h,k⟩ := minimum (fun E _ => Grid E n t u) (fun E => r (readRow E n a))
    ⟨_,fun _ => True,p⟩
  refine ⟨E,h,?_⟩
  intro g q
  have e : Slots.word (moved E 15 id g) 15 a = Slots.word E 15 a ∘ g := by
    funext i
    exact line ha
  simpa only [readRow,e] using k _ (fun _ => True) (h.move q)

def Reps (n : Nat) := ∀ t u, (t,u) ∈ Mixed.pairs → ∃ r : Ranking, ∃ a < 15,
  ∀ F, Grid F n t u → Least r F n u a → False

theorem reps (v : Reps n) : MixedTest n := by
  intro t u c E d h b
  obtain ⟨r,a,ha,z⟩ := v t u c
  obtain ⟨F,p,l⟩ := reduce ⟨d,h,b⟩ r ha
  exact z F p l

def words (n u : Nat) := Slots.rowList n u 5 ++ Slots.rowList n u 4

theorem Grid.list (p : Grid F n t u) (ha : a<15) :
    ∃ w ∈ words n u, w.size=n ∧ ∀ j<n, Slots.letter w j = F (row a) (col 15 j) := by
  obtain ⟨l,b,_⟩ := p.lines a ha
  rcases l with e|e
  · obtain ⟨q,h,m⟩ := Slots.listed p.chart ha b p.columns e
    exact ⟨q,List.mem_append.mpr (.inr h),m⟩
  obtain ⟨q,h,m⟩ := Slots.listed p.chart ha b p.columns e
  exact ⟨q,List.mem_append.mpr (.inl h),m⟩

theorem Grid.bit (p : Grid F n t u) (ha : a<15) (hb : b<15) (d : a≠b)
    {x y : Array Nat} {j : Nat} (l : ∀ i<n, Slots.letter x i = F (row a) (col 15 i))
    (r : ∀ i<n, Slots.letter y i = F (row b) (col 15 i)) (h : (words n u)[j]? = some y) :
    (Slots.partners (Slots.registry (words n u) n u) (Slots.letter x)
      (Slots.xInk t a b) (2^(words n u).length-1)).testBit j = true :=
  Slots.pairBit p.chart p.columns ha hb d l r h

end Schur.Join.Rect.Half
