import HoleProof

/-! Only the least possible exceptions need to be counted. A row
is charged exactly when its five labels do not have a single joint
placement; a column is charged when its weight is below four. -/
namespace Schur.Join.Rect.Finish
open Sixteen Fourteen Board Reorder Profile
variable {F : Edges} {t u a i : Nat} {r : Ranking} {w : Flag} {s : Bool}

def valid (F : Edges) (t u i : Nat) :=
  (emitList u (supportOnes F i)).contains (labels F t i)

def fee (F : Edges) (t u i : Nat) :=
  if valid F t u i then 0 else 1

def charge (F : Edges) (j : Nat) :=
  if colCount F j < 4 then 1 else 0

def Budgeted (F : Edges) (t u : Nat) :=
  (∀ a<16, valid F t u a = true ∨ rowCount F a = 5) ∧
  (∀ b<14, 3 ≤ colCount F b) ∧
  Budget (total (List.range 16) (fee F t u)) (total (List.range 14) (charge F))

theorem usable (p : Positioned s r t u a F w) (hi : i<16)
    (h : Big F 31 (row i) 1) : valid F t u i = true :=
  List.contains_iff_mem.mpr (p.profiles i hi h)

theorem weights (h : FamilyFor s F w) : Weights F := by
  cases s
  · exact h.1
  exact toWeights h

theorem bill (p : Positioned s r t u a F w) : Budgeted F t u := by
  obtain ⟨l,q,v,j,b,_⟩ := weights p.inst.result
  refine ⟨?_,?_,down b (total_le ?_) (total_le ?_)⟩
  · intro i hi
    rcases v i hi with z|z
    · exact .inl (usable p hi z.2)
    exact .inr z.2
  · intro i hi
    have := j i hi
    omega
  · intro i hi
    have h := List.mem_range.mp hi
    rcases v i h with z|z
    · simp [fee,usable p h z.2]
    unfold fee;split <;> omega
  · intro i hi
    have := j i (List.mem_range.mp hi)
    unfold charge;split <;> omega

def floorRule (s : Bool) (r : Ranking) (F : Edges) (t u : Nat) :=
  4 ≤ weight F 0 ∧
  (s = false → ∀ four, Ordered r F four → Bottom r F (atSite r F 0)) ∧
  (s = true → ∀ four light, Strong r F four light →
    ((atSite r F 0 < light ∧ Bottom r F (atSite r F 0)) ∨
    (light ≤ atSite r F 0 ∧ Bottom r F light ∧ rowCount F 0 = 5 ∧
      weight F 0 = 4 ∧ valid F t u 0 = true)))

structure Stage (s : Bool) (r : Ranking) (t u a : Nat) (F : Edges) : Prop where
  lines : Lines F t u
  limits : Budgeted F t u
  columns : ∀ g, Auto 14 u g → atSite r F 0 ≤ atSite r (moved F 16 id g) 0
  order : floorRule s r F t u
  star : useStar s F = true → valid F t u 0 = true ∧ LeastLabels t F
  plain : useStar s F = false → Second r t a F (fun _ => True)

theorem stage (p : Positioned s r t u a F w) : Stage s r t u a F := by
  refine ⟨lines p.inst.grid p.inst.shared,bill p,p.first.columns,
    ⟨p.bounds.1,p.bounds.2.1,?_⟩,?_,p.plain⟩
  · intro h four light ord
    rcases p.bounds.2.2 h _ _ ord with z|⟨e,f,g,k,m⟩
    · exact .inl z
    exact .inr ⟨e,f,g,k,usable p (by decide) m⟩
  intro k
  obtain ⟨b,h⟩ := p.rooted k
  exact ⟨usable p (by decide) b,h⟩

def WeightTest :=
  ∀ y t, (y,t) ∈ Twin.rectangles → ∃ s : Bool, ∃ r : Ranking, ∃ a < 16,
    ∀ E, Stage s r t (named y) a E → False

theorem byWeight (h : WeightTest) : ByWeights := by
  intro y t m
  obtain ⟨s,r,a,ha,z⟩ := h _ _ m
  exact ⟨s,r,a,ha,fun E _ p => z E (stage p)⟩

end Schur.Join.Rect.Finish
