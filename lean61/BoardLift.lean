import BoardStar

/-! A subproblem can be reordered on its free vertices and then read
using any other names which give the same edge colours there. -/
namespace Schur.Join.Board
variable {E F : Edges} {a b c x n : Nat} {A B P Q R V : List Nat} {f : Nat → Nat}

def Below (n : Nat) (V : List Nat) := ∀ y ∈ V, y < n
def Pulls (n : Nat) (F E : Edges) (f : Nat → Nat) :=
  ∀ x y, x < n → y < n → F x y = E (f x) (f y)

theorem belowAppend : Below n (A++B) ↔ Below n A ∧ Below n B := by
  simp [Below]
  grind

theorem cyclePull (p : Pulls n F E f) (h : Below n V) (w : Cycle E a b (V.map f)) :
    Cycle F a b V := by
  obtain ⟨x,y,z,s,t,eq,e⟩ := w
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at eq
  obtain ⟨x',_,rfl,rfl,y',_,rfl,rfl,z',_,rfl,rfl,s',_,rfl,rfl,t',_,rfl,rfl,rfl⟩ := eq
  simp [Below] at h
  refine ⟨_,_,_,_,_,rfl,?_⟩
  simpa only [CycleEdges,p _ _ h.1 h.2.1,p _ _ h.1 h.2.2.1,p _ _ h.1 h.2.2.2.1,
    p _ _ h.1 h.2.2.2.2,p _ _ h.2.1 h.2.2.1,p _ _ h.2.1 h.2.2.2.1,p _ _ h.2.1 h.2.2.2.2,
    p _ _ h.2.2.1 h.2.2.2.1,p _ _ h.2.2.1 h.2.2.2.2,p _ _ h.2.2.2.1 h.2.2.2.2] using e

theorem orientPull (p : Pulls n F E f) (t : Below n A) (u : Below n B)
    (w : Oriented E a b (A.map f) (B.map f)) : Oriented F a b A B := by
  have h := belowAppend.mpr ⟨t,u⟩
  have test : ((A.map f).length = 2 ∧ E (read (A.map f) 0) (read (A.map f) 1) = b) ↔
      (A.length = 2 ∧ F (read A 0) (read A 1) = b) := by
    by_cases d : A.length = 2
    · have l : 0 < A.length := by omega
      have r : 1 < A.length := by omega
      have m : 0 < (A.map f).length := by rwa [List.length_map]
      have k : 1 < (A.map f).length := by rwa [List.length_map]
      rw [read_at l,read_at r,read_at m,read_at k,List.getElem_map,List.getElem_map,
        p _ _ (t _ (List.getElem_mem l)) (t _ (List.getElem_mem r))]
      simp only [List.length_map]
    simp [d]
  unfold Oriented at *
  simp only [test,← List.map_append] at w
  split at w
  · rw [ite_eq_left (by assumption)]
    exact cyclePull p h w
  rw [ite_eq_right (by assumption)]
  exact cyclePull p h w

theorem rayPull (p : Pulls n F E f) (hx : x < n) (t : Below n A) (u : Below n B)
    (w : Ray E (f x) a b c (A.map f) (B.map f)) : Ray F x a b c A B := by
  have eq : fiber (E (f x)) a (A.map f) = (fiber (F x) a A).map f := by
    unfold fiber
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro y hy
    simp [p _ _ hx (t _ hy)]
  simp only [Ray,eq,List.length_map] at w
  refine ⟨fun y hy => (p _ _ hx (u _ hy)).trans (w.1 _ (List.mem_map_of_mem hy)),w.2.1,?_⟩
  exact fun d => orientPull p (fun _ h => t _ (inFiber.mp h).1) u (w.2.2 d)

theorem starPull (p : Pulls n F E f) (hx : x < n) (t : Below n A) (u : Below n B)
    (w : Star E (f x) a b c (A.map f) (B.map f)) : Star F x a b c A B := by
  obtain ⟨l,m,r,e,h,i,j⟩ := w
  obtain ⟨D,R,rfl,lm,rfl⟩ := List.map_eq_append_iff.mp e
  obtain ⟨P,Q,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp lm
  simp only [belowAppend] at u
  exact ⟨P,Q,R,rfl,rayPull p hx t u.1.1 h,rayPull p hx t u.1.2 i,rayPull p hx t u.2 j⟩

end Schur.Join.Board
