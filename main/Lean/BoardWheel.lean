import BoardNames

/-! On five vertices the two-colour Ramsey graph is forced. Keep the
first two vertices where they are: their edge specifies which cycle
runs in the forward direction. -/
namespace Schur.Join.Board
variable {E : Edges} {x y z p q a b : Nat} {V A B : List Nat}

def CycleEdges (E : Edges) (a b x y z p q : Nat) : Prop :=
  E x y = a ∧ E x z = b ∧ E x p = b ∧ E x q = a ∧
  E y z = a ∧ E y p = b ∧ E y q = b ∧ E z p = a ∧ E z q = b ∧ E p q = a

def Cycle (E : Edges) (a b : Nat) (V : List Nat) : Prop :=
  ∃ x y z p q, V = [x,y,z,p,q] ∧ CycleEdges E a b x y z p q

set_option maxHeartbeats 3200000 in
theorem keepEdge (g : Good E [x,y,z,p,q] [a,b]) (xy : E x y = a) :
    ∃ B, B.Perm [z,p,q] ∧ Cycle E a b (x :: y :: B) := by
  have d := g.vertices
  have u := g.uses
  have s := g.symm
  have t := g.triangle
  have c := g.colors
  simp only [List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at d c u s t
  have result : CycleEdges E a b x y z p q ∨ CycleEdges E a b x y z q p ∨
      CycleEdges E a b x y p z q ∨ CycleEdges E a b x y p q z ∨
      CycleEdges E a b x y q z p ∨ CycleEdges E a b x y q p z := by
    unfold CycleEdges
    grind
  have s₁ : [p,z,q].Perm [z,p,q] := List.Perm.swap _ _ _
  have s₂ : [z,q,p].Perm [z,p,q] := (List.Perm.swap _ _ _).cons _
  have s₃ : [p,q,z].Perm [z,p,q] := ((List.Perm.swap _ _ _).cons _).trans s₁
  have s₄ : [q,z,p].Perm [z,p,q] := (List.Perm.swap _ _ _).trans s₂
  have s₅ : [q,p,z].Perm [z,p,q] := (List.Perm.swap _ _ _).trans s₃
  rcases result with h|h|h|h|h|h
  · exact ⟨_,.rfl,_,_,_,_,_,rfl,h⟩
  · exact ⟨_,s₂,_,_,_,_,_,rfl,h⟩
  · exact ⟨_,s₁,_,_,_,_,_,rfl,h⟩
  · exact ⟨_,s₃,_,_,_,_,_,rfl,h⟩
  · exact ⟨_,s₄,_,_,_,_,_,rfl,h⟩
  exact ⟨_,s₅,_,_,_,_,_,rfl,h⟩

end Schur.Join.Board
