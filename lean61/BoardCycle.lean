import BoardWheel

/-! Completing an incomplete group, with the order of zero, one or
two already placed vertices prescribed. -/
namespace Schur.Join.Board
variable {E : Edges} {a b x y z p q n : Nat} {V A B P Q : List Nat}

theorem reorderGood (g : Good E V P) (pv : A.Perm V) (pp : Q.Perm P) : Good E A Q :=
  ⟨pv.nodup_iff.mpr g.vertices,pp.nodup_iff.mpr g.colors,
    fun _ h _ t => g.symm _ (pv.mem_iff.mp h) _ (pv.mem_iff.mp t),
    fun _ h _ t e => pp.mem_iff.mpr (g.uses _ (pv.mem_iff.mp h) _ (pv.mem_iff.mp t) e),
    fun _ h _ t _ w => g.triangle _ (pv.mem_iff.mp h) _ (pv.mem_iff.mp t) _ (pv.mem_iff.mp w)⟩

theorem exchangeCycle (h : Good E [x,y,z,p,q] [a,b])
    (t : CycleEdges E b a x y z p q) : CycleEdges E a b x z q y p := by
  obtain ⟨xy,xz,xp,xq,yz,yp,yq,zp,zq,pq⟩ := t
  exact ⟨xz,xq,xy,xp,zq,(h.symm z (by simp) y (by simp)).trans yz,
    zp,(h.symm q (by simp) y (by simp)).trans yq,(h.symm q (by simp) p (by simp)).trans pq,yp⟩

theorem orient (g : Good E [x,y,z,p,q] [a,b]) :
    ∃ B, B.Perm [z,p,q] ∧
      (if E x y = b then Cycle E b a (x::y::B) else Cycle E a b (x::y::B)) := by
  by_cases eq : E x y = b
  · obtain ⟨B,u,t⟩ := keepEdge (reorderGood g .rfl (List.Perm.swap _ _ _)) eq
    exact ⟨B,u,by rw [ite_eq_left eq];exact t⟩
  have xy := g.uses x (by simp) y (by simp) (fun e =>
    (List.nodup_cons.mp g.vertices).1 (by simp [e]))
  have ya : E x y = a := by simpa [eq] using xy
  obtain ⟨B,u,t⟩ := keepEdge g ya
  exact ⟨B,u,by rw [ite_eq_right eq];exact t⟩

theorem keepFirst (g : Good E [x,y,z,p,q] [a,b]) :
    ∃ B, B.Perm [y,z,p,q] ∧ Cycle E a b (x::B) := by
  obtain ⟨B,u,t⟩ := orient g
  split at t
  · obtain ⟨x',y',z',p',q',eq,c⟩ := t
    simp only [List.cons.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl⟩
    have h := reorderGood g ((u.cons y).cons x) .rfl
    have m : [z',q',y,p'].Perm [y,z',p',q'] :=
      ((List.Perm.swap _ _ _).cons _).trans ((List.Perm.swap _ _ _).trans
        (((List.Perm.swap _ _ _).cons _).cons _))
    exact ⟨_,m.trans (u.cons y),_,_,_,_,_,rfl,exchangeCycle h c⟩
  exact ⟨_,u.cons _,t⟩

def Oriented (E : Edges) (a b : Nat) (A B : List Nat) : Prop :=
  if A.length = 2 ∧ E (read A 0) (read A 1) = b
  then Cycle E b a (A++B) else Cycle E a b (A++B)

theorem splitThree (s : V.length = 3) : ∃ z p q, V = [z,p,q] := by
  match V with
  | [z,p,q] => exact ⟨z,p,q,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at s

theorem arrange (g : Good E (A++B) [a,b]) (len : A.length + B.length = 5)
    (fixed : A.length ≤ 2) : ∃ W, W.Perm B ∧ Oriented E a b A W := by
  match A with
  | [] =>
    match B with
    | x::y::V =>
      obtain ⟨z,p,q,rfl⟩ := splitThree (V:=V) (by simp at len;omega)
      obtain ⟨w,hw,t⟩ := keepFirst g
      exact ⟨_,hw.cons x,by simpa [Oriented] using t⟩
    | [] | [_] => simp at len
  | [x] =>
    match B with
    | y::V =>
      obtain ⟨z,p,q,rfl⟩ := splitThree (V:=V) (by simp at len;omega)
      obtain ⟨w,hw,t⟩ := keepFirst g
      exact ⟨_,hw,by simpa [Oriented] using t⟩
    | [] => simp at len
  | [x,y] =>
    obtain ⟨z,p,q,rfl⟩ := splitThree (V:=B) (by simp at len;omega)
    obtain ⟨w,hw,t⟩ := orient g
    exact ⟨_,hw,by simpa [Oriented,read] using t⟩
  | _::_::_::_ => simp at fixed

end Schur.Join.Board
