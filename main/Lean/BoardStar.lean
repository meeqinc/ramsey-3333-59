import BoardCycle

/-! Local star normal form, stated with an ordered list of old vertices
and an arbitrary list of free ones. Only the latter can be reordered. -/
namespace Schur.Join.Board
variable {E : Edges} {a b c x : Nat} {A B W : List Nat}

def Ray (E : Edges) (x a b c : Nat) (A W : List Nat) : Prop :=
  let fixed := fiber (E x) a A
  (∀ y ∈ W, E x y = a) ∧ fixed.length + W.length ≤ 5 ∧
    (fixed.length + W.length = 5 → Oriented E b c fixed W)

def Star (E : Edges) (x a b c : Nat) (A B : List Nat) : Prop :=
  ∃ P Q R, B = P ++ Q ++ R ∧ Ray E x a b c A P ∧ Ray E x b a c A Q ∧ Ray E x c a b A R

theorem groups {f : Nat → Nat} (palette : [a,b,c].Nodup) (d : B.Nodup)
    (u : ∀ x ∈ B, f x ∈ [a,b,c]) : (fiber f a B ++ fiber f b B ++ fiber f c B).Perm B := by
  have cut : ∀ i j, i ≠ j → ∀ y ∈ fiber f i B, ∀ z ∈ fiber f j B, y ≠ z := by
    intro i j ne y h z k eq
    exact ne (((inFiber.mp h).2.symm.trans (congrArg f eq)).trans (inFiber.mp k).2)
  have hd (i) : (fiber f i B).Nodup := List.filter_sublist.nodup d
  simp at palette
  have whole : (fiber f a B ++ fiber f b B ++ fiber f c B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨hd _,hd _,cut a b palette.1.1⟩,hd _,?_⟩
    intro y h
    rcases List.mem_append.mp h with h|h
    · exact cut a c palette.1.2 _ h
    exact cut b c palette.2 _ h
  apply (List.perm_ext_iff_of_nodup whole d).mpr
  intro y
  by_cases h : y ∈ B
  · simpa [h] using u y h
  simp [h]

theorem firstRay (g : Good E (x::(A++B)) [a,b,c]) (short : (fiber (E x) a A).length ≤ 2) :
    ∃ W, W.Perm (fiber (E x) a B) ∧ Ray E x a b c A W := by
  have cut := g.neighbors (v:=x) (by simp) a
  have t : Good E (fiber (E x) a A ++ fiber (E x) a B) [b,c] := by
    simpa [fiber,List.filter_append] using cut
  have cap := step (step zero) t rfl
  rw [List.length_append] at cap
  change (fiber (E x) a A).length + (fiber (E x) a B).length ≤ 5 at cap
  by_cases len : (fiber (E x) a A).length + (fiber (E x) a B).length = 5
  · obtain ⟨W,perm,h⟩ := arrange t len short
    exact ⟨W,perm,fun _ hy => (inFiber.mp (perm.mem_iff.mp hy)).2,by rw [perm.length_eq];exact cap,
      fun _ => h⟩
  exact ⟨_,.rfl,fun _ hy => (inFiber.mp hy).2,cap,fun e => (len e).elim⟩

theorem makeStar (g : Good E (x::(A++B)) [a,b,c])
    (fixed : ∀ i ∈ [a,b,c], (fiber (E x) i A).length ≤ 2) :
    ∃ W, W.Perm B ∧ Star E x a b c A W := by
  obtain ⟨P,p,h⟩ := firstRay g (fixed _ (by simp))
  have j : [b,a,c].Perm [a,b,c] := List.Perm.swap _ _ _
  have k : [c,a,b].Perm [a,b,c] := (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  obtain ⟨Q,q,t⟩ := firstRay (reorderGood g .rfl j) (fixed _ (by simp))
  obtain ⟨R,r,w⟩ := firstRay (reorderGood g .rfl k) (fixed _ (by simp))
  have d := List.nodup_cons.mp g.vertices
  have u (y) (hy : y ∈ B) := g.uses x (by simp) y (by simp [hy])
    (fun e => d.1 (e.symm ▸ List.mem_append_right A hy))
  exact ⟨_,((p.append q).append r).trans (groups g.colors (List.nodup_append.mp d.2).2.1 u),
    P,Q,R,rfl,h,t,w⟩

end Schur.Join.Board
