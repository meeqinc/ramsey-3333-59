import CrestTail

/-! Use one labelling on all three charts and the seven additional vertices. -/
namespace Schur.Crest
open Wing PentStar
variable {E : Edges} {V : List Nat} {z r x y i j : Nat}
  {u : Triple} {f g h e w : Nat → Nat}

def revertX (i : Nat) := if i=16 then 0 else i-11
def revertY (i : Nat) := if i=27 then 0 else i-22

def paste (f g h e : Nat → Nat) (i : Nat) :=
  if i<16 then f i else if i<27 then g (revertX i) else if i<38 then h (revertY i) else e i

theorem linkInfo (s : Bool) (d : Nat) (h : i<16) : link s d i<38 := by
  unfold link
  have a := rimSmall s (i-1+d)
  unfold hook
  cases s <;> unfold outside <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
    split <;> first | omega | split <;> omega

theorem firstAt (a : Fits false x f g) (l : i<16) :
    paste f g h e (link false x i) = g i := by
  by_cases b : i=0
  · subst i;rfl
  by_cases c : i≤5
  · rw [link,ite_eq_right b,ite_eq_left c,a i (by omega) c]
    exact ite_eq_left (rimSmall false _)
  rw [link,ite_eq_right b,ite_eq_right c]
  change paste f g h e (i+11)=g i
  unfold paste revertX
  rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]

theorem secondAt (a : Fits true y f h) (l : i<16) :
    paste f g h e (link true y i) = h i := by
  by_cases b : i=0
  · subst i;rfl
  by_cases c : i≤5
  · rw [link,ite_eq_right b,ite_eq_left c,a i (by omega) c]
    exact ite_eq_left (rimSmall true _)
  rw [link,ite_eq_right b,ite_eq_right c]
  change paste f g h e (i+22)=h i
  unfold paste revertY
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    ite_eq_right (by omega),Nat.add_sub_cancel]

theorem replaceTile {A : List Nat} {s : Bool}
    (a : Tile E A s x f) (eq : ∀ i, i<16 → g i=f i) : Tile E A s x g := by
  refine ⟨a.chart,?_,?_,?_⟩
  · intro i l;rw [eq i l];exact a.member i l
  · intro i j l m n;rw [eq i l,eq j m];exact a.inj _ _ l m n
  intro i j l m n;rw [eq i l,eq j m];exact a.col _ _ l m n

theorem replaceArm (a : Arm E V z r x f) (eq : ∀ i, i<16 → g i=f i) :
    Arm E V z r x g := by
  refine ⟨replaceTile a.tile eq,?_⟩
  rw [eq 0 (by decide)]
  exact a.meet

structure Plotted (E : Edges) (V : List Nat) (z r : Nat) (u : Triple) (w : Nat → Nat)
    : Prop where
  base : Base E V z r
  adm : Admitted u
  main : Tile E (leftArm E V z) false u.t w
  root : w 0=r
  first : Arm E V z r u.x (fun i => w (link false u.p i))
  second : Arm (turned E) V z r u.y (fun i => w (link true u.q i))
  tail : Tail E V z r w

theorem combine (a : Layout E V z r u f g h) : ∃ w, Plotted E V z r u w := by
  obtain ⟨e,d⟩ := pickTail a.base
  let w := paste f g h e
  have far (i) (l : 38≤i) : w i=e i := by
    unfold w paste
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  refine ⟨w,a.base,a.adm,replaceTile a.main (fun _ hi => ite_eq_left hi),a.root,
    replaceArm a.first (fun _ hi => firstAt a.matchX hi),
    replaceArm a.second (fun _ hi => secondAt a.matchY hi),⟨d.at38,?_,?_,?_⟩⟩
  · intro i l u;rw [far _ l];exact d.member _ l u
  · intro i j l n u;rw [far _ l,far _ (by omega)];exact d.distinct _ _ l n u
  intro i l u;rw [far _ (by omega)];exact d.colour _ l u

theorem inX (d : Nat) (l : 16≤i) (m : i<27) :
    revertX i<16 ∧ (revertX i=0 ∨ 5<revertX i) ∧ link false d (revertX i) = i := by
  by_cases q : i=16
  · subst i;exact ⟨by decide,Or.inl rfl,rfl⟩
  unfold revertX
  rw [ite_eq_right q,link,ite_eq_right (by omega : i-11≠0),ite_eq_right (by omega : ¬i-11≤5)]
  change i-11<16 ∧ (i-11=0 ∨ 5<i-11) ∧ i-11+11=i
  omega

theorem inY (d : Nat) (l : 27≤i) (m : i<38) :
    revertY i<16 ∧ (revertY i=0 ∨ 5<revertY i) ∧ link true d (revertY i) = i := by
  by_cases q : i=27
  · subst i;exact ⟨by decide,Or.inl rfl,rfl⟩
  unfold revertY
  rw [ite_eq_right q,link,ite_eq_right (by omega : i-22≠0),ite_eq_right (by omega : ¬i-22≤5)]
  change i-22<16 ∧ (i-22=0 ∨ 5<i-22) ∧ i-22+22=i
  omega

end Schur.Crest
