import Threshold

/-!
If two disjoint sets of at least eleven vertices see each other in only
two colours, one of those colours is absent inside both sets.
No computation or classification of templates is needed.
-/
namespace Schur
namespace TwoAcross
variable {E : Edges} {V P X Y : List Nat} {i j x : Nat}

def Clean (E : Edges) (X : List Nat) (i : Nat) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → E x y ≠ i

def Has (E : Edges) (X : List Nat) (i x : Nat) : Prop :=
  ∃ y ∈ X, x ≠ y ∧ E x y = i

def Occurs (E : Edges) (X : List Nat) (i : Nat) : Prop :=
  ∃ x ∈ X, Has E X i x

structure Cut (E : Edges) (V P X Y : List Nat) (i j : Nat) : Prop where
  g : Good E V P
  p : P.length = 4
  ip : i ∈ P
  jp : j ∈ P
  diff : i ≠ j
  xs : ∀ x ∈ X, x ∈ V
  ys : ∀ x ∈ Y, x ∈ V
  xn : X.Nodup
  yn : Y.Nodup
  xl : 11 ≤ X.length
  yl : 11 ≤ Y.length
  sep : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y
  two : ∀ x ∈ X, ∀ y ∈ Y, E x y = i ∨ E x y = j

theorem Cut.swap (c : Cut E V P X Y i j) : Cut E V P X Y j i :=
  ⟨c.g,c.p,c.jp,c.ip,Ne.symm c.diff,c.xs,c.ys,c.xn,c.yn,c.xl,c.yl,c.sep,
   fun a h b k => (c.two a h b k).symm⟩

theorem Cut.flip (c : Cut E V P X Y i j) : Cut E V P Y X i j := by
  refine ⟨c.g,c.p,c.ip,c.jp,c.diff,c.ys,c.xs,c.yn,c.xn,c.yl,c.xl,
    fun b k a h => Ne.symm (c.sep a h b k),?_⟩
  intro y hy z hz
  rw [c.g.symm y (c.ys y hy) z (c.xs z hz)]
  exact c.two z hz y hy

theorem noUse (h : ¬Occurs E X i) : Clean E X i :=
  fun a ha b hb ab e => h ⟨a,ha,b,hb,ab,e⟩

theorem trim (g : Good E V P) (nd : X.Nodup) (sub : ∀ a ∈ X, a ∈ V) (cl : Clean E X i) :
    Good E X (P.erase i) :=
  ⟨nd,g.colors.erase i,fun a ha b hb => g.symm a (sub a ha) b (sub b hb),
    fun a ha b hb ab => (List.mem_erase_of_ne (cl a ha b hb ab)).mpr
      (g.uses a (sub a ha) b (sub b hb) ab),
    fun a ha b hb d hd => g.triangle a (sub a ha) b (sub b hb) d (sub d hd)⟩

theorem small (g : Good E V P) (p : P.length = 4) (ip : i ∈ P) (jp : j ∈ P)
    (diff : i ≠ j) (nd : X.Nodup) (sub : ∀ a ∈ X, a ∈ V)
    (ci : Clean E X i) (cj : Clean E X j) : X.length ≤ 5 := by
  have t := trim g nd sub ci
  have q := trim t nd (fun _ h => h) cj
  have b : Bound 2 5 := step (step zero)
  have m := (List.mem_erase_of_ne (Ne.symm diff)).mpr jp
  exact b q (by rw [List.length_erase_of_mem m,List.length_erase_of_mem ip,p])

theorem slices (c : Cut E V P X Y i j) {f : Nat → Nat}
    (cov : ∀ a ∈ X, f a = i ∨ f a = j)
    (ai : ∀ t ∈ [i,j], Clean E (fiber f t X) i)
    (aj : ∀ t ∈ [i,j], Clean E (fiber f t X) j) : False := by
  have part : ∀ t ∈ [i,j], (fiber f t X).length ≤ 5 := by
    intro t ht
    exact small c.g c.p c.ip c.jp c.diff (List.Pairwise.filter _ c.xn)
      (fun _ h => c.xs _ (inFiber.mp h).1) (ai t ht) (aj t ht)
  have use : ∀ a ∈ X, f a ∈ [i,j] := fun a ha => by simpa using cov a ha
  have t := countColors use part
  have := c.xl
  simp at t
  omega

theorem blockSelf (c : Cut E V P X Y i j) (hx : x ∈ X) : Clean E (fiber (E x) i Y) i := by
  intro a ha b hb ab
  obtain ⟨ay,ea⟩ := inFiber.mp ha
  obtain ⟨byy,eb⟩ := inFiber.mp hb
  have h := c.g.triangle x (c.xs x hx) a (c.ys a ay) b (c.ys b byy)
    (c.sep x hx a ay) (c.sep x hx b byy) ab (ea.trans eb.symm)
  rw [ea] at h
  exact h

theorem blockOther (c : Cut E V P X Y i j) (hx : x ∈ X)
    (inc : Has E X i x) : Clean E (fiber (E x) i Y) j := by
  obtain ⟨u,hu,ne,e⟩ := inc
  have force : ∀ z ∈ fiber (E x) i Y, z ∈ fiber (E u) j Y := by
    intro z hz
    obtain ⟨zy,ez⟩ := inFiber.mp hz
    have no := c.g.triangle x (c.xs x hx) u (c.xs u hu) z (c.ys z zy)
      ne (c.sep x hx z zy) (c.sep u hu z zy) (e.trans ez.symm)
    rw [e] at no
    exact inFiber.mpr ⟨zy,(c.two u hu z zy).resolve_left no⟩
  exact fun a ha b hb => blockSelf c.swap hu a (force a ha) b (force b hb)

theorem noBoth (c : Cut E V P X Y i j) (hx : x ∈ X)
    (h : Has E X i x) (k : Has E X j x) : False := by
  apply slices c.flip (f:=E x) (c.two x hx)
  · intro t ht
    rcases (show t=i ∨ t=j by simpa using ht) with rfl|rfl
    · exact blockSelf c hx
    · exact blockOther c.swap hx k
  · intro t ht
    rcases (show t=i ∨ t=j by simpa using ht) with rfl|rfl
    · exact blockOther c hx h
    · exact blockSelf c.swap hx

theorem pass (c : Cut E V P X Y i j) (missing : Clean E Y i) : Clean E X i := by
  intro a ha b hb ab e
  apply slices c.flip (f:=E a) (c.two a ha)
  · intro t ht
    rcases (show t=i ∨ t=j by simpa using ht) with rfl|rfl
    · exact blockSelf c ha
    · exact fun u hu v hv => missing u (inFiber.mp hu).1 v (inFiber.mp hv).1
  · intro t ht
    rcases (show t=i ∨ t=j by simpa using ht) with rfl|rfl
    · exact blockOther c ha ⟨b,hb,ab,e⟩
    · exact blockSelf c.swap ha

theorem splitEdge (c : Cut E V P X Y i j) {a b y}
    (ay : a ∈ X) (byy : b ∈ X) (ab : a ≠ b) (e : E a b = i)
    (hy : y ∈ Y) (hj : Has E Y j y) : E a y ≠ E b y := by
  intro eq
  have u := c.g.symm y (c.ys y hy) a (c.xs a ay)
  have v := c.g.symm y (c.ys y hy) b (c.xs b byy)
  rcases c.two a ay y hy with q|q
  · exact blockSelf c.flip hy a (inFiber.mpr ⟨ay,u.trans q⟩)
      b (inFiber.mpr ⟨byy,v.trans (eq.symm.trans q)⟩) ab e
  · exact blockOther c.flip.swap hy hj a (inFiber.mpr ⟨ay,u.trans q⟩)
      b (inFiber.mpr ⟨byy,v.trans (eq.symm.trans q)⟩) ab e

theorem exclusive (c : Cut E V P X Y i j)
    (a : Occurs E Y i) (b : Occurs E Y j) : False := by
  classical
  obtain ⟨u,uy,ui⟩ := a
  obtain ⟨w,wy,wj⟩ := b
  let f := fun x => if Has E X i x then E x w else E x u
  have use : ∀ x ∈ X, f x = i ∨ f x = j := by
    intro x hx
    unfold f
    split
    · exact c.two x hx w wy
    · exact c.two x hx u uy
  apply slices c use
  · intro t _ x hx y hy xy e
    obtain ⟨xx,ex⟩ := inFiber.mp hx
    obtain ⟨yx,ey⟩ := inFiber.mp hy
    have xh : Has E X i x := ⟨y,yx,xy,e⟩
    have yh : Has E X i y := ⟨x,xx,Ne.symm xy,(c.g.symm y (c.xs y yx) x (c.xs x xx)).trans e⟩
    apply splitEdge c xx yx xy e wy wj
    simpa [f,xh,yh] using ex.trans ey.symm
  · intro t _ x hx y hy xy e
    obtain ⟨xx,ex⟩ := inFiber.mp hx
    obtain ⟨yx,ey⟩ := inFiber.mp hy
    have xh : ¬Has E X i x := fun h => noBoth c xx h ⟨y,yx,xy,e⟩
    have yh : ¬Has E X i y := fun h => noBoth c yx h
      ⟨x,xx,Ne.symm xy,(c.g.symm y (c.xs y yx) x (c.xs x xx)).trans e⟩
    apply splitEdge c.swap xx yx xy e uy ui
    simpa [f,xh,yh] using ex.trans ey.symm

theorem omitted (c : Cut E V P X Y i j) :
    (Clean E X i ∧ Clean E Y i) ∨ (Clean E X j ∧ Clean E Y j) := by
  by_cases h : Occurs E Y i
  · have y := noUse (fun k => exclusive c h k)
    exact Or.inr ⟨pass c.swap y,y⟩
  have y := noUse h
  exact Or.inl ⟨pass c y,y⟩

theorem sizes (c : Cut E V P X Y i j) : X.length ≤ 16 ∧ Y.length ≤ 16 := by
  rcases omitted c with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨three (trim c.g c.xn c.xs a) (by rw [List.length_erase_of_mem c.ip,c.p]),
           three (trim c.g c.yn c.ys b) (by rw [List.length_erase_of_mem c.ip,c.p])⟩
  · exact ⟨three (trim c.g c.xn c.xs a) (by rw [List.length_erase_of_mem c.jp,c.p]),
           three (trim c.g c.yn c.ys b) (by rw [List.length_erase_of_mem c.jp,c.p])⟩
end TwoAcross
end Schur
