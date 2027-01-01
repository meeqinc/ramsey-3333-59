import ExchangeCheck

/-! Relabel two stars at once. The list of labels is tested by the kernel
on every directed edge, independent of the procedure suggesting the map. -/
namespace Schur.TriangleTree.Exchange

def at15 (p a : Nat) := (p >>> (4*a)) % 16
def recolor (d : Bool) (a : Nat) := if d then change 1 2 a else a

theorem invol (d : Bool) (a : Nat) : recolor d (recolor d a)=a := by
  cases d
  · rfl
  exact twice 1 2 a

theorem small {a} (d : Bool) (h : a<3) : recolor d a<3 := by
  unfold recolor change
  grind

def relabelTest (A B : List Nat) (p : Nat) (d : Bool) :=
  (List.range 15).all fun x =>
    at15 p x < 15 && (List.range 15).all fun y =>
      (x==y || at15 p x != at15 p y) && (List.range 3).all fun k =>
        !(start B).testBit (pos x k+y) ||
        (start A).testBit (pos (at15 p x) (recolor d k) + at15 p y)

theorem relabel (A B : List Nat) (p : Nat) (d : Bool)
    (old : Absent B) (pass : relabelTest A B p d) : Absent A := by
  intro C g h
  let f := at15 p
  let D := fun x y => recolor d (C (f x) (f y))
  have each {x} (hx : x<15) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass x (List.mem_range.mpr hx))
  have inside {x} (hx : x<15) : f x<15 := of_decide_eq_true (each hx).1
  have pair {x y} (hx : x<15) (hy : y<15) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (each hx).2 y (List.mem_range.mpr hy))
  have inj {x y} (hx : x<15) (hy : y<15) (ne : x≠y) : f x ≠ f y := by
    simpa [f,ne] using (pair hx hy).1
  have back {x y u v} (e : D x y = D u v) : C (f x) (f y) = C (f u) (f v) := by
    have a := congrArg (recolor d) e
    simpa only [D,invol] using a
  refine old D ⟨?_,?_,?_⟩ ?_
  · exact fun _ _ hx hy => congrArg (recolor d) (g.symm _ _ (inside hx) (inside hy))
  · exact fun _ _ hx hy ne => small d (g.col _ _ (inside hx) (inside hy) (inj hx hy ne))
  · intro x y z hx hy hz a b c e u
    exact g.tri _ _ _ (inside hx) (inside hy) (inside hz)
      (inj hx hy a) (inj hx hz b) (inj hy hz c) (back e) (back u)
  intro x y k hx hy hk bit
  have e := List.all_eq_true.mp (pair hx hy).2 k (List.mem_range.mpr hk)
  obtain ⟨n,c⟩ := h _ _ _ (inside hx) (inside hy) (small d hk) (by simpa [bit,f] using e)
  exact ⟨fun q => n (congrArg f q),(congrArg (recolor d) c).trans (invol d k)⟩

end Schur.TriangleTree.Exchange
