import CrestRim

/-! Simultaneous placement of the three charts. The ordering of
the two arms is chosen before drawing the common chart. -/
namespace Schur.Crest
open Sixteen Wing
variable {E : Edges} {V : List Nat} {z r x y t p q : Nat}
variable {f g h : Nat → Nat} {s : Bool}

structure Admitted (u : Triple) : Prop where
  main : u.t ∈ charts
  both : (u.x,u.y) ∈ pairs
  shifts : (u.p,u.q) ∈ options u.t u.x u.y

def Fits (s : Bool) (d : Nat) (f g : Nat → Nat) :=
  ∀ i, 1≤i → i≤5 → g i = f (hook s d i)

theorem fitsAfter {w : List Nat} {a b d : Nat}
    (arm : Arm (scheme s E) V z r x g) (hb : b ∈ motions x)
    (m : ∀ j, 1≤j → j≤5 → g j = f (rimAt s (w[j]?.getD 0 - 1)))
    (e : positioned s w a d b = true) :
    Fits s d (fun j => f (slot a j)) (fun i => g (slot b i)) := by
  intro i l u
  obtain ⟨p,q⟩ := (motion arm.tile.chart hb).2.1 i l u
  exact (m _ p q).trans (congrArg f (agree e i l u))

structure Layout (E : Edges) (V : List Nat) (z r : Nat) (u : Triple)
    (f g h : Nat → Nat) : Prop where
  base : Base E V z r
  adm : Admitted u
  main : Tile E (leftArm E V z) false u.t f
  root : f 0=r
  first : Arm E V z r u.x g
  second : Arm (turned E) V z r u.y h
  matchX : Fits false u.p f g
  matchY : Fits true u.q f h

def Placed (E : Edges) (V : List Nat) (z r : Nat) := ∃ u f g h, Layout E V z r u f g h

theorem placeInOrder (d : Base E V z r) (a : Arm E V z r x g)
    (b : Arm (turned E) V z r y h) (xy : (x,y)∈pairs) :
    Placed E V z r := by
  obtain ⟨t,f,m,root⟩ := draw (s:=false) d.side.leftGood d.side.leftLen d.side.row
  obtain ⟨w,hw,aw⟩ := record false (E:=E) d.side m root a
  obtain ⟨v,hv,bv⟩ := record true (E:=E) d.other m root b
  obtain ⟨i,hi,j,hj,k,hk,p,q,sh,l,n⟩ := orient m.chart xy hw hv
  exact ⟨⟨t,x,y,p,q⟩,_,_,_,d,⟨m.chart,xy,sh⟩,m.move hi,
    (congrArg f (motion m.chart hi).1).trans root,a.change hj,b.change hk,
    fitsAfter (E:=E) (s:=false) a hj aw l,fitsAfter (E:=E) (s:=true) b hk bv n⟩

theorem place (d : Base E V z r) : ∃ F, Placed F V z r := by
  obtain ⟨x,g,a⟩ := arm d.side
  obtain ⟨y,h,b⟩ := arm d.other
  have hx := a.tile.chart
  have hy := b.tile.chart
  by_cases k : (x,y) ∈ pairs
  · exact ⟨E,placeInOrder d a b k⟩
  have s : (y,x) ∈ pairs := by
    simp only [charts,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      first | exact False.elim (k (by decide)) | decide
  refine ⟨turned E,placeInOrder d.turn b (g:=h) (h:=g) ?_ s⟩
  rw [restore]
  exact a

end Schur.Crest
