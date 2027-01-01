import JoinMove
import SevenWindow

/-! Finite obligations for the two cases in which the receiver and the
sender contribute three 15-vertex charts.  Coverage is separated from
the exclusion of a representative. -/
namespace Schur.Join
open Sixteen Fourteen
variable {G : F59} {s c r i j k : Nat} {m : Tables} {u v : Nat → Nat}

abbrev Family := Tables → (Nat → Nat) → (Nat → Nat) → Prop

/-- The two orders are kept at this stage.  A 4+5 witness is allowed
to land on a 5+4 representative.  The number b refers to the number
of positions in X or Y in addition to the other five. -/
def FlatKind (b : Nat) (m : Tables) : Prop :=
  m.nx = 15 ∧ m.ny = 15 ∧ m.nt = 15 ∧
  ((m.left.length = b ∧ m.right.length = 5) ∨ (m.left.length = 5 ∧ m.right.length = b)) ∧
  m.rest.length + b = 9

def Covers (b : Nat) (family : Family) : Prop :=
  ∀ m u v, FlatKind b m → Compatible m u v →
    ∃ m' u' v', family m' u' v' ∧ MovesTo m u v m' u' v'

/-- The only extra degree hypothesis on the receiver for 5+5
is the upper bound in the colour of the crossing. -/
def Absent (b : Nat) (family : Family) : Prop :=
  ∀ G : F59, ∀ s c r i j k m u v, family m u v →
    G.d r c ≤ 14 → (b = 4 → G.d r c = 14 ∧ G.d r k = 14) →
    ¬Realises G s c r i j k m u v

theorem flatGone {b : Nat} {family : Family}
    (cover : Covers b family) (stop : Absent b family)
    (sv : s ∈ G.V) (rn : r ∈ G.N s c) (C : G.Triple c i j k)
    (ds : G.d s c = 15) (di : G.d r i = 15) (dj : G.d r j = 15)
    (lo : G.d r c ≤ 14) (more : b = 4 → G.d r c = 14 ∧ G.d r k = 14)
    (a : G.part s c r i = b) (d : G.part s c r j = 5)
    (e : G.part s c r k + b = 9) : False := by
  obtain ⟨m,f,g,w,p⟩ := charts C sv rn (by omega) (by omega) (by omega)
  have knd : FlatKind b m := by
    obtain ⟨vx,vy,vt⟩ := p.sizes
    obtain ⟨rx,ry,rt⟩ := p.parts
    exact ⟨vx.symm.trans di,vy.symm.trans dj,vt.symm.trans ds,
      Or.inl ⟨rx.trans a,ry.trans d⟩,by omega⟩
  obtain ⟨u,v,h⟩ := p.glue
  obtain ⟨n,q,t,l,jump⟩ := cover m u v knd h.ok
  rcases h.move jump with h' | h'
  · exact stop G s c r i j k n q t l lo more h'
  exact stop G s c r j i k n q t l lo more h'

theorem five {family : Family} (cover : Covers 5 family) (stop : Absent 5 family) :
    ¬G.FiveFlat := by
  rintro ⟨s,sv,c,_,ds,r,rn,i,j,k,col,di,dj,h,a,d,e⟩
  exact flatGone cover stop sv rn col ds di dj h (by intro h0;omega) a d (by omega)

theorem four {family : Family} (cover : Covers 4 family) (stop : Absent 4 family) :
    ¬G.FourFlat := by
  rintro ⟨s,sv,c,_,ds,r,rn,i,j,k,col,di,dj,h,z,a,d,e⟩
  exact flatGone cover stop sv rn col ds di dj (by omega) (fun _ => ⟨h,z⟩) a d (by omega)
end Schur.Join

namespace Schur
theorem fromFlatJoins {A B : Join.Family}
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (c5 : Join.Covers 5 A) (s5 : Join.Absent 5 A)
    (c4 : Join.Covers 4 B) (s4 : Join.Absent 4 B)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) :
    Bound 4 58 :=
  fromExactTwo m15 m16 nm p x (fun _ => Join.five c5 s5) (fun _ => Join.four c4 s4)
    one two large weighted
end Schur
