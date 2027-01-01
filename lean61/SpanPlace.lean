import SpanExtend

/-! A chart frame with a possible missing name in the second side.
No assumption that the added vertex preserves all triangles. -/
namespace Schur.Span
open Wing DoubleHit PentStar
variable {E F : Edges} {V : List Nat} {z r x : Nat}

structure Frame (E F : Edges) (V : List Nat) (z r : Nat) (q : Window) (w : Nat → Nat)
    : Prop extends Setting E F V z r where
  at0 : w 0=r
  at27 : w 27=z
  left : Tile F (leftArm E V z) false q.t w
  right : Tile F (large E V z r) true q.x (fun i => w (q.vertex true i))
  out : ∀ a, 16≤a → a<27 → w a ∉ leftArm E V z
  turn : q.turn ∈ rotations q.t q.x

theorem cleanSide {A : List Nat} {i : Nat} (g : Good F A (colours.erase i)) :
    TwoAcross.Clean F A i := fun a ha b hb ab =>
  fun e => (show colours.Nodup from List.nodup_range).not_mem_erase
    (e ▸ g.uses a ha b hb ab)

namespace Setting
variable (p : Setting E F V z r)
include p

theorem common : ∃ h ∈ large E V z r, ∀ a ∈ large E V z r,
    a ∈ leftArm E V z ↔ a ≠ h ∧ F h a=1 := by
  let A := leftArm E V z
  let B := large E V z r
  let S := hit F 0 r A
  have len : S.length=5 := hit_len.trans (Clebsch.regular p.gl
    (by decide) p.aLen p.row (by decide : 0 ∈ colours.erase 1))
  have sv : S ⊆ B := by
    intro a h
    obtain ⟨ha,d,c⟩ := mem_hit.mp h
    exact (p.shared ha).mpr ⟨Ne.symm d,c⟩
  have clean : TwoAcross.Clean F S 1 := fun a ha b hb =>
    cleanSide p.gl a (mem_hit.mp ha).1 b (mem_hit.mp hb).1
  obtain ⟨h,hb,_,perm⟩ := occurs p.gr (by decide) p.bLen
    (by decide : 1 ∈ colours.erase 0) (List.filter_sublist.nodup p.gl.vertices)
    sv clean len
  refine ⟨h,hb,?_⟩
  intro a ab
  have eq : a ∈ S ↔ a ∈ A := by
    refine ⟨fun t => (mem_hit.mp t).1,?_⟩
    intro ha
    have h := (p.shared ha).mp ab
    exact mem_hit.mpr ⟨ha,Ne.symm h.1,h.2⟩
  have pe : a ∈ S ↔ a ∈ nbr F B h 1 := perm.mem_iff
  rw [←eq,pe,nbr_mem p.gr]
  simp [ab]


theorem prepare :
    ∃ q w, Frame E F V z r q w := by
  obtain ⟨h,hb,common⟩ := p.common
  obtain ⟨t,f,a,root⟩ := draw (s:=false) p.gl p.aLen p.row
  obtain ⟨u,g,b,star⟩ := draw (s:=true) p.gr p.bLen hb
  have matchRim (i : Fin 5) : ∃ j : Fin 5, g (i.val+1) = f (j.val+1) := by
    have gb := b.member (i.val+1) (by omega)
    have ga : g (i.val+1) ∈ leftArm E V z := by
      apply (common _ gb).mpr
      rw [←star]
      exact ⟨b.inj _ _ (by omega) (by decide) (by omega),
        (b.atRoot (by omega) (by omega)).mpr (by omega)⟩
    obtain ⟨j,hj,e⟩ := a.covers p.aLen ga
    obtain ⟨ne,col⟩ := (p.shared ga).mp gb
    rw [←e,←root] at ne col
    have j0 : 1≤j := by
      by_cases z0 : j=0
      · exact False.elim (ne (congrArg f z0))
      omega
    have j5 := (a.atRoot j0 hj).mp col
    exact ⟨⟨j-1,by omega⟩,by simpa [show j-1+1=j by omega] using e.symm⟩
  obtain ⟨d,hd,f',g',a',b',rf,rg,align⟩ := joinRims a b matchRim
  let q : Window := ⟨t,u,d⟩
  let w := fill f' g' z
  have rightAt (i) (hi : i<16) : w (q.vertex true i) = g' i := fillRight align i hi
  refine ⟨q,w,p,(fillLeft 0 (by decide)).trans (rf.trans root),rfl,
    ⟨a'.chart,?_,?_,?_⟩,⟨b'.chart,?_,?_,?_⟩,?_,hd⟩
  · intro i hi
    rw [show w i = f' i from fillLeft i hi]
    exact a'.member i hi
  · intro i j hi hj ne
    rw [show w i = f' i from fillLeft i hi,show w j = f' j from fillLeft j hj]
    exact a'.inj i j hi hj ne
  · intro i j hi hj ne
    rw [show w i = f' i from fillLeft i hi,show w j = f' j from fillLeft j hj]
    exact a'.col i j hi hj ne
  · intro i hi
    rw [rightAt i hi]
    exact b'.member i hi
  · intro i j hi hj ne
    rw [rightAt i hi,rightAt j hj]
    exact b'.inj i j hi hj ne
  · intro i j hi hj ne
    rw [rightAt i hi,rightAt j hj]
    exact b'.col i j hi hj ne
  intro i il ih
  obtain ⟨small,far,atI⟩ := backInfo q il ih
  rw [←atI,rightAt _ small,common _ (b'.member _ small),←star,←rg]
  rintro ⟨ne,e⟩
  rcases far with eq|big
  · exact ne (congrArg g' eq)
  have := (b'.atRoot (by omega : 1≤back i) small).mp e
  omega

end Setting
end Schur.Span

