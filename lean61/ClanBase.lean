import ClanSquares
import LayerClip
import RectTint

/-! A weighted centre is the only fork test needed.  We may use a
common missing colour when both solo classes have size at least eleven. -/
namespace Schur.F59
open Dense TwoAcross Join Join.Layer Clan
variable {G : F59} {i j k l r : Nat}

theorem Sides.withCentre (t : G.Sides i j) (hr : r ∈ G.lowSet j)
    (choice : FourOrTwo G.E (G.lowSet j) i j r) (strong : G.StrongRow i j r) : G.WeightedFork := by
  have rv := G.lowSub j hr
  have s := G.lowFork t.either hr
  refine ⟨i,t.ip,j,t.jp,t.ij,r,rv,s,?_,?_,choice,strong⟩
  · intro x hx
    have xv := ((nbr_mem G.good).mp hx).1
    refine ⟨t.full r rv i t.ip s.1 x hx,?_⟩
    by_cases a : G.Meets x j
    · exact Or.inr a
    exact Or.inl (G.lowFork t.either (G.inLowSet.mpr ⟨xv,by unfold Meets at a;omega⟩))
  intro y hy
  have yv := ((nbr_mem G.good).mp hy).1
  have nf : G.d y j ≠ 16 := by
    intro f
    have a : 15 ≤ G.d r j := t.full y yv j t.jp f r (G.rev rv hy)
    have := s.2 j t.jp (Ne.symm t.ij)
    omega
  rcases t.either y yv with a|a|a
  · exact ⟨show 15 ≤ G.d y i by rw [a.1]; decide,Or.inl a⟩
  · exact (nf a.1).elim
  have b : 15 ≤ G.d y j := a.2
  have := G.cap yv t.jp
  exact ⟨a.1,Or.inr (by omega)⟩

theorem Sides.smallCentre (t : G.Sides i j) (hr : r ∈ G.lowSet j)
    (seven : Dense.Seven G.E (G.lowSet j) i j r) : G.WeightedFork :=
  t.withCentre hr seven.choice (t.sevenRow (G.lowSub j hr) (G.lowFork t.either hr) seven.2.2)

theorem Sides.denseClass (t : G.Sides i j) (kp : k ∈ G.P) (ik : i ≠ k) (jk : j ≠ k)
    (cl : Clean G.E (G.lowSet j) k) (il : l ≠ i) (jl : l ≠ j)
    (all : ∀ v ∈ G.P, v=i ∨ v=j ∨ v=k ∨ v=l) (w : ¬G.WeightedFork) :
    Thick G.E (G.lowSet j) i j l := by
  have g := Mixed.subset G.good (G.lowNodup j) (G.lowSub j)
  refine ⟨⟨g.vertices,by simp [t.ij,Ne.symm il,Ne.symm jl],g.symm,?_,g.triangle⟩,?_⟩
  · intro u hu v hv d
    rcases all _ (g.uses u hu v hv d) with e|e|e|e
    · simp [e]
    · simp [e]
    · exact (cl u hu v hv d e).elim
    simp [e]
  intro x hx
  apply Nat.le_of_not_gt
  intro low
  exact w (t.smallCentre hx
    ⟨smallAt G.good G.p t.ip kp ik (G.lowNodup j) (G.lowSub j) cl hx,
      smallAt G.good G.p t.jp kp jk (G.lowNodup j) (G.lowSub j) cl hx,by omega⟩)

structure DoubleClass (G : F59) (i j k l : Nat) : Prop where
  t : G.Sides i j
  kp : k ∈ G.P
  ik : i ≠ k
  jk : j ≠ k
  ca : Clean G.E (G.lowSet j) k
  cb : Clean G.E (G.lowSet i) k
  a : Thick G.E (G.lowSet j) i j l
  b : Thick G.E (G.lowSet i) j i l

theorem Sides.doubleClass (t : G.Sides i j) (kp : k ∈ G.P) (ik : i ≠ k) (jk : j ≠ k)
    (ca : Clean G.E (G.lowSet j) k) (cb : Clean G.E (G.lowSet i) k) (w : ¬G.WeightedFork) :
    ∃ l, DoubleClass G i j k l := by
  have p : Rect.Palette G.P i j k := ⟨G.good.colors,G.p,t.ip,t.jp,kp,t.ij,ik,jk⟩
  obtain ⟨l,_,il,jl,_,all⟩ := p.fourth
  exact ⟨l,t,kp,ik,jk,ca,cb,t.denseClass kp ik jk ca il jl all w,
    t.swap.denseClass kp jk ik cb jl il (fun v hv => by simpa [or_left_comm] using all v hv) w⟩

namespace DoubleClass
variable (b : DoubleClass G i j k l)
include b

theorem swap : DoubleClass G j i k l :=
  ⟨b.t.swap,b.kp,b.jk,b.ik,b.cb,b.ca,b.b,b.a⟩

theorem base (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j) : Base G i j k r :=
  ⟨b.t,b.kp,b.ik,b.jk,b.ca,b.cb,rv,ri,rj⟩

theorem fourAt (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j)
    {u v} (uv : (u=j ∧ v=i) ∨ (u=i ∧ v=j))
    (d : deg G.E (G.lowSet u) i r = 4) (e : 3 ≤ deg G.E (G.lowSet v) i r) :
    Clan.Four G.E (G.lowSet u) (slice G r i u) i j := by
  have h := (b.base rv ri rj).limitsAt
  have q : limits G r i j u v := by
    rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.1
    exact h.2
  exact ⟨List.filter_sublist.nodup (G.lowNodup u),List.filter_sublist.subset,
    sliceLen.trans d,hitFree rv (G.lowSub u),q.2.2 (by omega) e⟩

theorem noPair (n : (G.lowSet j).length = 12)
    (rv : r ∈ G.V) (ri : G.Meets r i) (rj : G.Meets r j)
    (d : deg G.E (G.lowSet j) i r = 4) (f : deg G.E (G.lowSet j) j r = 4)
    (s : 3 ≤ deg G.E (G.lowSet i) i r) (t : 3 ≤ deg G.E (G.lowSet i) j r) : False := by
  have a := b.fourAt rv ri rj (Or.inl ⟨rfl,rfl⟩) d s
  have c := b.swap.fourAt rv rj ri (Or.inr ⟨rfl,rfl⟩) f t
  refine b.a.block n a c ?_ (fun _ hx => (b.swap.base rv rj ri).clipOut f t hx)
  intro x hx y hy eq
  subst y
  exact b.t.ij ((DoubleHit.mem_hit.mp hx).2.2.symm.trans (DoubleHit.mem_hit.mp hy).2.2)

end DoubleClass
end Schur.F59
