import LayerReduce

/-! Pairs of labelled 15-vertex neighbourhoods with at least thirteen
marks. Any shortened side has no mark of the second kind. -/
namespace Schur.Join.Layer
open Sixteen F59
variable {G : F59} {c i k r a b : Nat} {L M : List Nat} {f g : Nat → Nat}

theorem Frame.trim (p : Frame G c i k r a L f) :
    L = G.N r c ∨ ((tags G f c i 15).away = [] ∧
      ∃ z ∈ G.N r c, G.Meets z c ∧ G.Meets z i ∧ L = (G.N r c).erase z) := by
  rcases p.keep with h|⟨z,hz,zc,zi,h⟩
  · exact Or.inl h
  refine Or.inr ⟨?_,z,hz,zc,zi,h⟩
  have n := p.len
  rw [h,List.length_erase_of_mem hz] at n
  have full : G.d r c = 16 := by
    have sz : (G.N r c).length = G.d r c := (degree_list G.good c r p.rv).symm
    omega
  change slots G f c 15 = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u hu
  obtain ⟨lt,t⟩ := p.was (Nat.le_refl 15) hu
  have low := (G.inLowSet.mp t).2
  have hi : 15 ≤ G.d (f u) c :=
    p.sides.full r p.rv c p.sides.ip full _ (p.sub (p.place.member u lt))
  omega

def belongs (a : Nat) (w : Tags) (b : Nat) (z : Tags) : Prop :=
  (a=U ∨ a=T) ∧ w ∈ catalogue a ∧ (b=U ∨ b=T) ∧ z ∈ catalogue b ∧
  13 ≤ w.size + z.size ∧ rank a w ≤ rank b z

def Excluded : Prop :=
  ∀ a w b z, belongs a w b z → ∀ G : F59, ∀ c i k r L M f g,
    Frame G c i k r a L f → tags G f c i 15 = w →
    Frame G i c k r b M g → tags G g i c 15 = z → False

theorem reduce (check : Excluded) (p : Frame G c i k r a L f)
    (q : Frame G i c k r b M g) (mass : 13 ≤ G.loadBoth c i r) : False := by
  obtain ⟨u,x,hx⟩ := p.reduce
  obtain ⟨v,y,hy⟩ := q.reduce
  let w := tags G u c i 15
  let z := tags G v i c 15
  have n : 13 ≤ w.size + z.size := by
    rw [show w.size = _ from x.count,show z.size = _ from y.count]
    unfold loadBoth incidence at mass
    omega
  rcases Nat.le_total (rank a w) (rank b z) with h|h
  · exact check a w b z ⟨p.chart,hx,q.chart,hy,n,h⟩ G c i k r L M u v x rfl y rfl
  exact check b z a w ⟨q.chart,hy,p.chart,hx,by omega,h⟩ G i c k r M L v u y rfl x rfl

theorem gone (check : Excluded) (G : F59) : ¬G.HeavyFork := by
  rintro ⟨c,i,s,k,kp,ck,ik,l,h,r,rv,rc,ri,n⟩
  have p : Base G c i k r := ⟨s,kp,ck,ik,l,h,rv,rc,ri⟩
  obtain ⟨a,L,f,x⟩ := p.frame
  obtain ⟨b,M,g,y⟩ := p.swap.frame
  exact reduce check x y n

end Schur.Join.Layer
