import MarkedMaps
import MarkedStart
import MarkedCheck

/-! Reduce both arms of any marked witness by vertex changes within
its receiver charts. Each word is read along the order of the path
or pentagon in the marking chart. -/
namespace Schur.Join.Marked
open Sixteen Walk Fourteen
variable {G : F59} {s c r i j k n d t a b z : Nat}
variable {m : Tables} {f g w u v : Nat → Nat}

theorem high (l : Listed n t) (a : 15 ≤ n) : High n t :=
  l.resolve_left (fun h => by have := h.1;omega)

theorem High.index (q : High n t) : encode n t < 4 ∧ (n=16 → encode n t < 2) ∧
    sideSize (encode n t) = n ∧ sideType (encode n t) = t := by
  rcases q with ⟨rfl|rfl,rfl|rfl⟩ <;> decide +kernel

theorem bothSizes (h : Family n m) (p : Present G s c r i j k m f g w) :
    High m.nx m.X ∧ High m.ny m.Y ∧ High m.nt m.T :=
  ⟨high p.shapes.1 h.1,high p.shapes.2.1 h.2.1,high p.shapes.2.2 (by
    obtain ⟨_,_,nt,h'⟩ := h
    omega)⟩

theorem included (h : Family n m) (p : Present G s c r i j k m f g w) :
    m ∈ layouts n := by
  obtain ⟨x,y,t⟩ := bothSizes h p
  obtain ⟨a,a',xa,xt⟩ := x.index
  obtain ⟨b,_,yb,yt⟩ := y.index
  have tr := p.root
  obtain ⟨_,_,eq,other⟩ := h
  refine List.mem_flatMap.mpr ⟨encode m.nx m.X,List.mem_range.mpr ?_,
    List.mem_flatMap.mpr ⟨encode m.ny m.Y,List.mem_range.mpr b,
      List.mem_flatMap.mpr ⟨encode m.nt m.T,?_,List.mem_map.mpr ⟨m.root,List.mem_range.mpr ?_,?_⟩⟩⟩⟩
  · split <;> omega
  · rcases other with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rw [eq] <;>
      rcases t.2 with e|e <;> rw [e] <;> decide +kernel
  · split <;> omega
  rw [frame,xa,xt,yb,yt,t.index.2.2.1,t.index.2.2.2]

theorem chooseArm {L : List Nat} {x : Nat} (ht : High n t)
    (hx : High d x) (sm : i < 2) (hr : r < n)
    (eq : L = sectionOf n t r i) (hu : FixedOn L d u) (ok : Agree t x i L u) :
    ∃ a z, a < width d x L.length ∧ Change d x d x z id ∧
      (stem d x L.length a).map z = (order t n i r).map u := by
  subst L
  have per : (order t n i r).Perm (sectionOf n t r i) :=
    (orderOK ht.2 ht.1 ⟨r,hr⟩ ⟨i,sm⟩).1
  have h := transport ht.2 ht.1 sm hr ok
  have l : ((order t n i r).map u).length = (sectionOf n t r i).length :=
    by rw [List.length_map,per.length_eq]
  have len : (sectionOf n t r i).length = 4 ∨ (sectionOf n t r i).length = 5 := by
    rw [← l]
    generalize (order t n i r).map u = Q at *
    match Q with
    | [_,_,_,_] => exact .inl rfl
    | [_,_,_,_,_] => exact .inr rfl
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_::_ => contradiction
  rcases hx with ⟨rfl|rfl,xh⟩
  · exact Orbit.compress xh len (receiver ht.2 ht.1 sm hr ok hu.1)
  have b := Full.accept h (by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hu.1 _ (per.mem_iff.mp hb))
  rw [l] at b
  obtain ⟨a,q,ha,hq,mp⟩ := Full.assigned (Full.accepts xh len) b
  exact ⟨a,_,ha,move (n:=16) (h:=q) (t:=x) (b:=false) ⟨.inr rfl,xh⟩ hq,mp⟩

structure Pair (G : F59) (s c r i j k : Nat) (m : Tables) (a b : Nat) : Prop where
  left : a < ax m
  right : b < ay m
  charts : ∃ f g w, Present G s c r i j k m f g w ∧ (sx m a).map f = (leftOrd m).map w ∧
    (sy m b).map g = (rightOrd m).map w

theorem reduceArms (h : Family n m) (p : Present G s c r i j k m f g w) :
    ∃ a b, Pair G s c r i j k m a b := by
  obtain ⟨x,y,t⟩ := bothSizes h p
  obtain ⟨u,v,hu,hv,eu,ev⟩ := p.projections
  have q := p.overlap hu hv eu ev
  obtain ⟨a,gx,ha,px,ex⟩ := chooseArm t x (by decide : 0 < 2) p.root rfl hu q.agreeX
  obtain ⟨b,gy,hb,py,ey⟩ := chooseArm t y (by decide : 1 < 2) p.root rfl hv q.agreeY
  have perm := orderOK t.2 t.1 ⟨m.root,p.root⟩
  exact ⟨a,b,ha,hb,f ∘ gx,g ∘ gy,w,
    ⟨p.colors,p.sv,p.rv,p.shapes,p.sizes,px.ordinary p.rows,py.ordinary p.columns,
      p.mark,p.root,p.atRoot⟩,Orbit.mapNames (perm ⟨0,by decide⟩).1 ex eu,
      Orbit.mapNames (perm ⟨1,by decide⟩).1 ey ev⟩
end Schur.Join.Marked
