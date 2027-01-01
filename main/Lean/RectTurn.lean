import RectWindow
import RectWeight
import MarkedMaps

/-! Permutations of the rows and columns of a numbered rectangle.
These preserve the local tests, independently of the ambient graph. -/
namespace Schur.Join.Rect.Reorder
open Board Sixteen Fourteen
variable {F : Edges} {a b c i j k n m t u : Nat} {f g : Nat → Nat}

abbrev Auto (n t : Nat) (f : Nat → Nat) := Change n t n t f id

theorem stay (n t : Nat) : Auto n t id :=
  ⟨rfl,⟨fun _ h => h,fun _ _ _ _ h => h⟩,fun _ _ _ _ _ => rfl⟩

theorem after (a : Auto n t f) (b : Auto n t g) : Auto n t (f ∘ g) :=
  ⟨rfl,a.points.comp b.points,fun x y hx hy d =>
    (a.colours _ _ (b.points.lt x hx) (b.points.lt y hy) (b.points.ne _ _ hx hy d)).trans
      (b.colours x y hx hy d)⟩

def allRoots (t : Nat) :=
  (List.range 16).all fun a => (List.range (Marked.amount 16 t)).any fun j =>
    Marked.act 16 t false j 0 == a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem roots (h : t=U ∨ t=T) : allRoots t := by rcases h with rfl|rfl <;> decide +kernel

theorem root (h : t=U ∨ t=T) (ha : a < 16) : ∃ f, Auto 16 t f ∧ f 0 = a := by
  obtain ⟨q,hq,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp (roots h) a (List.mem_range.mpr ha))
  exact ⟨_,Marked.move (b:=false) ⟨.inr rfl,h⟩ (List.mem_range.mp hq),eq_of_beq e⟩

def renameAt (n : Nat) (f g : Nat → Nat) := attach 0 n (row ∘ f) (col n ∘ g)
def moved (F : Edges) (n : Nat) (f g : Nat → Nat) := pull F (renameAt n f g)

theorem atRow (ha : a<n) : renameAt n f g (row a) = row (f a) := attachRow ha
theorem atCol : renameAt n f g (col n b) = col n (g b) := attachCol
theorem atCentre : renameAt n f g 0 = 0 := rfl

theorem valid (p : Emb n f) (q : Emb m g) : Emb (size n m) (renameAt n f g) := by
  constructor
  · intro z hz
    rcases ranges hz with rfl|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · exact hz
    · rw [atRow hx];exact rowLt (p.lt _ hx) _
    rw [atCol];exact colLt (q.lt _ hy) _
  intro a b ha hb ne
  rcases ranges ha with rfl|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩ <;>
    rcases ranges hb with rfl|⟨v,hv,rfl⟩|⟨w,hw,rfl⟩
  · exact (ne rfl).elim
  · rw [atCentre,atRow hv];unfold row;omega
  · rw [atCentre,atCol];unfold col;omega
  · rw [atRow hx,atCentre];unfold row;omega
  · rw [atRow hx,atRow hv]
    have := p.ne _ _ hx hv (fun e => ne (congrArg row e))
    unfold row;omega
  · rw [atRow hx,atCol];have := p.lt _ hx;unfold row col;omega
  · rw [atCol,atCentre];unfold col;omega
  · rw [atCol,atRow hv];have := p.lt _ hv;unfold row col;omega
  rw [atCol,atCol]
  have := q.ne _ _ hy hw (fun e => ne (congrArg (col n) e))
  unfold col;omega

theorem renames (p : Emb n f) : ((List.range n).map f).Perm (List.range n) := by
  have nd : ((List.range n).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj d
    simp at hi hj
    simpa using p.ne _ _ hi hj (Nat.ne_of_lt d)
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (p.lt u (List.mem_range.mp hu))
  intro hz
  obtain ⟨v,b,h,_⟩ := inverse p
  exact List.mem_map.mpr ⟨v z,List.mem_range.mpr (b.lt _ (List.mem_range.mp hz)),
    h _ (List.mem_range.mp hz)⟩

theorem reSum (p : Emb n f) (h : Nat → Nat) :
    total (List.range n) (h ∘ f) = total (List.range n) h := by
  simpa only [total,List.map_map] using permTotal (renames p) h

theorem induced (h : Encoding.OK n F) (p : Emb n f) :
    Piece F (List.range n) n f := ⟨h,fun _ z => List.mem_range.mpr (p.lt _ z),p.ne⟩

theorem base (h : Base F n m t u) (p : Auto n t f) (q : Auto m u g) :
    Base (moved F n f g) n m t u := by
  refine ⟨(induced h.good (valid p.points q.points)).ok,?_,?_,?_,?_⟩
  · intro x hx
    rw [moved,pull,atCentre,atRow hx]
    exact h.toRows _ (p.points.lt x hx)
  · intro x hx
    rw [moved,pull,atCentre,atCol]
    exact h.toCols _ (q.points.lt x hx)
  · intro x y hx hy ne
    rw [moved,pull,atRow hx,atRow hy,h.rows _ _ (p.points.lt x hx) (p.points.lt y hy)
      (p.points.ne _ _ hx hy ne),← p.colours x y hx hy ne]
    rfl
  intro x y hx hy ne
  rw [moved,pull,atCol,atCol,h.cols _ _ (q.points.lt x hx) (q.points.lt y hy)
    (q.points.ne _ _ hx hy ne),← q.colours x y hx hy ne]
  rfl

end Schur.Join.Rect.Reorder
