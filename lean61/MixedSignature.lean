import MixedKeys

/-! For a fixed ordered group of five columns, compare signatures
of extra row vertices. The secondary bits are read only when the
signatures are all distinct. Thus labelling a tied set of vertices
in a different order can never invalidate a true hit. -/
namespace Schur.Join.Rect.Half
open Sixteen Board Pentagon Slots
variable {F E : Edges} {n t : Nat} {w w' g : Nat → Nat} {A B C : List Nat}

def sorted (s : List Nat) := s.mergeSort (fun i j => decide (i ≤ j))

theorem ordered (s : List Nat) : (sorted s).Pairwise (· ≤ ·) := by
  let v := fun i j : Nat => decide (i≤j)
  have r : ∀ a b c, v a b = true → v b c = true → v a c = true := by
    simp [v];omega
  have t : ∀ a b, (v a b || v b a) = true := by
    simp [v];omega
  simpa [v,sorted] using List.pairwise_mergeSort r t s

theorem sortPerm (s : List Nat) : (sorted s).Perm s := List.mergeSort_perm _ _

theorem sortEq (e : A.Perm B) : sorted A = sorted B :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (ordered _) (ordered _) ((sortPerm _).trans (e.trans (sortPerm _).symm))

def related (F : Edges) (w : Nat → Nat) (A : List Nat) (i j : Nat) :=
  A.any fun x => w x == i && A.any (fun y => w y == j && x != y && F x y == 3)

theorem rel {i j : Nat} : related F w A i j = true ↔
    ∃ a ∈ A, ∃ b ∈ A, w a=i ∧ w b=j ∧ a≠b ∧ F a b=3 := by
  simp only [related,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  grind

theorem relEq (p : (A.map g).Perm B) (ink : ∀ a∈A, ∀ b∈A, a≠b →
    g a ≠ g b ∧ F a b = E (g a) (g b)) (h : ∀ a∈A, w a=w' (g a)) :
    related F w A = related E w' B := by
  have v (a) (ha : a∈A) := p.mem_iff.mp (List.mem_map_of_mem ha)
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [rel,rel]
  constructor
  · rintro ⟨a,ha,b,hb,r,s,d,k⟩
    have t := ink a ha b hb d
    exact ⟨_,v a ha,_,v b hb,(h _ ha).symm.trans r,(h _ hb).symm.trans s,t.1,t.2.symm.trans k⟩
  rintro ⟨x,hx,y,hy,r,s,d,k⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (p.mem_iff.mpr hx)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (p.mem_iff.mpr hy)
  have e : a≠b := fun l => d (congrArg g l)
  exact ⟨a,ha,b,hb,(h _ ha).trans r,(h _ hb).trans s,e,(ink a ha b hb e).2.trans k⟩

def triangleBits (f : Nat → Nat → Bool) (s : List Nat) :=
  (s.zipIdx).flatMap fun p => (s.take p.2).map (f p.1)

def number (s : List Nat) (f : Nat → Nat → Bool) :=
  let k := s.foldl (fun n i => 256*n+i) 0
  if s.Nodup then (triangleBits f s).foldl (fun n b => 2*n+b.toNat) k else k

def shape (F : Edges) (w : Nat → Nat) (A : List Nat) :=
  number (sorted (A.map w)) (related F w A)

theorem shapeEq (p : (A.map g).Perm B) (ink : ∀ a∈A, ∀ b∈A, a≠b →
    g a ≠ g b ∧ F a b = E (g a) (g b)) (h : ∀ a∈A, w a=w' (g a)) :
    shape F w A = shape E w' B := by
  have e := p.map w'
  have d : A.map w = (A.map g).map w' := by
    rw [List.map_map];exact List.map_congr_left h
  rw [shape,shape,relEq p ink h,d,sortEq e]

end Schur.Join.Rect.Half
