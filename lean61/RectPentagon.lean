import RectPaths
import ContactMoves

/-! A pentagon in an ambient neighbourhood of size at least fourteen.
A test is allowed to use any one, two, or three further neighbours at
a time. They, and the entire pentagon, must have a common placement. -/
namespace Schur.Join.Rect.Pentagon
open Sixteen Board Fourteen
variable {F : Edges} {A S J : List Nat} {n p c t a b d e x k : Nat} {g : Nat → Nat}

def lower (c v : Nat) := if v < c then v else v-1
def localColors (F : Edges) (c : Nat) : Edges := fun a b => lower c (F a b)

theorem skipLower (v c : Nat) : lower c (skip c v) = v := by
  unfold lower skip
  split
  · rfl
  · split <;> omega

def circles (t : Nat) : List (List Nat) :=
  Contact.each 14 fun a => Contact.each 14 fun b => if paint t a b == 1 then
    Contact.each 14 fun c => if paint t a c == 2 && paint t b c == 1 then
      Contact.each 14 fun d => if paint t a d == 2 && paint t b d == 2 && paint t c d == 1 then
        Contact.each 14 fun e => if Walk.last t 1 a b c d e then [[a,b,c,d,e]] else []
      else []
    else []
  else []

theorem cycleIn {v : Nat} (ha : a<14) (hb : b<14) (hv : v<14) (hd : d<14) (he : e<14)
    (law : CycleEdges (paint t) 1 2 a b v d e) : [a,b,v,d,e] ∈ circles t := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := law
  unfold circles
  apply Contact.insideN ha
  apply Contact.insideN hb
  simp only [ab,beq_self_eq_true,ite_true]
  apply Contact.insideN hv
  simp only [ac,bc,beq_self_eq_true,Bool.and_self,ite_true]
  apply Contact.insideN hd
  simp only [ad,bd,cd,beq_self_eq_true,Bool.and_self,ite_true]
  apply Contact.insideN he
  simp [Walk.last,ae,be,ce,de]

structure Placing (F : Edges) (A : List Nat) (t : Nat) (g : Nat → Nat) : Prop where
  low : ∀ i ∈ A, g i < 14
  single : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → g i ≠ g j
  dots : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → F i j = paint t (g i) (g j)

theorem getMap (h : Fits F A c 14 t) : ∃ g, Placing (localColors F c) A t g := by
  obtain ⟨g,r,k,d⟩ := h
  refine ⟨g,r,k,?_⟩
  intro i hi j hj ne
  rw [localColors,d i hi j hj ne,skipLower]

theorem inCircles (h : Placing F A t g) (nd : S.Nodup) (sub : S ⊆ A) (r : Cycle F 1 2 S) :
    S.map g ∈ circles t := by
  obtain ⟨i,j,u,v,w,rfl,edges⟩ := r
  have r := fun a h' => h.low a (sub h')
  have z (a) (ha : a ∈ [i,j,u,v,w]) (b) (hb : b ∈ [i,j,u,v,w]) := h.dots a (sub ha) b (sub hb)
  refine cycleIn (r i (by simp)) (r j (by simp)) (r u (by simp))
    (r v (by simp)) (r w (by simp)) ?_
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at z
  unfold CycleEdges at *
  grind

def extra : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, l => l.flatMap fun i => (extra k (l.erase i)).map (i :: ·)

def remain (s : List Nat) := (List.range 14).filter fun i => !s.contains i

theorem extraList (nd : J.Nodup) (sub : J ⊆ S) : J ∈ extra J.length S := by
  induction J generalizing S with
  | nil => simp [extra]
  | cons i L ih =>
    obtain ⟨e,z⟩ := List.nodup_cons.mp nd
    have inc : L ⊆ S.erase i := by
      intro j hj
      have ne : j≠i := fun h => e (h ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hj))
    exact List.mem_flatMap.mpr ⟨i,sub (by simp),List.mem_map_of_mem (ih z inc)⟩

theorem mappedNd (h : Placing F A t g) (nd : A.Nodup) : (A.map g).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj lt
  exact h.single _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    (fun e => (Nat.ne_of_lt lt) (nd.getElem_inj.mp e))

theorem inExtras (h : Placing F (S++J) t g) (nd : (S++J).Nodup) :
    J.map g ∈ extra J.length (remain (S.map g)) := by
  have n := mappedNd h nd
  rw [List.map_append,List.nodup_append] at n
  have sub : J.map g ⊆ remain (S.map g) := by
    intro i hi
    have no : i ∉ S.map g := fun q => (n.2.2 _ q _ hi) rfl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (h.low _ (by simp [hj])),by simp [no]⟩
  simpa using extraList n.2.1 sub

theorem witness (medium : Medium F n p c) (shape : Cycle (localColors F c) 1 2 S)
    (nd : (S++J).Nodup) (sub : S++J ⊆ nbr F (List.range n) p c) (small : J.length ≤ 3) :
    ∃ y < 651, ∃ g, Placing (localColors F c) (S++J) (named y) g ∧
      S.map g ∈ circles (named y) ∧ J.map g ∈ extra J.length (remain (S.map g)) := by
  have len : S.length = 5 := by obtain ⟨_,_,_,_,_,rfl,_⟩ := shape;rfl
  obtain ⟨y,hy,fit⟩ := medium _ nd sub (by rw [List.length_append,len];omega)
  obtain ⟨g,h⟩ := getMap fit
  exact ⟨y,hy,g,h,inCircles h (List.nodup_append.mp nd).1 (List.subset_append_left _ _) shape,
    inExtras h nd⟩

end Schur.Join.Rect.Pentagon
