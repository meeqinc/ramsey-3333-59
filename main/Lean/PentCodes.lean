import RectPentagon

/-! Checking an incomplete assignment of the five rows.
Digits on successive visible rows go from least to most significant.
Within one digit the first additional vertex is most significant. -/
namespace Schur.Join.Rect.Pentagon
open Sixteen Board Fourteen
variable {F : Edges} {A S J : List Nat} {n p c t i : Nat} {g : Nat → Nat}

def trim (m : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => if m%2=1 then x::trim (m/2) xs else trim (m/2) xs

theorem trimMap (m : Nat) : trim m (S.map g) = (trim m S).map g := by
  induction S generalizing m with
  | nil => rfl
  | cons a b ih => simp only [List.map_cons,trim,ih]; split <;> rfl

theorem trimSub (m : Nat) : trim m S ⊆ S := by
  induction S generalizing m with
  | nil => exact List.Subset.refl _
  | cons a b ih =>
    rw [trim]
    split
    · exact List.cons_subset_cons _ (ih _)
    · exact List.subset_cons_of_subset _ (ih _)

def block (F : Edges) (i : Nat) : List Nat → Nat
  | [] => 0
  | j::l => 3^l.length * F j i + block F i l

def grid (F : Edges) (J : List Nat) : List Nat → Nat
  | [] => 0
  | a::l => block F a J + (3^J.length) * grid F J l

def edgeTag (F : Edges) : List Nat → Nat
  | [a,b,c] => 9 * F a b + 3 * F a c + F b c
  | [a,b] => F a b
  | _ => 0

def ticket (F : Edges) (S J : List Nat) := 32 * grid F J S + edgeTag F J

def choices (t k m : Nat) (s : List Nat) :=
  (extra k (remain s)).map fun J => ticket (paint t) (trim m s) J

theorem blockMap (h : Placing F A t g) (hi : i ∈ A) (sub : J ⊆ A) (ex : i ∉ J) :
    block F i J = block (paint t) (g i) (J.map g) := by
  induction J with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at ex
    simp only [List.map_cons,block,List.length_map]
    rw [h.dots _ (sub (by simp)) i hi (Ne.symm ex.1),
        ih (fun _ e => sub (List.mem_cons_of_mem _ e)) ex.2]

theorem gridMap (h : Placing F A t g) (s : S ⊆ A) (j : J ⊆ A) (dis : ∀ i ∈ S, i ∉ J) :
    grid F J S = grid (paint t) (J.map g) (S.map g) := by
  induction S with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,grid,List.length_map]
    rw [blockMap h (s (by simp)) j (dis i (by simp)),
        ih (fun _ e => s (List.mem_cons_of_mem _ e)) (fun _ e => dis _ (List.mem_cons_of_mem _ e))]

theorem tagMap (h : Placing F A t g) (sub : J ⊆ A) (nd : J.Nodup) :
    edgeTag F J = edgeTag (paint t) (J.map g) := by
  have eq := fun i hi j hj => h.dots i (sub hi) j (sub hj)
  match J with
  | [] | [_] | _::_::_::_::_ => rfl
  | [a,b] =>
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at nd
    exact eq a (by simp) b (by simp) nd.1
  | [a,b,c] =>
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    simp only [List.map_cons,List.map_nil,edgeTag]
    rw [eq a (by simp) b (by simp) nd.1.1,eq a (by simp) c (by simp) nd.1.2,
        eq b (by simp) c (by simp) nd.2.1]

theorem ticketMap (h : Placing F (S++J) t g) (nd : (S++J).Nodup) (m : Nat) :
    ticket F (trim m S) J = ticket (paint t) (trim m (S.map g)) (J.map g) := by
  obtain ⟨_,nj,sep⟩ := List.nodup_append.mp nd
  have js : J ⊆ S++J := List.subset_append_right _ _
  have ss : trim m S ⊆ S++J := fun _ e => List.mem_append_left _ (trimSub m e)
  have dis : ∀ i ∈ trim m S, i ∉ J := fun i hi hj => sep i (trimSub m hi) i hj rfl
  unfold ticket
  rw [trimMap,gridMap h ss js dis,tagMap h js nj]

theorem necessary (medium : Medium F n p c) (shape : Cycle (localColors F c) 1 2 S)
    (nd : (S++J).Nodup) (sub : S++J ⊆ nbr F (List.range n) p c) (small : J.length ≤ 3) :
    ∃ y < 651, ∃ s ∈ circles (named y), ∀ m,
      ticket (localColors F c) (trim m S) J ∈ choices (named y) J.length m s := by
  obtain ⟨y,hy,g,h,cy,ext⟩ := witness medium shape nd sub small
  refine ⟨y,hy,S.map g,cy,fun m => ?_⟩
  rw [ticketMap h nd m]
  exact List.mem_map_of_mem ext

end Schur.Join.Rect.Pentagon
