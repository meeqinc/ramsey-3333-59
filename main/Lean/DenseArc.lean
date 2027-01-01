import DenseWheel

/-! A compressed pair filter. A genuine pair sets a bit, even when
several unrelated labels are hashed to the same bucket. -/
namespace Schur.Join.Rect.Profile
open Reorder Board Sixteen Pentagon Slots
variable {F : Edges} {t u a b c i j : Nat}

def tag (F : Edges) (a b : Nat) :=
  let p := fun j => F (row a) (col 16 j) == 1
  encoded (Slots.word F 16 b) &&& lanes p p

theorem colourBound (d : Base F 16 14 t u) (hb : b<16) :
    ∀ j<14, Slots.word F 16 b j < 4 := by
  intro j hj
  exact List.mem_range.mp (d.good.uses _ (List.mem_range.mpr (rowLt hb 14)) _
    (List.mem_range.mpr (colLt hj 16)) (outsideRow hb j))

theorem tagAt (d : Base F 16 14 t u) (x : t=U ∨ t=T) (ha : a<16)
    (hi : i<5) (p : nth (wheel t a 1) i=b) :
    nth (labels F t a) i = tag F a b := by
  have l := Nat.lt_of_lt_of_eq hi (wheelSize x ha).symm
  have h : (wheel t a 1)[i]=b := by simpa [nth,List.getElem?_eq_getElem l] using p
  have r := ((info x ha (show 1 ∈ [1,2,3] by decide)).2.1 _ (List.getElem_mem l)).1
  rw [h] at r
  unfold tag
  dsimp only
  rw [readBack _ (colourBound d r)]
  simp only [nth,labels,observed,List.getElem?_map,List.getElem?_eq_getElem l,h]
  rfl

def bucket (v : Nat) := ((v * 0x9e3779b9) % 4294967296) / 67108864
theorem smallBucket (v : Nat) : bucket v < 64 := by unfold bucket;omega

def partners (hash : Nat → Nat) (L : List (List Nat)) (ink key : Nat) :=
  bits (L.flatMap fun z => (List.range 5).flatMap fun r =>
    ((List.range 5).filter fun s => r != s && arcColour r s == ink &&
      hash (nth z r) == key).map fun s => hash (nth z s))

theorem safePair (d : Base F 16 14 t u) (x : t=U ∨ t=T)
    (ha : a<16) (hb : b<16) (hc : c<16) (l : b≠a) (m : c≠a) (n : b≠c)
    (v : xInk t a b=1) (w : xInk t a c=1) (high : Big F 31 (row a) 1)
    (hash : Nat → Nat) :
    (partners hash (emitList u (supportOnes F a)) (xInk t b c) (hash (tag F a b))).testBit
      (hash (tag F a c)) = true := by
  obtain ⟨i,hi,p⟩ := indexOf x ha hb l v
  obtain ⟨j,hj,q⟩ := indexOf x ha hc m w
  have ne : i≠j := by intro y;subst j; exact n (p.symm.trans q)
  have e := arc x ha hi hj ne
  rw [p,q] at e
  have r := compiled d x ha high
  unfold partners
  apply marked
  refine List.mem_flatMap.mpr ⟨_,r,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
    List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,?_⟩,?_⟩⟩⟩
  · simp [ne,e,tagAt d x ha hi p]
  exact congrArg hash (tagAt d x ha hj q)

theorem shortHigh (z : Weights F) (ha : a<16) (s : rowCount F a=4) :
    Big F 31 (row a) 1 := by
  obtain ⟨l,_,h,_⟩ := z
  rcases h _ ha with ⟨_,hi⟩|⟨_,n⟩
  · exact hi
  omega

end Schur.Join.Rect.Profile
