import DensePartial
import RowBanks

/-! Relate the weighted tables to the array of retained words.
Row eligibility, both directed single-label filters and the pair
masks are required only on words of an actual solution. -/
namespace Schur.Join.Rect.Profile
open Reorder Board Sixteen Pentagon Slots
variable {F : Edges} {t u a b i : Nat} {p q : Array Nat}

def supportOf (p : Array Nat) := (List.range 14).filter fun j => letter p j == 1
def same (p : Array Nat) (F : Edges) (a : Nat) := ∀ j<14, letter p j = F (row a) (col 16 j)

theorem sameSupport (h : same p F a) : supportOf p = supportOnes F a := by
  unfold supportOf supportOnes
  apply List.filter_congr
  intro j hj
  rw [h j (List.mem_range.mp hj)]

def retained (u : Nat) :=
  rowList 14 u 5 ++ (rowList 14 u 4).filter (fun p => !(emitList u (supportOf p)).isEmpty)

theorem present (d : Base F 16 14 t u) (x : t=U ∨ t=T) (c : Common F)
    (z : Weights F) (ha : a<16) :
    ∃ p ∈ retained u, p.size=14 ∧ same p F a := by
  rcases c.counts a ha with h|h
  · obtain ⟨p,l,m,s⟩ := listed d ha (c.left _ ha) c.right h
    have v := compiled d x ha (shortHigh z ha h)
    have w : (emitList u (supportOnes F a)).isEmpty = false :=
      by cases eq : emitList u (supportOnes F a) with
        | nil => rw [eq] at v;cases v
        | cons => rfl
    exact ⟨p,List.mem_append.mpr (.inr (List.mem_filter.mpr
      ⟨l,by rw [sameSupport s,w];rfl⟩)),m,s⟩
  obtain ⟨p,l,m,s⟩ := listed d ha (c.left _ ha) c.right h
  exact ⟨p,List.mem_append.mpr (.inl l),m,s⟩

def entry (p q : Array Nat) :=
  let T := fun j => letter p j == 1
  encoded (letter q) &&& lanes T T

theorem entryTag (d : Base F 16 14 t u) (hb : b<16)
    (l : same p F a) (r : same q F b) : entry p q = tag F a b := by
  have k (j) (hj : j<14) : letter q j < 4 := by
    rw [r j hj]
    exact colourBound d hb j hj
  unfold entry tag
  dsimp only
  rw [readBack _ k,readBack _ (colourBound d hb)]
  change ((supportOf p).map _).sum = ((supportOnes F a).map _).sum
  rw [sameSupport l]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [r _ (List.mem_range.mp (List.mem_filter.mp hj).1)]
  rfl

def sig (key : Nat) := ((key * 0x9e3779b9) % 4294967296) / 1048576
theorem smallSig (key : Nat) : sig key < 4096 := by unfold sig;omega

def singlesMask (u : Nat) (p : Array Nat) (hash : Nat → Nat) :=
  bits (((emitList u (supportOf p)).flatten).map hash)

theorem oneLabel (d : Base F 16 14 t u) (x : t=U ∨ t=T) (z : Weights F)
    (ha : a<16) (hb : b<16) (ne : b≠a) (e : xInk t a b=1)
    (s : rowCount F a=4) (l : same p F a) (r : same q F b) (hash : Nat → Nat) :
    (singlesMask u p hash).testBit (hash (entry p q)) = true := by
  obtain ⟨i,hi,w⟩ := indexOf x ha hb ne e
  have v := compiled d x ha (shortHigh z ha s)
  have m : i < (labels F t a).length := by simpa [labels,observed,wheelSize x ha] using hi
  have k := tagAt d x ha hi w
  rw [nth,List.getElem?_eq_getElem m] at k
  rw [singlesMask,sameSupport l,entryTag d hb l r,← k]
  exact marked (List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,v,List.getElem_mem m⟩))

theorem rawPair (d : Base F 16 14 t u) (c : Common F)
    (ha : a<16) (hb : b<16) (ne : a≠b) (l : same p F a) (r : same q F b)
    {A : List (Array Nat)} (j : A[i]? = some q) :
    (Slots.partners (registry A 14 u) (letter p) (xInk t a b) (2^A.length-1)).testBit i = true :=
  pairBit d c.right ha hb ne l r j

end Schur.Join.Rect.Profile
