import DenseBasis
import RowProgram

/-! Place a support in the complement of a prescribed five-cycle.
An integer bitmask represents the available labels at a new column. -/
namespace Schur.Join.Rect.Profile
open Sixteen Fourteen Board Slots
variable {t u i j x y c : Nat} {s A : List Nat} {g : Nat → Nat}

def star (t i c : Nat) :=
  bits ((List.range 16).filter fun j => j != i && yInk t j i == c)

def palette (t : Nat) :=
  ((List.range 16).map fun i => ((List.range 4).map (star t i)).toArray).toArray

abbrev PaletteTable := Array (Array Nat)
def get (b : PaletteTable) (i c : Nat) := (b[i]?.getD #[])[c]?.getD 0

theorem atStar (lo : i<16) (r : c<4) : get (palette t) i c = star t i c := by
  simp [get,palette,lo,r]

theorem hit (lo : i<16) (hi : j<16) (ne : j≠i) (r : c<4) (e : yInk t j i=c) :
    (get (palette t) i c).testBit j = true := by
  rw [atStar lo r]
  exact marked (List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [ne,e]⟩)

def starts (s : List Nat) := bits ((List.range 16).filter fun i => !s.contains i)

def joinRows (b : PaletteTable) (u i : Nat) (p : Map) (z : Nat) :=
  p.foldl (fun a e => a &&& get b e.2 (yInk u i e.1)) z

structure Maps (u t : Nat) (s A : List Nat) (g : Nat → Nat) : Prop where
  bound : ∀ i ∈ A, g i < 16
  away : ∀ i ∈ A, g i ∉ s
  inj : ∀ i ∈ A, ∀ j ∈ A, i≠j → g i ≠ g j
  label : ∀ i ∈ A, ∀ j ∈ A, i≠j → yInk t (g i) (g j) = yInk u i j
  low : ∀ i ∈ A, ∀ j ∈ A, i≠j → yInk u i j < 4

theorem Masks (h : Maps u t s A g) (x : i∈A) {K : List Nat} (sub : K ⊆ A)
    (ne : i ∉ K) (a : Nat) (ok : a.testBit (g i) = true) :
    (joinRows (palette t) u i (fill K g) a).testBit (g i) = true := by
  induction K generalizing a with
  | nil => exact ok
  | cons j K ih =>
    obtain ⟨d,rest⟩ := List.cons_subset.mp sub
    have c : i≠j := fun e => ne (by simp [e])
    have q := hit (h.bound j d) (h.bound i x) (h.inj _ x _ d c) (h.low _ x _ d c)
      (h.label _ x _ d c)
    unfold joinRows fill at *
    rw [List.map_cons,List.foldl_cons]
    apply ih rest (fun p => ne (List.mem_cons_of_mem _ p))
    simp only [Nat.testBit_and,q,ok]; rfl

def appendAt (b : PaletteTable) (u m i : Nat) (p : Map) :=
  let d := joinRows b u i p m
  if d=0 then [] else
    ((List.range 16).filter (fun j => d.testBit j)).map (fun j => (i,j)::p)

def putAll (b : PaletteTable) (u m : Nat) : List Nat → List Map
  | [] => [[]]
  | i::A => (putAll b u m A).flatMap (appendAt b u m i)

def extensions (t u : Nat) (s A : List Nat) :=
  putAll (palette t) u (starts s) A

theorem Maps.mono (h : Maps u t s A g) {K : List Nat} (sub : K ⊆ A) : Maps u t s K g :=
  ⟨fun _ e => h.bound _ (sub e),fun _ e => h.away _ (sub e),
    fun _ e _ f => h.inj _ (sub e) _ (sub f),fun _ e _ f => h.label _ (sub e) _ (sub f),
    fun _ e _ f => h.low _ (sub e) _ (sub f)⟩

theorem put (h : Maps u t s A g) (nd : A.Nodup) :
    fill A g ∈ extensions t u s A := by
  induction A with
  | nil => simp [extensions,putAll,fill]
  | cons i A ih =>
    obtain ⟨e,d⟩ := List.nodup_cons.mp nd
    have sub : A ⊆ i::A := List.subset_cons_of_subset _ (List.Subset.refl _)
    have l := h.bound i (by simp)
    have a : (starts s).testBit (g i) = true :=
      marked (List.mem_filter.mpr ⟨List.mem_range.mpr l,by simp [h.away i (by simp)]⟩)
    have p := Masks h (by simp) sub e _ a
    refine List.mem_flatMap.mpr ⟨_,ih (h.mono sub) d,?_⟩
    unfold appendAt
    dsimp only
    split
    · rename_i z;rw [z] at p; simp at p
    exact List.mem_map.mpr ⟨g i,List.mem_filter.mpr ⟨List.mem_range.mpr l,p⟩,rfl⟩

end Schur.Join.Rect.Profile
