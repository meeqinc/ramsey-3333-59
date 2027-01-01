import MixedFive

/-! The long-row test can omit the 16-point tables completely.
The colour-1 neighbourhood of a row satisfies Medium, and no more
than ten vertices are used by a single lookup. -/
namespace Schur.Join.Rect.Half
open Sixteen Fourteen Board Pentagon Slots Profile
variable {F : Edges} {n t u a b v i j : Nat} {C D : List Nat} {g : Nat → Nat}

def pin (v u : Nat) (C : List Nat) :=
  (extensions v u [14,15] C).map (List.map Prod.snd)

def rowSig (F : Edges) (C : List Nat) (b : Nat) := seen C (Slots.word F 15 b)
def pairKey (x y c : Nat) := (x*256+y)*4+c
def pairKeys (v : Nat) (S : List Nat) :=
  let code := signature (yInk v) S
  (unused S).flatMap fun i => (((unused S).filter (· != i)).map fun j =>
    pairKey (code i) (code j) (yInk v i j))
def manyKeys (v : Nat) (S : List Nat) :=
  ((sets v S).filter (fun D => 3 ≤ D.length)).map fun D =>
    (D.length,shape (yInk v) (signature (yInk v) S) D)

theorem Image.pinned (q : Image F v C D g) (s : Selection F t n a C D)
    (p : Grid F n t u) : C.map (g ∘ col 15) ∈ pin v u C := by
  exact List.mem_map.mpr ⟨_,q.cols s p,by simp [fill,Function.comp_def]⟩

theorem Image.remaining (q : Image F v C D g) (s : Selection F t n a C D) (h : i ∈ D) :
    g (row i) ∈ unused (C.map (g ∘ col 15)) := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (q.small _ (rowIn h)),?_⟩
  rw [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
  intro t
  obtain ⟨k,hk,e⟩ := List.mem_map.mp t
  exact q.single _ (colIn hk) _ (rowIn h) (Ne.symm (outsideRow (s.rowEdge _ h).1 k)) e

theorem pair (s : Selection F t n a C D) (p : Grid F n t u) (ha : a<15)
    (hi : i ∈ D) (hj : j ∈ D) (ne : i≠j) :
    ∃ k < 651, ∃ S ∈ pin (named k) u C, pairKey (rowSig F C i) (rowSig F C j) (xInk t i j)
      ∈ pairKeys (named k) S := by
  obtain ⟨k,h,g,q⟩ := s.someImage p ha
  have e := (p.chart.rows _ _ (s.rowEdge _ hi).1 (s.rowEdge _ hj).1 ne).symm.trans
    (q.edge _ (rowIn hi) _ (rowIn hj) (different ne))
  have d := q.single _ (rowIn hj) _ (rowIn hi) (different (Ne.symm ne))
  refine ⟨k,h,_,q.pinned s p,?_⟩
  rw [rowSig,rowSig,q.signatureAt (s.rowEdge _ hi).1 hi,q.signatureAt (s.rowEdge _ hj).1 hj]
  exact List.mem_flatMap.mpr ⟨_,q.remaining s hi,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨q.remaining s hj,bne_iff_ne.mpr d⟩,by rw [show xInk t i j = _ from e]⟩⟩

theorem many (s : Selection F t n a C D) (p : Grid F n t u) (ha : a<15)
    (l : 3 ≤ D.length) (b : D.length ≤ 5) :
    ∃ k < 651, ∃ S ∈ pin (named k) u C,
      (D.length,shape (xInk t) (rowSig F C) D) ∈ manyKeys (named k) S := by
  obtain ⟨k,h,g,q⟩ := s.someImage p ha
  obtain ⟨L,v,w⟩ := q.extra s p (by omega) b
  have len : D.length = L.length := by simpa using w.length_eq
  refine ⟨k,h,_,q.pinned s p,List.mem_map.mpr ⟨L,List.mem_filter.mpr
    ⟨v,decide_eq_true (len ▸ l)⟩,?_⟩⟩
  exact Prod.ext len.symm (q.equal s p w).symm

end Schur.Join.Rect.Half
