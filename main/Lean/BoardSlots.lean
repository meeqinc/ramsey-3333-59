import BoardColour

/-! Positions in a displayed group may be named first, in any chosen
order. The construction preserves every previously prescribed name. -/
namespace Schur.Join.Board
open Sixteen F59
variable {G : F59} {c i j k x y r s n : Nat} {f g w : Nat → Nat} {m : Tables}
  {A V : List Nat}

structure Names (V : List Nat) (n : Nat) (f : Nat → Nat) : Prop where
  member : ∀ x, x < n → f x ∈ V
  ne : ∀ x y, x < n → y < n → x ≠ y → f x ≠ f y

theorem Names.fromChart {E : Edges} {d e t : Nat} (h : Placed E V d e t n f) :
    Names V n f := ⟨h.member,h.distinct⟩

def front (A V : List Nat) := A ++ V.filter fun x => !A.contains x
def read (V : List Nat) (n : Nat) := V[n]?.getD 0

theorem front_perm (nd : A.Nodup) (nv : V.Nodup) (sub : A ⊆ V) : (front A V).Perm V := by
  have d : (front A V).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd,List.filter_sublist.nodup nv,?_⟩
    rintro a ha b hb rfl
    have no := (List.mem_filter.mp hb).2
    simp [ha] at no
  apply (List.perm_ext_iff_of_nodup d nv).mpr
  intro a
  by_cases ha : a ∈ A
  · simp [front,ha,sub ha]
  simp [front,ha]

theorem read_at (h : x < V.length) : read V x = V[x] := by
  simp [read,List.getElem?_eq_getElem h]

theorem read_names (nd : A.Nodup) (nv : V.Nodup) (sub : A ⊆ V) (size : V.length = n) :
    Names V n (read (front A V)) := by
  have p := front_perm nd nv sub
  have d := p.nodup_iff.mpr nv
  have bound (a) (h : a < n) : a < (front A V).length := by rwa [p.length_eq,size]
  constructor
  · intro a h
    rw [read_at (bound a h)]
    exact p.mem_iff.mp (List.getElem_mem _)
  intro a b ha hb ne
  rw [read_at (bound a ha),read_at (bound b hb)]
  exact fun e => ne (d.getElem_inj.mp e)

theorem read_front (h : x < A.length) : read (front A V) x = A[x] := by
  simp only [read,front,List.getElem?_append_left h,List.getElem?_eq_getElem h,Option.getD_some]

theorem keepMap (nv : V.Nodup) (size : V.length = n)
    (nd : (A.map w).Nodup) (sub : A.map w ⊆ V) :
    ∃ z, Names V n z ∧ ∀ a ∈ A, A.idxOf a < n ∧ z (A.idxOf a) = w a := by
  refine ⟨_,read_names nd nv sub size,?_⟩
  intro a ha
  have d := List.idxOf_lt_length_of_mem ha
  have e : A.idxOf a < (A.map w).length := by rwa [List.length_map]
  have t : (A.map w).length ≤ V.length := card_subset nd (fun _ h => sub h)
  refine ⟨by omega,?_⟩
  rw [read_front e,List.getElem_map,List.getElem_idxOf]

theorem restPresent (h : Present G s c r i j k m f g w) :
    ∃ z, Names (G.N r k) (G.d r k) z ∧
      ∀ a ∈ m.rest, m.rest.idxOf a < G.d r k ∧ z (m.rest.idxOf a) = w a := by
  apply keepMap (G.good.neighbors h.rv k).vertices (degree_list G.good k r h.rv).symm
  · exact labelsNodup h.mark (List.filter_sublist.nodup List.nodup_range)
      (fun _ h => (memSection.mp h).1)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  apply h.subsetAt h.colors.kp
  simpa [TriangleTree.relabel,Ne.symm h.colors.ik,Ne.symm h.colors.jk] using
    (show b ∈ sectionOf m.nt m.T m.root 2 from hb)

theorem senderFirst (h : Present G s c r i j k m f g w) :
    ∃ z, Names (G.N r c) (G.d r c) z ∧ z 0 = s := by
  have sr : s ∈ G.N r c := G.rev h.sv (h.atRoot ▸ h.mark.member m.root h.root)
  have sub : [s] ⊆ G.N r c := by simpa using sr
  refine ⟨_,read_names (by simp : [s].Nodup) (G.good.neighbors h.rv c).vertices sub
    (degree_list G.good c r h.rv).symm,?_⟩
  exact read_front (A:=[s]) (V:=G.N r c) (x:=0) (by simp)

end Schur.Join.Board
