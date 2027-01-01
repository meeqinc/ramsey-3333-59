import FlatRows
import FourteenClass

/-! Intersections of three neighbourhoods, keeping all colour names.
The three tables are X = N_i(r), Y = N_j(r), T = N_c(s) with r in T.
The palettes, in order, are (j,c,k), (i,c,k) and (i,j,k). -/
namespace Schur.Join
open Sixteen TriangleTree Fourteen
variable {E : Edges} {V P : List Nat} {f w : Nat → Nat}
variable {n p q t a b d u x y : Nat}

/-- The names of the rows meeting a root in a specified colour. -/
def sectionOf (n t a d : Nat) :=
  (List.range n).filter (fun b => a != b && paint t a b == d)

theorem memSection : b ∈ sectionOf n t a d ↔ b < n ∧ a ≠ b ∧ paint t a b = d := by
  simp [sectionOf]

theorem labelsNodup (h : Placed E V p q t n f) {L : List Nat}
    (nd : L.Nodup) (small : ∀ v ∈ L, v < n) : (L.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map,List.pairwise_iff_getElem]
  rw [List.pairwise_iff_getElem] at nd
  intro i j hi hj lt
  exact h.distinct _ _ (small _ (List.getElem_mem hi)) (small _ (List.getElem_mem hj))
    (nd i j hi hj lt)

theorem entry (g : Good E V P) (l : P.length = 3) (pp : p ∈ P) (qp : q ∈ P)
    (pq : p ≠ q) (dx : x ∈ P) (h : Placed E V p q t n f)
    (an : a < n) (bn : b < n) (ne : a ≠ b) :
    E (f a) (f b) = x ↔ paint t a b = relabel p q x := by
  rw [← h.colour a b an bn ne]
  exact ⟨fun e => by rw [e], TriangleTree.inj l pp qp pq
    (g.uses _ (h.member _ an) _ (h.member _ bn) (h.distinct a b an bn ne)) dx⟩

theorem sectionPerm (g : Good E V P) (l : P.length = 3) (pp : p ∈ P) (qp : q ∈ P)
    (pq : p ≠ q) (dx : x ∈ P) (h : Placed E V p q t n f) (an : a < n) :
    ((sectionOf n t a (relabel p q x)).map f).Perm (DoubleHit.hit E x (f a) V) := by
  apply (List.perm_ext_iff_of_nodup
    (labelsNodup h (List.filter_sublist.nodup List.nodup_range)
      (fun _ hb => (memSection.mp hb).1)) (List.filter_sublist.nodup g.vertices)).mpr
  intro v
  change v ∈ (sectionOf n t a (relabel p q x)).map f ↔ v ∈ DoubleHit.hit E x (f a) V
  rw [List.mem_map,DoubleHit.mem_hit]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨bn,ne,col⟩ := memSection.mp hb
    exact ⟨h.member b bn,h.distinct _ _ an bn ne,(entry g l pp qp pq dx h an bn ne).mpr col⟩
  rintro ⟨hv,ne,col⟩
  obtain ⟨b,bn,rfl⟩ := h.covers _ hv
  have ab : a ≠ b := fun e => ne (congrArg f e)
  exact ⟨b,memSection.mpr ⟨bn,ab,(entry g l pp qp pq dx h an bn ab).mp col⟩,rfl⟩

/-- Record positions, with zero filler outside the specified subset. -/
def FixedOn (L : List Nat) (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ a ∈ L, f a < n) ∧ (∀ a ∈ L, ∀ b ∈ L, a ≠ b → f a ≠ f b) ∧
  (∀ a, a ∉ L → f a = 0)

theorem labelSubset {L : List Nat} (h : Placed E V p q t n f)
    (inc : ∀ a ∈ L, w a ∈ V) (inj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → w a ≠ w b) :
    ∃ z, FixedOn L n z ∧ ∀ a ∈ L, f (z a) = w a := by
  have pick (a : Nat) : ∃ b, (a ∈ L → b < n ∧ f b = w a) ∧ (a ∉ L → b = 0) := by
    by_cases e : a ∈ L
    · obtain ⟨b,bn,hb⟩ := h.covers _ (inc a e)
      exact ⟨b,fun _ => ⟨bn,hb⟩,fun x => (x e).elim⟩
    exact ⟨0,fun y => (e y).elim,fun _ => rfl⟩
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice pick
  refine ⟨z,⟨fun a ha => ((hz a).1 ha).1,?_,fun a => (hz a).2⟩,fun a ha => ((hz a).1 ha).2⟩
  intro a ha b hb ne eq
  apply inj _ ha _ hb ne
  rw [← ((hz a).1 ha).2,← ((hz b).1 hb).2,eq]

variable {G : F59} {c i j k s r : Nat}

structure Tables where
  nx : Nat
  ny : Nat
  nt : Nat
  X : Nat
  Y : Nat
  T : Nat
  root : Nat

def Tables.left (m : Tables) := sectionOf m.nt m.T m.root 0
def Tables.right (m : Tables) := sectionOf m.nt m.T m.root 1
def Tables.rest (m : Tables) := sectionOf m.nt m.T m.root 2

structure Present (G : F59) (s c r i j k : Nat) (m : Tables) (f g w : Nat → Nat) : Prop where
  colors : G.Triple c i j k
  sv : s ∈ G.V
  rv : r ∈ G.V
  shapes : Listed m.nx m.X ∧ Listed m.ny m.Y ∧ Listed m.nt m.T
  sizes : G.d r i = m.nx ∧ G.d r j = m.ny ∧ G.d s c = m.nt
  rows : Placed G.E (G.N r i) j c m.X m.nx f
  columns : Placed G.E (G.N r j) i c m.Y m.ny g
  mark : Placed G.E (G.N s c) i j m.T m.nt w
  root : m.root < m.nt
  atRoot : w m.root = r

theorem charts (col : G.Triple c i j k) (sv : s ∈ G.V) (rn : r ∈ G.N s c)
    (xsize : 14 ≤ G.d r i) (ysize : 14 ≤ G.d r j) (tsize : 14 ≤ G.d s c) :
    ∃ m f g w, Present G s c r i j k m f g w := by
  have rv := ((nbr_mem G.good).mp rn).1
  have ip := List.mem_of_mem_erase col.ip
  have jp := List.mem_of_mem_erase col.jp
  obtain ⟨X,f,hx,xh⟩ := fromFourteen G.good G.p rv ip xsize
    ((List.mem_erase_of_ne (Ne.symm col.ij)).mpr jp) ((List.mem_erase_of_ne col.ci).mpr col.cp)
    (Ne.symm col.rotate.ci)
  obtain ⟨Y,g,hy,yh⟩ := fromFourteen G.good G.p rv jp ysize
    ((List.mem_erase_of_ne col.ij).mpr ip) ((List.mem_erase_of_ne col.rotate.ci).mpr col.cp)
    (Ne.symm col.ci)
  obtain ⟨Z,w,hz,zh⟩ := fromFourteen G.good G.p sv col.cp tsize col.ip col.jp col.ij
  obtain ⟨a,an,e⟩ := zh.covers _ rn
  exact ⟨⟨G.d r i,G.d r j,G.d s c,X,Y,Z,a⟩,f,g,w,
    col,sv,rv,⟨hx,hy,hz⟩,⟨rfl,rfl,rfl⟩,xh,yh,zh,an,e⟩

variable {m : Tables} {g : Nat → Nat}

theorem Present.atColour (h : Present G s c r i j k m f g w) {v} (vp : v ∈ G.P.erase c) :
    ((sectionOf m.nt m.T m.root (relabel i j v)).map w).Perm
      (DoubleHit.hit G.E v r (G.N s c)) := by
  have p := h.colors
  have a := sectionPerm (G.good.neighbors h.sv c) (by rw [List.length_erase_of_mem p.cp,G.p])
    p.ip p.jp p.ij vp h.mark h.root
  rwa [h.atRoot] at a

theorem Present.parts (h : Present G s c r i j k m f g w) :
    m.left.length = G.part s c r i ∧ m.right.length = G.part s c r j ∧
    m.rest.length = G.part s c r k := by
  have p := h.colors
  have a := (h.atColour p.ip).length_eq
  have b := (h.atColour p.jp).length_eq
  have d := (h.atColour p.kp).length_eq
  rw [List.length_map,DoubleHit.hit_len] at a b d
  simp only [relabel,Ne.symm p.ij,Ne.symm p.ik,Ne.symm p.jk,ite_true,ite_false] at a b d
  exact ⟨a,b,d⟩
end Schur.Join
