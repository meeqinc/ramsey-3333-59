import RectMixed

/-! The three rectangle tests with 16 rows and 14 columns all use
the same numbered hypotheses. Position 0 is the centre, 1 to 16
are rows and 17 to 30 are columns. -/
namespace Schur.Join.Rect
open Sixteen Board Fourteen F59
variable {G : F59} {c i j k r y x a b : Nat} {f g : Nat → Nat} {E : Edges}

theorem paletteOfTriple (p : G.Triple c i j k) : Palette G.P c i j :=
  ⟨G.good.colors,G.p,p.cp,List.mem_of_mem_erase p.ip,List.mem_of_mem_erase p.jp,
    p.ci,p.rotate.ci,p.ij⟩

def rowCount (F : Edges) (a : Nat) := acrossRow F 16 14 a 0
def weight (F : Edges) (a : Nat) := acrossRow F 16 14 a 1
def colCount (F : Edges) (b : Nat) := acrossCol F 16 b 1

structure Common (F : Edges) : Prop where
  counts : ∀ a < 16, rowCount F a = 4 ∨ rowCount F a = 5
  left : ∀ a < 16, Big F 31 (row a) 0
  right : ∀ b < 14, Big F 31 (col 16 b) 0

def Other (F : Edges) (a : Nat) :=
  Medium F 31 (row a) 1 ∧ Medium F 31 (row a) 2 ∧ Medium F 31 (row a) 3

abbrev Tests (R : Edges → Prop) :=
  ∀ y x, (y,x) ∈ Twin.rectangles → ∀ F, Base F 16 14 x (named y) → Common F → R F → False

def recoded (G : F59) (c i j r : Nat) (f g : Nat → Nat) := localE G.E c i j r 16 f g

theorem totalLabels {A : List Nat} {n : Nat} (p : ((List.range n).map f).Perm A) (e : Nat → Nat) :
    total (List.range n) (e ∘ f) = total A e := by
  have a := permTotal p e
  simpa only [total,List.map_map] using a

namespace Bridge
variable (s : Twin.Both G c i j k r y x f g)
include s

theorem frame : Frame G.E G.V G.P r c i j 16 14 x (named y) f g :=
  source G.good (paletteOfTriple s.colors) s.center (List.Subset.refl _) (List.Subset.refl _)
    s.rows s.cols

theorem xlist : ((List.range 16).map f).Perm (G.N r c) :=
  namesPerm s.rows (G.good.neighbors s.center c).vertices
theorem ylist : ((List.range 14).map g).Perm (G.N r i) :=
  namesPerm s.cols (G.good.neighbors s.center i).vertices

theorem rowEq (ha : a < 16) :
    rowCount (recoded G c i j r f g) a = G.width c i r (f a) := by
  have z := (frame s).rowSum ha s.colors.cp (ylist s)
  rw [(frame s).pal.labels.1] at z
  exact z

theorem weightEq (ha : a < 16) :
    weight (recoded G c i j r f g) a = deg G.E (G.N r i) i (f a) := by
  have z := (frame s).rowSum ha (frame s).pal.ip (ylist s)
  rw [(frame s).pal.labels.2.1] at z
  exact z

theorem colEq (hb : b < 14) :
    colCount (recoded G c i j r f g) b = G.width i c r (g b) := by
  have z := (frame s).colSum hb (frame s).pal.ip (xlist s)
  rw [(frame s).pal.labels.2.1] at z
  exact z

theorem common (left : ∀ v ∈ G.N r c, G.Meets v c) (right : ∀ v ∈ G.N r i, G.Meets v c) :
    Common (recoded G c i j r f g) :=
  ⟨fun _ h => ((frame s).rowWidth (k:=0) h (ylist s) (.inl rfl)).short (left _ (s.rows.member _ h)),
    fun _ h => ((frame s).r0 h).high (left _ (s.rows.member _ h)),
    fun _ h => ((frame s).c0 h).high (right _ (s.cols.member _ h))⟩

theorem others (ha : a < 16) (v : G.OtherFourteen c (f a)) :
    Other (recoded G c i j r f g) a := by
  have p := frame s
  have b := (p.winRow ha p.pal.jp).mid (v _ s.colors.jp)
  have q := (p.winRow ha (List.mem_of_mem_erase s.colors.kp)).mid (v _ s.colors.kp)
  rw [p.pal.labels.2.2] at b
  rw [p.pal.other (Ne.symm s.colors.rotate.rotate.ci)
    (Ne.symm s.colors.ik) (Ne.symm s.colors.jk)] at q
  exact ⟨(p.r1 ha).mid (v _ s.colors.ip),b,q⟩

end Bridge
end Schur.Join.Rect
