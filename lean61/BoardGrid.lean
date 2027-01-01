import BoardCuts
import BoardBoth

/-! Exact numbering of the last two groups. In variable-size inputs
the guaranteed initial pieces come first, followed by the extra Z
and W vertices, in that order. For P16 the Y chart may be reordered
by any specified permutation. -/
namespace Schur.Join.Board
open Fourteen
variable {G : F59} {m : Tables} {E : Edges} {f g u v : Nat → Nat}
  {nz nw x y s k : Nat}

def pull (E : Edges) (f : Nat → Nat) : Edges := fun a b => E (f a) (f b)
def complete (f : Nat → Nat) (x : Nat) := if x < 59 then f x else x

theorem rename59 (ok : Encoding.OK 59 E) (e : Emb 59 f) :
    ∃ F, Encoding.OK 59 F ∧ pull F (complete f) = E := by
  obtain ⟨g,p,_,back⟩ := inverse e
  have goes (a) (ha : a ∈ List.range 59) : complete g a ∈ List.range 59 := by
    rw [complete,ite_eq_left (List.mem_range.mp ha)]
    exact List.mem_range.mpr (p.lt _ (List.mem_range.mp ha))
  have diff (a) (ha : a ∈ List.range 59) (b) (hb : b ∈ List.range 59) (ne : a ≠ b) :
      complete g a ≠ complete g b := by
    simp only [complete,ite_eq_left (List.mem_range.mp ha),ite_eq_left (List.mem_range.mp hb)]
    exact p.ne _ _ (List.mem_range.mp ha) (List.mem_range.mp hb) ne
  refine ⟨pull E (complete g),⟨ok.vertices,ok.colors,fun _ ha _ hb =>
    ok.symm _ (goes _ ha) _ (goes _ hb),fun _ ha _ hb ne =>
    ok.uses _ (goes _ ha) _ (goes _ hb) (diff _ ha _ hb ne),fun _ ha _ hb _ hc ab ac bc =>
    ok.triangle _ (goes _ ha) _ (goes _ hb) _ (goes _ hc) (diff _ ha _ hb ab)
      (diff _ ha _ hc ac) (diff _ hb _ hc bc)⟩,?_⟩
  have eq (a) : complete g (complete f a) = a := by
    by_cases ha : a < 59
    · simp [complete,ha,e.lt _ ha,back _ ha]
    simp [complete,ha]
  funext a b
  simp [pull,eq]

def width (m : Tables) := 42-m.nx-m.ny
def mix (s k n x : Nat) :=
  if x < s+k then x else if x < s+n then x+k
  else if x < s+n+k then x-n+k else x
def interleave (m : Tables) (nz : Nat) := mix (firstZ m) (width m) nz

theorem View.wide (p : View E m u v nz nw) : width m ≤ nz ∧ width m ≤ nw := by
  have h := p.caps
  have len := p.total
  unfold firstW firstZ at len
  unfold width
  omega

theorem View.inter (p : View E m u v nz nw) : Emb 59 (interleave m nz) := by
  have l := p.total
  unfold firstW at l
  have k := p.wide
  constructor
  · intro x hx
    unfold interleave mix
    repeat' split
    all_goals omega
  intro x y hx hy ne
  unfold interleave mix
  repeat' split
  all_goals omega

theorem zmove (lt : x < nz) :
    interleave m nz (firstZ m+x) =
    (if x < width m then firstZ m+x else firstZ m+2*width m+(x-width m)) := by
  unfold interleave mix
  repeat' split
  all_goals omega

theorem wmove (h : width m ≤ nz) :
    interleave m nz (firstW m nz+x) =
    (if x < width m then firstZ m+width m+x else firstW m nz+x) := by
  unfold interleave mix firstW
  repeat' split
  all_goals omega

def shuffle (s k : Nat) (f : Nat → Nat) (x : Nat) :=
  if s ≤ x ∧ x < s+k then s+f (x-s) else x

theorem shuffleOK (t : s+k ≤ 59) (e : Emb k f) : Emb 59 (shuffle s k f) := by
  have r (a) (h : s ≤ a ∧ a < s+k) := e.lt (a-s) (by omega)
  constructor
  · intro a ha
    unfold shuffle
    split
    · have := r a (by assumption)
      omega
    exact ha
  intro a b ha hb ne
  unfold shuffle
  split
  · next A =>
      have ar := r a A
      split
      · next B =>
          have h := e.ne (a-s) (b-s) (by omega) (by omega) (by omega)
          omega
      omega
  split
  · have := r b (by assumption)
    omega
  exact ne

end Schur.Join.Board
