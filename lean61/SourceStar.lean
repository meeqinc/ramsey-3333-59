import SourceCycle

/-! All possible cuts of the free part of a small neighbourhood.
A star is represented by a list of alternative updates to the grid. -/
namespace Schur.Join.Source
open Board Encoding
variable {E F D : Edges} {d x s n a b c : Nat} {K H : Grid}
  {A B : List Nat} {f : Nat → Nat}

def options (D : Edges) (x a b c : Nat) (A B : List Nat) : List (List Cell) :=
  (List.range 6).flatMap fun i => (List.range 6).flatMap fun j =>
    let P := B.take i
    let Q := (B.drop i).take j
    let R := (B.drop i).drop j
    if i+j ≤ B.length ∧
        (fiber (D x) a A).length + i ≤ 5 ∧
        (fiber (D x) b A).length + j ≤ 5 ∧
        (fiber (D x) c A).length + R.length ≤ 5 then
      [ray D x a b c A P ++ ray D x b a c A Q ++ ray D x c a b A R]
    else []

theorem optionsTrue (e : Agrees E D d) (hx : x<d) (h : Star E x a b c (old d x) B) :
    ∃ L ∈ options D x a b c (old d x) B, TrueOf L E := by
  obtain ⟨P,Q,R,rfl,p,q,r⟩ := h
  have pc := p.2.1
  have qc := q.2.1
  have rc := r.2.1
  refine ⟨_,?_,both.mpr ⟨both.mpr ⟨rayTrue e hx p,rayTrue e hx q⟩,rayTrue e hx r⟩⟩
  refine List.mem_flatMap.mpr ⟨P.length,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨Q.length,List.mem_range.mpr (by omega),?_⟩
  simp only [List.append_assoc,List.take_left,List.drop_left,List.length_append,
    sameFiber e hx]
  rw [ite_eq_left (by omega)]
  exact List.mem_singleton.mpr rfl

def overlays (K : Grid) (f : Nat → Nat) (s : Nat) (L : List (List Cell)) :=
  L.map fun facts => add K (translated (fun u => complete f (s+u)) facts)

def HasGrid (F : Edges) (L : List Grid) := ∃ J ∈ L, Fits 59 F (colors J)

theorem hasOverlay {L : List (List Cell)}
    (g : OK 59 F) (fit : Fits 59 F (colors K))
    (w : ∃ q ∈ L, TrueOf q (part (pull F (complete f)) s)) :
    HasGrid F (overlays K f s L) := by
  obtain ⟨q,hq,t⟩ := w
  exact ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,writes g fit
    (changes (f:=fun u => complete f (s+u)) t)⟩

def stars (K H : Grid) (f : Nat → Nat) (s n d x a b c : Nat) :=
  overlays K f s (options (predicted H s) x a b c (old d x) (free n d))

theorem starsSound (g : OK 59 F) (fit : Fits 59 F (colors K))
    (e : Agrees (part (pull F (complete f)) s) (predicted H s) d)
    (hx : x<d) (h : Straight (part (pull F (complete f)) s) n d x a b c) :
    HasGrid F (stars K H f s n d x a b c) :=
  hasOverlay g fit (optionsTrue e hx h)

end Schur.Join.Source
