import SourceStar

/-! From actual, checked input data to Board.Fixed. This applies also
when multiple placements of the Y chart share one SAT instance. -/
namespace Schur.Join.Source
open Board Encoding Encoding.Augmented
variable {E F : Edges} {m : Tables} {u v f : Nat → Nat} {nz nw a : Nat}
  {M : Mat} {B : List Choice}

def internal (m : Tables) (u v : Nat → Nat) (nz : Nat) :=
  add freeGrid (clues m u v nz)

theorem fitsInternal (p : View E m u v nz nw) :
    Fits 59 E (colors (internal m u v nz)) :=
  writes p.good (blank p.good) (cluesTrue p)

def zStar (K : Grid) (m : Tables) (f : Nat → Nat) (nz : Nat) :=
  stars K #[] f (firstZ m) nz 1 0 0 1 3

theorem hasZ (g : OK 59 F) (p : View (pull F (complete f)) m u v nz nw)
    (h : StarZ (pull F (complete f)) m nz) :
    HasGrid F (zStar (base m u v nz f) m f nz) :=
  starsSound g (fitsBase g p) (fun _ _ _ _ _ => by omega) (by decide) h

def fixedCheck (m : Tables) (u v f : Nat → Nat) (a : Nat) (M : Mat) (B : List Choice) :=
  let K := base m u v 14 f
  let H := internal m u v 14
  decide (a<m.rest.length) && known H (firstW m 14) m.rest.length &&
    checked K [zStar K m f 14, stars K H f (firstW m 14) 14 m.rest.length a 0 1 2] M B

theorem fixedSound (h : fixedCheck m u v f a M B = true) (pr : Refuted M B) :
    Fixed m u v f a := by
  intro F g E p extra
  obtain ⟨za,wa⟩ := extra
  obtain ⟨h₁,test⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨pos,w⟩ := Bool.and_eq_true_iff.mp h₁
  have fit := fitsBase g p
  have z := hasZ g p za
  have l := starsSound g fit (knownSound p.good (fitsInternal p) w)
    (of_decide_eq_true pos) wa
  refine impossible g fit ?_ test pr
  intro L hl
  rcases List.mem_cons.mp hl with rfl|hl
  · exact z
  obtain rfl := List.mem_singleton.mp hl
  exact l

end Schur.Join.Source
