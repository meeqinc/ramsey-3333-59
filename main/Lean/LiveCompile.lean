import LiveCNF
import CompactCNF

/-! Three presentations of the graph formula. The uncompressed
presentation also works with an empty list of selector groups. -/
namespace Schur.Live
open Std.Sat Encoding Encoding.Augmented

def build (n : Nat) (D : Domains) (B : List Choice) (mode : Nat) : Option (CNF Nat) :=
  if goodNames n B then
    match mode with
    | 0 => if B.isEmpty then some (formula n D) else none
    | 1 => some (compiled n D B)
    | 2 =>
      let R := Compact.number n D
      let L := Compact.simple n D B
      if Compact.auditMap n D R L then some (Compact.cnf R L) else none
    | _ => none
  else none

variable {n mode fuel limit : Nat} {E : Edges} {M : Mat} {B : List Choice}
  {F : CNF Nat} {blocks : List (Array Action)}

theorem model (ok : build n (domains (reduce n fuel M)) B mode = some F)
    (g : OK n E) (h : Fits n E (domains M)) (w : Compatible n E B) :
    ∃ f : Model, CNF.Sat f F := by
  have fit := reduce_sound g fuel M h
  unfold build at ok
  split at ok
  · rename_i good
    split at ok
    · split at ok
      · cases ok
        exact ⟨_,Encoding.encode_sound g fit⟩
      contradiction
    · cases ok
      exact ⟨_,compiled_sat g fit good w⟩
    · dsimp only at ok
      split at ok
      · rename_i test
        cases ok
        exact ⟨_,Compact.compact_sat g fit good test w⟩
      contradiction
    contradiction
  contradiction

def Accept (n : Nat) (M : Mat) (B : List Choice) : Prop :=
  ∃ mode fuel limit blocks F,
    build n (domains (reduce n fuel M)) B mode = some F ∧ check F blocks limit = true

theorem noModel (p : Accept n M B) (g : OK n E) (h : Fits n E (domains M))
    (w : Compatible n E B) : False := by
  obtain ⟨_,_,_,_,_,ok,t⟩ := p
  obtain ⟨f,sat⟩ := model ok g h w
  exact Bool.false_ne_true ((check_sound t f).symm.trans ((CNF.sat_def ..).mp sat))

end Schur.Live
