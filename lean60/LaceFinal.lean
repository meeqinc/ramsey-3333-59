import LaceRoute
import LaceSlabU
import LaceSlabT

namespace Schur
namespace Lace

theorem checked : Checks := ⟨closedU,closedT⟩

theorem rigid {E : Edges} {V P A : List Nat} {j x y : Nat}
    (g : Good E V P) (four : P.length=4) (jp : j ∈ P)
    (s : A ⊆ V) (sub : Good E A (P.erase j)) (n : A.length=16)
    (h : Nat → Nat) (ok : ∀ x∈A, h x ∈ P.erase j ∧ 15≤deg E V (h x) x)
    (xa : x∈A) (ya : y∈A) : h x=h y :=
  equal checked g four jp s sub n h ok xa ya

end Lace

theorem boundAt60 : Bound 4 59 := Lace.enough Lace.checked

theorem upper60 (c : Fin 60 → Fin 60 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d :=
  Lace.finite Lace.checked c

theorem schurFrom60 {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12433 :=
  Lace.schur Lace.checked ok
end Schur

#print axioms Schur.Lace.checked
#print axioms Schur.Lace.rigid
#print axioms Schur.boundAt60
#print axioms Schur.upper60
#print axioms Schur.schurFrom60
#check Schur.Lace.rigid
#check Schur.boundAt60
#check Schur.upper60
#check Schur.schurFrom60
