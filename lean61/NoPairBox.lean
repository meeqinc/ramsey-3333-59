import TriangleSelect
import TriangleCases

/-! The twelve leaves are checked by the kernel in TriangleCases. Here
only arithmetic is needed to prove that this list is exhaustive. -/
namespace Schur.TriangleTree

set_option maxHeartbeats 2500000 in
theorem allProfiles : AllCases := by
  intro a b c d e f g h fit
  obtain ⟨tot,⟨ha,hb,hc,he,hf,hg⟩,hd,⟨r,s,t⟩,⟨u,v,w⟩⟩ := fit
  have l : 3 ≤ a+b := by omega
  have n : 3 ≤ c+f := by omega
  rcases (by omega : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b=2)) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases (by omega : (c=1 ∧ f=2) ∨ (c=2 ∧ f=1) ∨ (c=2 ∧ f=2)) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · -- row 0 gives 1,2 and column 0 gives 1,2.
    rcases (by omega : (d=3 ∧ e=1 ∧ g=1 ∧ h=2) ∨ (d=4 ∧ e=0 ∧ g=0 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact case0
    · exact case1
  · -- row 0 gives 1,2 and column 0 gives 2,1.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=1 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact case2
  · -- row 0 gives 1,2 and column 0 gives 2,2.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=3) ∨ (d=3 ∧ e=0 ∧ g=1 ∧ h=2)) with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact case3
    · exact case4
  · -- row 0 gives 2,1 and column 0 gives 1,2.
    rcases (by omega : (d=3 ∧ e=1 ∧ g=0 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact case5
  · -- row 0 gives 2,1 and column 0 gives 2,1.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=4)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact case6
  · -- row 0 gives 2,1 and column 0 gives 2,2.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact case7
  · -- row 0 gives 2,2 and column 0 gives 1,2.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=3) ∨ (d=3 ∧ e=1 ∧ g=0 ∧ h=2)) with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact case8
    · exact case9
  · -- row 0 gives 2,2 and column 0 gives 2,1.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=3)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact case10
  · -- row 0 gives 2,2 and column 0 gives 2,2.
    rcases (by omega : (d=3 ∧ e=0 ∧ g=0 ∧ h=2)) with
      ⟨rfl,rfl,rfl,rfl⟩
    exact case11

end Schur.TriangleTree

namespace Schur.Fan

theorem no23 : No23 := TriangleTree.reduction TriangleTree.allProfiles

theorem noFrame {E : Edges} {V P A B C : List Nat} {c i j k : Nat}
    (q : Frame E V P A B C c i j k) : False :=
  threeClasses no23 q

end Schur.Fan
