import LiveCompile
import SourceBase

/-! A sufficient-conditions checker for input domains and selector terms.
Each list of grids includes a truthful grid. A choice is justified if
one such list is covered, with a possibly different option for each grid. -/
namespace Schur.Join.Source
open Encoding Encoding.Augmented Board
variable {F : Edges} {K : Grid} {M : Mat} {B : List Choice} {L : List (List Grid)}
  {z : Fact} {b : Choice}

def eachDomain (K : Grid) (M : Mat) : Bool :=
  (List.range 59).all fun x => (List.range x).all fun y =>
    (colors K x y).all fun c => (domains M x y).contains c

def enforced (K : Grid) (z : Fact) : Bool :=
  decide (z.x < 59 ∧ z.y < z.x ∧ z.c < 4) && colors K z.x z.y == [z.c]

def offered (K : Grid) (b : Choice) : Bool :=
  b.options.any fun p => p.edges.all (enforced K)

def admitted (K : Grid) (L : List (List Grid)) (b : Choice) : Bool :=
  offered K b || L.any fun family => family.all fun D => offered D b

def checked (K : Grid) (L : List (List Grid)) (M : Mat) (B : List Choice) : Bool :=
  eachDomain K M && B.all (admitted K L)

def Witness (F : Edges) (L : List (List Grid)) :=
  ∀ us ∈ L, ∃ k ∈ us, Fits 59 F (colors k)

theorem domainProof (h : Fits 59 F (colors K)) (a : eachDomain K M = true) :
    Fits 59 F (domains M) := by
  intro x hx y hy
  have c := List.all_eq_true.mp a x (List.mem_range.mpr hx)
  have d := List.all_eq_true.mp c y (List.mem_range.mpr hy)
  exact List.contains_iff_mem.mp (List.all_eq_true.mp d _ (h x hx y hy))

theorem isFact (h : Fits 59 F (colors K)) (a : enforced K z = true) : z.Holds 59 F := by
  obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨x,y,c⟩ := of_decide_eq_true p
  have w := h z.x x z.y y
  rw [beq_iff_eq.mp e,List.mem_singleton] at w
  exact ⟨x,y,c,w⟩

theorem isOption (h : Fits 59 F (colors K)) (a : offered K b = true) :
    ∃ p ∈ b.options, p.Holds 59 F := by
  obtain ⟨p,hp,a⟩ := List.any_eq_true.mp a
  exact ⟨p,hp,fun z u => isFact h (List.all_eq_true.mp a z u)⟩

theorem isChoice (h : Fits 59 F (colors K)) (w : Witness F L)
    (a : admitted K L b = true) : ∃ p ∈ b.options, p.Holds 59 F := by
  rcases Bool.or_eq_true_iff.mp a with u|u
  · exact isOption h u
  obtain ⟨d,hd,a⟩ := List.any_eq_true.mp u
  obtain ⟨k,hk,r⟩ := w _ hd
  exact isOption r (List.all_eq_true.mp a k hk)

theorem checkProof (h : Fits 59 F (colors K)) (w : Witness F L)
    (a : checked K L M B = true) : Fits 59 F (domains M) ∧ Augmented.Compatible 59 F B := by
  obtain ⟨d,r⟩ := Bool.and_eq_true_iff.mp a
  exact ⟨domainProof h d,fun b hb => isChoice h w (List.all_eq_true.mp r b hb)⟩

open Std.Tactic.BVDecide
def Standard (M : Mat) (B : List Choice) : Prop :=
  ∃ fuel : Nat, ∃ proof : Array LRAT.IntAction,
    (B=[] ∧ Encoding.check 59 fuel M proof = true) ∨
    Augmented.verify 59 fuel M B proof = true ∨
    ∃ R, Compact.verify 59 fuel M B R proof = true

def Refuted (M : Mat) (B : List Choice) : Prop :=
  Standard M B ∨ Live.Accept 59 M B

theorem Refuted.noModel (a : Refuted M B) (g : OK 59 F) (h : Fits 59 F (domains M))
    (w : Augmented.Compatible 59 F B) : False := by
  rcases a with a|a
  case inr => exact Live.noModel a g h w
  obtain ⟨fuel,p,⟨_,u⟩|u|⟨R,u⟩⟩ := a
  · exact Encoding.check_sound u g h
  · exact Augmented.verify_sound u g h w
  exact Compact.verify_sound u g h w

theorem impossible (g : OK 59 F) (h : Fits 59 F (colors K)) (w : Witness F L)
    (checkedInput : checked K L M B = true) (proof : Refuted M B) : False := by
  obtain ⟨fit,compat⟩ := checkProof h w checkedInput
  exact proof.noModel g fit compat

end Schur.Join.Source
