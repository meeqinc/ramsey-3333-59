import MixedOrder

/-! Ordered paths need one extra base in T. Extending every path to
a pentagon before embedding it in the new chart would be unsound. -/
namespace Schur.Join.Rect.Half
open Sixteen Fourteen Board Profile Pentagon Slots
variable {F E : Edges} {t a b c d : Nat} {A S : List Nat} {f g : Nat → Nat}

def Four (F : Edges) (A : List Nat) : Prop :=
  ∃ i j k l, A=[i,j,k,l] ∧ F i j=1 ∧ F i k=2 ∧ F i l=2 ∧ F j k=1 ∧ F j l=2 ∧ F k l=1

def startsAtZero (t : Nat) : List (List Nat) :=
  Contact.each 16 fun b => if paint t 0 b == 1 then
    Contact.each 16 fun c => if paint t 0 c == 2 && paint t b c == 1 then
      Contact.each 16 fun d => if paint t 0 d == 2 && paint t b d == 2 && paint t c d == 1
        then [[0,b,c,d]] else []
    else []
  else []

def shortBases (t : Nat) :=
  (bases t).map (List.take 4) ++ if t=T then [[0,9,13,11]] else []

def missing (t : Nat) :=
  (startsAtZero t).filter fun w => !((rooted t).map (List.take 4)).contains w

def checkBases (t : Nat) :=
  (startsAtZero t).all (fun w => (centreMoves t).any fun h =>
    (shortBases t).contains (w.map (slot h)))

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
theorem extra :
    (startsAtZero U).length=10 ∧ (startsAtZero T).length=12 ∧
    missing U=[] ∧ missing T=[[0,9,13,11],[0,10,15,12]] ∧
    (shortBases U).length=1 ∧ (shortBases T).length=6 := by decide +kernel

theorem checked (ht : t=U ∨ t=T) : checkBases t = true := by
  rcases ht with rfl|rfl <;> decide +kernel

theorem transfer (h : Four F S) (nd : S.Nodup)
    (eq : ∀ i∈S, ∀ j∈S, i≠j → F i j=E (g i) (g j)) :
    Four E (S.map g) := by
  obtain ⟨i,j,k,l,rfl,v⟩ := h
  refine ⟨g i,g j,g k,g l,rfl,?_⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
  grind

theorem placed (hb : b<16) (hc : c<16) (hd : d<16)
    (u : Four (paint t) [0,b,c,d]) : [0,b,c,d] ∈ startsAtZero t := by
  simp only [Four,List.cons.injEq] at u
  obtain ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl,_⟩,ab,ac,ad,bc,bd,cd⟩ := u
  unfold startsAtZero
  apply Contact.insideN hb
  simp only [ab,beq_self_eq_true,ite_true]
  apply Contact.insideN hc
  simp only [ac,bc,beq_self_eq_true,Bool.and_self,ite_true]
  apply Contact.insideN hd
  simp [ad,bd,cd]

theorem fourNormal (ht : t=U ∨ t=T) (v : View F A t g) (r : Four F S)
    (nd : S.Nodup) (sub : S ⊆ A) :
    ∃ h, View F A t h ∧ S.map h ∈ shortBases t := by
  have w := verify ht
  simp only [Profile.check,Bool.and_eq_true] at w
  obtain ⟨i,j,k,l,rfl,edges⟩ := r
  obtain ⟨u,hu,z⟩ := List.any_eq_true.mp (List.all_eq_true.mp w.1.2 (g i)
    (List.mem_range.mpr (v.small _ (sub (by simp)))))
  let f := slot u ∘ g
  have a : View F A t f := v.move (List.all_eq_true.mp w.1.1.1 _ hu)
  have fi : f i=0 := beq_iff_eq.mp z
  have b : Four (paint t) ([i,j,k,l].map f) :=
    transfer ⟨i,j,k,l,rfl,edges⟩ nd (fun _ h _ k => a.colour _ (sub h) _ (sub k))
  have e : [i,j,k,l].map f ∈ startsAtZero t := by
    simp only [List.map_cons,List.map_nil,fi] at b ⊢
    exact placed (a.small _ (sub (by simp))) (a.small _ (sub (by simp)))
      (a.small _ (sub (by simp))) b
  obtain ⟨u,hu,r⟩ := List.any_eq_true.mp (List.all_eq_true.mp (checked ht) _ e)
  rw [List.contains_iff_mem,List.map_map] at r
  exact ⟨_,a.move (List.all_eq_true.mp w.1.1.2 _ hu),r⟩

end Schur.Join.Rect.Half
