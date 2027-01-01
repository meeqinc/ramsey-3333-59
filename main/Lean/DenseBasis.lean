import DenseMaps

/-! Reduction of an arbitrary ordered pentagon in a 16-chart to the
six ordered bases used by the weighted test. Colour labels are fixed. -/
namespace Schur.Join.Rect.Profile
open Sixteen Fourteen Board Slots Pentagon
variable {t p : Nat} {A S : List Nat} {f g : Nat → Nat} {F : Edges}

def rooted (t : Nat) : List (List Nat) :=
  Contact.each 16 fun b => if paint t 0 b == 1 then
    Contact.each 16 fun c => if paint t 0 c == 2 && paint t b c == 1 then
      Contact.each 16 fun d => if paint t 0 d == 2 && paint t b d == 2 && paint t c d == 1 then
        Contact.each 16 fun e => if Walk.last t 1 0 b c d e then [[0,b,c,d,e]] else []
      else []
    else []
  else []

def check (t : Nat) :=
  (roots t).all (fun h => Contact.test t h id) &&
  (centreMoves t).all (fun h => Contact.test t h id) &&
  (List.range 16).all (fun a => (roots t).any (fun h => slot h a == 0)) &&
  (rooted t).all (fun V => (centreMoves t).any fun h => (bases t).contains (V.map (slot h)))

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem verify (ht : t=U ∨ t=T) : check t = true := by
  rcases ht with rfl|rfl <;> decide +kernel

theorem six : (bases U).length=1 ∧ (bases T).length=5 ∧
    (rooted U).length=10 ∧ (rooted T).length=10 := by decide +kernel

theorem rootedMem {b c d e : Nat} (hb : b<16) (hc : c<16) (hd : d<16) (he : e<16)
    (law : CycleEdges (paint t) 1 2 0 b c d e) : [0,b,c,d,e] ∈ rooted t := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := law
  unfold rooted
  apply Contact.insideN hb
  simp only [ab,beq_self_eq_true,ite_true]
  apply Contact.insideN hc
  simp only [ac,bc,beq_self_eq_true,Bool.and_self,ite_true]
  apply Contact.insideN hd
  simp only [ad,bd,cd,beq_self_eq_true,Bool.and_self,ite_true]
  apply Contact.insideN he
  simp [Walk.last,ae,be,ce,de]

structure View (F : Edges) (A : List Nat) (t : Nat) (g : Nat → Nat) : Prop where
  small : ∀ i ∈ A, g i<16
  single : ∀ i ∈ A, ∀ j ∈ A, i≠j → g i≠g j
  colour : ∀ i ∈ A, ∀ j ∈ A, i≠j → F i j = paint t (g i) (g j)

theorem View.move (v : View F A t g) (r : Contact.test t p id = true) :
    View F A t (slot p ∘ g) := by
  have q := Contact.test_ok r
  exact ⟨fun _ h => q.points.lt _ (v.small _ h),
    fun _ h _ k d => q.points.ne _ _ (v.small _ h) (v.small _ k) (v.single _ h _ k d),
    fun _ h _ k d => (v.colour _ h _ k d).trans
      (q.colours _ _ (v.small _ h) (v.small _ k) (v.single _ h _ k d)).symm⟩

theorem normalize (ht : t=U ∨ t=T) (v : View F A t g) (r : Cycle F 1 2 S)
    (nd : S.Nodup) (sub : S ⊆ A) :
    ∃ h, View F A t h ∧ S.map h ∈ bases t := by
  have w := verify ht
  simp only [check,Bool.and_eq_true] at w
  obtain ⟨i,j,k,l,m,rfl,edges⟩ := r
  obtain ⟨u,hu,z⟩ := List.any_eq_true.mp (List.all_eq_true.mp w.1.2 (g i)
    (List.mem_range.mpr (v.small _ (sub (by simp)))))
  let f := slot u ∘ g
  have a : View F A t f := v.move (List.all_eq_true.mp w.1.1.1 _ hu)
  have fi : f i=0 := beq_iff_eq.mp z
  have b : Cycle (paint t) 1 2 ([i,j,k,l,m].map f) :=
    routed ⟨i,j,k,l,m,rfl,edges⟩ nd (fun _ h _ k => a.colour _ (sub h) _ (sub k))
  have e : [i,j,k,l,m].map f ∈ rooted t := by
    simp only [Cycle,List.map_cons,List.map_nil,List.cons.injEq,fi] at b
    obtain ⟨x,y,z,p,q,⟨rfl,rfl,rfl,rfl,rfl,_⟩,h⟩ := b
    simp only [List.map_cons,List.map_nil,fi]
    exact rootedMem (a.small _ (sub (by simp))) (a.small _ (sub (by simp)))
      (a.small _ (sub (by simp))) (a.small _ (sub (by simp))) h
  obtain ⟨u,hu,r⟩ := List.any_eq_true.mp (List.all_eq_true.mp w.2 _ e)
  rw [List.contains_iff_mem,List.map_map] at r
  exact ⟨_,a.move (List.all_eq_true.mp w.1.1.2 _ hu),r⟩

end Schur.Join.Rect.Profile
