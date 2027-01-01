import SpanNames
import SpanProfile

/-! The sixteen-vertex concentration conclusion on an arbitrary palette. -/
namespace Schur.Span
open TriangleTree Wing PentStar Sixteen
variable {E : Edges} {V P : List Nat} {z r i j k l x y a b t : Nat}

def shade (i k l a : Nat) := if a=0 then i else if a=1 then k else l

def Cluster (E : Edges) (V A : List Nat) (i : Nat) : Prop :=
  ∃ u ∈ A, ∀ x ∈ A, x≠u → ¬15 ≤ deg E V i x

theorem otherFull (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (xv : x ∈ V) (jp : j ∈ P) (ip : i ∈ P.erase j) (low : ¬15 ≤ deg E V i x) :
    ∃ k ∈ P.erase j, k≠i ∧ deg E V k x=16 := by
  apply Classical.byContradiction
  intro bad
  have b : total ((P.erase j).erase i) (fun k => deg E V k x) ≤
      total ((P.erase j).erase i) (fun _ => 15) := by
    apply total_le
    intro k h
    have kp := List.mem_of_mem_erase h
    have ne : k≠i := fun e => (g.colors.erase j).not_mem_erase (e ▸ h)
    have small : deg E V k x ≠ 16 := fun eq => bad ⟨k,kp,ne,eq⟩
    have := deg_le16 g p (List.mem_of_mem_erase kp) xv
    omega
  rw [total_const,List.length_erase_of_mem ip,List.length_erase_of_mem jp,p] at b
  have s := sum_degrees g x xv
  rw [total_erase jp,total_erase ip] at s
  have := deg_le16 g p jp xv
  omega

namespace Order
variable (o : Order P j i k l)
include o

theorem member (_ha : a<3) : shade i k l a ∈ P.erase j := by
  unfold shade
  split
  · exact o.ip
  split
  · exact o.kp
  exact o.lp

theorem code (ha : a<3) : relabel i k (shade i k l a) = a := by
  rcases (by omega : a=0 ∨ a=1 ∨ a=2) with rfl|rfl|rfl <;>
    simp [shade,relabel,Ne.symm o.ik,Ne.symm o.il,Ne.symm o.kl]

theorem unique (ha : a<3) (hb : b<3) (ne : a≠b) : shade i k l a ≠ shade i k l b := by
  intro eq
  exact ne ((o.code ha).symm.trans ((congrArg (relabel i k) eq).trans (o.code hb)))

theorem decode (h : (P.erase j).length=3) (xp : x ∈ P.erase j) :
    shade i k l (relabel i k x) = x := by
  have a : relabel i k x < 3 := by
    unfold relabel
    split <;> first | decide | split <;> decide
  exact TriangleTree.inj h o.ip o.kp o.ik (o.member a) xp (o.code a)

theorem fromProfile (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (jp : j ∈ P) (zv : z ∈ V) (zd : deg E V j z = 16)
    (ra : r ∈ nbr E V z j) (rd : deg E V i r = 16) :
    ∃ c ∈ P.erase j, Cluster E V (nbr E V z j) c := by
  let A := nbr E V z j
  let C := shade i k l
  have u : (P.erase j).length=3 := by rw [List.length_erase_of_mem jp,p]
  have hA : A.length=16 := (degree_list g j z zv).symm.trans zd
  have gA := g.neighbors zv j
  obtain ⟨t,f,ty,w,h⟩ := place16 classify gA u hA o.ip o.kp o.ik ra
  have ht : t ∈ charts := by simpa [charts] using ty
  have mem (a) (ha : a<16) : f a ∈ V := vertices g z j (w.member _ ha)
  let H := fun a b => 15 ≤ deg E V (C b) (f a)
  let F := fun a b => deg E V (C b) (f a)=16
  have profile : Labels.Profile t H F := by
    constructor
    · change deg E V i (f 0)=16
      rwa [h]
    · intro a b c ha hb hc ne
      exact pairHigh g p n (mem _ ha) (List.mem_of_mem_erase (o.member hb))
        (List.mem_of_mem_erase (o.member hc)) (o.unique hb hc ne)
    · intro a b _ _ e
      unfold H F at *
      omega
    · intro a b ha hb low
      obtain ⟨d,dp,ne,e⟩ := otherFull g p n (mem _ ha) jp (o.member hb) low
      have m : relabel i k d<3 := by
        unfold relabel
        split <;> first | decide | split <;> decide
      have cd : C (relabel i k d) = d := o.decode u dp
      exact ⟨_,m,fun r => ne (cd.symm.trans (congrArg C r)),by unfold F;rw [cd,e]⟩
    intro a b c d e v ha hb hc ab ac hd he hv de dv ev pb pc
    have ord : Order P j (C d) (C e) (C v) :=
      ⟨o.member hd,o.member he,o.member hv,o.unique hd he de,
       o.unique hd hv dv,o.unique he hv ev⟩
    have disp (a b) (ha : a<16) (hb : b<16) (ab : a≠b) :
        E (f a) (f b) = C (paint t a b) := by
      rw [←w.colour _ _ ha hb ab]
      exact (o.decode u (gA.uses _ (w.member _ ha) _ (w.member _ hb) (w.distinct _ _ ha hb ab))).symm
    exact ord.implication g p n jp zv zd (w.member a ha) (w.member b hb) (w.member c hc)
      (Ne.symm (w.distinct _ _ ha hb ab)) (Ne.symm (w.distinct _ _ ha hc ac))
      ((disp _ _ ha hb ab).trans (congrArg C pb))
      ((disp _ _ ha hc ac).trans (congrArg C pc))
  obtain ⟨v,hv,exc,he,low⟩ := Labels.concentrate profile ht
  refine ⟨C v,o.member hv,f exc,w.member exc he,?_⟩
  intro x xa ne
  obtain ⟨a,ha,rfl⟩ := w.covers x xa
  exact low _ ha (fun h => ne (congrArg f h))

end Order
end Schur.Span
