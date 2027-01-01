import SpanFull

/-! Transport the implication about two full charts to any order
of the four colours. -/
namespace Schur.Span
open TriangleTree Wing PentStar
variable {E F : Edges} {V P : List Nat} {z r i j k l x y a b : Nat}

def dye (j i l a : Nat) :=
  if a=j then 1 else useColour false (relabel i l a)

structure Order (P : List Nat) (j i k l : Nat) : Prop where
  ip : i ∈ P.erase j
  kp : k ∈ P.erase j
  lp : l ∈ P.erase j
  ik : i≠k
  il : i≠l
  kl : k≠l

theorem getOrder (g : Good E V P) (p : P.length=4) (jp : j ∈ P) (ip : i ∈ P.erase j) :
    ∃ k l, Order P j i k l := by
  have n : ((P.erase j).erase i).length = 2 := by
    rw [List.length_erase_of_mem ip,List.length_erase_of_mem jp,p]
  obtain ⟨k,h⟩ := List.length_pos_iff_exists_mem.mp (show 0<((P.erase j).erase i).length by omega)
  have m := List.length_erase_of_mem h
  obtain ⟨l,f⟩ := List.length_pos_iff_exists_mem.mp
    (show 0<(((P.erase j).erase i).erase k).length by omega)
  have nd := g.colors.erase j
  exact ⟨k,l,⟨ip,List.mem_of_mem_erase h,List.mem_of_mem_erase (List.mem_of_mem_erase f),
    fun e => nd.not_mem_erase (e.symm ▸ h),
    fun e => nd.not_mem_erase (e.symm ▸ List.mem_of_mem_erase f),
    fun e => (nd.erase i).not_mem_erase (e.symm ▸ f)⟩⟩

def changed (E : Edges) (j i l : Nat) : Edges := fun a b => dye j i l (E a b)

namespace Order
variable (u : Order P j i k l)
include u

theorem dyes (nd : P.Nodup) :
    dye j i l i = 0 ∧ dye j i l j = 1 ∧ dye j i l k = 3 ∧ dye j i l l = 2 := by
  have ij : i≠j := fun e => nd.not_mem_erase (e ▸ u.ip)
  have kj : k≠j := fun e => nd.not_mem_erase (e ▸ u.kp)
  have lj : l≠j := fun e => nd.not_mem_erase (e ▸ u.lp)
  simp [dye,relabel,ij,kj,lj,Ne.symm u.ik,u.kl,Ne.symm u.il,useColour]

theorem inject (p : P.length=4) (jp : j ∈ P) (ap : a ∈ P) (bp : b ∈ P)
    (e : dye j i l a = dye j i l b) : a=b := by
  have skip (v) : useColour false v ≠ 1 := by cases v <;> simp [useColour]
  unfold dye at e
  split at e <;> split at e
  · exact ‹a=j›.trans ‹b=j›.symm
  · exact (skip _ e.symm).elim
  · exact (skip _ e).elim
  rename_i aj bj
  exact TriangleTree.inj (by rw [List.length_erase_of_mem jp,p]) u.ip u.lp u.il
    ((List.mem_erase_of_ne aj).mpr ap) ((List.mem_erase_of_ne bj).mpr bp)
    ((useInject false _ _).mp e)

theorem good (g : Good E V P) (p : P.length=4) (jp : j ∈ P) :
    Good (changed E j i l) V colours := by
  refine ⟨g.vertices,List.nodup_range,?_,?_,?_⟩
  · exact fun a ha b hb => congrArg (dye j i l) (g.symm _ ha _ hb)
  · intro a ha b hb ab
    apply List.mem_range.mpr
    unfold changed dye
    split
    · decide
    apply useSmall
    unfold relabel
    split <;> first | decide | split <;> decide
  intro a ha b hb c hc ab ac bc eq r
  have h := g.uses _ ha _ hb ab
  exact g.triangle _ ha _ hb _ hc ab ac bc
    (u.inject p jp h (g.uses _ ha _ hc ac) eq)
    (u.inject p jp (g.uses _ hb _ hc bc) h r)

theorem link (g : Good E V P) (p : P.length=4) (jp : j ∈ P)
    {c d} (cp : c ∈ P) (v : dye j i l c=d) (av : a ∈ V) (bv : b ∈ V) (ne : a≠b) :
    changed E j i l a b=d ↔ E a b=c := by
  rw [←v]
  exact ⟨u.inject p jp (g.uses _ av _ bv ne) cp,congrArg (dye j i l)⟩

theorem implication (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (jp : j ∈ P) (zv : z ∈ V) (zd : deg E V j z = 16)
    (ra : r ∈ nbr E V z j) (xa : x ∈ nbr E V z j) (ya : y ∈ nbr E V z j)
    (xr : x ≠ r) (yr : y ≠ r) (rx : E r x = i) (ry : E r y = k)
    (rd : deg E V i r=16) (yi : 15≤deg E V i y) (yk : 15≤deg E V k y) :
    ¬15≤deg E V l x := by
  intro xl
  have m := u.good g p jp
  obtain ⟨di,dj,dk,dl⟩ := u.dyes g.colors
  have h0 := fun {a} (av : a ∈ V) (b) (bv : b ∈ V) (ne : a ≠ b) =>
    u.link g p jp (List.mem_of_mem_erase u.ip) di av bv ne
  have h1 := fun (b) (bv : b ∈ V) (ne : z ≠ b) => u.link g p jp jp dj zv bv ne
  have h2 := fun {a} (av : a ∈ V) (b) (bv : b ∈ V) (ne : a ≠ b) =>
    u.link g p jp (List.mem_of_mem_erase u.lp) dl av bv ne
  have h3 := fun {a} (av : a ∈ V) (b) (bv : b ∈ V) (ne : a ≠ b) =>
    u.link g p jp (List.mem_of_mem_erase u.kp) dk av bv ne
  have eq := sameNbr g m zv h1
  have rv := vertices g _ _ ra
  have xv := vertices g _ _ xa
  have yv := vertices g _ _ ya
  have roots : Roots (changed E j i l) V z r := ⟨m,zv,eq.mem_iff.mpr ra,
    eq.length_eq.trans ((degree_list g _ _ zv).symm.trans zd),
    (degree_list m _ _ rv).symm.trans ((sameDegree g m rv (h0 rv)).trans rd)⟩
  apply force roots n (eq.mem_iff.mpr xa) (eq.mem_iff.mpr ya) xr yr
    ((h0 rv _ xv (Ne.symm xr)).mpr rx) ((h3 rv _ yv (Ne.symm yr)).mpr ry)
  · rwa [sameDegree g m xv (h2 xv)]
  · rwa [sameDegree g m yv (h0 yv)]
  rwa [sameDegree g m yv (h3 yv)]

end Order
end Schur.Span
