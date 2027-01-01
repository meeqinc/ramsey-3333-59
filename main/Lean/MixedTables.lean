import TwinCases

/-! Select the two labelled internal charts even when the fifteen
rows are a proper subset of the centre's colour class. No condition
on the total number of vertices is added here. -/
namespace Schur.Join.Mixed
open Sixteen
variable {E : Edges} {V P X : List Nat} {c i j r n a b : Nat}

def pairs := [(U,U),(U,T),(T,U),(T,T)]

theorem pair_mem (x : a=U ∨ a=T) (y : b=U ∨ b=T) : (a,b) ∈ pairs := by
  rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> simp [pairs]

theorem subset (g : Good E V P) (nd : X.Nodup) (sub : X ⊆ V) : Good E X P :=
  ⟨nd,g.colors,fun _ h _ q => g.symm _ (sub h) _ (sub q),
    fun _ h _ q => g.uses _ (sub h) _ (sub q),
    fun _ h _ q _ v => g.triangle _ (sub h) _ (sub q) _ (sub v)⟩

theorem extra (g : Good E V P) (hp : P.length=4) (cp : c ∈ P) (ip : i ∈ P) (ci : c≠i) :
    ∃ j ∈ P, c ≠ j ∧ i ≠ j := by
  have jp := (List.mem_erase_of_ne (Ne.symm ci)).mpr ip
  have len : ((P.erase c).erase i).length = 2 := by
    rw [List.length_erase_of_mem jp,List.length_erase_of_mem cp,hp]
  obtain ⟨j,h⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < ((P.erase c).erase i).length by omega)
  have t := List.mem_of_mem_erase h
  exact ⟨j,List.mem_of_mem_erase t,fun e => g.colors.not_mem_erase (e.symm ▸ t),
    fun e => (g.colors.erase c).not_mem_erase (e.symm ▸ h)⟩

structure Charts (E : Edges) (V P X : List Nat) (c i j r n a b : Nat) (f g : Nat → Nat) : Prop where
  good : Good E V P
  hp : P.length=4
  rv : r ∈ V
  cp : c ∈ P
  ip : i ∈ P
  jp : j ∈ P
  ci : c ≠ i
  cj : c ≠ j
  ij : i ≠ j
  rows : 15 ≤ deg E V c r
  cols : deg E V i r = n
  nd : X.Nodup
  sub : X ⊆ nbr E V r c
  len : X.length=15
  rowChart : Placed E X i j a 15 f
  colChart : Placed E (nbr E V r i) c j b n g

theorem select (g : Good E V P) (hp : P.length=4) (rv : r ∈ V)
    (cp : c ∈ P) (ip : i ∈ P) (ci : c ≠ i)
    (rc : 15 ≤ deg E V c r) (ri : deg E V i r=n)
    (nd : X.Nodup) (sub : X ⊆ nbr E V r c) (len : X.length=15) (hn : 15 ≤ n) :
    ∃ j a b, (a,b) ∈ pairs ∧ ∃ f w, Charts E V P X c i j r n a b f w := by
  obtain ⟨j,jp,cj,ij⟩ := extra g hp cp ip ci
  have x := subset (g.neighbors rv c) nd sub
  obtain ⟨a,f,ha,px⟩ := chart15 x (by rw [List.length_erase_of_mem cp,hp]) len
    ((List.mem_erase_of_ne (Ne.symm ci)).mpr ip)
    ((List.mem_erase_of_ne (Ne.symm cj)).mpr jp) ij
  have y := g.neighbors rv i
  have ly : (nbr E V r i).length = n := (degree_list g i r rv).symm.trans ri
  unfold nbr at ly
  obtain ⟨b,w,hb,py⟩ := highChart y (by rw [List.length_erase_of_mem ip,hp])
    (by rw [ly];exact hn) ((List.mem_erase_of_ne ci).mpr cp)
    ((List.mem_erase_of_ne (Ne.symm ij)).mpr jp) cj
  rw [ly] at py
  exact ⟨j,a,b,pair_mem ha hb,f,w,g,hp,rv,cp,ip,jp,ci,cj,ij,rc,ri,nd,sub,len,px,py⟩

def Excluded (n : Nat) : Prop :=
  ∀ a b, (a,b) ∈ pairs → ∀ E V P X c i j r f g, Charts E V P X c i j r n a b f g →
    (∀ x ∈ X, PairAt E V c i x ∨ (deg E V c x = 16 ∧ deg E V i x = 14)) →
    (∀ y ∈ nbr E V r i, 15 ≤ deg E V c y) → False

theorem mixed (hn : 15 ≤ n) (check : Excluded n) : MixedSideForbidden n := by
  intro E V P g hp r rv c cp i ip ci rc ri X nd sub len rows cols
  obtain ⟨j,a,b,h,f,w,u⟩ := select g hp rv cp ip ci rc ri nd sub len hn
  exact check a b h E V P X c i j r f w u rows cols
end Schur.Join.Mixed
