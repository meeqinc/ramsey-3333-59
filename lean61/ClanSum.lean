import ClanBase

/-! Total incidences from a solo class to the double-high vertices.
Count each high-colour edge once, and additionally single out the
class's own high colour. -/
namespace Schur.F59
open Reach DoubleHit Clan
variable {G : F59} {i j k l x : Nat} {B : List Nat}

structure BothList (G : F59) (i j : Nat) (B : List Nat) : Prop where
  split : (G.lowSet j ++ G.lowSet i ++ B).Perm G.V
  meets : ∀ r ∈ B, r ∈ G.V ∧ G.Meets r i ∧ G.Meets r j

theorem Sides.bothList (t : G.Sides i j) : ∃ B, BothList G i j B := by
  let R := G.lowSet j ++ G.lowSet i
  have nd : R.Nodup := by
    refine List.nodup_append.mpr ⟨G.lowNodup j,G.lowNodup i,?_⟩
    intro x hx y hy d
    subst y
    have := (G.lowFork t.either hx).1
    have := (G.inLowSet.mp hy).2
    omega
  have sub : R ⊆ G.V := by
    intro x hx
    rcases List.mem_append.mp hx with a|a <;> exact G.lowSub _ a
  refine ⟨Clan.rest G.V R,diff G.good.vertices nd sub,?_⟩
  intro r hr
  obtain ⟨rv,out⟩ := inRest.mp hr
  simp only [R,List.mem_append,inLowSet,rv,true_and,not_or] at out
  exact ⟨rv,by unfold Meets;omega,by unfold Meets;omega⟩

theorem BothList.swap (u : BothList G i j B) : BothList G j i B :=
  ⟨(List.perm_append_comm.append_right B).trans u.split,
    fun _ h => ⟨(u.meets _ h).1,(u.meets _ h).2.symm⟩⟩

theorem BothList.size (u : BothList G i j B) :
    (G.lowSet j).length + (G.lowSet i).length + B.length = 59 := by
  simpa only [List.length_append,G.n] using u.split.length_eq

theorem BothList.add (u : BothList G i j B) (f : Nat → Nat) :
    total (G.lowSet j) f + total (G.lowSet i) f + total B f = total G.V f := by
  simpa only [total,List.map_append,List.sum_append] using (u.split.map f).sum_nat

def received (G : F59) (i j : Nat) (B : List Nat) := total B (G.incidence i j (G.lowSet j))

namespace DoubleClass
variable (b : DoubleClass G i j k l)
include b

theorem own (u : BothList G i j B) :
    (G.lowSet j).length * 11 ≤ total B (deg G.E (G.lowSet j) i) := by
  let f := deg G.E (G.lowSet j) i
  have all : total G.V f = (G.lowSet j).length * 16 := by
    rw [cross_sum G.good (List.Subset.refl _) (G.lowSub j)]
    exact fixed (fun _ hv => (G.lowFork b.t.either hv).1)
  have z : total (G.lowSet i) f = (G.lowSet i).length * 0 := by
    apply fixed
    intro x hx
    have a := b.t.swap.external hx
    unfold incidence at a
    unfold f
    omega
  have a : total (G.lowSet j) f ≤ (G.lowSet j).length * 5 :=
    bounded (fun _ hx => b.a.five hx)
  have := u.add f
  change (G.lowSet j).length * 11 ≤ total B f
  omega

theorem count (u : BothList G i j B) :
    total (G.lowSet j) (G.incidence i j (G.lowSet j)) + G.received i j B =
      (G.lowSet j).length * 30 := by
  have h := u.add (G.incidence i j (G.lowSet j))
  have z : total (G.lowSet i) (G.incidence i j (G.lowSet j)) = (G.lowSet i).length * 0 := by
    apply fixed
    intro x hx
    have a := b.t.swap.external hx
    unfold incidence at *
    omega
  rw [z,Nat.mul_zero,Nat.add_zero,b.t.incidenceTotal] at h
  exact h

theorem twenty (u : BothList G i j B) :
    (G.lowSet j).length * 20 ≤ G.received i j B := by
  have a : total (G.lowSet j) (G.incidence i j (G.lowSet j)) ≤ (G.lowSet j).length * 10 := by
    apply bounded
    intro x hx
    have := b.a.five hx
    have := b.a.swap.five hx
    unfold incidence
    omega
  have := b.count u
  omega

theorem amount11 (u : BothList G i j B) (n : (G.lowSet j).length = 11) :
    G.received i j B = 242 := by
  have a : total (G.lowSet j) (G.incidence i j (G.lowSet j)) = (G.lowSet j).length * 8 := by
    apply fixed
    intro x hx
    rw [incidence,b.a.eleven n hx,b.a.swap.eleven n hx]
  have := b.count u
  omega

theorem amount12 (u : BothList G i j B) (n : (G.lowSet j).length = 12) :
    250 ≤ G.received i j B := by
  have a : total (G.lowSet j) (G.incidence i j (G.lowSet j)) ≤ 110 := b.a.tightTwelve n
  have := b.count u
  omega

theorem totalLimit (u : BothList G i j B) :
    (G.lowSet j).length + (G.lowSet i).length ≤ 25 := by
  have h : total B (fun r => G.incidence i j (G.lowSet j) r +
      G.incidence j i (G.lowSet i) r + 2 * deg G.E (G.lowSet j) i r +
      2 * deg G.E (G.lowSet i) j r) ≤ B.length * 32 := by
    apply bounded
    intro r hr
    obtain ⟨rv,ri,rj⟩ := u.meets r hr
    have := ((b.base rv ri rj).limitsAt).1.2.1
    have := ((b.swap.base rv rj ri).limitsAt).1.2.1
    unfold incidence
    omega
  rw [total_add,total_add,total_add,total_mul,total_mul] at h
  have a := b.twenty u
  have c := b.swap.twenty u.swap
  unfold received at a c
  have := b.own u
  have := b.swap.own u.swap
  have := u.size
  omega

end DoubleClass
end Schur.F59
