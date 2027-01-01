import Clebsch
import SevenWeight
import ClanTools

/-! Independent fives in a single colour of a good three-coloured K16.
No list of K16 types is needed. -/
namespace Schur.PentStar
open DoubleHit TwoAcross
variable {E : Edges} {V P S A B : List Nat} {v x y i j z : Nat}

theorem flip (g : Good E V P) (av : A ⊆ V) (bv : B ⊆ V) (i : Nat) :
    total A (deg E B i) = total B (deg E A i) := by
  unfold deg
  rw [swap_sum A B (bit E i)]
  exact total_eq fun b hb => total_eq fun a ha => bit_symm g i a (av ha) b (bv hb)

theorem occurs (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) (sz : S.length = 5) :
    ∃ v ∈ V, v ∉ S ∧ S.Perm (nbr E V v i) := by
  have some : ∃ v ∈ V, 3 ≤ deg E S i v := by
    apply Classical.byContradiction
    intro none
    have b : total V (deg E S i) = 25 := by
      rw [flip g (List.Subset.refl V) sv i,
        total_eq (L:=S) (f:=deg E V i) (g:=fun _ => 5)
          (fun x hx => Clebsch.regular g p n (sv hx) ip),total_const,sz]
    have a := Clan.bounded (f:=deg E S i) (L:=Clan.rest V S) (b:=2) (by
      intro x hx
      have xv := (Clan.inRest.mp hx).1
      have : ¬3 ≤ deg E S i x := fun h => none ⟨x,xv,h⟩
      omega)
    have t := Clan.pieces g.vertices sn sv (deg E S i)
    have h := Clan.restLen g.vertices sn sv
    rw [total_eq (L:=S) (f:=deg E S i) (g:=fun _ => 0)
      (fun _ hx => Clan.cleanZero cl hx),total_const] at t
    omega
  obtain ⟨v,vv,more⟩ := some
  have out : v ∉ S := fun h => by have := Clan.cleanZero cl h;omega
  have five := Clebsch.regular g p n vv ip
  have nl := (degree_list g i v vv).symm.trans five
  have nd := (g.neighbors vv i).vertices
  have ex : ∃ w ∈ V, w ≠ v ∧ w ∉ S ∧ w ∉ nbr E V v i := by
    apply Classical.byContradiction
    intro h
    have sub : V ⊆ v::(S ++ nbr E V v i) := by
      intro w hw
      by_cases d : w=v
      · simp [d]
      by_cases e : w ∈ S
      · simp [e]
      have a : w ∈ nbr E V v i := Classical.byContradiction (fun l => h ⟨w,hw,d,e,l⟩)
      simp [a]
    have := card_subset g.vertices sub
    simp only [List.length_cons,List.length_append,nbr,sz] at this
    omega
  obtain ⟨w,wv,wv',ws,wn⟩ := ex
  have woff : E v w ≠ i := fun e => wn ((nbr_mem g).mpr ⟨wv,wv',e⟩)
  have small := Join.Mixed.subset g (g.vertices.erase w) (fun _ h => List.mem_of_mem_erase h)
  have vsmall := (List.mem_erase_of_ne (Ne.symm wv')).mpr vv
  have ssmall : S ⊆ V.erase w := by
    intro x hx
    exact (List.mem_erase_of_ne (by intro d;exact ws (d ▸ hx))).mpr (sv hx)
  have full : deg E (V.erase w) i v = 5 := by
    unfold deg at five ⊢
    simpa [total_erase wv (bit E i v),bit,woff] using five
  have sub : S ⊆ nbr E V v i := by
    have h := SevenWeight.largeHit small p (by rw [List.length_erase_of_mem wv,n])
        ip vsmall full sn ssmall cl sz more
    intro x hx
    obtain ⟨_,a,b⟩ := (nbr_mem small).mp (h hx)
    exact (nbr_mem g).mpr ⟨sv hx,a,b⟩
  have back := SevenWeight.reverseSub sn sub (by unfold nbr;omega)
  exact ⟨v,vv,out,(List.perm_ext_iff_of_nodup sn nd).mpr (fun _ => ⟨fun h => sub h,fun h => back h⟩)⟩

theorem into (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) (sz : S.length = 5)
    (xv : x ∈ V) (out : x ∉ S) : deg E S i x = 2 ∨ deg E S i x = 5 := by
  obtain ⟨v,vv,_,h⟩ := occurs g p n ip sn sv cl sz
  have e : deg E S i x = deg E (nbr E V v i) i x := (h.map (bit E i x)).sum_nat
  by_cases eq : x=v
  · subst x
    right
    unfold deg
    have t : total S (bit E i v) = total S (fun _ => 1) := by
      apply total_eq
      intro y hy
      obtain ⟨_,ne,c⟩ := (nbr_mem g).mp (h.mem_iff.mp hy)
      simp [bit,Ne.symm ne,c]
    rw [t,total_const,sz]
  have off : E v x ≠ i := fun a => out (h.mem_iff.mpr ((nbr_mem g).mpr ⟨xv,eq,a⟩))
  exact .inl (e.trans (Clebsch.mu g p n vv xv (Ne.symm eq) ip off))

end Schur.PentStar
