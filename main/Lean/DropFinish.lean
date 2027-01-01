import DropThreshold
import CommonSecond
import Deficit

/-! The 16-column check suffices. When no degree is 16, the
missing colour in a 15-star is forced everywhere to have odd
degree 5, contrary to the handshake identity on 15 vertices. -/
namespace Schur
namespace Four
variable (G : Four)

theorem noFullOfUniform (mixed : MixedSideForbidden 16) (keep : G.NoCross)
    (s) (sv : s∈G.V) : ¬G.Full s := by
  rintro ⟨i,ip,eq⟩
  obtain ⟨c,cp,ci,cs⟩ := G.second sv ip
  have big : 51 ≤ G.V.length := by rw [G.n];decide
  have a := closedUniform G.good G.p big cp (keep c cp) sv cs
  have b := closedUniform G.good G.p big ip (keep i ip) sv
    (Nat.le_trans (by decide : 15≤16) (Nat.le_of_eq eq.symm))
  let X := G.N s c
  have l : 15≤X.length := Nat.le_trans cs (Nat.le_of_eq (G.size sv c).symm)
  have sub := List.take_sublist 15 X
  apply mixed G.good G.p s sv c cp i ip ci cs eq (X.take 15)
    (sub.nodup (G.nd sv c)) sub.subset (by rw [List.length_take,Nat.min_eq_left l])
  · intro x mem
    have xv : x∈G.V := (G.m (sub.subset mem)).1
    exact .inl ⟨a x xv,b x xv⟩
  exact fun y yn => a y (G.m yn).1

theorem oddStar (all : ∀ H : F59, H.Reply) (keep : G.NoCross)
    (flat : ∀ s∈G.V, ¬G.Full s) : False := by
  obtain ⟨s,sv⟩ := List.length_pos_iff_exists_mem.mp (show 0<G.V.length by rw [G.n];decide)
  obtain ⟨k,kp,low⟩ : ∃ k∈G.P, G.d s k ≤ 14 := by
    apply Classical.byContradiction
    intro no
    have z : total G.P (fun _ => 15) ≤ total G.P (fun c => deg G.E G.V c s) := by
      apply total_le
      intro c cp
      exact Nat.le_of_not_gt fun e => no ⟨c,cp,Nat.le_of_lt_succ e⟩
    rw [total_const,G.p,sum_degrees G.good s sv,G.n] at z
    omega
  have small (r) (rv : r∈G.V) : G.d r k ≤ 14 := by
    by_cases e : 15 ≤ G.d r k
    · have z : 15 ≤ G.d s k := closedUniform G.good G.p (by rw [G.n];decide) kp (keep k kp) rv e s sv
      omega
    omega
  obtain ⟨c,cp,ck,a⟩ := G.second sv kp
  have z := (G.nofull sv (flat _ sv)).1 c cp
  have cs : G.d s c=15 := by omega
  have reg : ∀ r∈G.N s c, deg G.E (G.N s c) k r=5 := by
    intro r rn
    have rv := (G.m rn).1
    obtain ⟨cap,pair⟩ := G.nofull rv (flat _ rv)
    obtain ⟨_,j,jp,b,f⟩ := G.fromFifteen all sv cp cs rn (cap c cp)
    have same : j=k := by
      by_cases t : j=k
      · exact t
      have := pair j (List.mem_of_mem_erase jp) k kp t
      have := small r rv
      omega
    subst j
    exact Nat.le_antisymm (Charge.threeDegree (G.good.neighbors sv c)
      (by rw [List.length_erase_of_mem cp,G.p]) jp rn).1 f
  obtain ⟨m,h⟩ := Reach.regular_even G.good (fun _ a => (G.m a).1) reg
  rw [G.size sv,cs] at h
  omega

include G in
theorem impossibleByDeletion (all : ∀ H : F59, H.Reply) (mixed : MixedSideForbidden 16) :
    False := by
  have keep := G.thresholdOfReply all
  exact G.oddStar all keep (G.noFullOfUniform mixed keep)
end Four

theorem byDeletion (all : ∀ H : F59, H.Reply) (mixed : MixedSideForbidden 16) : Bound 4 59 := by
  intro E L P g hp
  by_cases ok : L.length ≤ 59
  · exact ok
  let V := L.take 60
  have size : V.length = 60 := by simp only [V,List.length_take]; omega
  have sub : ∀ z ∈ V, z ∈ L := fun _ hz => List.mem_of_mem_take hz
  have gg : Good E V P :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  let G : Four := ⟨E,V,P,gg,size,hp⟩
  exact (G.impossibleByDeletion all mixed).elim

end Schur
