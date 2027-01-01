import FlatRows
import Threshold

/-! Only two of the 59-vertex tests are needed to control all
high-to-low edges at order 60. Choose the deleted vertex locally. -/
namespace Schur
namespace F59

/-- At the low end of a 15-crossing, the incoming colour has
degree 14 and some other low colour occupies a block of five. -/
def Reply (H : F59) :=
  ∀ s∈H.V, ∀ c∈H.P, H.d s c=15 → ∀ r∈H.N s c, H.d r c≤14 →
    H.d r c=14 ∧ ∃ j∈H.P.erase c, H.d r j≤14 ∧ H.part s c r j=5

theorem replyOfTwo (H : F59) (x : ¬ H.CrossAt 15 H.Rich) (five : ¬H.FiveFlat) :
    H.Reply := by
  intro s sv c cp a r rn low
  obtain ⟨i,j,k,t,u,v,w⟩ := splitAtFifteen sv cp a rn
  have rv := ((nbr_mem H.good).mp rn).1
  rcases H.threeTypes rv with ⟨l,_,f,b⟩|rich|⟨cap,_⟩
  · have cl : c ≠ l := by intro e;subst l;omega
    refine ⟨b c cp cl,?_⟩
    by_cases jl : j = l
    · exact ⟨k,t.kp,Nat.le_of_eq (b k (List.mem_of_mem_erase t.kp) (jl ▸ Ne.symm t.jk)),w⟩
    exact ⟨j,t.jp,Nat.le_of_eq (b j (List.mem_of_mem_erase t.jp) jl),v⟩
  · exact (x ⟨s,sv,c,cp,a,r,rn,low,rich⟩).elim
  have z := H.sum rv
  rw [total_erase cp,t.eq] at z
  have b := cap i (List.mem_of_mem_erase t.ip)
  have d := cap j (List.mem_of_mem_erase t.jp)
  have e := cap k (List.mem_of_mem_erase t.kp)
  by_cases small : H.d r j≤14
  · exact ⟨by omega,j,t.jp,small,v⟩
  by_cases other : H.d r k≤14
  · exact ⟨by omega,k,t.kp,other,w⟩
  exact (five ⟨s,sv,c,cp,a,r,rn,j,k,i,t.rotate,by omega,by omega,low,v,w,u⟩).elim

end F59

namespace Four
variable (G : Four) {s r c y i : Nat}

def minus (yv : y∈G.V) : F59 where
  E := G.E
  V := G.V.erase y
  P := G.P
  n := by rw [List.length_erase_of_mem yv,G.n]
  p := G.p
  good := ⟨G.good.vertices.erase y,G.good.colors,
    fun _ a _ b => G.good.symm _ (List.mem_of_mem_erase a) _ (List.mem_of_mem_erase b),
    fun _ a _ b => G.good.uses _ (List.mem_of_mem_erase a) _ (List.mem_of_mem_erase b),
    fun _ a _ b _ d => G.good.triangle _ (List.mem_of_mem_erase a)
      _ (List.mem_of_mem_erase b) _ (List.mem_of_mem_erase d)⟩

theorem kept (yv : y∈G.V) (a : s∈G.V) (ne : s ≠ y) : s∈(G.minus yv).V :=
  (List.mem_erase_of_ne ne).mpr a

theorem degMinus (yv : y∈G.V) (s i : Nat) :
    G.d s i = bit G.E i s y + (G.minus yv).d s i := total_erase yv _

theorem sameDeg (yv : y∈G.V) (ne : G.E s y ≠ i) :
    (G.minus yv).d s i = G.d s i := by
  have z := G.degMinus yv s i
  rw [show bit G.E i s y = 0 by simp [bit,ne],Nat.zero_add] at z
  exact z.symm

theorem fallDeg (yv : y∈G.V) (ne : s≠y) (eq : G.E s y = i) :
    G.d s i = 1 + (G.minus yv).d s i := by
  simpa only [show bit G.E i s y = 1 by simp [bit,ne,eq]] using G.degMinus yv s i

theorem keptEdge (yv : y∈G.V) (a : r∈G.N s c) (ne : r ≠ y) :
    r∈(G.minus yv).N s c := by
  obtain ⟨rv,u,v⟩ := G.m a
  exact (nbr_mem (G.minus yv).good).mpr ⟨G.kept yv rv ne,u,v⟩

theorem cutPart (yv : y∈G.V) (sv : s∈G.V) (syn : y∈G.N s c) (r i : Nat) :
    deg G.E (G.N s c) i r = bit G.E i r y + (G.minus yv).part s c r i := by
  let H := G.minus yv
  have a : ((G.N s c).erase y).Perm (H.N s c) := by
    apply (List.perm_ext_iff_of_nodup ((G.nd sv c).erase y)
      (H.good.neighbors (G.kept yv sv (Ne.symm (G.m syn).2.1)) c).vertices).mpr
    intro w
    by_cases e : w=y
    · subst w
      have out : y∉H.N s c := fun m => G.good.vertices.not_mem_erase ((nbr_mem H.good).mp m).1
      exact iff_of_false ((G.nd sv c).not_mem_erase) out
    rw [List.mem_erase_of_ne e]
    change w ∈ G.N s c ↔ w ∈ H.N s c
    refine ⟨fun a => G.keptEdge yv a e,?_⟩
    intro a
    obtain ⟨wv,ws,u⟩ := (nbr_mem H.good).mp a
    exact (nbr_mem G.good).mpr ⟨List.mem_of_mem_erase wv,ws,u⟩
  unfold F59.part
  have z : total ((G.N s c).erase y) (bit G.E i r) =
      total (H.N s c) (bit G.E i r) := (a.map _).sum_nat
  exact (total_erase syn _).trans (congrArg (fun n => bit G.E i r y + n) z)

end Four
end Schur
