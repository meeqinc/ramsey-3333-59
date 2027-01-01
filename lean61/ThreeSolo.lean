import BInternal
/-! A 59-vertex graph must admit a rectangular test, three arrivals
at a solo vertex, or an arrival at a nonsolo vertex. No hypothesis
about full neighbours is needed for this alternative. -/
namespace Schur.F59
open Reach DoubleHit
variable (G : F59)
def Rows18 : Prop := ∃ i ∈ G.P, G.Common i ∧ G.exceptionCount i ≤ 18 ∧
    ∃ r ∈ G.V, G.Solo r i ∧ ∃ j ∈ G.P.erase i, ∃ h ∈ G.N r i,
      total ((G.N r i).erase h) (G.exc i) ≤ 4 ∧
      ∀ x ∈ (G.N r i).erase h, deg G.E (G.N r j) i x = 5

theorem rowsOfBuffered (pair : HighPairForbidden)
    (buf : G.Buffered) (few : ¬G.ThreeSolo) : G.Rows18 := by
  obtain ⟨i,ip,h⟩ := G.sharedOfFew buf few
  have b := (G.sizeLimits pair buf few ip h).1
  obtain ⟨r,rv,solo,few⟩ := G.fiveNear18 pair buf few ip h
  obtain ⟨j,jk,amt⟩ := G.longRows ip h rv solo few
  have jp := List.mem_of_mem_erase jk
  have ji : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jk)
  have sz : (G.N r i).length = 16 := (degree_list G.good i r rv).symm.trans solo.1
  refine ⟨i,ip,h,b,r,rv,solo,j,jk,dropOneOfSixteen sz ?_ amt ?_ few⟩
  · intro x hx
    have xv := ((nbr_mem G.good).mp hx).1
    have q := Charge.threeDegree (G.good.neighbors xv i)
       (by rw [List.length_erase_of_mem ip,G.p]) jk (G.rev rv hx)
    exact Nat.le_trans (Nat.le_of_eq (Charge.interchange G.good rv xv j i)) q.1
  · intro x hx e
    have xv := ((nbr_mem G.good).mp hx).1
    exact Charge.row G.good G.p ip jp (Ne.symm ji) rv hx (G.zeroExc ip xv e).1

theorem alternative18 (pair : HighPairForbidden) :
    G.Rows18 ∨ G.ThreeSolo ∨ ¬G.Buffered := by
  by_cases b : G.Buffered
  · by_cases t : G.ThreeSolo
    · exact Or.inr (Or.inl t)
    exact Or.inl (G.rowsOfBuffered pair b t)
  exact Or.inr (Or.inr b)

theorem bufferedFour (s : ¬G.CrossAt 16 G.Rich) (e : ¬G.CrossAt 16 G.Flat)
    (x : ¬G.CrossAt 15 G.Rich) (b : ¬G.CrossAt 15 G.Flat) : G.Buffered := by
  intro u uv i ip hi v vn no
  apply Classical.byContradiction
  intro bad
  have up := G.cap uv ip
  have lo : G.d v i ≤ 14 := by unfold Meets at bad;omega
  unfold Meets at hi
  rcases G.threeTypes ((nbr_mem G.good).mp vn).1 with one|a|a
  · exact no one
  · by_cases f : G.d u i = 16
    · exact s ⟨u,uv,i,ip,f,v,vn,lo,a⟩
    exact x ⟨u,uv,i,ip,by omega,v,vn,lo,a⟩
  by_cases f : G.d u i = 16
  · exact e ⟨u,uv,i,ip,f,v,vn,lo,a⟩
  exact b ⟨u,uv,i,ip,by omega,v,vn,lo,a⟩

def TripleArrival : Prop := ∃ i ∈ G.P, ∃ j ∈ G.P, i ≠ j ∧ ∃ r ∈ G.V, G.Solo r j ∧
    ∃ L : List Nat, L.Nodup ∧ 3 ≤ L.length ∧ L ⊆ G.N r i ∧
    (∀ s ∈ L, G.d s i = 15 ∧ G.Meets s j ∧
      ∀ x ∈ G.N r j, x ∈ G.N s i → G.Meets x j ∧ (G.Solo x j ∨ G.Meets x i))

theorem tripleArrival (full : G.NeighboursHigh) (buf : G.Buffered) (three : G.ThreeSolo) :
    G.TripleArrival := by
  obtain ⟨i,ip,r,rl,⟨j,jp,solo⟩,a⟩ := three
  obtain ⟨rv,lo⟩ := G.inLowSet.mp rl
  have ne : i ≠ j := by intro e; subst j; have := solo.1;omega
  let L := hit G.E i r (G.richSet i)
  have nd : L.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup G.good.vertices)
  have sz : 3 ≤ L.length := by rw [show L.length=_ from hit_len]; exact a
  have sub : L ⊆ G.N r i := by
    intro s sl
    obtain ⟨sh,n,c⟩ := mem_hit.mp sl
    exact (nbr_mem G.good).mpr ⟨(G.inRichSet.mp sh).1,Ne.symm n,c⟩
  refine ⟨i,ip,j,jp,ne,r,rv,solo,L,nd,sz,sub,?_⟩
  intro s sl
  obtain ⟨sv,hi⟩ := G.inRichSet.mp (mem_hit.mp sl).1
  have rn := G.rev rv (sub sl)
  have notFull : G.d s i ≠ 16 := by
    intro f
    have z : 15 ≤ G.d r i := full s sv i ip f r rn
    omega
  have up := G.cap sv ip
  have fifteen : G.d s i = 15 := by unfold Meets at hi;omega
  exact ⟨fifteen,G.atFifteen full buf sv ip fifteen rn jp solo⟩
end Schur.F59

namespace Schur
theorem fromTripleArrival (pair : HighPairForbidden)
    (grid : ∀ G : F59, ¬G.Rows18)
    (s : ∀ G : F59, ¬G.CrossAt 16 G.Rich) (e : ∀ G : F59, ¬G.CrossAt 16 G.Flat)
    (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (b : ∀ G : F59, ¬G.CrossAt 15 G.Flat)
    (t : ∀ G : F59, ¬G.TripleArrival) : Bound 4 58 := by
  have bad (G : F59) : False := by
    have high := G.firstThree (p G) (s G) (e G)
    have buf := G.bufferedFour (s G) (e G) (x G) (b G)
    rcases G.alternative18 pair with a|a|a
    · exact grid G a
    · exact t G (G.tripleArrival high buf a)
    exact a buf
  intro E V P g hp
  exact fromThreshold59 pair (fun G _ => bad G) (fun G _ => bad G) g hp
end Schur
