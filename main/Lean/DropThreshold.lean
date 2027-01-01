import DropOne
import ClanTools

/-! At a 15-star remove a vertex adjacent to its neighbour in the
star colour. At a 16-star remove a vertex in a specified internal
colour. The choices may depend on the edge and the colour. -/
namespace Schur.Four
variable (G : Four) {s r c : Nat}

theorem fromFifteen (all : ∀ H : F59, H.Reply) (sv : s∈G.V) (cp : c∈G.P)
    (sc : G.d s c=15) (rn : r∈G.N s c) (le : G.d r c≤15) :
    G.d r c=15 ∧ ∃ j∈G.P.erase c, G.d r j≤14 ∧ 5 ≤ deg G.E (G.N s c) j r := by
  obtain ⟨rv,rs,_⟩ := G.m rn
  have rem : 0 < ((G.N r c).erase s).length := by
    rw [List.length_erase_of_mem (G.rev sv rn),G.size rv]
    have b := lowerDeg G.good G.p rv cp
    rw [G.n] at b
    unfold d
    omega
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp rem
  have yn := List.mem_of_mem_erase hy
  obtain ⟨yv,yr,col⟩ := G.m yn
  have sy : s≠y := by intro e;subst y;exact (G.nd rv c).not_mem_erase hy
  have notC : G.E s y ≠ c := by
    have u := (G.m (G.rev sv rn)).2.2
    have v := G.good.triangle r rv s sv y yv rs (Ne.symm yr) sy (u.trans col.symm)
    exact fun h => v (h.trans u.symm)
  let H := G.minus yv
  have a : H.d s c=15 := (G.sameDeg yv notC).trans sc
  have d1 : G.d r c = 1+H.d r c := G.fallDeg yv (Ne.symm yr) col
  have e : r∈H.N s c := G.keptEdge yv rn (Ne.symm yr)
  obtain ⟨m,j,jp,lo,f⟩ := all H _ (G.kept yv sv sy) _ cp a _ e (by omega)
  have ne : j ≠ c := fun h => G.good.colors.not_mem_erase (h ▸ jp)
  have h : H.d r j = G.d r j := G.sameDeg yv (fun t => ne (t.symm.trans col))
  have sub : H.N s c ⊆ G.N s c := by
    intro t ht
    obtain ⟨b,y0,u⟩ := (nbr_mem H.good).mp ht
    exact (nbr_mem G.good).mpr ⟨List.mem_of_mem_erase b,y0,u⟩
  have nd : (H.N s c).Nodup := (H.good.neighbors (G.kept yv sv sy) c).vertices
  exact ⟨by omega,j,jp,by omega,Nat.le_trans (Nat.le_of_eq f.symm)
    (Clan.restrictDeg nd sub j r)⟩

theorem secondLow (all : ∀ H : F59, H.Reply) (sv : s∈G.V) (cp : c∈G.P)
    (sc : G.d s c=16) (rn : r∈G.N s c) (low : G.d r c≤14)
    {k} (kp : k∈G.P.erase c) : ∃ i∈G.P.erase c, i≠k ∧ G.d r i≤14 := by
  have g : Good G.E (G.N s c) (G.P.erase c) := G.good.neighbors sv c
  have b := Charge.threeDegree g (by rw [List.length_erase_of_mem cp,G.p]) kp rn
  rw [G.size sv,sc] at b
  have pos : 0 < (nbr G.E (G.N s c) r k).length :=
    Nat.lt_of_lt_of_eq (by omega : 0 < deg G.E (G.N s c) k r) (degree_list g k r rn)
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨yn,yr,col⟩ := (nbr_mem g).mp hy
  obtain ⟨yv,ys,sy⟩ := G.m yn
  let H := G.minus yv
  have hc : H.d s c = 15 := by
    have z : G.d s c=1+H.d s c := G.fallDeg yv (Ne.symm ys) sy
    omega
  have hl : H.d r c ≤ 14 := by
    have z : G.d r c = bit G.E c r y + H.d r c := G.degMinus yv r c
    omega
  obtain ⟨_,i,ip,l,f⟩ := all H s (G.kept yv sv (Ne.symm ys)) c cp hc r
    (G.keptEdge yv rn (Ne.symm yr)) hl
  have ik : i≠k := by
    intro q;subst i
    have z := G.cutPart yv sv yn r k
    rw [show bit G.E k r y=1 by simp [bit,Ne.symm yr,col]] at z
    change (G.minus yv).part s c r k=5 at f
    omega
  have q : H.d r i = G.d r i := G.sameDeg yv (fun t => ik (t.symm.trans col))
  exact ⟨i,ip,ik,by omega⟩

theorem thresholdOfReply (all : ∀ H : F59, H.Reply) : G.NoCross := by
  intro c cp s sv hs r rn
  by_cases rc : 15 ≤ G.d r c
  · exact rc
  have low : G.d r c≤14 := by omega
  have sc : G.d s c = 16 := by
    have cap := G.cap sv cp
    have bad : G.d s c ≠ 15 := fun e => rc (Nat.le_of_eq (G.fromFifteen all sv cp e rn (by omega)).1.symm)
    unfold d at *
    omega
  obtain ⟨k,kp,kc⟩ := G.other cp
  obtain ⟨i,ip,_,loi⟩ := G.secondLow all sv cp sc rn low ((List.mem_erase_of_ne kc).mpr kp)
  obtain ⟨j,jp,ji,loj⟩ := G.secondLow all sv cp sc rn low ip
  have t := (List.mem_erase_of_ne ji).mpr jp
  have rv := (G.m rn).1
  have sum := sum_degrees G.good r rv
  rw [G.n,total_erase cp,total_erase ip,total_erase t] at sum
  let L := ((G.P.erase c).erase i).erase j
  have fin : total L (fun x => G.d r x) ≤ total L (fun _ => 16) :=
    total_le fun _ z => G.cap rv (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase z)))
  unfold L at fin
  rw [total_const,List.length_erase_of_mem t,List.length_erase_of_mem ip,
    List.length_erase_of_mem cp,G.p] at fin
  unfold d at *
  omega

end Schur.Four
