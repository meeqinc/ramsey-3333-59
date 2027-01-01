import MixedTables

/-! An overloaded centre. Retain fifteen neighbours in each of the
two colours. A discarded vertex is high in both colours and no mark
of either kind is lost. This will allow a single 15 by 15 enumeration. -/
namespace Schur.Join.Layer
open Sixteen TwoAcross F59
variable {G : F59} {c i k r a u b : Nat} {L : List Nat} {f : Nat → Nat}

structure Base (G : F59) (c i k r : Nat) : Prop where
  sides : G.Sides c i
  kp : k ∈ G.P
  ck : c ≠ k
  ik : i ≠ k
  left : Clean G.E (G.lowSet i) k
  right : Clean G.E (G.lowSet c) k
  rv : r ∈ G.V
  high : G.Meets r c
  high' : G.Meets r i

theorem Base.swap (p : Base G c i k r) : Base G i c k r :=
  ⟨p.sides.swap,p.kp,p.ik,p.ck,p.right,p.left,p.rv,p.high',p.high⟩

def Retains (G : F59) (c i r : Nat) (L : List Nat) : Prop :=
  L = G.N r c ∨ ∃ z ∈ G.N r c, G.Meets z c ∧ G.Meets z i ∧ L = (G.N r c).erase z

structure Frame (G : F59) (c i k r a : Nat) (L : List Nat) (f : Nat → Nat)
    : Prop extends Base G c i k r where
  chart : a = U ∨ a = T
  keep : Retains G c i r L
  len : L.length = 15
  nd : L.Nodup
  sub : L ⊆ G.N r c
  place : Placed G.E L i k a 15 f

theorem Base.take15 (p : Base G c i k r) :
    ∃ L, Retains G c i r L ∧ L.length = 15 ∧ L.Nodup ∧ L ⊆ G.N r c := by
  have eq : (G.N r c).length = G.d r c := (degree_list G.good c r p.rv).symm
  have g := G.good.neighbors p.rv c
  have nd : (G.N r c).Nodup := g.vertices
  by_cases e : G.d r c = 15
  · exact ⟨_,Or.inl rfl,eq.trans e,nd,List.Subset.refl _⟩
  have full : G.d r c = 16 := by
    have h : 15 ≤ G.d r c := p.high
    have := G.cap p.rv p.sides.ip
    omega
  have hi := p.sides.full r p.rv c p.sides.ip full
  have pick : ∃ z ∈ G.N r c, G.Meets z i := by
    apply Classical.byContradiction
    intro no
    have sub : G.N r c ⊆ G.lowSet i := by
      intro z hz
      have n : ¬G.Meets z i := fun h => no ⟨z,hz,h⟩
      exact G.inLowSet.mpr ⟨((nbr_mem G.good).mp hz).1,by unfold Meets at n;omega⟩
    have cl : Clean G.E (G.N r c) c :=
      DoubleHit.inStar G.good p.rv (fun _ h => ((nbr_mem G.good).mp h).1)
        (fun _ h => ⟨Ne.symm ((nbr_mem G.good).mp h).2.1,((nbr_mem G.good).mp h).2.2⟩)
    have lim := small G.good G.p p.sides.ip p.kp p.ck nd
      (fun _ h => ((nbr_mem G.good).mp h).1) cl (fun _ x _ y => p.left _ (sub x) _ (sub y))
    omega
  obtain ⟨z,hz,h⟩ := pick
  exact ⟨_,Or.inr ⟨z,hz,hi z hz,h,rfl⟩,by rw [List.length_erase_of_mem hz,eq,full],nd.erase z,
    fun _ h => List.mem_of_mem_erase h⟩

theorem Base.frame (p : Base G c i k r) : ∃ a L f, Frame G c i k r a L f := by
  obtain ⟨L,h,len,nd,sub⟩ := p.take15
  have good := Mixed.subset (G.good.neighbors p.rv c) nd sub
  obtain ⟨a,f,name,chart⟩ := chart15 good (by rw [List.length_erase_of_mem p.sides.ip,G.p])
    len ((List.mem_erase_of_ne (Ne.symm p.sides.ij)).mpr p.sides.jp)
      ((List.mem_erase_of_ne (Ne.symm p.ck)).mpr p.kp) p.ik
  exact ⟨a,L,f,p,name,h,len,nd,sub,chart⟩

theorem Frame.perm (p : Frame G c i k r a L f) : ((List.range 15).map f).Perm L := by
  apply (List.perm_ext_iff_of_nodup (labelsNodup p.place List.nodup_range
    (fun _ h => List.mem_range.mp h)) p.nd).mpr
  intro v
  rw [List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact p.place.member x (List.mem_range.mp h)
  intro h
  obtain ⟨x,t,e⟩ := p.place.covers v h
  exact ⟨x,List.mem_range.mpr t,e⟩

theorem Frame.volume (p : Frame G c i k r a L f) :
    total (List.range 15) (fun u => G.lowTag i (f u) + G.lowTag c (f u)) =
    deg G.E (G.lowSet i) c r + deg G.E (G.lowSet c) c r := by
  rw [← countLow G p.rv,← countLow G p.rv,← total_add]
  let w := fun x => G.lowTag i x + G.lowTag c x
  have e : total (List.range 15) (fun u => G.lowTag i (f u) + G.lowTag c (f u)) =
      total L w := by
    have t := (p.perm.map w).sum_nat
    simpa [total,w,Function.comp_def] using t
  rw [e]
  change total L w = total (G.N r c) w
  rcases p.keep with h|⟨z,hz,hc,hi,h⟩
  · rw [h]
  rw [h,total_erase hz]
  simp [w,lowTag,hi,hc]

end Schur.Join.Layer
