import TwoAcross
/-! A pair of exceptional vertices cannot meet every pair-neighbourhood.
This is purely combinatorial. The last applications take two finite
obstructions as explicit parameters. -/
namespace Schur
open TwoAcross

def PairAt (E : Edges) (V : List Nat) (i j x : Nat) : Prop :=
  15 ≤ deg E V i x ∧ 15 ≤ deg E V j x

def FifteenPairForbidden : Prop :=
  ∀ {E : Edges} {L P : List Nat}, Good E L P → P.length = 4 →
  ∀ r ∈ L, ∀ i ∈ P, ∀ j ∈ P, i ≠ j → deg E L i r = 15 → deg E L j r = 15 →
  (∀ x ∈ nbr E L r i, PairAt E L i j x) →
  (∀ y ∈ nbr E L r j, PairAt E L i j y) → False

section
variable {E : Edges} {V P : List Nat} {i j u v : Nat}

theorem twoHitBound (g : Good E V P) (hp : P.length = 4)
    (ip : i ∈ P) (jp : j ∈ P) (ij : i ≠ j) (uv : u ∈ V) (vv : v ∈ V) (vu : v ≠ u)
    (hit : ∀ x ∈ V, x ≠ u → x ≠ v → E v x ≠ i → E v x ≠ j → E u x = i ∨ E u x = j) :
    V.length ≤ 22 + deg E V i v + deg E V j v := by
  let L := V.erase u
  have sub : ∀ z ∈ L, z ∈ V := fun _ h => List.mem_of_mem_erase h
  have q : Good E L P := ⟨g.vertices.erase u,g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  have vl : v ∈ L := (List.mem_erase_of_ne vu).mpr vv
  have smaller (c : Nat) : deg E L c v ≤ deg E V c v := by
    rw [degree_list q c v vl,degree_list g c v vv]
    have h : (V.erase u).Sublist V := List.erase_sublist
    exact (List.Sublist.filter _ (h.erase v)).length_le
  have jt : j ∈ P.erase i := (List.mem_erase_of_ne (Ne.symm ij)).mpr jp
  have low : ∀ k ∈ (P.erase i).erase j, deg E L k v ≤ 10 := by
    intro k kt
    have kj : k ≠ j := fun e => (g.colors.erase i).not_mem_erase (e ▸ kt)
    have kz := List.mem_of_mem_erase kt
    have ki : k ≠ i := fun e => g.colors.not_mem_erase (e ▸ kz)
    have kp := List.mem_of_mem_erase kz
    let X := nbr E L v k
    have smallX : Good E X (P.erase k) := q.neighbors vl k
    have old : ∀ x ∈ X, x ∈ V := fun x hx => sub x ((nbr_mem q).mp hx).1
    have out : ∀ x ∈ X, x ≠ u := by
      intro x hx h
      exact g.vertices.not_mem_erase (h ▸ ((nbr_mem q).mp hx).1)
    have use : ∀ x ∈ X, E u x ∈ [i,j] := by
      intro x hx
      obtain ⟨_,ne,e⟩ := (nbr_mem q).mp hx
      have a := hit x (old x hx) (out x hx) ne (e ▸ ki) (e ▸ kj)
      simpa using a
    have part : ∀ t ∈ [i,j], (fiber (E u) t X).length ≤ 5 := by
      intro t ht
      have tp : t ∈ P := by
        rcases (show t = i ∨ t = j by simpa using ht) with rfl | rfl
        · exact ip
        · exact jp
      have kt' : k ≠ t := by
        rcases (show t = i ∨ t = j by simpa using ht) with rfl | rfl
        · exact ki
        · exact kj
      apply small g hp kp tp kt' (List.Pairwise.filter _ smallX.vertices)
        (fun a ha => old a (inFiber.mp ha).1)
      · intro a ha b hb ab h
        have acc := smallX.uses a (inFiber.mp ha).1 b (inFiber.mp hb).1 ab
        rw [h] at acc
        exact g.colors.not_mem_erase acc
      · intro a ha b hb ab
        obtain ⟨ax,ea⟩ := inFiber.mp ha
        obtain ⟨bx,eb⟩ := inFiber.mp hb
        have h := g.triangle u uv a (old a ax) b (old b bx)
          (Ne.symm (out a ax)) (Ne.symm (out b bx)) ab (ea.trans eb.symm)
        rw [ea] at h
        exact h
    have t := countColors use part
    rw [degree_list q k v vl]
    exact t
  have z := total_le (f:=fun k => deg E L k v) (g:=fun _ => 10) low
  rw [total_const,List.length_erase_of_mem jt,List.length_erase_of_mem ip,hp] at z
  have w := sum_degrees q v vl
  rw [total_erase ip,total_erase jt] at w
  have l : L.length = V.length - 1 := List.length_erase_of_mem uv
  have := smaller i
  have := smaller j
  omega

theorem pairLocal (h : HighPairForbidden) (f : FifteenPairForbidden)
    (g : Good E V P) (hp : P.length = 4) (ip : i ∈ P) (jp : j ∈ P) (ij : i ≠ j)
    (vv : v ∈ V) (both : PairAt E V i j v)
    (a : ∀ x ∈ nbr E V v i, PairAt E V i j x)
    (b : ∀ x ∈ nbr E V v j, PairAt E V i j x) : False := by
  rcases both with ⟨hi,hj⟩
  by_cases fi : deg E V i v = 16
  · exact h g hp v vv i ip j jp ij fi hj a b
  by_cases fj : deg E V j v = 16
  · exact h g hp v vv j jp i ip (Ne.symm ij) fj hi
      (fun x hx => (b x hx).symm) (fun x hx => (a x hx).symm)
  have := deg_le16 g hp ip vv
  have := deg_le16 g hp jp vv
  exact f g hp v vv i ip j jp ij (by omega) (by omega) a b

theorem fewExceptions (h : HighPairForbidden) (f : FifteenPairForbidden)
    (g : Good E V P) (hp : P.length = 4) (ip : i ∈ P) (jp : j ∈ P) (ij : i ≠ j)
    (uv : u ∈ V) (vv : v ∈ V) (vu : v ≠ u)
    (all : ∀ x ∈ V, x ≠ u → x ≠ v → PairAt E V i j x) :
    V.length ≤ 52 := by
  have hit : ∀ x ∈ V, x ≠ u → x ≠ v → E v x ≠ i → E v x ≠ j → E u x = i ∨ E u x = j := by
    intro x xv xu xv' vi vj
    by_cases ui : E u x = i
    · exact Or.inl ui
    by_cases uj : E u x = j
    · exact Or.inr uj
    have good (c : Nat) (uc : E u x ≠ c) (vc : E v x ≠ c) :
        ∀ y ∈ nbr E V x c, PairAt E V i j y := by
      intro y hy
      obtain ⟨yv,_,e⟩ := (nbr_mem g).mp hy
      apply all y yv
      · rintro rfl
        exact uc ((g.symm y yv x xv).trans e)
      · rintro rfl
        exact vc ((g.symm y yv x xv).trans e)
    exact False.elim (pairLocal h f g hp ip jp ij xv (all x xv xu xv') (good i ui vi) (good j uj vj))
  have step' (w : Nat) (wv : w ∈ V)
      (bound : V.length ≤ 22 + deg E V i w + deg E V j w) (bad : ¬ PairAt E V i j w) :
      V.length ≤ 52 := by
    have := deg_le16 g hp ip wv
    have := deg_le16 g hp jp wv
    unfold PairAt at bad
    omega
  by_cases miss : PairAt E V i j v
  · by_cases more : PairAt E V i j u
    · have every : ∀ x ∈ V, PairAt E V i j x := by
        intro x hx
        by_cases z : x=u
        · exact z ▸ more
        by_cases y : x=v
        · exact y ▸ miss
        exact all x hx z y
      exact False.elim (pairLocal h f g hp ip jp ij vv miss
        (fun x hx => every x ((nbr_mem g).mp hx).1)
        (fun x hx => every x ((nbr_mem g).mp hx).1))
    apply step' u uv _ more
    apply twoHitBound g hp ip jp ij vv uv (Ne.symm vu)
    intro x hx xv xu ui uj
    by_cases vi : E v x = i
    · exact Or.inl vi
    by_cases vj : E v x = j
    · exact Or.inr vj
    exact False.elim ((hit x hx xu xv vi vj).elim ui uj)
  exact step' v vv (twoHitBound g hp ip jp ij uv vv vu hit) miss

end

theorem allFifteenOff (f : FifteenPairForbidden) (G : Four) : G.NoF := by
  intro k kp all
  obtain ⟨i,ip,ik⟩ := G.other kp
  have mk : i ∈ G.P.erase k := (List.mem_erase_of_ne ik).mpr ip
  have len : ((G.P.erase k).erase i).length = 2 := by
    rw [List.length_erase_of_mem mk,List.length_erase_of_mem kp,G.p]
  obtain ⟨j,jt⟩ := List.length_pos_iff_exists_mem.mp (show 0 < ((G.P.erase k).erase i).length by omega)
  have ji : j ≠ i := fun e => (G.good.colors.erase k).not_mem_erase (e ▸ jt)
  have t := List.mem_of_mem_erase jt
  have jk : j ≠ k := fun e => G.good.colors.not_mem_erase (e ▸ t)
  have jp := List.mem_of_mem_erase t
  have e (x) (hx : x ∈ G.V) : PairAt G.E G.V i j x :=
    ⟨Nat.le_of_eq (all x hx i ip ik).symm,Nat.le_of_eq (all x hx j jp jk).symm⟩
  obtain ⟨v,vv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < G.V.length by rw [G.n]; decide)
  exact f G.good G.p v vv i ip j jp (Ne.symm ji) (all v vv i ip ik) (all v vv j jp jk)
    (fun x hx => e x (G.m hx).1) (fun x hx => e x (G.m hx).1)

theorem pairsAndCuts (h : HighPairForbidden) (f : FifteenPairForbidden)
    (a : ∀ G : Four, G.NoCrossFull) (b : ∀ G : Four, G.NoCrossFlat) : Bound 4 59 :=
  threshold60 h a b (allFifteenOff f)
end Schur
