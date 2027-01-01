import LocalAgreement
import PairCover
/-! A common high colour. Marked vertices have two additional high
colours and form an independent set in the common colour. When a marked
vertex sees a whole single class in the common colour, the other two
single classes together have at most 15 vertices. -/
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v : Nat}

theorem chosenTriple (G : F59) (cp : c ∈ G.P) (ip : i ∈ G.P) (ic : i ≠ c) :
    ∃ j k, G.Triple c i j k := by
  obtain ⟨a,b,d,t⟩ := G.takeThree cp
  rcases t.covers i ip with e|e|e|e
  · exact (ic e).elim
  · exact ⟨b,d,e.symm ▸ t⟩
  · exact ⟨d,a,e.symm ▸ t.rotate⟩
  exact ⟨a,b,e.symm ▸ t.rotate.rotate⟩

theorem ofMarked (G : F59) (vv : v ∈ G.V) (m : MarkAt G.E G.V G.P v c) :
    v ∈ G.moreList c := by
  obtain ⟨i,ip,j,jp,ci,cj,ij,hi,hj⟩ := m
  apply G.inMore.mpr
  refine ⟨vv,?_⟩
  have h := (List.mem_erase_of_ne (Ne.symm ci)).mpr ip
  have z := (List.mem_erase_of_ne (Ne.symm ij)).mpr
    ((List.mem_erase_of_ne (Ne.symm cj)).mpr jp)
  have ai : G.flag v i = 1 := ite_eq_left hi
  have aj : G.flag v j = 1 := ite_eq_left hj
  unfold score
  rw [total_erase h,total_erase z,ai,aj]
  omega

theorem Triple.asMarked (t : G.Triple c i j k) (mv : v ∈ G.moreList c) :
    MarkAt G.E G.V G.P v c := by
  have h := (G.inMore.mp mv).2
  rw [t.scores] at h
  have ip := List.mem_of_mem_erase t.ip
  have jp := List.mem_of_mem_erase t.jp
  have kp := List.mem_of_mem_erase t.kp
  unfold flag at h
  by_cases a : 15 ≤ G.d v i
  · by_cases b : 15 ≤ G.d v j
    · exact ⟨i,ip,j,jp,t.ci,t.rotate.ci,t.ij,a,b⟩
    refine ⟨i,ip,k,kp,t.ci,t.rotate.rotate.ci,t.ik,a,?_⟩
    by_cases z : 15 ≤ G.d v k
    · exact z
    simp [a,b,z] at h
  have b : 15 ≤ G.d v j := by
    by_cases b : 15 ≤ G.d v j
    · exact b
    simp only [a,b,ite_false] at h
    split at h <;> omega
  refine ⟨j,jp,k,kp,t.rotate.ci,t.rotate.rotate.ci,t.jk,b,?_⟩
  by_cases z : 15 ≤ G.d v k
  · exact z
  simp [a,b,z] at h

theorem Triple.distinct (t : G.Triple c i j k) {u v}
    (a : u ∈ G.singleList c i) (b : v ∈ G.singleList c j) : u ≠ v := by
  intro e
  subst v
  have := (t.singleStatus a).2.1
  have := (t.rotate.singleStatus b).1
  omega

theorem Triple.moreInside (t : G.Triple c i j k) (nm : NoMark 59 16) (buf : G.Buffered)
    (hi : G.Common c) (v) (mv : v ∈ G.moreList c) :
    15 ≤ deg G.E (G.exList c) c v ∧ deg G.E (G.moreList c) c v = 0 := by
  have vv := (G.inMore.mp mv).1
  have a := t.asMarked mv
  have o := G.markAvoidsSolo nm t.cp hi vv a
  have sep := G.markSeparated nm buf t.cp hi vv a
  constructor
  · rw [← G.touchEx vv]
    have h := total_eq (L:=G.N v c) (f:=G.exc c) (g:=fun _ => 1)
      (fun y hy => G.oneExc t.cp ((nbr_mem G.good).mp hy).1 (o y hy))
    have z : 15 ≤ G.d v c := hi v vv
    rw [h,total_const,Nat.mul_one]
    exact Nat.le_trans z (Nat.le_of_eq (degree_list G.good c v vv))
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx,ne,h⟩ := deg_pos (Nat.pos_of_ne_zero bad)
  exact sep x ((nbr_mem G.good).mpr ⟨(G.inMore.mp hx).1,Ne.symm ne,h⟩) (t.asMarked hx)

theorem intoIndependent {E : Edges} {V P A : List Nat} {u : Nat}
    (g : Good E V P) (p : P.length = 4) (cp : c ∈ P) (kp : k ∈ P) (ck : c ≠ k)
    (ad : A.Nodup) (av : A ⊆ V) (cl : Clean E A c) (uv : u ∈ V)
    (lim : ∀ x ∈ A, u ≠ x ∧ (E u x = c ∨ E u x = k)) :
    A.length ≤ deg E A c u + 5 := by
  let B := hit E k u A
  have ba : B ⊆ A := List.filter_sublist.subset
  have bv := ba.trans av
  have bc : Clean E B c := fun x hx y hy => cl x (ba hx) y (ba hy)
  have bk := inStar (i:=k) g uv bv (fun x hx => (mem_hit.mp hx).2)
  have h := small g p cp kp ck (List.filter_sublist.nodup ad) bv bc bk
  have eq : total A (fun _ => 1) = deg E A c u + deg E A k u := by
    unfold deg
    rw [← total_add]
    apply total_eq
    intro x hx
    obtain ⟨ne,t⟩ := lim x hx
    rcases t with a|b
    · simp [bit,ne,a,ck]
    simp [bit,ne,b,Ne.symm ck]
  change (hit E k u A).length ≤ 5 at h
  rw [hit_len] at h
  rw [total_const,Nat.mul_one] at eq
  omega

theorem independentExcess {E : Edges} {V P A U : List Nat} {d : Nat}
    (g : Good E V P) (p : P.length = 4) (cp : c ∈ P) (dv : d ∈ V)
    (un : U.Nodup) (uv : U ⊆ V) (av : A ⊆ V)
    (big : 15 ≤ A.length) (out : d ∉ U) (miss : ∀ u ∈ U, E d u ≠ c)
    (lower : ∀ u ∈ U, A.length ≤ deg E A c u + 5) :
    U.length ≤ 15 := by
  have cl : Clean E U c := by
    intro u hu w hw ne e
    have h : deg E A c u + deg E A c w ≤ total A (fun _ => 1) := by
      unfold deg
      rw [← total_add]
      apply total_le
      intro x hx
      unfold bit
      split
      · next a =>
        split
        · next b =>
          exact (g.triangle u (uv hu) w (uv hw) x (av hx) ne a.1 b.1
            (e.trans a.2.symm) (b.2.trans e.symm)).elim
        decide
      split <;> decide
    rw [total_const] at h
    have := lower u hu
    have := lower w hw
    omega
  have nd := List.nodup_cons.mpr ⟨out,un⟩
  have sub : d :: U ⊆ V := fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ dv) (fun b => uv b)
  have m := three (trim g nd (fun _ h => sub h) (plusOneClean g dv uv cl miss))
    (by rw [List.length_erase_of_mem cp,p])
  rw [List.length_cons] at m
  omega

theorem Triple.blocks (t : G.Triple c i j k) (buf : G.Buffered)
    (hi : G.Common c) (vv : v ∈ G.V) (mv : v ∈ G.moreList c)
    (cone : ∀ x, x ∈ G.N v c ↔ x ∈ G.singleList c i) :
    (G.singleList c j).length + (G.singleList c k).length ≤ 15 ∧
    (G.singleList c j).length * ((G.singleList c i).length - 5) ≤
      total (G.singleList c j) (deg G.E (G.singleList c i) c) ∧
    (G.singleList c k).length * ((G.singleList c i).length - 5) ≤
      total (G.singleList c k) (deg G.E (G.singleList c i) c) := by
  let U := G.singleList c j ++ G.singleList c k
  have sv (a) : G.singleList c a ⊆ G.V := List.filter_sublist.subset
  have snd (a) : (G.singleList c a).Nodup := List.filter_sublist.nodup G.good.vertices
  have uv : U ⊆ G.V := fun _ h => (List.mem_append.mp h).elim (fun r => sv j r) (fun r => sv k r)
  have ud : U.Nodup := List.nodup_append.mpr
    ⟨snd j,snd k,fun _ a _ b => t.rotate.distinct a b⟩
  have vc : v ∉ U := by
    intro h
    have z := (G.inMore.mp mv).2
    rcases List.mem_append.mp h with a|a <;> have := (G.inSingle.mp a).2.1 <;> omega
  have miss (u) (hu : u ∈ U) : G.E v u ≠ c := by
    intro e
    have n : u ∈ G.N v c := (nbr_mem G.good).mpr ⟨uv hu,fun q => vc (q ▸ hu),e⟩
    have a := (cone u).mp n
    rcases List.mem_append.mp hu with b|b
    · exact t.distinct a b rfl
    exact t.rotate.rotate.distinct b a rfl
  have cl : Clean G.E (G.singleList c i) c :=
    inStar G.good vv (sv i) (fun x hx =>
      let h := (nbr_mem G.good).mp ((cone x).mpr hx)
      ⟨Ne.symm h.2.1,h.2.2⟩)
  have l (u) (hu : u ∈ U) :
      (G.singleList c i).length ≤ deg G.E (G.singleList c i) c u + 5 := by
    rcases List.mem_append.mp hu with a|a
    · exact intoIndependent G.good G.p t.cp (List.mem_of_mem_erase t.kp)
        t.rotate.rotate.ci (snd i) (sv i) cl (sv j a)
        ((t.singleLinks buf hi).flip G.good (sv i) (sv j) u a)
    exact intoIndependent G.good G.p t.cp (List.mem_of_mem_erase t.jp)
      t.rotate.ci (snd i) (sv i) cl (sv k a) (t.rotate.rotate.singleLinks buf hi u a)
  have big : 15 ≤ (G.singleList c i).length := by
    have a : (G.N v c).Nodup := (G.good.neighbors vv c).vertices
    exact Nat.le_trans (hi v vv) (Nat.le_trans (Nat.le_of_eq (degree_list G.good c v vv))
      (a.length_le_of_subset (fun x hx => (cone x).mp hx)))
  refine ⟨?_,?_,?_⟩
  · rw [← List.length_append]
    exact independentExcess G.good G.p t.cp vv ud uv (sv i) big vc miss l
  · rw [← total_const]
    apply total_le
    intro u hu
    have := l u (List.mem_append.mpr (Or.inl hu))
    omega
  rw [← total_const]
  apply total_le
  intro u hu
  have := l u (List.mem_append.mpr (Or.inr hu))
  omega

theorem Triple.noCone (t : G.Triple c i j k) (nm : NoMark 59 16) (buf : G.Buffered)
    (hi : G.Common c) (no : ¬G.LocalRows) (vv : v ∈ G.V) (mv : v ∈ G.moreList c)
    (cone : ∀ x, x ∈ G.N v c ↔ x ∈ G.singleList c i) : False := by
  have av : G.singleList c i ⊆ G.V := List.filter_sublist.subset
  have bv : G.singleList c j ⊆ G.V := List.filter_sublist.subset
  have cv : G.singleList c k ⊆ G.V := List.filter_sublist.subset
  have dv : G.moreList c ⊆ G.V := List.filter_sublist.subset
  have nd : (G.singleList c i).Nodup := List.filter_sublist.nodup G.good.vertices
  have sn : (G.N v c).Nodup := (G.good.neighbors vv c).vertices
  have len : (G.singleList c i).length = G.d v c := by
    refine Eq.trans ?_ (degree_list G.good c v vv).symm
    exact Nat.le_antisymm (nd.length_le_of_subset (fun x hx => (cone x).mpr hx))
      (sn.length_le_of_subset (fun x hx => (cone x).mp hx))
  have up := G.exUpper t.cp (by
    rintro ⟨r,rv,s,small⟩
    have := G.noFewNearby no t.cp hi rv s
    omega)
  have ne := List.length_pos_iff_exists_mem.mpr ⟨v,mv⟩
  obtain ⟨bound,bj,bk⟩ := t.blocks buf hi vv mv cone
  have d : 15 * (G.moreList c).length ≤ total (G.moreList c) (deg G.E (G.exList c) c) := by
    rw [Nat.mul_comm,← total_const]
    exact total_le (fun x hx => (t.moreInside nm buf hi x hx).1)
  have z : total (G.moreList c) (deg G.E (G.moreList c) c) = 0 := by
    have a := total_eq (L:=G.moreList c) (f:=deg G.E (G.moreList c) c) (g:=fun _ => 0)
      (fun x hx => (t.moreInside nm buf hi x hx).2)
    simpa using a
  rw [t.splitSum,t.expand av,t.expand bv,t.expand cv,t.expand dv] at up
  rw [cross_sum G.good av bv,cross_sum G.good av cv,
      cross_sum G.good av dv,cross_sum G.good bv dv,cross_sum G.good cv dv] at up
  rw [t.expand dv,cross_sum G.good av dv,cross_sum G.good bv dv,cross_sum G.good cv dv] at d
  have s := t.splitSize
  have lower : 15 ≤ G.d v c := hi v vv
  have upper := G.cap vv t.cp
  rcases (show (G.singleList c i).length=15 ∨ (G.singleList c i).length=16 by omega) with h|h
  · rw [h,show 15-5=10 by decide] at bj bk
    omega
  rw [h,show 16-5=11 by decide] at bj bk
  omega

/-- A marked vertex can only see a single class for an additional
colour that is high at the vertex itself. -/
theorem markShares (G : F59) (nm : NoMark 59 16) (buf : G.Buffered)
    (cp : c ∈ G.P) (hi : G.Common c) (no : ¬G.LocalRows)
    (vv : v ∈ G.V) (mv : MarkAt G.E G.V G.P v c) :
    ∃ i ∈ G.P, i ≠ c ∧ G.Meets v i ∧ ∀ x ∈ G.N v c, G.Meets x i := by
  obtain ⟨i,ip,ic,all⟩ := G.uniformOther buf cp vv (hi v vv)
    (G.markAvoidsSolo nm cp hi vv mv)
  refine ⟨i,ip,ic,?_,all⟩
  apply Classical.byContradiction
  intro low
  obtain ⟨j,k,t⟩ := G.chosenTriple cp ip ic
  have md := G.ofMarked vv mv
  have vi : G.flag v i = 0 := ite_eq_right low
  apply t.noCone nm buf hi no vv md
  intro x
  constructor
  · intro hx
    have xv := ((nbr_mem G.good).mp hx).1
    have xi := all x hx
    have f : G.flag x i = 1 := ite_eq_left xi
    have s := G.scoreHigh t.ip xi
    have b : ¬2 ≤ G.score (G.P.erase c) x :=
      fun h => G.markSeparated nm buf cp hi vv mv x hx (t.asMarked (G.inMore.mpr ⟨xv,h⟩))
    exact G.inSingle.mpr ⟨xv,by omega,f⟩
  intro hx
  have xv := (G.inSingle.mp hx).1
  have ne : v ≠ x := by
    have a := (t.singleStatus hx).1
    intro w
    subst x
    omega
  have q := (G.inMore.mp md).2
  rw [t.scores] at q
  have bj := G.flagCap v j
  have bk := G.flagCap v k
  obtain ⟨a,b,d⟩ := t.singleStatus hx
  have same {l} (e : G.E v x = l) := G.matchFlag buf cp hi (G.moreSub c md)
    (G.singleSub c i hx) ne e
  refine (nbr_mem G.good).mpr ⟨xv,Ne.symm ne,?_⟩
  rcases t.covers _ (G.good.uses v vv x xv ne) with e|e|e|e
  · exact e
  · have := same e; omega
  · have := same e; omega
  have := same e; omega

end Schur.F59

namespace Schur

/-- A local obstruction with no hypothesis on the degree in the
second colour on the second side. -/
def OneSideForbidden : Prop :=
  ∀ {E : Edges} {V P : List Nat}, Good E V P → P.length = 4 →
  ∀ r ∈ V, ∀ c ∈ P, ∀ i ∈ P, c ≠ i → 15 ≤ deg E V c r → 15 ≤ deg E V i r →
  (∀ x ∈ nbr E V r c, PairAt E V c i x) →
  (∀ y ∈ nbr E V r i, 15 ≤ deg E V c y) → False

theorem OneSideForbidden.large (side : OneSideForbidden) : HighPairForbidden := by
  intro E V P g p r rv c cp i ip ci a b x y
  exact side g p r rv c cp i ip ci (by omega) b x (fun z hz => (y z hz).1)

theorem OneSideForbidden.fifteen (side : OneSideForbidden) : FifteenPairForbidden := by
  intro E V P g p r rv c cp i ip ci a b x y
  exact side g p r rv c cp i ip ci (by omega) (by omega) x (fun z hz => (y z hz).1)

theorem F59.commonNoMark (G : F59) (nm : NoMark 59 16) (buf : G.Buffered)
    {c : Nat} (cp : c ∈ G.P) (hi : G.Common c) (no : ¬G.LocalRows)
    (side : OneSideForbidden) : ∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c := by
  intro v vv mv
  obtain ⟨i,ip,ic,h,all⟩ := G.markShares nm buf cp hi no vv mv
  exact side G.good G.p v vv c cp i ip (Ne.symm ic) (hi v vv) h
    (fun x hx => ⟨hi x ((nbr_mem G.good).mp hx).1,all x hx⟩)
    (fun y hy => hi y ((nbr_mem G.good).mp hy).1)
end Schur
