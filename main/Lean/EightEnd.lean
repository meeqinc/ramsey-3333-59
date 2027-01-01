import EightTwo
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y z p q : Nat} {L : List Nat}

theorem oneColourTwo (g : Good G.E G.V G.P) (nd : L.Nodup) (lv : L ⊆ G.V)
    (h : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.E x y = k) : L.length ≤ 2 := by
  apply Nat.le_of_not_gt
  intro b
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < L.length)
  obtain ⟨x,hx,y,hy,ne⟩ := takeTwo (nd.erase v) (by rw [List.length_erase_of_mem hv];omega)
  have xiv := List.mem_of_mem_erase hx
  have yiv := List.mem_of_mem_erase hy
  have u : v ≠ x := fun e => nd.not_mem_erase (e.symm ▸ hx)
  have r : v ≠ y := fun e => nd.not_mem_erase (e.symm ▸ hy)
  exact g.triangle v (lv hv) x (lv xiv) y (lv yiv) u r ne
    ((h v hv x xiv u).trans (h v hv y yiv r).symm)
    ((h x xiv y yiv ne).trans (h v hv x xiv u).symm)

namespace Eight
structure Last (G : F59) (c i j k : Nat) : Prop extends G.Eight c where
  t : G.Triple c i j k
  aim : G.serves c i
  ext : G.singleList c j ≠ []
  empty : G.singleList c k = []

namespace Last

theorem unused (n : Last G c i j k) : ¬G.serves c j :=
  n.onlyFirst n.t n.aim n.empty
theorem allA (n : Last G c i j k) (h : v ∈ G.singleList c j) :
    G.N v c ⊆ G.singleList c i := n.entire n.t n.aim n.unused h
theorem otherEdge (n : Last G c i j k) (h : v ∈ G.singleList c j)
    (u : w ∈ G.singleList c j) (d : v ≠ w) : G.E v w = k := by
  have t := n.t
  have vv := G.singleV c j h
  have wv := G.singleV c j u
  by_cases e : G.E v w = c
  · exact (t.distinct (n.allA h ((nbr_mem G.good).mpr ⟨wv,Ne.symm d,e⟩)) u rfl).elim
  have pos : G.E v w ∈ G.P.erase c := (List.mem_erase_of_ne e).mpr (G.good.uses v vv w wv d)
  have a := n.witnessesToward pos vv wv d rfl
  obtain ⟨x,hx,_,ex⟩ := deg_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) a)
  have l := (t.singleLinks n.buf n.hi).flip G.good (G.singleV c i) (G.singleV c j)
  have b := (l v h x (n.allA u hx)).2
  rw [ex] at b
  exact b.resolve_left e

theorem tiny (n : Last G c i j k) : (G.singleList c j).length ≤ 2 :=
  oneColourTwo (k:=k) G.good (G.singleN c j) (G.singleV c j) (fun _ h _ u => n.otherEdge h u)

theorem totalLimit (n : Last G c i j k) :
    (G.soloSet c).length * 8 + total (G.singleList c i) (deg G.E (G.singleList c i) c) ≤
      (G.singleList c i).length * 14 := by
  have b := n.flow n.t n.empty
  have e := total_eq (L:=G.singleList c j) (f:=deg G.E (G.soloSet c) c) (g:=fun _ => 0)
    (fun _ h => n.notSent n.t.rotate n.unused h)
  have a := total_le (L:=G.singleList c i)
    (f:=fun x => deg G.E (G.soloSet c) c x + deg G.E (G.singleList c i) c x)
    (g:=fun _ => 14) (fun _ h => n.localCap n.t h)
  rw [e,total_const,Nat.mul_zero] at b
  rw [total_add,total_const] at a
  omega

theorem large (n : Last G c i j k) : 21 ≤ (G.singleList c i).length := by
  have a := n.totalLimit
  have b := n.sizes n.t n.empty
  have d := n.tiny
  omega

theorem leaves (n : Last G c i j k) (a : v ∈ G.singleList c i) :
    0 < deg G.E (G.singleList c j) c v := by
  have all : G.d v c = deg G.E (G.soloSet c) c v + deg G.E (G.singleList c i) c v +
      deg G.E (G.singleList c j) c v + deg G.E (G.singleList c k) c v := n.parts n.t (bit G.E c v)
  rw [n.empty,show deg G.E [] c v = 0 from rfl] at all
  have cap := n.localCap n.t a
  have hi : 15 ≤ G.d v c := n.hi v (G.singleV c i a)
  omega

theorem soleOther (n : Last G c i j k) (h : v ∈ G.singleList c j)
    (a : x ∈ G.singleList c i) (e : G.E v x = k) :
    ∃ u ∈ (G.singleList c j).erase v, x ≠ u ∧ G.E x u = c := by
  obtain ⟨u,hu,ne,d⟩ := deg_pos (n.leaves a)
  have q : u ≠ v := by
    intro eq
    subst u
    exact n.t.rotate.rotate.ci (d.symm.trans
      ((G.good.symm x (G.singleV c i a) v (G.singleV c j h)).trans e))
  exact ⟨u,(List.mem_erase_of_ne q).mpr hu,ne,d⟩

theorem misses (n : Last G c i j k) (h : v ∈ G.singleList c j) :
    Clean G.E (hit G.E k v (G.singleList c i)) c := by
  intro x hx y hy ne e
  obtain ⟨ax,_,ex⟩ := mem_hit.mp hx
  obtain ⟨ay,_,ey⟩ := mem_hit.mp hy
  obtain ⟨u,hu,xu,eu⟩ := n.soleOther h ax ex
  obtain ⟨w,hw,yw,ew⟩ := n.soleOther h ay ey
  have l : ((G.singleList c j).erase v).length ≤ 1 := by
    have t := n.tiny
    rw [List.length_erase_of_mem h];omega
  have eq : u = w := by
    apply Classical.byContradiction
    intro d
    have pos : 0 < (((G.singleList c j).erase v).erase u).length := List.length_pos_iff_exists_mem.mpr
      ⟨w,(List.mem_erase_of_ne (Ne.symm d)).mpr hw⟩
    rw [List.length_erase_of_mem hu] at pos
    omega
  subst w
  exact G.good.triangle x (G.singleV c i ax) y (G.singleV c i ay)
    u (G.singleV c j (List.mem_of_mem_erase hu)) ne xu yw (e.trans eu.symm) (ew.trans e.symm)

theorem saturated (n : Last G c i j k) (h : v ∈ G.singleList c j) :
    (G.singleList c i).length = 21 ∧ (G.N v c).length = 16 := by
  have l := (n.t.singleLinks n.buf n.hi).flip G.good (G.singleV c i) (G.singleV c j)
  have vv := G.singleV c j h
  have u := small G.good G.p n.cp (List.mem_of_mem_erase n.t.kp) n.t.rotate.rotate.ci
    (show (hit G.E k v (G.singleList c i)).Nodup from List.filter_sublist.nodup (G.singleN c i))
    (fun _ q => G.singleV c i (mem_hit.mp q).1) (n.misses h) (hitFree vv (G.singleV c i))
  rw [hit_len] at u
  have q : total (G.singleList c i) (fun _ => 1) ≤
      deg G.E (G.singleList c i) c v + deg G.E (G.singleList c i) k v := by
    unfold deg;rw [← total_add]
    apply total_le
    intro x hx
    obtain ⟨d,e|e⟩ := l v h x hx <;> simp [bit,d,e]
  rw [total_const,Nat.mul_one] at q
  have cap := G.cap vv n.cp
  have a := subsetSum (G.singleN c i) (G.singleV c i) (bit G.E c v)
  change deg G.E (G.singleList c i) c v ≤ G.d v c at a
  have e : G.d v c = (G.N v c).length := degree_list G.good c v vv
  have m := n.large
  omega

theorem atLeastTwo (n : Last G c i j k) (a : x ∈ G.singleList c i) :
    2 ≤ deg G.E (G.singleList c i) c x + deg G.E (G.singleList c j) c x := by
  have l := n.leaves a
  by_cases none : deg G.E (G.singleList c i) c x = 0
  · have b (v) (h : v ∈ G.singleList c j) : G.E x v = c := by
      apply Classical.byContradiction
      intro e
      have vv := G.singleV c j h
      have xv := G.singleV c i a
      have cl : Clean G.E (G.N v c) c :=
        inStar G.good vv (fun _ q => ((nbr_mem G.good).mp q).1)
          (fun _ q => ⟨Ne.symm ((nbr_mem G.good).mp q).2.1,((nbr_mem G.good).mp q).2.2⟩)
      have r := twoCleanCap n.cp (L:=[x]) (M:=G.N v c) (by simp) (by simpa using xv)
        (List.filter_sublist.nodup (G.good.vertices.erase v)) (n.allA h |>.trans (G.singleV c i))
        (by simp [Clean]) cl (by
          intro z hz y hy
          have u : z = x := by simpa using hz
          subst z
          have d : x ≠ y := by
            intro eq
            subst y
            exact e ((G.good.symm x xv v vv).trans ((nbr_mem G.good).mp hy).2.2)
          exact ⟨d,zeroBit none (n.allA h hy) d⟩)
      rw [(n.saturated h).2] at r
      simp at r
    have s : deg G.E (G.singleList c j) c x = (G.singleList c j).length := by
      have e : deg G.E (G.singleList c j) c x = total (G.singleList c j) (fun _ => 1) :=
        total_eq fun v hv => by simp [bit,n.t.distinct a hv,b v hv]
      simpa using e
    obtain ⟨v,h⟩ := List.exists_mem_of_ne_nil _ n.ext
    have r := (n.saturated h).1
    by_cases largeB : 2 ≤ (G.singleList c j).length
    · omega
    have all : (G.singleList c i).length ≤ (G.N v c).length := by
      apply card_subset (G.singleN c i)
      intro w hw
      obtain ⟨z,hz,ne,ez⟩ := deg_pos (n.leaves hw)
      have m : z = v := by
        apply Classical.byContradiction
        intro nez
        have e : 0 < ((G.singleList c j).erase v).length := List.length_pos_iff_exists_mem.mpr
          ⟨z,(List.mem_erase_of_ne nez).mpr hz⟩
        rw [List.length_erase_of_mem h] at e
        omega
      subst z
      exact (nbr_mem G.good).mpr ⟨G.singleV c i hw,ne,(G.good.symm v (G.singleV c j h) w (G.singleV c i hw)).trans ez⟩
    rw [(n.saturated h).2] at all
    omega
  omega

theorem impossible (n : Last G c i j k) : False := by
  have sum := total_le (L:=G.singleList c i) (f:=fun _ => 2)
    (g:=fun x => deg G.E (G.singleList c i) c x + deg G.E (G.singleList c j) c x)
    (fun _ h => n.atLeastTwo h)
  rw [total_const,total_add,cross_sum G.good (G.singleV c i) (G.singleV c j)] at sum
  have m := total_le (L:=G.singleList c j) (f:=deg G.E (G.singleList c i) c) (g:=fun _ => 16)
    (fun _ h => Nat.le_trans (subsetSum (G.singleN c i) (G.singleV c i) (bit G.E c _))
      (G.cap (G.singleV c j h) n.cp))
  rw [total_const] at m
  have s := n.sizes n.t n.empty
  have a := n.totalLimit
  have b := n.tiny
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ n.ext
  have e := (n.saturated hx).1
  omega
end Last

theorem impossible (n : G.Eight c) : False := by
  obtain ⟨i,j,k,t,w,a,b⟩ := n.twoGroups
  exact Last.impossible ⟨n,t,w,a,b⟩
end Eight
end Schur.F59

namespace Schur
theorem F59.noRegular (G : F59) (mixed : MixedSideForbidden 15)
    (narrow : ¬G.NarrowWindow) (buf : G.Buffered) : ¬G.RegularCommon := by
  rintro ⟨c,cp,hi,no,off,i,_,j,jp,_,r,rv,s,_⟩
  have h : G.CommonPattern c := ⟨cp,hi,no,off⟩
  have e : G.Eight c := by
    refine ⟨h,buf,?_,mixed,r,rv,G.monoInCommon cp hi rv ⟨j,jp,s⟩⟩
    intro v vv a
    rw [← G.touchEx vv]
    exact G.eightNear narrow h vv a
  exact e.impossible

/-- Both mixed rectangular tests and the narrow-window test are
explicit premises here. The fork case retains its own hypotheses. -/
theorem fromNarrow (side : OneSideForbidden)
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (b : ∀ G : F59, ¬G.CrossAt 15 G.Flat)
    (grid : ∀ G : F59, ¬G.LocalRows) (narrow : ∀ G : F59, ¬G.NarrowWindow)
    (fork : ∀ G : F59, G.NeighboursHigh → G.Buffered → ¬G.ClearFork) : Bound 4 58 :=
  fromRegular side m16 nm p x b grid (fun G _ buf _ => G.noRegular m15 (narrow G) buf) fork
end Schur
