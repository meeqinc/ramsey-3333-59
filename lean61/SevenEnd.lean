import SevenTwo
namespace Schur.F59
open Price Reach DoubleHit TwoAcross SevenWeight
variable {G : F59} {c i j k v w x y z p q : Nat} {L : List Nat}

namespace Seven
structure Last (G : F59) (c i j k : Nat) : Prop extends G.Seven c where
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

theorem sizeCap (n : Last G c i j k) (h : v ∈ G.singleList c j) :
    (G.singleList c i).length ≤ 21 := by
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
  omega

theorem pure (n : Last G c i j k) (h : v ∈ G.singleList c j) :
    G.N v j ⊆ G.soloSet c := by
  intro x hx
  have t := n.t
  have vv := G.singleV c j h
  obtain ⟨xv,ne,e⟩ := (nbr_mem G.good).mp hx
  refine n.soloMem.mpr ⟨xv,G.zeroExc n.cp xv ?_⟩
  have z := n.noMore xv
  rw [t.scores] at z
  have hi := G.flagCap x i
  have hj := G.flagCap x j
  have hk := G.flagCap x k
  have i0 : G.flag x i ≠ 1 := by
    intro a
    have b : x ∈ G.singleList c i := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
    have r := (t.singleLinks n.buf n.hi x b v h).2
    rw [G.good.symm x xv v vv,e] at r
    exact t.jk (r.resolve_left (Ne.symm t.rotate.ci))
  have j0 : G.flag x j ≠ 1 := by
    intro a
    have b : x ∈ G.singleList c j := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
    exact t.jk (e.symm.trans (n.otherEdge h b (Ne.symm ne)))
  have k0 : G.flag x k ≠ 1 := by
    intro a
    have b : x ∈ G.singleList c k := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
    rw [n.empty] at b
    contradiction
  unfold exc;rw [t.scores];omega

theorem forced (n : Last G c i j k) (h : y ∈ G.soloSet c) :
    7 ≤ deg G.E (G.singleList c i) c y := by
  obtain ⟨yv,py⟩ := n.soloMem.mp h
  have a := n.near y yv py
  rw [n.degrees n.t,n.empty,show deg G.E [] c y = 0 from rfl] at a
  have b : ¬0 < deg G.E (G.singleList c j) c y :=
    fun d => n.unused ⟨y,mem_around.mpr ⟨h,d⟩⟩
  omega
end Last

/-- A 15-vertex three-colour neighbourhood with seven incident edges of
one of its colours at each vertex requires at least 22 target vertices. -/
theorem needTwentyTwo {A Y : List Nat} (a : A ⊆ G.V) (y : Y ⊆ G.V)
    (g : Good G.E Y (G.P.erase j)) (jp : j ∈ G.P) (cp : c ∈ G.P.erase j)
    (l : Y.length = 15) (d : ∀ v ∈ Y, 7 ≤ deg G.E A c v) : 22 ≤ A.length := by
  have p : (G.P.erase j).length = 3 := by rw [List.length_erase_of_mem jp,G.p]
  let f := SevenWeight.price G.E Y c
  have tot : total Y f = 25 := by
    have u := weightSum g p l cp (List.Subset.refl Y)
    have v := Lift15.fiveMissing g p l cp
    unfold f
    omega
  have upper := total_le (L:=A) (f:=fun x => total (hit G.E c x Y) f)
    (g:=fun _ => 8) (fun _ h => weightCap g p l cp (List.filter_sublist.nodup g.vertices)
      List.filter_sublist.subset (hitFree (a h) y))
  have lower := total_le (L:=Y) (f:=fun v => 7 * f v)
    (g:=fun v => f v * deg G.E A c v)
    (fun v h => by rw [Nat.mul_comm 7];exact Nat.mul_le_mul_left _ (d v h))
  rw [total_const,bothSums G.good a y] at upper
  rw [total_mul,tot] at lower
  omega

theorem Last.impossible (n : Last G c i j k) : False := by
  obtain ⟨v,h⟩ := List.exists_mem_of_ne_nil _ n.ext
  have vv := G.singleV c j h
  have jp := List.mem_of_mem_erase n.t.jp
  have l : (G.N v j).length = 15 := by
    have a : 15 ≤ G.d v j := n.fromGroup h
    have b := G.cap vv jp
    have e : G.d v j ≠ 16 := fun q => n.off j jp n.t.rotate.ci ⟨v,vv,q⟩
    have f : G.d v j = (G.N v j).length := degree_list G.good j v vv
    omega
  have u := needTwentyTwo (G.singleV c i) ((n.pure h).trans (G.soloV c)) (G.good.neighbors vv j)
    jp ((List.mem_erase_of_ne n.t.rotate.ci).mpr n.cp) l (fun _ hy => n.forced (n.pure h hy))
  have b := n.sizeCap h
  omega

theorem impossible (n : G.Seven c) : False := by
  obtain ⟨i,j,k,t,w,a,b⟩ := n.twoGroups
  exact Last.impossible ⟨n,t,w,a,b⟩
end Seven

theorem CommonPattern.smallSix (hc : G.CommonPattern c) (buf : G.Buffered)
    (mixed : MixedSideForbidden 15) (has : ∃ v ∈ G.V, G.Solo v c) :
    ∃ v ∈ G.V, G.Solo v c ∧ deg G.E (G.exList c) c v ≤ 6 := by
  apply Classical.byContradiction
  intro no
  refine Seven.impossible (G:=G) (c:=c) ⟨hc,buf,?_,mixed,has⟩
  exact fun v hv s => Nat.lt_of_not_ge (fun le => no ⟨v,hv,s,le⟩)
end Schur.F59
