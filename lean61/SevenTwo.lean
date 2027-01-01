import SevenGroups
namespace Schur.F59.Seven
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y p q : Nat}

theorem smallAssigned (n : G.Seven c) (t : G.Triple c i j k) (a : G.serves c i)
    (l : (G.singleList c j).length ≤ 10) : (G.assigned c j).length ≤ 9 := by
  have cl : Clean G.E (G.assigned c j) c := by
    intro p hp q hq ne e
    let A := G.singleList c j
    have av := G.singleV c j
    have pv := G.assignedV c j hp
    have qv := G.assignedV c j hq
    have d : ∀ x ∈ hit G.E c p A, ∀ y ∈ hit G.E c q A, x ≠ y := by
      intro x hx y hy u
      subst y
      obtain ⟨xa,xp,ex⟩ := mem_hit.mp hx
      obtain ⟨_,xq,ey⟩ := mem_hit.mp hy
      exact G.good.triangle p pv q qv x (av xa) ne xp xq
        (e.trans ex.symm) (ey.trans e.symm)
    have len := lengthSum (List.filter_sublist.nodup (G.singleN c j))
      (List.filter_sublist.nodup (G.singleN c j))
      (show hit G.E c p A ⊆ A from List.filter_sublist.subset)
      (show hit G.E c q A ⊆ A from List.filter_sublist.subset) d
    change (hit G.E c p A).length + (hit G.E c q A).length ≤ A.length at len
    unfold A at len
    rw [hit_len,hit_len] at len
    have x := (n.asg t.rotate hp).1
    have y := (n.asg t.rotate hq).1
    omega
  obtain ⟨L,nd,sub,len,h⟩ := n.witness t a
  have e := twoCleanCap n.cp (G.assignedNd c j) (G.assignedV c j) nd
    (sub.trans (G.singleV c i)) cl h (fun _ h _ r => n.avoid t.rotate.reflect h (sub r))
  omega

theorem smallClean (n : G.Seven c) (t : G.Triple c i j k) (a : G.serves c i)
    (d : G.singleList c k = []) (l : (G.singleList c j).length ≤ 10) :
    Clean G.E (G.singleList c j) c := by
  intro v hv w hw ne e
  have z := n.smallAssigned t a l

  have lower {p q : Nat} (ph : p ∈ G.singleList c j) (qh : q ∈ G.singleList c j)
      (neq : p ≠ q) (edge : G.E p q = c) : 9 ≤ deg G.E (G.soloSet c) c p := by
    have pos : 0 < deg G.E (G.singleList c j) c p := by
      rw [← hit_len,List.length_pos_iff_exists_mem]
      exact ⟨q,mem_hit.mpr ⟨qh,neq,edge⟩⟩
    have pv := G.singleV c j ph
    have hi : 15 ≤ G.d p c := n.hi p pv
    have f : G.d p c = deg G.E (G.soloSet c) c p + deg G.E (G.singleList c i) c p +
        deg G.E (G.singleList c j) c p + deg G.E (G.singleList c k) c p := n.parts t (bit G.E c p)
    rw [d, show deg G.E [] c p = 0 from rfl] at f
    have two := n.sends t a ph
    by_cases big : 3 ≤ deg G.E (G.singleList c i) c p
    · have := n.route t pv big pos;omega
    have := n.route t.rotate.reflect pv
    omega
  have u := lower hv hw ne e
  have r := lower hw hv (Ne.symm ne) ((G.good.symm _ (G.singleV c j hw) _ (G.singleV c j hv)).trans e)
  have dis : ∀ x ∈ hit G.E c v (G.soloSet c), ∀ y ∈ hit G.E c w (G.soloSet c), x ≠ y := by
    intro x hx y hy h
    subst y
    obtain ⟨sx,vx,b⟩ := mem_hit.mp hx
    obtain ⟨_,wx,k⟩ := mem_hit.mp hy
    exact G.good.triangle _ (G.singleV c j hv) _ (G.singleV c j hw) _ (G.soloV c sx)
      ne vx wx (e.trans b.symm) (k.trans e.symm)
  have len := lengthSum (List.filter_sublist.nodup (G.soloN c))
    (List.filter_sublist.nodup (G.soloN c)) (n.incoming t.rotate hv) (n.incoming t.rotate hw) dis
  change (hit G.E c v (G.soloSet c)).length + (hit G.E c w (G.soloSet c)).length ≤ _ at len
  rw [hit_len,hit_len] at len
  omega

theorem edgeFromSmall (n : G.Seven c) (t : G.Triple c i j k)
    (cl : Clean G.E (G.singleList c j) c) (l : 7 ≤ (G.singleList c j).length)
    (h : v ∈ G.singleList c j) :
    ∃ w ∈ G.singleList c j, v ≠ w ∧ (G.E v w = i ∨ G.E v w = j) := by
  apply Classical.byContradiction
  intro no
  have u := trim G.good (G.singleN c j) (fun _ b => G.singleV c j b) cl
  have cap := (Charge.threeDegree u (by rw [List.length_erase_of_mem n.cp,G.p]) t.kp h).1
  have many : total (G.singleList c j) (fun _ => 1) ≤
      deg G.E (G.singleList c j) k v + 1 := by
    rw [total_erase h,deg,total_erase h]
    have r : total ((G.singleList c j).erase v) (fun _ => 1) ≤
        total ((G.singleList c j).erase v) (bit G.E k v) := by
      apply total_le
      intro w hw
      have ne : v ≠ w := fun e => (G.singleN c j).not_mem_erase (e.symm ▸ hw)
      have a := List.mem_of_mem_erase hw
      have e : G.E v w = k := by
        rcases t.covers _ (G.good.uses _ (G.singleV c j h) _ (G.singleV c j a) ne) with e|e|e|e
        · exact (cl _ h _ a ne e).elim
        · exact (no ⟨w,a,ne,Or.inl e⟩).elim
        · exact (no ⟨w,a,ne,Or.inr e⟩).elim
        exact e
      simp [bit,ne,e]
    omega
  rw [total_const,Nat.mul_one] at many
  omega


theorem edgeMisses (n : G.Seven c) (t : G.Triple c i j k)
    (cl : Clean G.E (G.singleList c j) c) (d : G.singleList c k = [])
    (h : v ∈ G.singleList c j) (hw : w ∈ G.singleList c j) (ne : v ≠ w)
    (e : G.E v w = i ∨ G.E v w = j) :
    deg G.E (G.assigned c j) c v + G.d v (G.E v w) ≤ (G.assigned c j).length + 11 := by
  have vv := G.singleV c j h
  have wv := G.singleV c j hw
  have ep : G.E v w ∈ G.P.erase c := e.elim (fun p => p.symm ▸ t.ip) (fun p => p.symm ▸ t.jp)
  have dif : c ≠ G.E v w := fun q => G.good.colors.not_mem_erase (q.symm ▸ ep)
  have z : G.d v (G.E v w) ≤ deg G.E (G.N w c) (G.E v w) v + 11 := by
    rw [Charge.interchange G.good wv vv]
    exact starLower G.good G.p vv (List.mem_of_mem_erase ep) n.cp dif
      ((nbr_mem G.good).mpr ⟨wv,Ne.symm ne,rfl⟩)
  let U := hit G.E (G.E v w) v (G.N w c)
  have un : U.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (G.good.vertices.erase w))
  have us : U ⊆ G.assigned c j := by
    intro x hx
    obtain ⟨xw,_,ex⟩ := mem_hit.mp hx
    obtain ⟨xv,nw,ew⟩ := (nbr_mem G.good).mp xw
    apply n.incoming t.rotate hw
    apply mem_hit.mpr
    refine ⟨n.soloMem.mpr ⟨xv,?_⟩,Ne.symm nw,ew⟩
    apply G.zeroExc n.cp xv
    have z := n.noMore xv
    rw [t.scores] at z
    have h0 := G.flagCap x i
    have hj := G.flagCap x j
    have hk := G.flagCap x k
    have i0 : G.flag x i ≠ 1 := by
      intro a
      have b : x ∈ G.singleList c i := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
      have r := (t.singleLinks n.buf n.hi x b v h).2
      rw [G.good.symm x xv v vv,ex] at r
      have := t.ci
      have := t.rotate.ci
      have := t.ik
      have := t.jk
      omega
    have j0 : G.flag x j ≠ 1 := by
      intro a
      exact cl w hw x (G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩) (Ne.symm nw) ew
    have k0 : G.flag x k ≠ 1 := by
      intro a
      have b : x ∈ G.singleList c k := G.inSingle.mpr ⟨xv,by rw [t.scores];omega,a⟩
      rw [d] at b
      contradiction
    unfold exc;rw [t.scores];omega
  have dis : ∀ x ∈ hit G.E c v (G.assigned c j), ∀ y ∈ U, x ≠ y := by
    intro x hx y hy eq
    subst y
    exact cl v h w hw ne ((mem_hit.mp hy).2.2.symm.trans (mem_hit.mp hx).2.2)
  have r := lengthSum (List.filter_sublist.nodup (G.assignedNd c j)) un
    List.filter_sublist.subset us dis
  change (hit G.E c v (G.assigned c j)).length + U.length ≤ (G.assigned c j).length at r
  unfold U at r
  rw [hit_len,hit_len] at r
  omega

theorem notSmall (n : G.Seven c) (t : G.Triple c i j k)
    (a : G.serves c i) (b : G.serves c j) (d : G.singleList c k = [])
    (l : (G.singleList c j).length ≤ 10) : False := by
  obtain ⟨p,hp⟩ := b
  have u := (n.asg t.rotate hp).1
  have m := degCard (G:=G) (i:=c) (v:=p) (G.singleList c j)
  have len := Nat.le_trans u m
  have cl := n.smallClean t a d l
  have cap := n.smallAssigned t a l

  let J := G.singleList c j
  let small (v : Nat) := decide (deg G.E J j v = 0)
  have clean : Clean G.E (J.filter small) j := by
    intro v hv w hw ne e
    have q : deg G.E J j v = 0 := of_decide_eq_true (List.mem_filter.mp hv).2
    exact zeroBit q (List.mem_filter.mp hw).1 ne e
  have few : (J.filter small).length ≤ 5 :=
    TwoAcross.small G.good G.p n.cp (List.mem_of_mem_erase t.jp) t.rotate.ci
      (List.filter_sublist.nodup (G.singleN c j))
      (fun _ h => G.singleV c j (List.mem_filter.mp h).1)
      (fun v hv w hw => cl v (List.mem_filter.mp hv).1 w (List.mem_filter.mp hw).1) clean
  have high : total J (fun v => deg G.E (G.assigned c j) c v + 4) ≤
      total J (fun v => (G.assigned c j).length + if small v then 2 else 0) := by
    apply total_le
    intro v h
    split
    · obtain ⟨w,hw,ne,e⟩ := n.edgeFromSmall t cl len h
      have ub := n.edgeMisses t cl d h hw ne e
      have q : G.E v w ∈ G.P.erase c := e.elim (fun h => h.symm ▸ t.ip) (fun h => h.symm ▸ t.jp)
      have := (n.lowDegrees (G.singleV c j h) q).1
      omega
    next he =>
      have pos : 0 < deg G.E J j v := Nat.pos_of_ne_zero (by simpa [small] using he)
      obtain ⟨w,hw,ne,e⟩ := deg_pos pos
      have ub := n.edgeMisses t cl d h hw ne (.inr e)
      rw [e] at ub
      have hi : 15 ≤ G.d v j := n.fromGroup h
      omega
  have low := total_le (L:=G.assigned c j)
    (f:=fun _ => 7) (g:=deg G.E (G.singleList c j) c) (fun _ h => (n.asg t.rotate h).1)
  have bonus := filteredTotal J small (fun _ => 2)
  rw [total_add,total_add,←bonus,total_const,total_const,total_const] at high
  unfold J at high few
  rw [cross_sum G.good (G.singleV c j) (G.assignedV c j)] at high
  rw [total_const] at low
  have bnd := Nat.mul_le_mul_left ((G.singleList c j).length - 7) cap
  rw [Nat.sub_mul,Nat.sub_mul] at bnd
  omega

theorem onlyFirst (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (d : G.singleList c k = []) : ¬G.serves c j := by
  intro b
  by_cases small : (G.singleList c j).length ≤ 10
  · exact n.notSmall t w b d small
  by_cases smallI : (G.singleList c i).length ≤ 10
  · exact n.notSmall t.rotate.reflect b w d smallI
  exact n.notLarge t w d (by omega) (by omega)

end Schur.F59.Seven
