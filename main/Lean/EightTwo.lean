import EightCapacity
namespace Schur.F59.Eight
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y p q : Nat}

theorem smallAssigned (n : G.Eight c) (t : G.Triple c i j k) (a : G.serves c i)
    (l : (G.singleList c j).length ≤ 10) : (G.assigned c j).length ≤ 8 := by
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

theorem smallClean (n : G.Eight c) (t : G.Triple c i j k) (a : G.serves c i)
    (d : G.singleList c k = []) (l : (G.singleList c j).length ≤ 10) :
    Clean G.E (G.singleList c j) c := by
  intro v hv w hw ne e
  have z := n.smallAssigned t a l
  have x := card_subset (List.filter_sublist.nodup (G.soloN c)) (fun _ h => n.incoming t.rotate hv h)
  change (hit G.E c v (G.soloSet c)).length ≤ (G.assigned c j).length at x
  rw [hit_len] at x
  have pos : 0 < deg G.E (G.singleList c j) c v := by
    rw [← hit_len,List.length_pos_iff_exists_mem]
    exact ⟨w,mem_hit.mpr ⟨hw,ne,e⟩⟩
  have vv := G.singleV c j hv
  have hi : 15 ≤ G.d v c := n.hi v vv
  have f : G.d v c = deg G.E (G.soloSet c) c v + deg G.E (G.singleList c i) c v +
      deg G.E (G.singleList c j) c v + deg G.E (G.singleList c k) c v := n.parts t (bit G.E c v)
  rw [d,show deg G.E [] c v = 0 from rfl] at f
  have r := n.route t vv (n.sends t a hv) pos
  omega

theorem edgeFromSmall (n : G.Eight c) (t : G.Triple c i j k)
    (cl : Clean G.E (G.singleList c j) c) (l : 8 ≤ (G.singleList c j).length)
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

theorem smallMisses (n : G.Eight c) (t : G.Triple c i j k)
    (cl : Clean G.E (G.singleList c j) c) (d : G.singleList c k = [])
    (l : 8 ≤ (G.singleList c j).length) (h : v ∈ G.singleList c j) :
    deg G.E (G.assigned c j) c v + 2 ≤ (G.assigned c j).length := by
  obtain ⟨w,hw,ne,e⟩ := n.edgeFromSmall t cl l h
  have vv := G.singleV c j h
  have wv := G.singleV c j hw
  have ep : G.E v w ∈ G.P.erase c := e.elim (fun p => p.symm ▸ t.ip) (fun p => p.symm ▸ t.jp)
  have z := n.witnessesToward ep vv wv ne rfl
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

theorem notSmall (n : G.Eight c) (t : G.Triple c i j k)
    (a : G.serves c i) (b : G.serves c j) (d : G.singleList c k = [])
    (l : (G.singleList c j).length ≤ 10) : False := by
  obtain ⟨p,hp⟩ := b
  have u := (n.asg t.rotate hp).1
  have m := degCard (G:=G) (i:=c) (v:=p) (G.singleList c j)
  have len := Nat.le_trans u m
  have cl := n.smallClean t a d l
  have cap := n.smallAssigned t a l
  have high := total_le (L:=G.singleList c j)
    (f:=fun v => deg G.E (G.assigned c j) c v + 2) (g:=fun _ => (G.assigned c j).length)
    (fun _ h => n.smallMisses t cl d len h)
  have low := total_le (L:=G.assigned c j)
    (f:=fun _ => 8) (g:=deg G.E (G.singleList c j) c) (fun _ h => (n.asg t.rotate h).1)
  rw [total_add,total_const,total_const,cross_sum G.good (G.singleV c j) (G.assignedV c j)] at high
  rw [total_const] at low
  have bnd : (G.singleList c j).length * (G.assigned c j).length ≤ 10 * (G.assigned c j).length :=
    Nat.mul_le_mul_right _ l
  have e := Nat.mul_le_mul_right (8:Nat) cap
  by_cases short : (G.singleList c j).length ≤ 9
  · have s := Nat.mul_le_mul_right (G.assigned c j).length short
    omega
  omega

theorem onlyFirst (n : G.Eight c) (t : G.Triple c i j k) (w : G.serves c i)
    (d : G.singleList c k = []) : ¬G.serves c j := by
  intro b
  by_cases small : (G.singleList c j).length ≤ 10
  · exact n.notSmall t w b d small
  by_cases smallI : (G.singleList c i).length ≤ 10
  · exact n.notSmall t.rotate.reflect b w d smallI
  exact n.notLarge t w d (by omega) (by omega)

end Schur.F59.Eight
