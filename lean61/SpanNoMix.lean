import SpanCluster

/-! An exceptional degree cannot propagate to a full neighbourhood.
Two concentrations agree on the five common vertices, however their
two different omitted colours cannot then pass the density test. -/
namespace Schur.Span
open Wing PentStar DoubleHit
variable {E : Edges} {V P A L : List Nat} {z r i j k l x : Nat}

theorem different (nd : A.Nodup) (lt : L.length < A.length) : ∃ a ∈ A, a ∉ L := by
  apply Classical.byContradiction
  intro bad
  exact Nat.not_le_of_gt lt (card_subset nd (fun a h =>
    Classical.byContradiction fun out => bad ⟨a,h,out⟩))

theorem thickAny (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (jp : j ∈ P) (ip : i ∈ P.erase j) (zv : z ∈ V)
    (zd : deg E V j z=16) (ra : r ∈ nbr E V z j) (rd : deg E V i r=16)
    (xa : x ∈ nbr E V z j) (xr : x≠r) (off : E r x ≠ i) (big : 15≤deg E V i x)
    (allBut : ∀ a ∈ nbr E V r i, ∀ b ∈ nbr E V r i, a≠b →
      15 ≤ deg E V j a ∨ 15 ≤ deg E V j b) : False := by
  have ij : i≠j := fun e => g.colors.not_mem_erase (e ▸ ip)
  obtain ⟨F,m⟩ := Wing.rename g p (List.mem_of_mem_erase ip) jp ij
  have rv := vertices g z j ra
  have xv := vertices g z j xa
  have e := sameNbr g m.good zv (m.second z zv)
  have f := sameNbr g m.good rv (m.first r rv)
  have roots : Roots F V z r := ⟨m.good,zv,e.mem_iff.mpr ra,
    e.length_eq.trans ((degree_list g j z zv).symm.trans zd),
    f.length_eq.trans ((degree_list g i r rv).symm.trans rd)⟩
  apply thick roots n (e.mem_iff.mpr xa) xr
    (fun h => off ((m.first _ rv _ xv (Ne.symm xr)).mp h))
  · rwa [sameDegree g m.good xv (m.first _ xv)]
  intro a ha b hb ne
  have av := vertices m.good r 0 ha
  have bv := vertices m.good r 0 hb
  rw [sameDegree g m.good av (m.second _ av),sameDegree g m.good bv (m.second _ bv)]
  exact allBut _ (f.mem_iff.mp ha) _ (f.mem_iff.mp hb) ne

theorem noCluster (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (jp : j ∈ P) (zv : z ∈ V) (zd : deg E V j z=16)
    {c : Nat} (cp : c ∈ P.erase j) (cl : Cluster E V (nbr E V z j) c) : False := by
  let A := nbr E V z j
  have av : A ⊆ V := vertices g z j
  have al : A.length=16 := (degree_list g _ _ zv).symm.trans zd
  have an : A.Nodup := (g.neighbors zv j).vertices
  obtain ⟨u,_,low⟩ := cl
  obtain ⟨r,ra,rn⟩ := different (L:=[u]) an (by simp [al])
  have rv := av ra
  obtain ⟨i,ip,ic,rd⟩ := otherFull g p n rv jp cp (low r ra (by simpa using rn))
  let B := nbr E V r i
  let S := hit E i r A
  have sn : S.Nodup := List.filter_sublist.nodup an
  have sl : S.length=5 := hit_len.trans (Clebsch.regular (g.neighbors zv j)
    (by rw [List.length_erase_of_mem jp,p]) al ra ip)
  have sa : S ⊆ A := List.filter_sublist.subset
  have sb : S ⊆ B := overlap g A av i
  obtain ⟨y,ys,yn⟩ := different (L:=[u]) sn (by simp [sl])
  have ip' := List.mem_of_mem_erase ip
  have cp' := List.mem_of_mem_erase cp
  have ci := (List.mem_erase_of_ne (Ne.symm ic)).mpr cp'
  obtain ⟨k,kp,_,kd⟩ := otherFull g p n (av (sa ys)) ip' ci (low _ (sa ys) (by simpa using yn))
  obtain ⟨a,b,order⟩ := getOrder g p ip' kp
  obtain ⟨d,dp,v,_,other⟩ := order.fromProfile g p n ip' rv rd (sb ys) kd
  have eq : c=d := by
    obtain ⟨m,ms,out⟩ := different (L:=[u,v]) sn (by simp [sl])
    simp at out
    apply Classical.byContradiction
    intro cd
    exact (pairHigh g p n (av (sa ms)) cp' (List.mem_of_mem_erase dp) cd).elim
      (low _ (sa ms) out.1) (other _ (sb ms) out.2)
  subst d
  obtain ⟨x,xa,xn⟩ := different (L:=u::r::S) an (by simp [al,sl])
  simp only [List.mem_cons,not_or] at xn
  have off : E r x ≠ i := fun e => xn.2.2 (mem_hit.mpr ⟨xa,Ne.symm xn.2.1,e⟩)
  have xi := (pairHigh g p n (av xa) ip' cp' ic).resolve_right (low _ xa xn.1)
  apply thickAny g p n jp ip zv zd ra rd xa xn.2.1 off xi
  have jc : j≠c := fun e => g.colors.not_mem_erase (e.symm ▸ cp)
  have high (a) (h : a ∈ B) (ne : a≠v) :=
    (pairHigh g p n (vertices g r i h) jp cp' jc).resolve_right (other _ h ne)
  intro a ha b hb ab
  by_cases va : a=v
  · exact .inr (high b hb (fun bv => ab (va.trans bv.symm)))
  exact .inl (high a ha va)

theorem noMix (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (jp : j ∈ P) (zv : z ∈ V) (zd : deg E V j z=16)
    (ra : r ∈ nbr E V z j) (ip : i ∈ P) (rd : deg E V i r=16) : i=j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,l,o⟩ := getOrder g p jp ((List.mem_erase_of_ne ne).mpr ip)
  obtain ⟨_,cp,cl⟩ := o.fromProfile g p n jp zv zd ra rd
  exact noCluster g p n jp zv zd cp cl

end Schur.Span
