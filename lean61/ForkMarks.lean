import ForkDense

/-! If all vertices are solo of one of two colours, or high in both,
a third high colour is extremely restrictive. -/
namespace Schur.F59
open Reach DoubleHit
variable {G : F59} {i j k u v r x y : Nat}

structure Sides (G : F59) (i j : Nat) : Prop where
  ip : i ∈ G.P
  jp : j ∈ G.P
  ij : i ≠ j
  either : ∀ z ∈ G.V, G.Solo z i ∨ G.Solo z j ∨ (G.Meets z i ∧ G.Meets z j)
  nm : NoMark 59 16
  full : G.NeighboursHigh
  buf : G.Buffered

theorem Sides.swap (t : G.Sides i j) : G.Sides j i :=
  ⟨t.jp,t.ip,Ne.symm t.ij,fun z h => by
    rcases t.either z h with a|a|a
    · exact Or.inr (Or.inl a)
    · exact Or.inl a
    · exact Or.inr (Or.inr a.symm),t.nm,t.full,t.buf⟩

structure Third (G : F59) (i j k : Nat) : Prop extends Sides G i j where
  kp : k ∈ G.P
  ik : i ≠ k
  jk : j ≠ k

theorem Third.swap (t : G.Third i j k) : G.Third j i k :=
  ⟨t.toSides.swap,t.kp,t.jk,t.ik⟩

theorem Third.other (t : G.Third i j k) (xv : x ∈ G.V)
    (hi : G.Meets x k) : G.Meets x j := by
  rcases t.either x xv with a|a|a
  · have := a.2 k t.kp (Ne.symm t.ik)
    unfold Meets at hi;omega
  · have := a.1
    unfold Meets;omega
  exact a.2

theorem Third.mark (t : G.Third i j k) (xv : x ∈ G.V)
    (hi : G.Meets x k) : MarkAt G.E G.V G.P x i :=
  ⟨j,t.jp,k,t.kp,t.ij,t.ik,t.jk,t.other xv hi,hi⟩

theorem Third.miss (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (yN : y ∈ G.N x i) (yi : G.Solo y i) : False :=
  t.nm G.good G.p G.n y ((nbr_mem G.good).mp yN).1 i t.ip (Nat.le_of_eq yi.1.symm)
    x (G.rev xv yN) (t.mark xv hi)

theorem Third.across (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (yN : y ∈ G.N x i) : G.Meets y j := by
  rcases t.either y ((nbr_mem G.good).mp yN).1 with a|a|a
  · exact (t.miss xv hi yN a).elim
  · have := a.1;unfold Meets;omega
  exact a.2

/-- Each principal colour neighbourhood of a third-high vertex contains
a solo vertex of the opposite principal colour. -/
theorem Third.arrives (t : G.Third i j k) (side : OneSideForbidden)
    (xv : x ∈ G.V) (hi : G.Meets x k) :
    ∃ y ∈ G.N x i, G.Solo y j := by
  apply Classical.byContradiction
  intro no
  apply side G.good G.p x xv i t.ip j t.jp t.ij (t.swap.other xv hi) (t.other xv hi)
  · intro y hy
    refine ⟨?_,t.across xv hi hy⟩
    rcases t.either y ((nbr_mem G.good).mp hy).1 with e|e|e
    · exact (t.miss xv hi hy e).elim
    · exact (no ⟨y,hy,e⟩).elim
    exact e.1
  exact fun _ hy => t.swap.across xv hi hy

theorem Third.exactMain (t : G.Third i j k) (side : OneSideForbidden)
    (xv : x ∈ G.V) (hi : G.Meets x k) : G.d x i = 15 := by
  have a : 15 ≤ G.d x i := t.swap.other xv hi
  have b := G.cap xv t.ip
  obtain ⟨y,hy,p⟩ := t.arrives side xv hi
  have c := p.2 i t.ip t.ij
  by_cases f : G.d x i = 16
  · have q : 15 ≤ G.d y i := t.full x xv i t.ip f y hy
    omega
  omega

/-- The solo label i cannot change along an edge of colour i whose
two ends both occur in the k-neighbourhood of a k-high vertex. -/
theorem Third.propagate (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (a : u ∈ G.N x k) (b : v ∈ G.N x k) (e : v ∈ G.N u i)
    (p : G.Solo u i) : G.Solo v i := by
  have uv := ((nbr_mem G.good).mp a).1
  have vv := ((nbr_mem G.good).mp b).1
  have vi : 15 ≤ G.d v i := t.full u uv i t.ip p.1 v e
  by_cases z : G.One v
  · obtain ⟨w,_,q⟩ := z
    by_cases g : i=w
    · subst w;exact q
    have := q.2 i t.ip g
    omega
  exact (t.miss vv (t.buf x xv k t.kp hi v b z) (G.rev uv e) p).elim

theorem Third.same (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (a : u ∈ G.N x k) (p : G.Solo u i) : ∀ z ∈ G.N x k, G.Solo z i := by
  have len : 15 ≤ (G.N x k).length := Nat.le_trans hi (Nat.le_of_eq (degree_list G.good k x xv))
  have p' := (List.mem_erase_of_ne t.ik).mpr t.ip
  apply fun z hz => Agreement.connected (G.good.neighbors xv k)
    (by rw [List.length_erase_of_mem t.kp,G.p]) len p' (fun w => G.Solo w i) ?_ u a z hz p
  intro w hw d hd ne ed
  have wv := ((nbr_mem G.good).mp hw).1
  have dn : d ∈ G.N w i := (nbr_mem G.good).mpr
    ⟨((nbr_mem G.good).mp hd).1,Ne.symm ne,ed⟩
  exact ⟨t.propagate xv hi hw hd dn,t.propagate xv hi hd hw (G.rev wv dn)⟩

/-- If one neighbour is high in k, they all are. -/
theorem Third.pure (t : G.Third i j k) (xv : x ∈ G.V) (hi : G.Meets x k)
    (a : u ∈ G.N x k) (p : G.Meets u k) : ∀ z ∈ G.N x k, G.Meets z k := by
  intro z hz
  apply t.buf x xv k t.kp hi z hz
  rintro ⟨f,_,hf⟩
  have bad (g : G.Solo u i) : False := by
    have := g.2 k t.kp (Ne.symm t.ik)
    unfold Meets at p;omega
  have zV := ((nbr_mem G.good).mp hz).1
  rcases t.either z zV with h|h|h
  · exact bad (t.same xv hi hz h u a)
  · have q := (t.swap.same xv hi hz h u a).2 k t.kp (Ne.symm t.jk)
    unfold Meets at p;omega
  by_cases fi : i=f
  · have q := hf.2 j t.jp (fun e => t.ij (fi.trans e.symm))
    have v : 15 ≤ G.d z j := h.2
    omega
  have q := hf.2 i t.ip fi
  have v : 15 ≤ G.d z i := h.1
  omega

end Schur.F59

namespace Schur.F59
open Reach DoubleHit
variable {G : F59} {i j k u v r x y : Nat}

/-- A solo witness in the first colour prevents two adjacent k-high
vertices. Otherwise the witness must send 30 edges in two low colours. -/
theorem Third.noPair (t : G.Third i j k) (rv : r ∈ G.V) (sr : G.Solo r i)
    (xv : x ∈ G.V) (hx : G.Meets x k) (yN : y ∈ G.N x k) (hy : G.Meets y k) : False := by
  obtain ⟨yv,yx,xy⟩ := (nbr_mem G.good).mp yN
  have xN := G.rev xv yN
  let L := G.N x k ++ G.N y k
  have nd : L.Nodup := by
    refine List.nodup_append.mpr
      ⟨(G.good.neighbors xv k).vertices,(G.good.neighbors yv k).vertices,?_⟩
    intro a ha b hb e
    subst b
    obtain ⟨av,ax,xa⟩ := (nbr_mem G.good).mp ha
    obtain ⟨_,ay,ya⟩ := (nbr_mem G.good).mp hb
    exact G.good.triangle x xv y yv a av (Ne.symm yx) (Ne.symm ax) (Ne.symm ay)
      (xy.trans xa.symm) (ya.trans xy.symm)
  have size : 30 ≤ L.length := by
    have u := degree_list G.good k x xv
    have v := degree_list G.good k y yv
    unfold L
    rw [List.length_append]
    unfold Meets d at hx hy
    unfold N nbr
    omega
  have rk := sr.2 k t.kp (Ne.symm t.ik)
  have close (a) (ha : a ∈ L) : a ∈ G.V ∧ G.Meets a k ∧ ∀ z ∈ G.N a k, G.Meets z k := by
    rcases List.mem_append.mp ha with h|h
    · have av := ((nbr_mem G.good).mp h).1
      have m := t.pure xv hx yN hy a h
      exact ⟨av,m,t.pure av m (G.rev xv h) hx⟩
    have av := ((nbr_mem G.good).mp h).1
    have m := t.pure yv hy xN hx a h
    exact ⟨av,m,t.pure av m (G.rev yv h) hy⟩
  let Q := (G.P.erase i).erase k
  have qk := (List.mem_erase_of_ne (Ne.symm t.ik)).mpr t.kp
  have ql : Q.length=2 := by
    unfold Q
    rw [List.length_erase_of_mem qk,List.length_erase_of_mem t.ip,G.p]
  have neq (a) (ha : a ∈ L) : a ≠ r := by
    intro e;subst a
    have f : 15 ≤ G.d r k := (close r ha).2.1
    omega
  have used : ∀ a ∈ L, G.E r a ∈ Q := by
    intro a ha
    obtain ⟨av,aa,al⟩ := close a ha
    have e := neq a ha
    have ni : G.E r a ≠ i := fun w =>
      t.miss av aa (G.rev rv ((nbr_mem G.good).mpr ⟨av,e,w⟩)) sr
    have nk : G.E r a ≠ k := by
      intro w
      have f : 15 ≤ G.d r k := al r (G.rev rv ((nbr_mem G.good).mpr ⟨av,e,w⟩))
      omega
    exact (List.mem_erase_of_ne nk).mpr ((List.mem_erase_of_ne ni).mpr
      (G.good.uses r rv a av (Ne.symm e)))
  have cap : ∀ d ∈ Q, (fiber (G.E r) d L).length ≤ 14 := by
    intro c hc
    have c' := List.mem_of_mem_erase hc
    have ci : c ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ c')
    have low := sr.2 c (List.mem_of_mem_erase c') ci
    have s : fiber (G.E r) c L ⊆ G.N r c := by
      intro a ha
      obtain ⟨al,e⟩ := inFiber.mp ha
      exact (nbr_mem G.good).mpr ⟨(close a al).1,neq a al,e⟩
    exact Nat.le_trans ((List.filter_sublist.nodup nd).length_le_of_subset s)
      (Nat.le_of_eq ((degree_list G.good c r rv).symm.trans low))
  have le := countColors used cap
  omega

end Schur.F59

namespace Schur.F59
variable {G : F59} {i j k u v r x y : Nat}

theorem Third.allSolo (t : G.Third i j k) (rv : r ∈ G.V) (sr : G.Solo r i)
    (xv : x ∈ G.V) (hx : G.Meets x k) :
    (∀ z ∈ G.N x k, G.Solo z i) ∨ (∀ z ∈ G.N x k, G.Solo z j) := by
  obtain ⟨y,h⟩ := G.pick xv (i:=k) (Nat.le_trans (by decide : 1 ≤ 15) hx)
  have yv := ((nbr_mem G.good).mp h).1
  have s : G.One y := by
    apply Classical.byContradiction
    intro no
    exact t.noPair rv sr xv hx h (t.buf x xv k t.kp hx y h no)
  rcases t.either y yv with a|a|a
  · exact Or.inl (t.same xv hx h a)
  · exact Or.inr (t.swap.same xv hx h a)
  obtain ⟨b,_,q⟩ := s
  have hi : 15 ≤ G.d y i := a.1
  have hj : 15 ≤ G.d y j := a.2
  have ij := t.ij
  by_cases e : i=b
  · have := q.2 j t.jp (by omega);omega
  have := q.2 i t.ip e
  omega

theorem Third.exactExtra (t : G.Third i j k) (rv : r ∈ G.V) (sr : G.Solo r i)
    (xv : x ∈ G.V) (hx : G.Meets x k) : G.d x k = 15 := by
  obtain ⟨y,h⟩ := G.pick xv (i:=k) (Nat.le_trans (by decide : 1 ≤ 15) hx)
  have lo : G.d x k ≠ 16 :=
    fun a => t.noPair rv sr xv hx h (t.full x xv k t.kp a y h)
  have := G.cap xv t.kp
  unfold Meets at hx;omega

theorem Third.atLeast (t : G.Third i j k) (side : OneSideForbidden)
    (xv : x ∈ G.V) (hx : G.Meets x k) (a : ∀ z ∈ G.N x k, G.Solo z i) :
    16 ≤ (G.lowSet j).length := by
  obtain ⟨y,hy,sy⟩ := t.swap.arrives side xv hx
  obtain ⟨yv,_,e⟩ := (nbr_mem G.good).mp hy
  have fresh : y ∉ G.N x k := fun w => t.jk (e.symm.trans ((nbr_mem G.good).mp w).2.2)
  have nd := List.nodup_cons.mpr ⟨fresh,(G.good.neighbors xv k).vertices⟩
  have sub : y::G.N x k ⊆ G.lowSet j := by
    intro z hz
    have u : z ∈ G.V ∧ G.Solo z i := by
      rcases List.mem_cons.mp hz with rfl|h
      · exact ⟨yv,sy⟩
      exact ⟨((nbr_mem G.good).mp h).1,a z h⟩
    have low := u.2.2 j t.jp (Ne.symm t.ij)
    exact G.inLowSet.mpr ⟨u.1,by omega⟩
  have le := nd.length_le_of_subset sub
  rw [List.length_cons] at le
  have hi : 15 ≤ (G.N x k).length := Nat.le_trans hx (Nat.le_of_eq (degree_list G.good k x xv))
  omega

theorem Third.main (t : G.Third i j k) (side : OneSideForbidden)
    (rv : r ∈ G.V) (sr : G.Solo r i) (xv : x ∈ G.V) (hx : G.Meets x k) :
    G.d x i = 15 ∧ G.d x j = 15 ∧ G.d x k = 15 ∧
    (((∀ z ∈ G.N x k, G.Solo z i) ∧ 16 ≤ (G.lowSet j).length) ∨
      ((∀ z ∈ G.N x k, G.Solo z j) ∧ 16 ≤ (G.lowSet i).length)) := by
  refine ⟨t.exactMain side xv hx,t.swap.exactMain side xv hx,t.exactExtra rv sr xv hx,?_⟩
  rcases t.allSolo rv sr xv hx with a|a
  · exact Or.inl ⟨a,t.atLeast side xv hx a⟩
  exact Or.inr ⟨a,t.swap.atLeast side xv hx a⟩

end Schur.F59

namespace Schur.F59
open Reach
variable {G : F59} {i j k x y : Nat}

/-- The i-neighbourhood of a solo-j vertex contains no solo-i vertex.
It has fourteen vertices, so from any vertex inside it at least three
edges of colour k stay inside it. -/
theorem Third.notMono (t : G.Third i j k) (side : OneSideForbidden)
    (xv : x ∈ G.V) (hx : G.Meets x k) (a : ∀ z ∈ G.N x k, G.Solo z i) : False := by
  obtain ⟨y,yn,p⟩ := t.arrives side xv hx
  have yv := ((nbr_mem G.good).mp yn).1
  have xn : x ∈ G.N y i := G.rev xv yn
  have d : (G.N y i).length = 14 :=
    (degree_list G.good i y yv).symm.trans (p.2 i t.ip t.ij)
  have q : (G.N y i).length ≤ 11 + deg G.E (G.N y i) k x :=
    (Charge.threeDegree (G.good.neighbors yv i) (by rw [List.length_erase_of_mem t.ip,G.p])
      ((List.mem_erase_of_ne (Ne.symm t.ik)).mpr t.kp) xn).2
  obtain ⟨z,zh,xz,e⟩ := deg_pos (by omega : 0 < deg G.E (G.N y i) k x)
  have zv := ((nbr_mem G.good).mp zh).1
  have zi := a z ((nbr_mem G.good).mpr ⟨zv,Ne.symm xz,e⟩)
  have h : 15 ≤ G.d y i := t.full z zv i t.ip zi.1 y (G.rev yv zh)
  have := p.2 i t.ip t.ij
  omega

/-- The two-way fork has no vertex high in a third colour. -/
theorem Third.impossible (t : G.Third i j k) (side : OneSideForbidden)
    (xv : x ∈ G.V) (hx : G.Meets x k) : False := by
  obtain ⟨r,h,sr⟩ := t.swap.arrives side xv hx
  have rv := ((nbr_mem G.good).mp h).1
  rcases t.allSolo rv sr xv hx with a|a
  · exact t.notMono side xv hx a
  exact t.swap.notMono side xv hx a

theorem Sides.twoOnly (t : G.Sides i j) (side : OneSideForbidden) (xv : x ∈ G.V)
    (kp : k ∈ G.P) (hi : G.Meets x k) : k=i ∨ k=j := by
  by_cases ki : k=i
  · exact Or.inl ki
  by_cases kj : k=j
  · exact Or.inr kj
  have a : G.Third i j k := ⟨t,kp,Ne.symm ki,Ne.symm kj⟩
  exact (a.impossible side xv hi).elim

end Schur.F59
