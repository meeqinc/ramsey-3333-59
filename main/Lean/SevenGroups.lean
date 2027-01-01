import SevenWeight

namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y r : Nat}

structure Seven (G : F59) (c : Nat) : Prop extends CommonPattern G c where
  buf : G.Buffered
  near : ∀ v ∈ G.V, G.Solo v c → 7 ≤ deg G.E (G.exList c) c v
  mixed : MixedSideForbidden 15
  has : ∃ v ∈ G.V, G.Solo v c

namespace Seven

theorem soloMem (n : G.Seven c) : v ∈ G.soloSet c ↔ v ∈ G.V ∧ G.Solo v c := by
  have cap := G.excLe c v
  simp only [soloSet,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨vv,h⟩
    exact ⟨vv,G.zeroExc n.cp vv (by omega)⟩
  rintro ⟨vv,s⟩
  have q := (G.excCommon n.cp vv).mpr s
  exact ⟨vv,by omega⟩

theorem noBig (n : G.Seven c) : G.moreList c = [] := by
  cases h : G.moreList c with
  | nil => rfl
  | cons a L =>
    have v : a ∈ G.moreList c := by rw [h];simp
    obtain ⟨vv,t⟩ := G.inMore.mp v
    have := n.noMore vv
    omega

theorem parts (n : G.Seven c) (t : G.Triple c i j k) (f : Nat → Nat) :
    total G.V f = total (G.soloSet c) f + total (G.singleList c i) f +
      total (G.singleList c j) f + total (G.singleList c k) f := by
  have e : total (G.exList c) f + total (G.soloSet c) f = total G.V f :=
    splitSum G.V (fun v => decide (G.exc c v=1)) f
  rw [t.splitSum,n.noBig,total_nil] at e
  omega

theorem degrees (n : G.Seven c) (t : G.Triple c i j k) (v) :
    deg G.E (G.exList c) c v = deg G.E (G.singleList c i) c v +
      deg G.E (G.singleList c j) c v + deg G.E (G.singleList c k) c v := by
  unfold deg;rw [t.splitSum,n.noBig,total_nil,Nat.add_zero]

theorem route (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (atLeast : 3 ≤ deg G.E (G.singleList c i) c v)
    (other : 0 < deg G.E (G.singleList c j) c v) :
    deg G.E (G.singleList c i) c v ≤ 5 ∧ deg G.E (G.singleList c j) c v ≤ 1 := by
  let A := hit G.E c v (G.singleList c i)
  let B := hit G.E c v (G.singleList c j)
  have an : A.Nodup := List.filter_sublist.nodup (G.singleN c i)
  have bn : B.Nodup := List.filter_sublist.nodup (G.singleN c j)
  have ae : A.length = _ := hit_len
  have be : B.length = _ := hit_len
  have sub {u} (a) (h : u ∈ hit G.E c v (G.singleList c a)) : u ∈ G.N v c := by
    obtain ⟨s,d,e⟩ := mem_hit.mp h
    exact (nbr_mem G.good).mpr ⟨G.singleV c a s,Ne.symm d,e⟩
  have av : A ⊆ G.N v c := fun _ h => sub i h
  have bv : B ⊆ G.N v c := fun _ h => sub j h
  have l : 15 ≤ (G.N v c).length := Nat.le_trans (n.hi v vv)
    (Nat.le_of_eq (degree_list G.good c v vv))
  have g := G.good.neighbors vv c
  have p : (G.P.erase c).length=3 := by rw [List.length_erase_of_mem n.cp,G.p]
  have cl : Clean G.E (G.N v c) c :=
    inStar G.good vv (fun _ h => ((nbr_mem G.good).mp h).1)
      (fun _ h => ⟨Ne.symm ((nbr_mem G.good).mp h).2.1,((nbr_mem G.good).mp h).2.2⟩)
  have link : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ G.E a b = k := by
    intro a ha b hb
    obtain ⟨ne,e⟩ := t.singleLinks n.buf n.hi a (mem_hit.mp ha).1 b (mem_hit.mp hb).1
    exact ⟨ne,e.resolve_left (cl a (av ha) b (bv hb) ne)⟩
  rw [← ae,← be]
  constructor
  · obtain ⟨b,hb⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < B.length)
    apply Nat.le_trans _ (Charge.threeDegree g p t.kp (bv hb)).1
    rw [← hit_len]
    apply card_subset an
    intro a ha
    have d := link a ha b hb
    exact mem_hit.mpr ⟨av ha,Ne.symm d.1,(g.symm b (bv hb) a (av ha)).trans d.2⟩
  exact Nat.le_of_not_gt fun sz => Fan.no23 g p l k t.kp A B an bn av bv (by omega) sz link


-- If all three groups occur in one neighbourhood then each group
-- uses only a single colour on its internal edges.
theorem sharedClean (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (other : 0 < deg G.E (G.singleList c j) c v) :
    Clean G.E (hit G.E c v (G.singleList c i)) k := by
  obtain ⟨x,hx,ne,ex⟩ := deg_pos other
  have xv := G.singleV c j hx
  apply inStar G.good xv (List.filter_sublist.subset.trans (G.singleV c i))
  intro y hy
  obtain ⟨a,b,e⟩ := mem_hit.mp hy
  obtain ⟨xy,col⟩ := t.rotate.reflect.singleLinks n.buf n.hi x hx y a
  have no := G.good.triangle v vv x xv y (G.singleV c i a) ne b xy (ex.trans e.symm)
  rw [ex] at no
  exact ⟨xy,col.resolve_left no⟩

theorem allSmall (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (b : 0 < deg G.E (G.singleList c j) c v)
    (d : 0 < deg G.E (G.singleList c k) c v) :
    deg G.E (G.singleList c i) c v ≤ 2 := by
  let A := hit G.E c v (G.singleList c i)
  have nd : A.Nodup := List.filter_sublist.nodup (G.singleN c i)
  have sub : A ⊆ G.V := List.filter_sublist.subset.trans (G.singleV c i)
  have a := trim G.good nd (fun _ h => sub h) (hitFree vv (G.singleV c i))
  have u := trim a nd (fun _ h => h) (n.sharedClean t vv b)
  have w := trim u nd (fun _ h => h) (n.sharedClean t.reflect vv d)
  rw [←hit_len]
  exact step zero w (by
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne t.jk).mpr t.jp),
      List.length_erase_of_mem t.kp,List.length_erase_of_mem t.cp,G.p])

theorem choose (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (h : 7 ≤ deg G.E (G.exList c) c v)
    (a : 3 ≤ deg G.E (G.singleList c i) c v) :
    7 ≤ deg G.E (G.singleList c i) c v ∧
    deg G.E (G.singleList c j) c v = 0 ∧ deg G.E (G.singleList c k) c v = 0 := by
  rw [n.degrees t] at h
  have q := n.allSmall t vv
  have l := n.route t vv a
  have r := n.route t.reflect vv a
  omega

theorem pick (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (h : 7 ≤ deg G.E (G.exList c) c v) :
    7 ≤ deg G.E (G.singleList c i) c v ∨ 7 ≤ deg G.E (G.singleList c j) c v ∨
    7 ≤ deg G.E (G.singleList c k) c v := by
  have e := n.degrees t v
  have a := n.choose t vv h
  have b := n.choose t.rotate vv h
  have d := n.choose t.rotate.rotate vv h
  omega

theorem only (n : G.Seven c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (h : 7 ≤ deg G.E (G.exList c) c v)
    (a : 0 < deg G.E (G.singleList c i) c v) :
    deg G.E (G.singleList c i) c v = deg G.E (G.exList c) c v ∧
    deg G.E (G.singleList c j) c v = 0 ∧ deg G.E (G.singleList c k) c v = 0 := by
  have e := n.degrees t v
  rcases n.pick t vv h with b|b|b
  · have q := n.choose t vv h (by omega); omega
  · have q := n.choose t.rotate vv h (by omega); omega
  have q := n.choose t.rotate.rotate vv h (by omega); omega

theorem asg (n : G.Seven c) (t : G.Triple c i j k) (h : v ∈ G.assigned c i) :
    7 ≤ deg G.E (G.singleList c i) c v ∧ deg G.E (G.singleList c j) c v = 0 ∧
      deg G.E (G.singleList c k) c v = 0 := by
  obtain ⟨p,s⟩ := mem_around.mp h
  obtain ⟨vv,u⟩ := n.soloMem.mp p
  have a := n.near v vv u
  have b := n.only t vv a s
  omega

theorem existsFirst (n : G.Seven c) : ∃ i j k, G.Triple c i j k ∧ G.serves c i := by
  obtain ⟨v,vv,s⟩ := n.has
  obtain ⟨i,j,k,t⟩ := G.takeThree n.cp
  have p := n.soloMem.mpr ⟨vv,s⟩
  rcases n.pick t vv (n.near v vv s) with h|h|h
  · exact ⟨i,j,k,t,v,mem_around.mpr ⟨p,by omega⟩⟩
  · exact ⟨j,k,i,t.rotate,v,mem_around.mpr ⟨p,by omega⟩⟩
  exact ⟨k,i,j,t.rotate.rotate,v,mem_around.mpr ⟨p,by omega⟩⟩
theorem witness (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i) :
    ∃ L : List Nat, L.Nodup ∧ L ⊆ G.singleList c i ∧ 7 ≤ L.length ∧ Clean G.E L c := by
  obtain ⟨v,h⟩ := w
  exact ⟨hit G.E c v (G.singleList c i),List.filter_sublist.nodup (G.singleN c i),
    List.filter_sublist.subset,by rw [hit_len];exact (n.asg t h).1,
    hitFree (G.soloV c (mem_around.mp h).1) (G.singleV c i)⟩

theorem sends (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (a : v ∈ G.singleList c j) : 2 ≤ deg G.E (G.singleList c i) c v := by
  obtain ⟨L,nd,sub,len,cl⟩ := n.witness t w
  have l := (t.singleLinks n.buf n.hi).flip G.good (G.singleV c i) (G.singleV c j)
  have b := cleanReach t.cp t.kp nd (sub.trans (G.singleV c i)) cl (G.singleV c j a)
    (fun x h => l v a x (sub h))
  have h := subsetSum nd sub (bit G.E c v)
  change deg G.E L c v ≤ deg G.E (G.singleList c i) c v at h
  omega

theorem notSent (_n : G.Seven c) (_t : G.Triple c i j k) (w : ¬G.serves c i)
    (a : v ∈ G.singleList c i) : deg G.E (G.soloSet c) c v = 0 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,h,nu,e⟩ := deg_pos (Nat.pos_of_ne_zero ne)
  exact w ⟨u,link G.good (G.singleV c i a) (G.soloV c h) nu e a h⟩

theorem entire (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (b : ¬G.serves c j) (a : v ∈ G.singleList c j) :
    G.N v c ⊆ G.singleList c i := by
  have vv := G.singleV c j a
  have z := n.notSent t.rotate b a
  have e : G.d v c = deg G.E (G.soloSet c) c v + deg G.E (G.singleList c i) c v +
      deg G.E (G.singleList c j) c v + deg G.E (G.singleList c k) c v := n.parts t (bit G.E c v)
  have ex := n.degrees t v
  have h : 15 ≤ G.d v c := n.hi v vv
  have r := n.only t vv (by omega) (by have := n.sends t w a;omega)
  have sz := degree_list G.good c v vv
  intro x hx
  apply Classical.byContradiction
  intro miss
  have s : (hit G.E c v (G.singleList c i)).length ≤ ((G.N v c).erase x).length := by
    apply card_subset (List.filter_sublist.nodup (G.singleN c i))
    intro y hy
    have ne : y ≠ x := fun eq => miss (eq ▸ (mem_hit.mp hy).1)
    exact (List.mem_erase_of_ne ne).mpr (hitToN (G.singleV c i) hy)
  rw [hit_len,List.length_erase_of_mem hx] at s
  change G.d v c = (G.N v c).length at sz
  omega

theorem witnessesToward (n : G.Seven c) (ip : i ∈ G.P.erase c)
    (vv : v ∈ G.V) (xv : x ∈ G.V) (vx : v ≠ x) (e : G.E v x = i) :
    2 ≤ deg G.E (G.N x c) i v := by
  have ne : c ≠ i := fun q => G.good.colors.not_mem_erase (q.symm ▸ ip)
  have s := starLower G.good G.p vv (List.mem_of_mem_erase ip) n.cp ne
    ((nbr_mem G.good).mpr ⟨xv,Ne.symm vx,e⟩)
  have d := (n.lowDegrees vv ip).1
  rw [Charge.interchange G.good xv vv]
  change G.d v i ≤ deg G.E (G.N v i) c x + 11 at s
  change 2 ≤ deg G.E (G.N v i) c x
  omega

theorem thirdGone (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (b : ¬G.serves c j) (a : v ∈ G.singleList c j) (u : x ∈ G.singleList c k) : False := by
  have f := n.entire t w b a
  obtain ⟨ne,h|h⟩ := t.rotate.singleLinks n.buf n.hi v a x u
  · exact t.reflect.distinct (f ((nbr_mem G.good).mpr ⟨G.singleV c k u,Ne.symm ne,h⟩))
      (by exact u) rfl
  have xv := G.singleV c k u
  have vv := G.singleV c j a
  have z := n.witnessesToward t.ip xv vv (Ne.symm ne) ((G.good.symm x xv v vv).trans h)
  obtain ⟨y,hy,_,ey⟩ := deg_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) z)
  rcases (t.rotate.rotate.singleLinks n.buf n.hi x u y (f hy)).2 with d|d
  · exact t.ci (d.symm.trans ey)
  exact t.ij (ey.symm.trans d)

theorem avoid (n : G.Seven c) (t : G.Triple c i j k) (s : v ∈ G.assigned c i)
    (a : w ∈ G.singleList c j) : v ≠ w ∧ G.E v w ≠ c := by
  have z := G.separateP (G.assignedSub c i s) a
  exact ⟨z,fun e => zeroBit (n.asg t s).2.1 a z e⟩

theorem incoming (_n : G.Seven c) (_t : G.Triple c i j k) (a : v ∈ G.singleList c i) :
    hit G.E c v (G.soloSet c) ⊆ G.assigned c i := by
  intro x h
  obtain ⟨s,ne,e⟩ := mem_hit.mp h
  exact link G.good (G.singleV c i a) (G.soloV c s) ne e a s

theorem localCap (n : G.Seven c) (t : G.Triple c i j k)
    (a : v ∈ G.singleList c i) :
    deg G.E (G.soloSet c) c v + deg G.E (G.singleList c i) c v ≤ 14 := by
  let S := hit G.E c v (G.soloSet c)
  let T := hit G.E c v (G.singleList c i)
  have sn : S.Nodup := List.filter_sublist.nodup (G.soloN c)
  have tn : T.Nodup := List.filter_sublist.nodup (G.singleN c i)
  have st : ∀ x ∈ S, ∀ y ∈ T, x ≠ y := fun _ h _ u => G.separateP (mem_hit.mp h).1 (mem_hit.mp u).1
  have sub : S ++ T ⊆ G.N v c := by
    intro x h
    exact (List.mem_append.mp h).elim (fun z => hitToN (G.soloV c) z) (fun z => hitToN (G.singleV c i) z)
  have vv := G.singleV c i a
  have ip := List.mem_of_mem_erase t.ip
  have d := (G.secondProfile t.cp ip t.ci n.hi n.no (n.off i ip t.ci) vv (n.fromGroup a)).1
  apply Nat.le_of_not_gt
  intro big
  apply G.mixedSideNot n.mixed t.cp ip t.ci n.hi vv d (S++T)
    (List.nodup_append.mpr ⟨sn,tn,st⟩) sub
  · rw [List.length_append]
    unfold S T
    rw [hit_len,hit_len]
    exact big
  intro z h
  rcases List.mem_append.mp h with h|h
  · exact Or.inl ⟨c,n.cp,(n.soloMem.mp (mem_hit.mp h).1).2⟩
  exact Or.inr (n.fromGroup (mem_hit.mp h).1)

theorem sizes (n : G.Seven c) (t : G.Triple c i j k) (d : G.singleList c k = []) :
    (G.soloSet c).length + (G.singleList c i).length + (G.singleList c j).length = 59 := by
  have q := n.parts t (fun _ => 1)
  simp only [total_const,Nat.mul_one,G.n,d,List.length_nil,Nat.add_zero] at q
  exact q.symm

theorem flow (n : G.Seven c) (t : G.Triple c i j k) (d : G.singleList c k = []) :
    (G.soloSet c).length * 7 ≤ total (G.singleList c i) (deg G.E (G.soloSet c) c) +
      total (G.singleList c j) (deg G.E (G.soloSet c) c) := by
  rw [cross_sum G.good (G.singleV c i) (G.soloV c),
      cross_sum G.good (G.singleV c j) (G.soloV c),← total_add,← total_const]
  apply total_le
  intro v h
  have z := n.near v (G.soloV c h) (n.soloMem.mp h).2
  rw [n.degrees t,d] at z
  simpa [deg] using z

theorem boundedByOther (n : G.Seven c) (t : G.Triple c i j k)
    (cl : Clean G.E (G.singleList c j) c) (a : v ∈ G.singleList c i) :
    deg G.E (G.soloSet c) c v + (G.singleList c j).length ≤ 16 := by
  rw [← hit_len]
  exact twoCleanCap n.cp (List.filter_sublist.nodup (G.soloN c))
    (List.filter_sublist.subset.trans (G.soloV c))
    (G.singleN c j) (G.singleV c j)
    (hitFree (G.singleV c i a) (G.soloV c)) cl
    (fun _ h _ b => n.avoid t (n.incoming t a h) b)

theorem notLarge (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (d : G.singleList c k = []) (a : 11 ≤ (G.singleList c i).length)
    (b : 11 ≤ (G.singleList c j).length) : False := by
  have l := t.singleLinks n.buf n.hi
  have cut : Cut G.E G.V G.P (G.singleList c i) (G.singleList c j) c k :=
    ⟨G.good,G.p,n.cp,List.mem_of_mem_erase t.kp,t.rotate.rotate.ci,
      fun _ h => G.singleV c i h,fun _ h => G.singleV c j h,G.singleN c i,G.singleN c j,
      a,b,fun x h y e => (l x h y e).1,fun x h y e => (l x h y e).2⟩
  have u := TwoAcross.sizes cut
  rcases omitted cut with h|h
  · have p := n.flow t d
    have count := n.sizes t d
    have xi := total_le (L:=G.singleList c i) (f:=deg G.E (G.soloSet c) c)
      (g:=fun _ => 5) (fun v av => by have := n.boundedByOther t h.2 av;omega)
    have xj := total_le (L:=G.singleList c j) (f:=deg G.E (G.soloSet c) c)
      (g:=fun _ => 5) (fun v av => by have := n.boundedByOther t.rotate.reflect h.1 av;omega)
    rw [total_const] at xi xj
    omega
  obtain ⟨L,nd,sub,h8,cl⟩ := n.witness t w
  have q := small G.good G.p n.cp (List.mem_of_mem_erase t.kp) t.rotate.rotate.ci nd
    (fun _ q => G.singleV c i (sub q)) cl (fun a ha b hb => h.1 a (sub ha) b (sub hb))
  omega



theorem towardTwo (n : G.Seven c) (t : G.Triple c i j k)
    (a : G.serves c i) (b : G.serves c j) (u : x ∈ G.singleList c k) :
    deg G.E (G.singleList c i) c x = 2 := by
  have r := n.sends t.reflect a u
  have s := n.sends t.rotate b u
  have h := n.route t (G.singleV c k u)
  omega

-- In the three-target case every member of the first type must
-- lie in the same independent set. A neighbour outside that set
-- would be a third contact wherever there are exactly two.
theorem allInWitness (n : G.Seven c) (t : G.Triple c i j k)
    (a : G.serves c i) (b : G.serves c j) (d : G.serves c k) :
    Clean G.E (G.singleList c i) c := by
  obtain ⟨L,nd,sub,len,cl⟩ := n.witness t a
  have allIn : G.singleList c i ⊆ L := by
    intro z hz
    apply Classical.byContradiction
    intro miss
    have seen := n.sends t.rotate.reflect b hz
    obtain ⟨u,hu,ne,e⟩ := deg_pos (by omega : 0 < deg G.E (G.singleList c j) c z)
    have pair := n.towardTwo t.reflect a d hu
    have l := (t.singleLinks n.buf n.hi).flip G.good (G.singleV c i) (G.singleV c j)
    have r := cleanReach t.cp t.kp nd (sub.trans (G.singleV c i)) cl
      (G.singleV c j hu) (fun x h => l u hu x (sub h))
    have small : L ⊆ (G.singleList c i).erase z := by
      intro x hx
      exact (List.mem_erase_of_ne (by intro f; exact miss (f ▸ hx))).mpr (sub hx)
    have s := subsetSum nd small (bit G.E c u)
    change total (G.singleList c i) (bit G.E c u) = 2 at pair
    have ed := (G.good.symm u (G.singleV c j hu) z (G.singleV c i hz)).trans e
    have edge : bit G.E c u z = 1 := by simp [bit,Ne.symm ne,ed]
    rw [total_erase hz,edge] at pair
    unfold deg at r
    omega
  exact fun v hv w hw => cl v (allIn hv) w (allIn hw)

theorem notThree (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i)
    (a : v ∈ G.singleList c j) (u : x ∈ G.singleList c k) : False := by
  by_cases b : G.serves c j
  · by_cases d : G.serves c k
    · have cl := n.allInWitness t w b d
      have cj := n.allInWitness t.rotate b d w
      obtain ⟨p,hp⟩ := w
      obtain ⟨z,hz,_,_⟩ := deg_pos (mem_around.mp hp).2
      have low := n.towardTwo t.rotate b d hz
      have other := n.towardTwo t.rotate.rotate.reflect d b hz
      have count := n.boundedByOther t cj hz
      obtain ⟨q,hq⟩ := b
      have many := Nat.le_trans (n.asg t.rotate hq).1 (degCard (G:=G) (i:=c) (v:=q) _)
      have no : deg G.E (G.singleList c i) c z = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        obtain ⟨y,hy,r,e⟩ := deg_pos h
        exact cl z hz y hy r e
      have e : G.d z c = deg G.E (G.soloSet c) c z + deg G.E (G.singleList c i) c z +
        deg G.E (G.singleList c j) c z + deg G.E (G.singleList c k) c z := n.parts t (bit G.E c z)
      have hi : 15 ≤ G.d z c := n.hi z (G.singleV c i hz)
      omega
    exact n.thirdGone t.reflect w d u a
  exact n.thirdGone t w b a u
theorem otherPresent (n : G.Seven c) (t : G.Triple c i j k) (w : G.serves c i) :
    G.singleList c j ≠ [] ∨ G.singleList c k ≠ [] := by
  obtain ⟨p,hp⟩ := w
  obtain ⟨x,h,_,_⟩ := deg_pos (mem_around.mp hp).2
  have l := n.localCap t h
  have hi : 15 ≤ G.d x c := n.hi x (G.singleV c i h)
  have e : G.d x c = deg G.E (G.soloSet c) c x + deg G.E (G.singleList c i) c x +
      deg G.E (G.singleList c j) c x + deg G.E (G.singleList c k) c x := n.parts t (bit G.E c x)
  by_cases a : G.singleList c j = []
  · refine Or.inr ?_
    intro b
    rw [a,b,show deg G.E [] c x=0 from rfl] at e
    omega
  exact Or.inl a

theorem twoGroups (n : G.Seven c) :
    ∃ i j k, G.Triple c i j k ∧ G.serves c i ∧ G.singleList c j ≠ [] ∧ G.singleList c k = [] := by
  obtain ⟨i,j,k,t,w⟩ := n.existsFirst
  have clear {u v} (z : G.Triple c i u v) (b : G.singleList c u ≠ []) : G.singleList c v = [] := by
    obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil _ b
    apply Classical.byContradiction
    intro e
    obtain ⟨y,a⟩ := List.exists_mem_of_ne_nil _ e
    exact n.notThree z w h a
  rcases n.otherPresent t w with d|d
  · exact ⟨i,j,k,t,w,d,clear t d⟩
  exact ⟨i,k,j,t.reflect,w,d,clear t.reflect d⟩
end Seven
end Schur.F59
