import DoubleHit

/-! Boundary expansion in a single colour of a triangle-free four-colouring.
    When each low vertex has at most k high neighbours, every independent
    set of at least eight low vertices reaches at least 25-4k low vertices.
    All degree estimates in this file use elementary Ramsey bounds only. -/

namespace Schur
namespace Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P A B W : List Nat} {x y z i j k : Nat}

theorem lengthSum (a : A.Nodup) (b : B.Nodup) (av : A ⊆ V) (bv : B ⊆ V)
    (dis : ∀ u ∈ A, ∀ v ∈ B, u ≠ v) : A.length + B.length ≤ V.length := by
  rw [← List.length_append]
  apply card_subset (List.nodup_append.mpr ⟨a,b,dis⟩)
  intro u hu
  exact (List.mem_append.mp hu).elim (fun h => av h) (fun h => bv h)

theorem lower (g : Good E V P) (xv : x ∈ V) (ip : i ∈ P)
    {m b : Nat} (size : P.length = m+1) (bound : Bound m b) :
    V.length ≤ deg E V i x + m*b + 1 := by
  have h := sum_degrees g x xv
  rw [total_erase ip] at h
  have small : total (P.erase i) (fun j => deg E V j x) ≤ total (P.erase i) (fun _ => b) := by
    apply total_le
    intro j jp
    rw [degree_list g j x xv]
    have jP := List.mem_of_mem_erase jp
    exact bound (g.neighbors xv j) (by rw [List.length_erase_of_mem jP,size];omega)
  rw [total_const,List.length_erase_of_mem ip,size,Nat.add_sub_cancel] at small
  omega

theorem deg_pos (d : 0 < deg E A i x) :
    ∃ y ∈ A, x ≠ y ∧ E x y = i := by
  rw [← hit_len,List.length_pos_iff_exists_mem] at d
  simpa only [mem_hit] using d

/-- In a three-colouring on eight or more vertices one vertex sees all
three colours. If not, a vertex missing a colour has four equal neighbours;
each of these four sees all three colours. -/
theorem allColours (g : Good E A P) (p : P.length = 3) (len : 8 ≤ A.length) :
    ∃ r ∈ A, ∀ c ∈ P, ∃ x ∈ A, r ≠ x ∧ E r x = c := by
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
  by_cases all : ∀ c ∈ P, 0 < deg E A c u
  · exact ⟨u,hu,fun c hc => deg_pos (all c hc)⟩
  have big : ∃ j ∈ P, 4 ≤ deg E A j u := by
    apply Classical.byContradiction
    intro bad
    apply all
    intro i ip
    have h := sum_degrees g u hu
    rw [total_erase ip] at h
    have t : total (P.erase i) (fun j => deg E A j u) ≤ total (P.erase i) (fun _ => 3) := by
      apply total_le
      intro j jp
      have hn : ¬4 ≤ deg E A j u := fun k => bad ⟨j,List.mem_of_mem_erase jp,k⟩
      omega
    rw [total_const,List.length_erase_of_mem ip,p] at t
    omega
  obtain ⟨j,jp,big⟩ := big
  have size : 4 ≤ (nbr E A u j).length := by rw [degree_list g j u hu] at big; exact big
  obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (nbr E A u j).length)
  obtain ⟨ra,ne,e⟩ := (nbr_mem g).mp hr
  refine ⟨r,ra,?_⟩
  intro c cp
  by_cases equal : c = j
  · subst c; exact ⟨u,hu,ne,(g.symm r ra u hu).trans e⟩
  have cm := (List.mem_erase_of_ne equal).mpr cp
  have t := lower (g.neighbors hu j) hr cm (m:=1)
    (by rw [List.length_erase_of_mem jp,p]) (step zero)
  change (nbr E A u j).length ≤ deg E (nbr E A u j) c r + 1 * 2 + 1 at t
  obtain ⟨w,hw,rw,ec⟩ := deg_pos (by omega : 0 < deg E (nbr E A u j) c r)
  exact ⟨w,((nbr_mem g).mp hw).1,rw,ec⟩

def around (E : Edges) (i : Nat) (L A : List Nat) : List Nat :=
  L.filter (fun x => decide (0 < deg E A i x))

@[simp] theorem mem_around : x ∈ around E i V A ↔ x ∈ V ∧ 0 < deg E A i x := by
  simp [around]

theorem link (g : Good E V P) (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y)
    (e : E x y = i) (xa : x ∈ A) {L} (yl : y ∈ L) : y ∈ around E i L A := by
  apply mem_around.mpr
  refine ⟨yl,?_⟩
  rw [← hit_len, List.length_pos_iff_exists_mem]
  exact ⟨x,mem_hit.mpr ⟨xa,Ne.symm ne,(g.symm y yv x xv).trans e⟩⟩

theorem apart (cl : Clean E A i) {L} :
    ∀ a ∈ A, ∀ b ∈ around E i L A, a ≠ b := by
  intro a ha b hb e
  subst b
  obtain ⟨x,hx,ax,ex⟩ := deg_pos (mem_around.mp hb).2
  exact cl a ha x hx ax ex

theorem starLower (g : Good E V P) (p : P.length = 4) (xv : x ∈ V)
    (jp : j ∈ P) (ip : i ∈ P) (ne : i ≠ j)
    (yw : y ∈ nbr E V x j) :
    deg E V j x ≤ deg E (nbr E V x j) i y + 11 := by
  have t := lower (g.neighbors xv j) yw ((List.mem_erase_of_ne ne).mpr ip) (m:=2)
    (by rw [List.length_erase_of_mem jp,p]) (step (step zero))
  rw [degree_list g j x xv]
  exact t

theorem localSum (g : Good E V P) (av : A ⊆ V) (xv : x ∈ V)
    (notin : x ∉ A) : total P (fun j => deg E A j x) = A.length := by
  unfold deg
  rw [swap_sum P A (fun j => bit E j x)]
  have cnt (y : Nat) (hy : y ∈ A) : total P (fun i => bit E i x y) = 1 := by
    have ne : x ≠ y := fun e => notin (e.symm ▸ hy)
    have count (Q : List Nat) : total Q (fun i => bit E i x y) = Q.count (E x y) := by
      induction Q with
      | nil => simp
      | cons c Q ih =>
        rw [total_cons,ih,List.count_cons]
        by_cases e : E x y = c
        · subst c;simp [bit,ne,Nat.add_comm]
        · simp [bit,ne,e,Ne.symm e]
    rw [count,g.colors.count,ite_eq_left (g.uses x xv y (av hy) ne)]
  rw [total_eq cnt,total_const,Nat.mul_one]

end Reach
end Schur

namespace Schur.F59
open DoubleHit Reach TwoAcross
variable (G : F59) {A : List Nat} {x y r i j k : Nat}

def FewContacts (i k : Nat) : Prop :=
  ∀ x ∈ G.lowSet i, deg G.E (G.richSet i) i x ≤ k

theorem lowNodup (i) : (G.lowSet i).Nodup := List.filter_sublist.nodup G.good.vertices
theorem lowSub (i) : G.lowSet i ⊆ G.V := List.filter_sublist.subset

theorem lowBound (few : G.FewContacts i k) (hx : x ∈ G.lowSet i) :
    G.d x i ≤ deg G.E (G.lowSet i) i x + k := by
  have v := few x hx
  have h : deg G.E (G.richSet i) i x + deg G.E (G.lowSet i) i x = G.d x i :=
    splitSum G.V (fun v => decide (G.Meets v i)) (bit G.E i x)
  omega

theorem otherReach (few : G.FewContacts i k) (ip : i ∈ G.P) (jp : j ∈ G.P) (ij : i ≠ j)
    (al : A ⊆ G.lowSet i) (ra : r ∈ A) (xa : x ∈ A) (ne : r ≠ x) (e : G.E r x = j) :
    G.d r j ≤ deg G.E (around G.E i (G.lowSet i) A) j r + (11+k) := by
  let W := G.N r j
  let D := around G.E i (G.lowSet i) A
  have rv := G.lowSub i (al ra)
  have xv := G.lowSub i (al xa)
  have xw : x ∈ W := (nbr_mem G.good).mpr ⟨xv,Ne.symm ne,e⟩
  have less : (hit G.E i x W).length ≤
      (hit G.E i x (G.richSet i) ++ hit G.E j r D).length := by
    have wn : W.Nodup := List.filter_sublist.nodup (G.good.vertices.erase r)
    apply card_subset (List.filter_sublist.nodup wn)
    intro y hy
    obtain ⟨yw,xy,cy⟩ := mem_hit.mp hy
    obtain ⟨yv,yr,ey⟩ := (nbr_mem G.good).mp yw
    by_cases h : G.Meets y i
    · exact List.mem_append.mpr (Or.inl (mem_hit.mpr ⟨G.inRichSet.mpr ⟨yv,h⟩,xy,cy⟩))
    · have yl : y ∈ G.lowSet i := G.inLowSet.mpr ⟨yv,by unfold Meets at h;omega⟩
      have yd : y ∈ D := Reach.link G.good xv yv xy cy xa yl
      exact List.mem_append.mpr (Or.inr (mem_hit.mpr ⟨yd,Ne.symm yr,ey⟩))
  rw [List.length_append,hit_len,hit_len,hit_len] at less
  have b := few x (al xa)
  have s := starLower G.good G.p rv jp ip ij xw
  change G.d r j ≤ deg G.E W i x + 11 at s
  change G.d r j ≤ deg G.E D j r + (11+k)
  omega

theorem expansion (few : G.FewContacts i k) (ip : i ∈ G.P) (nd : A.Nodup)
    (al : A ⊆ G.lowSet i) (cl : Clean G.E A i) (big : 8 ≤ A.length) :
    25 ≤ (around G.E i (G.lowSet i) A).length + 4*k := by
  have av := al.trans (G.lowSub i)
  have g := trim G.good nd (fun _ h => av h) cl
  have q : (G.P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,G.p]
  obtain ⟨r,ra,all⟩ := allColours g q big
  let D := around G.E i (G.lowSet i) A
  have ds : D ⊆ G.lowSet i := List.filter_sublist.subset
  have out : r ∉ D := fun h => apart cl r ra _ h rfl
  let p := fun j => deg G.E D j r
  have sum : total G.P p = D.length :=
    localSum G.good (ds.trans (G.lowSub i)) (av ra) out
  have small : (hit G.E i r (G.lowSet i)).length ≤ (hit G.E i r D).length := by
    apply card_subset (List.filter_sublist.nodup (G.lowNodup i))
    intro y hy
    obtain ⟨yl,ry,e⟩ := mem_hit.mp hy
    exact mem_hit.mpr ⟨Reach.link G.good (av ra) (G.lowSub i yl) ry e ra yl,ry,e⟩
  rw [hit_len,hit_len] at small
  have low := G.lowBound few (al ra)
  change deg G.E (G.lowSet i) i r ≤ p i at small
  have le : total (G.P.erase i) (G.d r) ≤ total (G.P.erase i) (fun j => p j + (11+k)) := by
    apply total_le
    intro j h
    obtain ⟨x,xa,ne,e⟩ := all j h
    have neq : i ≠ j := fun w => G.good.colors.not_mem_erase (w.symm ▸ h)
    exact G.otherReach few ip (List.mem_of_mem_erase h) neq al ra xa ne e
  rw [total_add,total_const,q] at le
  have s := G.sum (av ra)
  rw [total_erase ip] at s sum
  change 25 ≤ D.length + 4*k
  omega

end Schur.F59

namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P A L : List Nat} {u a b v w i : Nat}

theorem pair_cap (g : Good E V P) (uv : u ∈ V) (av : a ∈ V)
    (ne : u ≠ a) (e : E u a = i) {x} (xv : x ∈ V) :
    bit E i u x + bit E i a x ≤ 1 := by
  unfold bit
  split
  · rename_i h
    split
    · rename_i k
      exact False.elim (g.triangle u uv a av x xv ne h.1 k.1 (e.trans h.2.symm) (k.2.trans e.symm))
    · decide
  · split <;> decide

/-- No simple-cycle recognition is required. A closed walk with five edges
already forces the sum of the five local degrees to be at most 2 |L|. -/
theorem walk_bound (g : Good E V P) (sub : L ⊆ V) (hu : u ∈ L)
    (ha : a ∈ L) (hv : v ∈ L) (hw : w ∈ L) (hb : b ∈ L)
    (ua : u ≠ a) (av : a ≠ v) (vw : v ≠ w) (wb : w ≠ b) (bu : b ≠ u)
    (ea : E u a = i) (ev : E a v = i) (ew : E v w = i)
    (eb : E w b = i) (eu : E b u = i) :
    deg E L i u + deg E L i a + deg E L i v + deg E L i w + deg E L i b ≤ 2 * L.length := by
  have h : total L (fun x => bit E i u x + bit E i a x + bit E i v x +
               bit E i w x + bit E i b x) ≤ total L (fun _ => 2) := by
    apply total_le
    intro x hx
    have t1 := pair_cap g (sub hu) (sub ha) ua ea (sub hx)
    have t2 := pair_cap g (sub ha) (sub hv) av ev (sub hx)
    have t3 := pair_cap g (sub hv) (sub hw) vw ew (sub hx)
    have t4 := pair_cap g (sub hw) (sub hb) wb eb (sub hx)
    have t5 := pair_cap g (sub hb) (sub hu) bu eu (sub hx)
    omega
  simp only [total_add,total_const] at h
  unfold deg
  omega

theorem clean_second (g : Good E V P) (sub : L ⊆ V) (hu : u ∈ L) {m : Nat}
    (lower : ∀ x ∈ L, m ≤ deg E L i x) (large : 2 * L.length < 5*m) :
    Clean E (around E i L (hit E i u L)) i := by
  intro v hv w hw vw e
  obtain ⟨vl,tv⟩ := mem_around.mp hv
  obtain ⟨wl,tw⟩ := mem_around.mp hw
  obtain ⟨a,ha,va,ea⟩ := deg_pos tv
  obtain ⟨b,hb,wb,eb⟩ := deg_pos tw
  obtain ⟨al,ua,ca⟩ := mem_hit.mp ha
  obtain ⟨bl,ub,cb⟩ := mem_hit.mp hb
  have h := walk_bound g sub hu al vl wl bl ua (Ne.symm va) vw wb (Ne.symm ub)
    ca ((g.symm a (sub al) v (sub vl)).trans ea) e eb
    ((g.symm b (sub bl) u (sub hu)).trans cb)
  have t1 := lower u hu
  have t2 := lower a al
  have t3 := lower v vl
  have t4 := lower w wl
  have t5 := lower b bl
  omega

end Schur.Reach

namespace Schur.F59
open DoubleHit Reach TwoAcross
variable (G : F59) {i k x : Nat}

def shortage (i : Nat) : Nat := total G.V (fun v => 15 - G.d v i)

theorem shortage_eq (i : Nat) : G.shortage i =
    (G.lowSet i).length + total (G.lowSet i) (fun v => 14 - G.d v i) := by
  have split := splitSum G.V (fun v => decide (G.Meets v i)) (fun v => 15 - G.d v i)
  have high : total (G.richSet i) (fun v => 15 - G.d v i) = 0 := by
    have eq : total (G.richSet i) (fun v => 15 - G.d v i) = total (G.richSet i) (fun _ => 0) :=
      total_eq fun _ h => Nat.sub_eq_zero_of_le (G.inRichSet.mp h).2
    simpa using eq
  have low : total (G.lowSet i) (fun v => 15 - G.d v i) =
      total (G.lowSet i) (fun v => 1 + (14 - G.d v i)) := by
    apply total_eq
    intro v h
    have := (G.inLowSet.mp h).2
    omega
  rw [total_add,total_const,Nat.mul_one] at low
  exact split.symm.trans (by rw [show total ((G.V.filter (fun v => decide (G.Meets v i)))) _
      = 0 from high, Nat.zero_add];exact low)

theorem minLow (few : G.FewContacts i k) (ip : i ∈ G.P) (hx : x ∈ G.lowSet i) :
    10 ≤ deg G.E (G.lowSet i) i x + k := by
  have h := lower G.good (G.lowSub i hx) ip (m:=3) G.p three
  rw [G.n] at h
  have l := G.lowBound few hx
  unfold d at l
  omega

theorem lowLength (few : G.FewContacts i k) (ip : i ∈ G.P)
    (hl : 0 < (G.lowSet i).length) (kc : k ≤ 6) :
    20 ≤ (G.lowSet i).length + 2*k := by
  let L := G.lowSet i
  obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp hl
  have a := G.minLow few ip hr
  obtain ⟨s,hs,ne,e⟩ := deg_pos (by omega : 0 < deg G.E (G.lowSet i) i r)
  have b := G.minLow few ip hs
  have sep : ∀ u ∈ hit G.E i r L, ∀ v ∈ hit G.E i s L, u ≠ v := by
    intro u hu v hv uv
    subst v
    obtain ⟨ul,ru,hru⟩ := mem_hit.mp hu
    obtain ⟨_,su,hsu⟩ := mem_hit.mp hv
    exact G.good.triangle r (G.lowSub i hr) s (G.lowSub i hs) u (G.lowSub i ul)
      ne ru su (e.trans hru.symm) (hsu.trans e.symm)
  have dis : (hit G.E i r L).length + (hit G.E i s L).length ≤ L.length :=
    lengthSum (List.filter_sublist.nodup (G.lowNodup i)) (List.filter_sublist.nodup (G.lowNodup i))
      List.filter_sublist.subset List.filter_sublist.subset sep
  rw [hit_len,hit_len] at dis
  unfold L at dis
  omega

theorem lowPos (nc : ¬G.Common i) : 0 < (G.lowSet i).length := by
  apply Classical.byContradiction
  intro h
  apply nc
  intro v hv
  apply Classical.byContradiction
  intro lo
  have vl : v ∈ G.lowSet i := G.inLowSet.mpr ⟨hv,by unfold Meets at lo;omega⟩
  exact h (List.length_pos_iff_exists_mem.mpr ⟨v,vl⟩)

def Limit (k p : Nat) : Prop :=
  (k = 2 ∧ p ≤ 29) ∨ (k = 3 ∧ p ≤ 25) ∨ (k = 4 ∧ p ≤ 18) ∨
  (k = 5 ∧ p ≤ 13) ∨ (k = 6 ∧ p ≤ 8)

/-- Each of the five thresholds guarantees one vertex with k+1 or
more received edges. The cases k >= 4 need only one expansion. -/
theorem manyContacts (ip : i ∈ G.P) (nc : ¬G.Common i) (lim : Limit k (G.shortage i)) :
    ∃ r ∈ G.lowSet i, k + 1 ≤ deg G.E (G.richSet i) i r := by
  apply Classical.byContradiction
  intro bad
  have few : G.FewContacts i k := by
    intro r hr
    have b : ¬k+1 ≤ deg G.E (G.richSet i) i r := fun h => bad ⟨r,hr,h⟩
    omega
  let L := G.lowSet i
  unfold Limit at lim
  have bound := G.lowLength few ip (G.lowPos nc) (by omega)
  have short : G.shortage i = L.length + total L (fun v => 14 - G.d v i) := G.shortage_eq i
  have bound' : 20 ≤ L.length + 2*k := bound
  have best : ∃ u ∈ L, G.d u i = 14 := by
    apply Classical.byContradiction
    intro miss
    have le : total L (fun _ => 1) ≤ total L (fun v => 14 - G.d v i) := by
      apply total_le
      intro u hu
      have t := (G.inLowSet.mp hu).2
      have n : G.d u i ≠ 14 := fun e => miss ⟨u,hu,e⟩
      omega
    rw [total_const,Nat.mul_one] at le
    omega
  obtain ⟨u,hu,d⟩ := best
  let A := hit G.E i u L
  have big : 14 ≤ A.length + k := by
    unfold A L
    rw [hit_len]
    exact d ▸ G.lowBound few hu
  have asub : A ⊆ L := List.filter_sublist.subset
  have nd : A.Nodup := List.filter_sublist.nodup (G.lowNodup i)
  have clean : Clean G.E A i := inStar G.good (G.lowSub i hu)
    (asub.trans (G.lowSub i)) (fun _ h => (mem_hit.mp h).2)
  let D := around G.E i L A
  have ds : D ⊆ L := List.filter_sublist.subset
  have dn : D.Nodup := List.filter_sublist.nodup (G.lowNodup i)
  have de : 25 ≤ D.length + 4*k := G.expansion few ip nd asub clean (by omega)
  have first : A.length + D.length ≤ L.length := lengthSum nd dn asub ds (apart clean)
  -- The last three cases are already excluded. The first two have
  -- enough minimum degree to rule out a closed walk on five edges.
  let m := 14 - k - total L (fun v => 14 - G.d v i)
  have lower : ∀ x ∈ L, m ≤ deg G.E L i x := by
    intro x hx
    have a := total_erase hx (fun v => 14 - G.d v i)
    have b : G.d x i ≤ deg G.E L i x + k := G.lowBound few hx
    unfold m
    omega
  have large : 2*L.length < 5*m := by unfold m;omega
  have cleanD : Clean G.E D i := clean_second G.good (G.lowSub i) hu lower large
  let M := around G.E i L D
  have ms : M ⊆ L := List.filter_sublist.subset
  have mn : M.Nodup := List.filter_sublist.nodup (G.lowNodup i)
  have me : 25 ≤ M.length + 4*k := G.expansion few ip dn ds cleanD (by omega)
  have second : D.length + M.length ≤ L.length := lengthSum dn mn ds ms (apart cleanD)
  omega

theorem tripleHit (ip : i ∈ G.P) (nc : ¬G.Common i) (lim : G.shortage i ≤ 29) :
    ∃ r ∈ G.lowSet i, 3 ≤ deg G.E (G.richSet i) i r :=
  G.manyContacts ip nc (k:=2) (.inl ⟨rfl,lim⟩)

theorem noFullTriple (flat : ∀ x ∈ G.V, ∀ i ∈ G.P, G.d x i ≤ 15) :
    ∃ i ∈ G.P, ∃ r ∈ G.lowSet i, 3 ≤ deg G.E (G.richSet i) i r := by
  have row (x : Nat) (hx : x ∈ G.V) : total G.P (fun i => 15 - G.d x i) = 2 := by
    have a : total G.P (fun i => 15 - G.d x i + G.d x i) = total G.P (fun _ => 15) :=
      total_eq fun i h => Nat.sub_add_cancel (flat x hx i h)
    rw [total_add,G.sum hx,total_const,G.p] at a
    omega
  have s : total G.P G.shortage = 118 := by
    unfold shortage
    rw [swap_sum G.P G.V (fun i x => 15 - G.d x i),total_eq row,total_const,G.n]
  have small : ∃ i ∈ G.P, G.shortage i ≤ 29 := by
    apply Classical.byContradiction
    intro bad
    have le : total G.P (fun _ => 30) ≤ total G.P G.shortage := by
      apply total_le
      intro j jp
      have h : ¬G.shortage j ≤ 29 := fun k => bad ⟨j,jp,k⟩
      omega
    rw [total_const,G.p] at le
    omega
  obtain ⟨j,jp,b⟩ := small
  have nc : ¬G.Common j := by
    intro cj
    obtain ⟨x,hx,f⟩ := G.fullSome jp cj
    have h := flat x hx j jp
    omega
  exact ⟨j,jp,G.tripleHit jp nc b⟩
end Schur.F59
