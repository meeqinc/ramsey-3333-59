import FifteenLift

/-! Each colour of a good K16 is the Clebsch graph. The common-neighbour
count and the definition of its natural coordinates use no template. -/
namespace Schur.Clebsch
open Charge DoubleHit Lift15
variable {E : Edges} {V P L : List Nat} {x y z r i : Nat}

theorem regular (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (xv : x ∈ V) (ip : i ∈ P) : deg E V i x = 5 := by
  have := threeDegree g p ip xv
  omega

theorem mu (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y) (ip : i ∈ P) (diff : E x y ≠ i) :
    deg E (nbr E V x i) i y = 2 := by
  let X := nbr E V x i
  have h := regular g p n xv ip
  have m : X.length = 5 := (degree_list g i x xv).symm.trans h
  have u : total V (deg E X i) = total X (deg E V i) := by
    unfold deg
    rw [swap_sum V X (bit E i)]
    exact total_eq fun t ht => total_eq fun z hz =>
      bit_symm g i z hz t ((nbr_mem g).mp ht).1
  have v : total X (deg E V i) = total X (fun _ => 5) :=
    total_eq fun w hw => regular g p n ((nbr_mem g).mp hw).1 ip
  have diag : deg E X i x = 5 := by
    have a : deg E X i x = total X (fun _ => 1) := by
      apply total_eq
      intro w hw
      obtain ⟨_,wx,e⟩ := (nbr_mem g).mp hw
      simp [bit,Ne.symm wx,e]
    rw [a,total_const,m]
  have ht : total (V.erase x) (bit E i x) = 5 := by
    change total V (bit E i x) = 5 at h
    simpa [total_erase xv (bit E i x),bit] using h
  rw [v,total_const,m,total_erase xv,diag] at u
  have eq : total (V.erase x) (fun t => deg E X i t + 2 * bit E i x t) =
      total (V.erase x) (fun _ => 2) := by
    rw [total_add,total_mul,ht,total_const,List.length_erase_of_mem xv,n]
    omega
  have edge := tight (fun t ht => pairBound g p (by omega) xv
      (List.mem_of_mem_erase ht) (fun h => g.vertices.not_mem_erase (h.symm ▸ ht)) ip)
    eq ((List.mem_erase_of_ne (Ne.symm ne)).mpr yv)
  simpa [bit,diff] using edge

/-- A pair inside the neighbourhood has exactly one common neighbour
apart from the root, and this second vertex sees precisely that pair. -/
theorem pairPoint (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (rv : r ∈ V) (ip : i ∈ P) (hx : x ∈ nbr E V r i) (hy : y ∈ nbr E V r i)
    (ne : x ≠ y) :
    ∃ w ∈ V, w ≠ r ∧ E r w ≠ i ∧
      ∀ z ∈ nbr E V r i, E z w = i ↔ z = x ∨ z = y := by
  obtain ⟨xv,xr,ex⟩ := (nbr_mem g).mp hx
  obtain ⟨yv,yr,ey⟩ := (nbr_mem g).mp hy
  have diff : E x y ≠ i := by
    rw [← ex]
    exact g.triangle r rv x xv y yv (Ne.symm xr) (Ne.symm yr) ne (ex.trans ey.symm)
  let S := hit E i y (nbr E V x i)
  have q : S.length = 2 := hit_len.trans (mu g p n xv yv ne ip diff)
  have nd : S.Nodup := List.filter_sublist.nodup (g.neighbors xv i).vertices
  obtain ⟨a,ha,b,hb,ab⟩ := takeTwo nd (by omega)
  obtain ⟨w,hw,wr⟩ : ∃ w ∈ S, w ≠ r := by
    by_cases ar : a = r
    · exact ⟨b,hb,by omega⟩
    exact ⟨a,ha,ar⟩
  obtain ⟨xw,_,yw⟩ := mem_hit.mp hw
  obtain ⟨wv,wx,c⟩ := (nbr_mem g).mp xw
  have rw' : E r w ≠ i := by
    intro e
    exact g.triangle r rv x xv w wv (Ne.symm xr) (Ne.symm wr) (Ne.symm wx)
      (ex.trans e.symm) (c.trans ex.symm)
  refine ⟨w,wv,wr,rw',?_⟩
  intro z hz
  have wm : ∀ u ∈ nbr E V r i, E u w = i → u ∈ hit E i w (nbr E V r i) := by
    intro u hu e
    obtain ⟨uv,_,eu⟩ := (nbr_mem g).mp hu
    have wu : w ≠ u := fun h => rw' (h.symm ▸ eu)
    exact mem_hit.mpr ⟨hu,wu,(g.symm w wv u uv).trans e⟩
  constructor
  · intro e
    apply Classical.byContradiction
    intro bad
    have zx : z ≠ x := fun a => bad (.inl a)
    have zy : z ≠ y := fun a => bad (.inr a)
    have bnd : [z,x,y].length ≤ (hit E i w (nbr E V r i)).length := by
      apply card_subset (by simp [zx,zy,ne])
      intro u hu
      simp at hu
      rcases hu with rfl|rfl|rfl
      · exact wm _ hz e
      · exact wm _ hx c
      · exact wm _ hy yw
    rw [hit_len,mu g p n rv wv (Ne.symm wr) ip rw'] at bnd
    simp at bnd
  rintro (rfl|rfl)
  · exact c
  · exact yw

end Schur.Clebsch

namespace Schur.Clebsch
open TriangleTree
variable {E : Edges} {V P : List Nat} {f : Nat → Nat} {r i a b : Nat}

/-- 0 is the root, 1,...,5 its neighbours. The other vertices are
indexed by the two neighbours which they have in common with 0. -/
def lo (t : Nat) : Nat := [1,1,1,1,2,2,2,3,3,4].getD (t-6) 0
def hi (t : Nat) : Nat := [2,3,4,5,3,4,5,4,5,5].getD (t-6) 0
def touches (t j : Nat) : Bool := j == lo t || j == hi t

theorem ends (a : Nat) (al : 6 ≤ a) (au : a < 16) :
    1 ≤ lo a ∧ lo a < hi a ∧ hi a ≤ 5 := by
  have t : ∀ k : Fin 16, 6 ≤ k.val → 1 ≤ lo k.val ∧ lo k.val < hi k.val ∧ hi k.val ≤ 5 :=
    by decide +kernel
  exact t ⟨a,au⟩ al

theorem separates (al : 6 ≤ a) (ab : a < b) (bu : b < 16) :
    lo a ≠ lo b ∨ hi a ≠ hi b := by
  have t : ∀ j k : Fin 16, 6 ≤ j.val → j.val < k.val →
      lo j.val ≠ lo k.val ∨ hi j.val ≠ hi k.val := by decide +kernel
  exact t ⟨a,by omega⟩ ⟨b,bu⟩ al ab

structure Layout (E : Edges) (V : List Nat) (r i : Nat) (f : Nat → Nat) : Prop where
  root : f 0 = r
  one : ∀ a, 1 ≤ a → a ≤ 5 → f a ∈ nbr E V r i
  apart : ∀ a b, 1 ≤ a → a < b → b ≤ 5 → f a ≠ f b
  pair : ∀ b, 6 ≤ b → b < 16 → f b ∈ V ∧ f b ≠ r ∧ E r (f b) ≠ i ∧
    ∀ a, 1 ≤ a → a ≤ 5 → (E (f a) (f b) = i ↔ touches b a)

theorem layout (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (rv : r ∈ V) (ip : i ∈ P) : ∃ f, Layout E V r i f := by
  let X := nbr E V r i
  have m : X.length = 5 := (degree_list g i r rv).symm.trans (regular g p n rv ip)
  let u := fun a => name X (a-1)
  have mem : ∀ a, 1 ≤ a → a ≤ 5 → u a ∈ X := by
    intro a al au
    unfold u
    rw [name_eq (by omega : a-1 < X.length)]
    exact List.getElem_mem _
  have inj : ∀ a b, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 → u a = u b → a = b := by
    intro a b al au bl bu h
    have am : a-1 < X.length := by omega
    have bm : b-1 < X.length := by omega
    have e : a-1 = b-1 := by
      apply (List.Nodup.getElem?_inj am (show X.Nodup from (g.neighbors rv i).vertices)).mp
      rw [List.getElem?_eq_getElem am,List.getElem?_eq_getElem bm,←name_eq am,←name_eq bm]
      exact congrArg some h
    omega
  have points (b : Nat) : ∃ w, 6 ≤ b → b < 16 →
      w ∈ V ∧ w ≠ r ∧ E r w ≠ i ∧
      ∀ a, 1 ≤ a → a ≤ 5 → (E (u a) w = i ↔ touches b a) := by
    by_cases k : 6 ≤ b ∧ b < 16
    · obtain ⟨bl,bu⟩ := k
      obtain ⟨l,h,v⟩ := ends b bl bu
      have neq : u (lo b) ≠ u (hi b) :=
        fun e => (Nat.ne_of_lt h) (inj _ _ l (by omega) (by omega) v e)
      obtain ⟨w,wv,wr,d,hits⟩ := pairPoint g p n rv ip
        (mem (lo b) l (by omega)) (mem (hi b) (by omega) v) neq
      refine ⟨w,fun _ _ => ⟨wv,wr,d,?_⟩⟩
      intro a al au
      rw [hits _ (mem a al au)]
      simp only [touches,Bool.or_eq_true,beq_iff_eq]
      exact or_congr ⟨inj _ _ al au l (by omega),congrArg u⟩
        ⟨inj _ _ al au (by omega) v,congrArg u⟩
    exact ⟨r,fun bl bu => (k ⟨bl,bu⟩).elim⟩
  let f (a : Nat) := if a = 0 then r else if a ≤ 5 then u a else Classical.choose (points a)
  have single (a : Nat) (al : 1 ≤ a) (au : a ≤ 5) : f a = u a :=
    by simp [f,au,show a ≠ 0 by omega]
  refine ⟨f,by simp [f],?_,?_,?_⟩
  · intro a al au
    rw [single a al au]
    exact mem a al au
  · intro a b al ab bu
    rw [single a al (by omega),single b (by omega) bu]
    exact fun e => (Nat.ne_of_lt ab) (inj _ _ al (by omega) (by omega) bu e)
  intro b bl bu
  have e : f b = Classical.choose (points b) := by
    simp [f,show b ≠ 0 by omega,show ¬ b ≤ 5 by omega]
  rw [e]
  obtain ⟨wv,wr,d,hits⟩ := Classical.choose_spec (points b) bl bu
  refine ⟨wv,wr,d,?_⟩
  intro a al au
  rw [single a al au]
  exact hits a al au
end Schur.Clebsch

namespace Schur.Clebsch
variable {E : Edges} {V P : List Nat} {f : Nat → Nat} {r i a b : Nat}

/-- Called with a < b. True means that the first colour is forbidden. -/
def blocked (a b : Nat) : Bool :=
  if b ≤ 5 then a != 0 else if a = 0 then true else
    if a ≤ 5 then !touches b a else touches b (lo a) || touches b (hi a)

theorem Layout.mem (h : Layout E V r i f) (g : Good E V P) (rv : r ∈ V)
    (au : a < 16) : f a ∈ V := by
  by_cases e : a = 0
  · rwa [e,h.root]
  by_cases s : a ≤ 5
  · exact ((nbr_mem g).mp (h.one a (by omega) s)).1
  exact (h.pair a (by omega) au).1

theorem Layout.distinct (h : Layout E V r i f) (g : Good E V P)
    (ab : a < b) (bu : b < 16) : f a ≠ f b := by
  by_cases bs : b ≤ 5
  · by_cases az : a = 0
    · rw [az,h.root]
      exact Ne.symm ((nbr_mem g).mp (h.one b (by omega) bs)).2.1
    exact h.apart a b (by omega) ab bs
  obtain ⟨_,br,d,pb⟩ := h.pair b (by omega) bu
  by_cases az : a = 0
  · rw [az,h.root]; exact Ne.symm br
  by_cases as' : a ≤ 5
  · have ca := ((nbr_mem g).mp (h.one a (by omega) as')).2.2
    exact fun e => d (e ▸ ca)
  have pa := (h.pair a (by omega) (by omega)).2.2.2
  obtain ⟨a1,a2,a3⟩ := ends a (by omega) (by omega)
  obtain ⟨b1,b2,b3⟩ := ends b (by omega) bu
  intro e
  have l := (pb (lo a) a1 (by omega)).mp
    (e ▸ (pa (lo a) a1 (by omega)).mpr (by simp [touches]))
  have u := (pb (hi a) (by omega) a3).mp
    (e ▸ (pa (hi a) (by omega) a3).mpr (by simp [touches]))
  simp only [touches,Bool.or_eq_true,beq_iff_eq] at l u
  have sep := separates (by omega) ab bu
  omega

theorem Layout.notEdge (h : Layout E V r i f) (g : Good E V P) (rv : r ∈ V)
    (ab : a < b) (bu : b < 16) (bad : blocked a b) : E (f a) (f b) ≠ i := by
  have av := h.mem g rv (a:=a) (by omega)
  have bv := h.mem g rv bu
  have ne := h.distinct g ab bu
  by_cases bs : b ≤ 5
  · have az : a ≠ 0 := by intro z; simp [blocked,bs,z] at bad
    obtain ⟨_,ar,ca⟩ := (nbr_mem g).mp (h.one a (by omega) (by omega))
    obtain ⟨_,br,cb⟩ := (nbr_mem g).mp (h.one b (by omega) bs)
    intro e
    exact g.triangle r rv _ av _ bv (Ne.symm ar) (Ne.symm br) ne
      (ca.trans cb.symm) (e.trans ca.symm)
  have pb := h.pair b (by omega) bu
  by_cases az : a = 0
  · rw [az,h.root];exact pb.2.2.1
  by_cases sa : a ≤ 5
  · intro col
    have := (pb.2.2.2 a (by omega) sa).mp col
    simp [blocked,bs,az,sa,this] at bad
  have pa := h.pair a (by omega) (by omega)
  obtain ⟨al,d,au⟩ := ends a (by omega) (by omega)
  have both : ∃ j, 1 ≤ j ∧ j ≤ 5 ∧ touches a j ∧ touches b j := by
    simp [blocked,bs,az,sa] at bad
    rcases bad with l|u
    · exact ⟨lo a,al,by omega,by simp[touches],l⟩
    · exact ⟨hi a,by omega,au,by simp[touches],u⟩
  obtain ⟨j,jl,ju,ta,tb⟩ := both
  have ca := (pa.2.2.2 j jl ju).mpr ta
  have cb := (pb.2.2.2 j jl ju).mpr tb
  intro e
  exact g.triangle _ (h.mem g rv (a:=j) (by omega)) _ av _ bv
    (h.distinct g (by omega) (by omega)) (h.distinct g (by omega) bu)
    ne (ca.trans cb.symm) (e.trans ca.symm)

theorem Layout.indexed (h : Layout E V r i f) (g : Good E V P) (rv : r ∈ V) :
    Good (fun j k => E (f j) (f k)) (List.range 16) P := by
  have mem (j) (hj : j ∈ List.range 16) := h.mem g rv (List.mem_range.mp hj)
  have ne (j) (hj : j ∈ List.range 16) (k) (hk : k ∈ List.range 16) (t : j ≠ k) :
      f j ≠ f k := by
    rcases Nat.lt_or_gt_of_ne t with a|b
    · exact h.distinct g a (List.mem_range.mp hk)
    exact Ne.symm (h.distinct g b (List.mem_range.mp hj))
  refine ⟨List.nodup_range,g.colors,?_,?_,?_⟩
  · exact fun j hj k hk => g.symm _ (mem j hj) _ (mem k hk)
  · exact fun j hj k hk q => g.uses _ (mem j hj) _ (mem k hk) (ne j hj k hk q)
  exact fun j hj k hk t ht a b d => g.triangle _ (mem j hj) _ (mem k hk) _ (mem t ht)
    (ne j hj k hk a) (ne j hj t ht b) (ne k hk t ht d)
end Schur.Clebsch

namespace Schur.Clebsch
def free (a b : Nat) : Bool := blocked (min a b) (max a b)
def allowed (a b : Nat) : Nat := if a = b ∨ free a b then 0 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem five : ∀ x : Fin 16, total (List.range 16) (allowed x.val) = 5 := by decide +kernel

/-- Labels are fixed, including the root. Exactly the 80 pairs with
'free' true remain to be coloured with 1 or 2. -/
structure Ordered (C : Edges) : Prop where
  good : Good C (List.range 16) [0,1,2]
  first : ∀ a b, a < 16 → b < 16 → a ≠ b → (C a b ≠ 0 ↔ free a b)

variable {C E : Edges} {V : List Nat} {r : Nat} {f : Nat → Nat}

theorem ordered (g : Good C (List.range 16) [0,1,2])
    (far : ∀ a b, a < b → b < 16 → blocked a b → C a b ≠ 0) : Ordered C := by
  refine ⟨g,?_⟩
  intro a b au bu ab
  have no (j) (ju : j < 16) (ne : a ≠ j) (e : free a j) : C a j ≠ 0 := by
    rcases Nat.lt_or_gt_of_ne ne with u|v
    · exact far a j u ju (by simpa [free,Nat.min_eq_left (Nat.le_of_lt u),Nat.max_eq_right (Nat.le_of_lt u)] using e)
    rw [g.symm _ (List.mem_range.mpr au) _ (List.mem_range.mpr ju)]
    exact far j a v au (by simpa [free,Nat.min_eq_right (Nat.le_of_lt v),Nat.max_eq_left (Nat.le_of_lt v)] using e)
  refine ⟨?_,no b bu ab⟩
  have top : ∀ j ∈ List.range 16, bit C 0 a j ≤ allowed a j := by
    intro j hj
    by_cases q : a = j
    · simp [bit,allowed,q]
    by_cases t : free a j
    · simp [bit,no j (List.mem_range.mp hj) q t]
    simp [bit,allowed,t,q]
    split <;> decide
  have eq : total (List.range 16) (bit C 0 a) = total (List.range 16) (allowed a) :=
    (regular g rfl (by simp) (List.mem_range.mpr au) (by simp)).trans (five ⟨a,au⟩).symm
  have z := Lift15.tight top eq (List.mem_range.mpr bu)
  intro t
  by_cases e : free a b
  · exact e
  simp [bit,allowed,t,ab,e] at z

theorem coordinates (g : Good E V [0,1,2]) (n : V.length = 16) (rv : r ∈ V) :
    ∃ f : Nat → Nat, f 0 = r ∧ (∀ a, a < 16 → f a ∈ V) ∧
      (∀ a b, a < b → b < 16 → f a ≠ f b) ∧ Ordered (fun a b => E (f a) (f b)) := by
  obtain ⟨f,h⟩ := layout g rfl n rv (show 0 ∈ [0,1,2] by simp)
  refine ⟨f,h.root,fun _ u => h.mem g rv u,fun _ _ a b => h.distinct g a b,?_⟩
  exact ordered (h.indexed g rv) fun _ _ a b => h.notEdge g rv a b
end Schur.Clebsch
