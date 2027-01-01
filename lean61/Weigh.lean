import Deficit

/-!
A weighted expansion for the high side. The cost of a high vertex is
its number of neighbours on the low side. The lower affine bound uses
only small integer inequalities, checked in the kernel.
-/
namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P H L A : List Nat} {i x : Nat}

theorem peak (f : Nat → Nat) (pos : 0 < H.length) :
    ∃ a ∈ H, ∀ b ∈ H, f b ≤ f a := by
  induction H with
  | nil => simp at pos
  | cons a H ih =>
    by_cases hp : 0 < H.length
    · obtain ⟨b,hb,m⟩ := ih hp
      by_cases ab : f a ≤ f b
      · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|h
        · exact ab
        exact m c h
      refine ⟨a,by simp,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|h
      · exact Nat.le_refl _
      exact Nat.le_trans (m c h) (by omega)
    have eq := List.length_eq_zero_iff.mp (by omega : H.length = 0)
    simp [eq]

theorem cross_sum (g : Good E V P) (hv : H ⊆ V) (lv : L ⊆ V) :
    total H (deg E L i) = total L (deg E H i) := by
  unfold deg
  rw [swap_sum]
  exact total_eq (fun y hy => total_eq (fun x hx => bit_symm g i x (hv hx) y (lv hy)))

theorem weight_sum (g : Good E V P) (hv : H ⊆ V) (i : Nat) (c : Nat → Nat) :
    total H (fun x => total (hit E i x H) c) = total H (fun x => deg E H i x * c x) := by
  have expand (x) (L : List Nat) :
      total (hit E i x L) c = total L (fun y => bit E i x y * c y) := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      unfold hit at *
      by_cases h : x ≠ a ∧ E x a = i <;> simp [h,bit] at ih ⊢ <;> exact ih
  simp only [expand]
  rw [swap_sum H H (fun x y => bit E i x y * c y)]
  apply total_eq
  intro x hx
  rw [Nat.mul_comm,deg,← total_mul]
  exact total_eq (fun y hy => by rw [bit_symm g i y (hv hy) x (hv hx), Nat.mul_comm])

theorem mantel (g : Good E V P) (hv : H ⊆ V) (nd : H.Nodup) (pos : 0 < H.length)
    (i : Nat) :
    ∃ d ≤ H.length, total H (deg E H i) ≤ 2*(H.length-d)*d := by
  obtain ⟨x,hx,high⟩ := peak (deg E H i) pos
  let A := hit E i x H
  let B := H.filter (fun y => !decide (x ≠ y ∧ E x y = i))
  have size : A.length+B.length=H.length := splitLen H (fun y => decide (x ≠ y ∧ E x y = i))
  have av : A ⊆ V := (show A ⊆ H from List.filter_sublist.subset).trans hv
  have bv : B ⊆ V := (show B ⊆ H from List.filter_sublist.subset).trans hv
  have degA : A.length = deg E H i x := hit_len
  have cl : Clean E A i := inStar g (hv hx) av (fun _ h => (mem_hit.mp h).2)
  have z (y) (hy : y ∈ A) : deg E H i y = deg E B i y := by
    have zero : deg E A i y = 0 := by
      have e : total A (bit E i y) = total A (fun _ => 0) := by
        apply total_eq
        intro u hu
        unfold bit
        split
        · rename_i h;exact (cl y hy u hu h.1 h.2).elim
        rfl
      simpa [deg] using e
    have s : deg E A i y + deg E B i y = deg E H i y :=
      splitSum H (fun u => decide (x ≠ u ∧ E x u = i)) (bit E i y)
    omega
  have s : total A (deg E H i) + total B (deg E H i) = total H (deg E H i) :=
    splitSum H (fun y => decide (x ≠ y ∧ E x y = i)) (deg E H i)
  rw [total_eq z,cross_sum g av bv] at s
  have upper : total B (deg E H i) ≤ total B (fun _ => A.length) := by
    apply total_le
    intro y hy
    rw [degA]
    exact high y (List.mem_filter.mp hy).1
  have mono : total B (deg E A i) ≤ total B (deg E H i) := by
    apply total_le
    intro y _
    rw [← hit_len,← hit_len]
    apply card_subset (List.filter_sublist.nodup (List.filter_sublist.nodup nd))
    intro u hu
    obtain ⟨ua,ne,e⟩ := mem_hit.mp hu
    exact mem_hit.mpr ⟨(mem_hit.mp ua).1,ne,e⟩
  rw [total_const] at upper
  refine ⟨A.length,by omega,?_⟩
  rw [show H.length-A.length = B.length by omega,Nat.mul_assoc]
  omega

end Schur.Reach
namespace Schur.F59
open Reach DoubleHit TwoAcross
variable (G : F59) {A : List Nat} {i j x r : Nat}

theorem richNodup (i) : (G.richSet i).Nodup := List.filter_sublist.nodup G.good.vertices
theorem richSub (i) : G.richSet i ⊆ G.V := List.filter_sublist.subset
theorem richSplit (i x) :
    deg G.E (G.richSet i) i x + deg G.E (G.lowSet i) i x = G.d x i :=
  splitSum G.V (fun v => decide (G.Meets v i)) (bit G.E i x)
theorem sizeSplit (i) : (G.richSet i).length + (G.lowSet i).length = 59 :=
  (splitLen G.V (fun v => decide (G.Meets v i))).trans G.n
theorem budget (few : G.FewContacts i 2) :
    total (G.richSet i) (deg G.E (G.lowSet i) i) ≤ (G.lowSet i).length*2 := by
  rw [cross_sum G.good (G.richSub i) (G.lowSub i),← total_const]
  exact total_le few

/-- A high-side cost, measured only where the elementary bound is insufficient. -/
def price (i : Nat) (A : List Nat) (j r : Nat) :=
  G.d r j - (deg G.E (around G.E i (G.richSet i) A) j r + 11)

theorem priceBound (ip : i ∈ G.P) (jp : j ∈ G.P) (ij : i ≠ j)
    (ah : A ⊆ G.richSet i) (ra : r ∈ A) (xa : x ∈ A) (ne : r ≠ x) (e : G.E r x = j) :
    G.price i A j r ≤ deg G.E (G.lowSet i) i x := by
  let W := G.N r j
  let D := around G.E i (G.richSet i) A
  have rv := G.richSub i (ah ra)
  have xv := G.richSub i (ah xa)
  have xw : x ∈ W := (nbr_mem G.good).mpr ⟨xv,Ne.symm ne,e⟩
  have less : (hit G.E i x W).length ≤
      (hit G.E i x (G.lowSet i) ++ hit G.E j r D).length := by
    have wn : W.Nodup := List.filter_sublist.nodup (G.good.vertices.erase r)
    apply card_subset (List.filter_sublist.nodup wn)
    intro y hy
    obtain ⟨yw,xy,cy⟩ := mem_hit.mp hy
    obtain ⟨yv,yr,ey⟩ := (nbr_mem G.good).mp yw
    by_cases h : G.Meets y i
    · have yh := G.inRichSet.mpr ⟨yv,h⟩
      have yd : y ∈ D := link G.good xv yv xy cy xa yh
      exact List.mem_append.mpr (Or.inr (mem_hit.mpr ⟨yd,Ne.symm yr,ey⟩))
    · have yl : y ∈ G.lowSet i := G.inLowSet.mpr ⟨yv,by unfold Meets at h;omega⟩
      exact List.mem_append.mpr (Or.inl (mem_hit.mpr ⟨yl,xy,cy⟩))
  rw [List.length_append,hit_len,hit_len,hit_len] at less
  have s := starLower G.good G.p rv jp ip ij xw
  change G.d r j ≤ deg G.E W i x + 11 at s
  change G.d r j - (deg G.E D j r + 11) ≤ _
  omega

theorem pricePoint (ip : i ∈ G.P) (ad : A.Nodup) (ah : A ⊆ G.richSet i)
    (cl : Clean G.E A i) (ra : r ∈ A) :
    25 + A.length ≤ (G.richSet i).length + deg G.E (G.lowSet i) i r +
        total (G.P.erase i) (fun j => G.price i A j r) := by
  let D := around G.E i (G.richSet i) A
  have av := ah.trans (G.richSub i)
  have dh : D ⊆ G.richSet i := List.filter_sublist.subset
  have dis : A.length+D.length ≤ (G.richSet i).length :=
    lengthSum ad (List.filter_sublist.nodup (G.richNodup i)) ah dh (apart cl)
  let p := fun j => deg G.E D j r
  have sum : total G.P p = D.length :=
    localSum G.good (dh.trans (G.richSub i)) (av ra) (fun h => apart cl r ra _ h rfl)
  have le : total (G.P.erase i) (G.d r) ≤
      total (G.P.erase i) (fun j => p j + 11 + G.price i A j r) := by
    apply total_le
    intro j _
    change G.d r j ≤ p j + 11 + (G.d r j - (p j + 11))
    omega
  have h : (hit G.E i r (G.richSet i)).length ≤ (hit G.E i r D).length := by
    apply card_subset (List.filter_sublist.nodup (G.richNodup i))
    intro y hy
    obtain ⟨yh,ry,e⟩ := mem_hit.mp hy
    exact mem_hit.mpr ⟨link G.good (av ra) (G.richSub i yh) ry e ra yh,ry,e⟩
  rw [hit_len,hit_len] at h
  change deg G.E (G.richSet i) i r ≤ p i at h
  have ds := G.richSplit i r
  have rs := G.sum (av ra)
  rw [total_erase ip] at rs sum
  rw [total_add,total_add,total_const,List.length_erase_of_mem ip,G.p] at le
  omega

theorem highExpansion (ip : i ∈ G.P) (ad : A.Nodup) (ah : A ⊆ G.richSet i)
    (cl : Clean G.E A i) :
    A.length * (25 + A.length) ≤ A.length * (G.richSet i).length +
        4 * total A (deg G.E (G.lowSet i) i) + 15 * (12 - A.length) := by
  have av := ah.trans (G.richSub i)
  have g := trim G.good ad (fun _ h => av h) cl
  have p : (G.P.erase i).length = 3 := by rw [List.length_erase_of_mem ip,G.p]
  let c := deg G.E (G.lowSet i) i
  have b : total (G.P.erase i) (fun j => total A (G.price i A j)) ≤
      total (G.P.erase i) (fun _ => total A c + 5*(12-A.length)) := by
    apply total_le
    intro j hj
    have jp := List.mem_of_mem_erase hj
    have ne : i ≠ j := fun e => G.good.colors.not_mem_erase (e.symm ▸ hj)
    apply weighted g p hj
    · intro r ra
      have := G.cap (av ra) jp
      unfold price
      omega
    intro r ra x xa rx col
    exact G.priceBound ip jp ne ah ra xa rx col
  rw [total_const,p,swap_sum (G.P.erase i) A (G.price i A)] at b
  have v : total A (fun _ => 25 + A.length) ≤
      total A (fun r => (G.richSet i).length + c r +
        total (G.P.erase i) (fun j => G.price i A j r)) :=
    total_le (fun _ h => G.pricePoint ip ad ah cl h)
  rw [total_const,total_add,total_add,total_const] at v
  unfold c at *
  omega
end Schur.F59

namespace Schur.Reach
set_option maxHeartbeats 5000000 in
theorem lowNumeric (h d : Nat) (lo : 10 ≤ h) (hi : h ≤ 24) (dh : d ≤ h) :
    2*(h-d)*d + (59-h)*2 < h*15 := by
  have s : ∀ a b : Fin 25, 10 ≤ a.val → b.val ≤ a.val →
      2*(a.val-b.val)*b.val + (59-a.val)*2 < a.val*15 := by decide
  exact s ⟨h,by omega⟩ ⟨d,by omega⟩ lo dh

set_option maxHeartbeats 12000000 in
theorem affine (a c h : Nat) (lo : 25 ≤ h) (hi : h ≤ 31)
    (minD : 15 ≤ a+c) (maxD : a+c ≤ 16) :
    528 + (a*h + 4*(a*c) + 15*(12-a)) ≤ a*(25+a) + 69*c + 13*h := by
  have s : ∀ b : Fin 17, ∀ t : Fin 7, ∀ d : Fin 2,
      b.val ≤ 15+d.val →
      528 + (b.val*(25+t.val) + 4*(b.val*(15+d.val-b.val)) + 15*(12-b.val)) ≤
        b.val*(25+b.val) + 69*(15+d.val-b.val) + 13*(25+t.val) := by decide
  have r := s ⟨a,by omega⟩ ⟨h-25,by omega⟩ ⟨a+c-15,by omega⟩ (by simp;omega)
  change 528 + (a*(25+(h-25)) + 4*(a*(15+(a+c-15)-a)) + 15*(12-a)) ≤
        a*(25+a) + 69*(15+(a+c-15)-a) + 13*(25+(h-25)) at r
  rwa [show 25+(h-25) = h by omega, show 15+(a+c-15)-a = c by omega] at r

theorem numeric (h : Nat) (lo : 25 ≤ h) (hi : h ≤ 31) :
    69 * ((59-h)*2) + h*(13*h) < h*528 := by
  have s : ∀ a : Fin 32, 25 ≤ a.val →
      69 * ((59-a.val)*2) + a.val*(13*a.val) < a.val*528 := by decide
  exact s ⟨h,by omega⟩ lo
end Schur.Reach

namespace Schur.F59
open DoubleHit Reach TwoAcross
variable (G : F59) {i : Nat}

theorem fewSmall (few : G.FewContacts i 2) (lo : 10 ≤ (G.richSet i).length)
    (hi : (G.richSet i).length ≤ 24) : False := by
  let H := G.richSet i
  let L := G.lowSet i
  obtain ⟨d,dh,m⟩ := mantel G.good (G.richSub i) (G.richNodup i) (by omega) i
  have t : total H (fun _ => 15) ≤ total H (fun x => deg G.E H i x + deg G.E L i x) :=
    total_le (fun x hx => by
      rw [show deg G.E H i x + deg G.E L i x = G.d x i from G.richSplit i x]
      exact (G.inRichSet.mp hx).2)
  rw [total_const,total_add] at t
  have b := G.budget few
  have n := G.sizeSplit i
  have k := lowNumeric _ _ lo hi dh
  rw [show 59 - (G.richSet i).length = (G.lowSet i).length by omega] at k
  unfold H L at t
  omega

theorem fewMiddle (ip : i ∈ G.P) (few : G.FewContacts i 2)
    (lo : 25 ≤ (G.richSet i).length) (hi : (G.richSet i).length ≤ 31) : False := by
  let H := G.richSet i
  let h := H.length
  let a := deg G.E H i
  let c := deg G.E (G.lowSet i) i
  let star := fun x => hit G.E i x H
  have hv : H ⊆ G.V := G.richSub i
  have grow (x) (hx : x ∈ H) :
      a x * (25 + a x) ≤ a x * h + 4 * total (star x) c + 15 * (12 - a x) := by
    have ah : star x ⊆ H := List.filter_sublist.subset
    have cl : Clean G.E (star x) i := inStar G.good (hv hx) (ah.trans hv)
      (fun _ h => (mem_hit.mp h).2)
    have v := G.highExpansion ip (List.filter_sublist.nodup (G.richNodup i)) ah cl
    rw [← show (star x).length = a x from hit_len]
    exact v
  have pt (x) (hx : x ∈ H) :
      528 + 4*(a x*c x) ≤ 4*total (star x) c + 69*c x + 13*h := by
    have t : a x+c x = G.d x i := G.richSplit i x
    have bot : 15 ≤ G.d x i := (G.inRichSet.mp hx).2
    have top := G.cap (hv hx) ip
    have v := affine (a x) (c x) h lo hi (by omega) (by omega)
    have u := grow x hx
    omega
  have s : total H (fun x => 528 + 4*(a x*c x)) ≤
      total H (fun x => 4*total (star x) c + 69*c x + 13*h) := total_le pt
  rw [total_add,total_const,total_mul,total_add,total_add,total_mul,total_mul,total_const] at s
  have w : total H (fun x => total (star x) c) = total H (fun x => a x*c x) :=
    weight_sum G.good hv i c
  have v : total H c ≤ (G.lowSet i).length * 2 := G.budget few
  have n : h + (G.lowSet i).length = 59 := G.sizeSplit i
  have t := numeric h lo hi
  rw [show 59-h = (G.lowSet i).length by omega] at t
  unfold h at *
  omega

theorem hitMiddle (ip : i ∈ G.P) (lo : 10 ≤ (G.richSet i).length)
    (hi : (G.richSet i).length ≤ 31) : ¬ G.FewContacts i 2 := by
  intro few
  by_cases k : (G.richSet i).length ≤ 24
  · exact G.fewSmall few lo k
  exact G.fewMiddle ip few (by omega) hi
end Schur.F59
