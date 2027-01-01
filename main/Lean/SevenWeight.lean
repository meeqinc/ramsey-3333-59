import MixedOnly
import FifteenLift

/-! Each independent five in a colour of a triangle-free K15 meets
at least two of the five degree-four vertices of that colour.
We work directly at order 15, with no labelled table lookup. -/
namespace Schur.SevenWeight
open Lift15 Reach DoubleHit TwoAcross Price
variable {E : Edges} {V P S L : List Nat} {v i y : Nat}

theorem reverseSub (nd : S.Nodup) (sub : S ⊆ L) (size : L.length ≤ S.length) :
    L ⊆ S := by
  intro x hx
  apply Classical.byContradiction
  intro ns
  have a : S.length ≤ (L.erase x).length := by
    apply card_subset nd
    intro y hy
    exact (List.mem_erase_of_ne (by intro e; exact ns (e ▸ hy))).mpr (sub hy)
  have l := List.length_pos_iff_exists_mem.mpr ⟨x,hx⟩
  rw [List.length_erase_of_mem hx] at a
  omega

theorem pairExact (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (vv : v ∈ V) (full : deg E V i v = 5)
    (yv : y ∈ V) (ne : v ≠ y) (off : E v y ≠ i) : deg E (nbr E V v i) i y = 2 := by
  let X := nbr E V v i
  have len : X.length = 5 := (degree_list g i v vv).symm.trans full
  have ub : ∀ z ∈ V.erase v, deg E X i z + 2 * bit E i v z ≤ 2 := by
    intro z hz
    exact pairBound g p (by omega) vv (List.mem_of_mem_erase hz)
      (fun e => g.vertices.not_mem_erase (e.symm ▸ hz)) ip
  have dv : deg E X i v = 5 := by
    have h : deg E X i v = total X (fun _ => 1) := by
      apply total_eq
      intro a ha
      obtain ⟨_,an,col⟩ := (nbr_mem g).mp ha
      simp [bit,col,Ne.symm an]
    rw [h,total_const,len]
  have all : total V (deg E X i) = 23 := by
    have eq : total X (deg E V i) = total V (deg E X i) := by
      unfold deg
      rw [swap_sum X V (bit E i)]
      exact total_eq fun u uv => total_eq fun z hz =>
        bit_symm g i z ((nbr_mem g).mp hz).1 u uv
    have add : total X (fun z => deg E V i z + missing E V i z) =
        total X (fun _ => 5) := by
      apply total_eq
      intro a ha
      have := missingEq g p n ip ((nbr_mem g).mp ha).1
      omega
    have count := receivedEq g p n ip vv
    change total X (missing E V i) + 2 * (5 - deg E V i v) = 2 at count
    rw [total_add,total_const,len] at add
    omega
  have bitEq : total (V.erase v) (bit E i v) = 5 := by
    change total V (bit E i v) = 5 at full
    simpa [total_erase vv (bit E i v),bit] using full
  have eq : total (V.erase v) (fun z => deg E X i z + 2 * bit E i v z) =
      total (V.erase v) (fun _ => 2) := by
    rw [total_add,total_mul,bitEq,total_const,List.length_erase_of_mem vv,n]
    rw [total_erase vv,dv] at all
    omega
  have b := tight ub eq ((List.mem_erase_of_ne (Ne.symm ne)).mpr yv)
  simpa [bit,off] using b

theorem largeHit (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (vv : v ∈ V) (full : deg E V i v = 5)
    (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) (sz : S.length = 5)
    (many : 3 ≤ deg E S i v) : S ⊆ nbr E V v i := by
  let N := nbr E V v i
  have nd := (g.neighbors vv i).vertices
  have nl : N.length = 5 := (degree_list g i v vv).symm.trans full
  have out : v ∉ S := by
    intro vs
    obtain ⟨u,a,b,c⟩ := deg_pos (by omega : 0 < deg E S i v)
    exact cl v vs u a b c
  let H := hit E i v S
  let W := S.filter (fun x => !(decide (v ≠ x ∧ E v x = i)))
  let R := N.filter (fun x => !(decide (x ∈ S)))
  have hn : H.Nodup := List.filter_sublist.nodup sn
  have rn : R.Nodup := List.filter_sublist.nodup nd
  have wn : W.Nodup := List.filter_sublist.nodup sn
  have wsub : W ⊆ S := List.filter_sublist.subset
  have rsub : R ⊆ N := List.filter_sublist.subset
  have hsub : H ⊆ N := by
    intro x hx
    obtain ⟨m,b,e⟩ := mem_hit.mp hx
    exact (nbr_mem g).mpr ⟨sv m,Ne.symm b,e⟩
  have rs : H.length + R.length ≤ N.length := by
    apply lengthSum hn rn hsub rsub
    intro x hx y hy e
    have yn : y ∉ S := by simpa using (List.mem_filter.mp hy).2
    exact yn (e ▸ (mem_hit.mp hx).1)
  have lh : H.length = deg E S i v := hit_len
  have lw : H.length + W.length = 5 := (splitLen S _).trans sz
  have pair (x) (hx : x ∈ W) :
      2 ≤ R.length ∧ ∀ z ∈ R, x ≠ z ∧ E x z = i := by
    have xm := wsub hx
    have vx : v ≠ x := by intro e;exact out (e ▸ xm)
    have e : E v x ≠ i := by simpa [vx] using (List.mem_filter.mp hx).2
    let B := hit E i x N
    have bsub : B ⊆ R := by
      intro z hz
      obtain ⟨a,b,c⟩ := mem_hit.mp hz
      exact List.mem_filter.mpr ⟨a,by simpa using (show z ∉ S from fun h => cl x xm z h b c)⟩
    have bn : B.Nodup := List.filter_sublist.nodup nd
    have bl : B.length = 2 := hit_len.trans (pairExact g p n ip vv full (sv xm) vx e)
    have cap := card_subset bn bsub
    have cover := reverseSub bn bsub (by omega)
    exact ⟨by omega,fun z hz => (mem_hit.mp (cover hz)).2⟩
  intro x hx
  apply Classical.byContradiction
  intro ns
  have xw : x ∈ W := List.mem_filter.mpr ⟨hx,by
    have u : ¬(v ≠ x ∧ E v x = i) := fun q => ns ((nbr_mem g).mpr ⟨sv hx,Ne.symm q.1,q.2⟩)
    by_cases ne : v = x
    · simp [ne]
    simp [ne,show E v x ≠ i from fun e => u ⟨ne,e⟩]⟩
  have low := (pair x xw).1
  refine Fan.no23 g p (by omega) i ip (v::W) R
    (List.nodup_cons.mpr ⟨fun h => out (wsub h),wn⟩) rn ?_ ?_
    (by rw [List.length_cons];omega) low ?_
  · intro u hu
    exact (List.mem_cons.mp hu).elim (by intro e;exact e.symm ▸ vv) (fun h => sv (wsub h))
  · intro u hu;exact ((nbr_mem g).mp (rsub hu)).1
  intro a ha z hz
  rcases List.mem_cons.mp ha with eq|aw
  · subst a
    obtain ⟨_,b,e⟩ := (nbr_mem g).mp (rsub hz)
    exact ⟨Ne.symm b,e⟩
  exact (pair a aw).2 z hz

theorem bothSums {A B : List Nat} (g : Good E V P) (a : A ⊆ V) (b : B ⊆ V)
    (i : Nat) (f : Nat → Nat) :
    total A (fun x => total (hit E i x B) f) =
    total B (fun y => f y * deg E A i y) := by
  have eq : total A (fun x => total (hit E i x B) f) =
      total A (fun x => total B (fun y => bit E i x y * f y)) :=
    total_eq (fun x _ => Dense.hitTotal E B i x f)
  rw [eq,swap_sum A B (fun x y => bit E i x y * f y)]
  apply total_eq
  intro y hy
  unfold deg
  rw [←total_mul]
  apply total_eq
  intro x hx
  rw [bit_symm g i x (a hx) y (b hy),Nat.mul_comm]

theorem sumWithin (sn : S.Nodup) (sv : S ⊆ V) (f : Nat → Nat) :
    total S f ≤ total V (fun y => if y ∈ S then f y else 0) := by
  have e : total S f = total S (fun y => if y ∈ S then f y else 0) :=
    total_eq fun y h => by simp [h]
  rw [e]
  exact subsetSum sn sv _

theorem independentFive (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) (sz : S.length = 5) :
    2 ≤ total S (missing E V i) := by
  apply Nat.le_of_not_gt
  intro few
  let f (v) := 1 - missing E V i v
  have weighted {L : List Nat} (sub : L ⊆ V) :
      total L f + total L (missing E V i) = L.length := by
    have h : total L (fun y => f y + missing E V i y) = total L (fun _ => 1) := by
      apply total_eq
      intro y hy
      have := missingEq g p n ip (sub hy)
      unfold f
      omega
    rw [total_add,total_const,Nat.mul_one] at h
    exact h
  have cap : total V (fun v => f v * deg E S i v + 2 * (if v ∈ S then f v else 0)) ≤
      total V (fun v => 2 * f v) := by
    apply total_le
    intro x hx
    by_cases a : x ∈ S
    · have z : deg E S i x = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro b
        obtain ⟨y,h,ne,e⟩ := deg_pos b
        exact cl x a y h ne e
      simp [z,a]
    rw [ite_eq_right a,Nat.add_zero]
    rcases missingEq g p n ip hx with ⟨h,full⟩|⟨h,_⟩
    · have lim : deg E S i x ≤ 2 := by
        apply Nat.le_of_not_gt
        intro big
        have sub := largeHit g p n ip hx full sn sv cl sz big
        have xl : (nbr E V x i).length = 5 := (degree_list g i x hx).symm.trans full
        have back := reverseSub sn sub (by omega)
        have u : total (nbr E V x i) (missing E V i) ≤ total S (missing E V i) :=
          subsetSum (g.neighbors hx i).vertices back _
        have z := receivedEq g p n ip hx
        change total (nbr E V x i) (missing E V i) + 2 * missing E V i x = 2 at z
        omega
      simpa [f,h] using lim
    simp [f,h]
  have lower : total S (fun _ => 3) ≤ total S (fun x => total (hit E i x V) f) := by
    apply total_le
    intro x hx
    have xv := sv hx
    have sub : hit E i x V ⊆ nbr E V x i := by
      intro u hu
      obtain ⟨b,d,e⟩ := mem_hit.mp hu
      exact (nbr_mem g).mpr ⟨b,Ne.symm d,e⟩
    have u : total (hit E i x V) (missing E V i) ≤ total (nbr E V x i) (missing E V i) :=
      subsetSum (List.filter_sublist.nodup g.vertices) sub _
    have z := receivedEq g p n ip xv
    change total (nbr E V x i) (missing E V i) + 2 * missing E V i x = 2 at z
    have d := missingEq g p n ip xv
    have r := weighted (L:=hit E i x V) List.filter_sublist.subset
    rw [hit_len] at r
    omega
  have h := weighted (List.Subset.refl V)
  rw [fiveMissing g p n ip,n] at h
  have b := weighted sv
  have c := sumWithin sn sv f
  rw [total_const,sz,bothSums g sv (List.Subset.refl V)] at lower
  rw [total_add,total_mul,total_mul] at cap
  omega

def price (E : Edges) (V : List Nat) (i v : Nat) := 2 - missing E V i v

theorem weightSum (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (sub : S ⊆ V) :
    total S (price E V i) + total S (missing E V i) = S.length * 2 := by
  rw [←total_add,←total_const]
  apply total_eq
  intro x hx
  have := missingEq g p n ip (sub hx)
  unfold price
  omega

theorem weightCap (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) :
    total S (price E V i) ≤ 8 := by
  have cap : S.length ≤ 5 := step (step zero) (trim g sn (fun _ h => sv h) cl)
    (by rw [List.length_erase_of_mem ip,p])
  have eq := weightSum g p n ip sv
  by_cases a : S.length = 5
  · have := independentFive g p n ip sn sv cl a
    omega
  omega

end Schur.SevenWeight
