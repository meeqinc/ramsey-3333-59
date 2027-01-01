import ThreePrices

/-! A local obstruction for three classes whose cross edges are confined
to a common colour and one further colour depending on the two classes.
The only external graph input is exclusion of K₂,₃ in a large star. -/
namespace Schur.Fan
open Price DoubleHit Reach TwoAcross
variable {E : Edges} {V P A B C H : List Nat} {c i j k x y z : Nat}

def No23 : Prop := ∀ {F : Edges} {L Q : List Nat}, Good F L Q → Q.length=3 →
    15 ≤ L.length → ∀ h ∈ Q, ∀ U W : List Nat, U.Nodup → W.Nodup →
    U ⊆ L → W ⊆ L → 3 ≤ U.length → 2 ≤ W.length →
    (∀ a ∈ U, ∀ b ∈ W, a ≠ b ∧ F a b = h) → False

structure Core (E : Edges) (V A : List Nat) (c j k : Nat) : Prop where
  nd : A.Nodup
  sub : A ⊆ V
  high : ∀ x ∈ A, 15 ≤ deg E V c x
  clean : Clean E A c
  shape : A.length=6 ∨ (A.length=5 ∧ (Clean E A j ∨ Clean E A k))

theorem Core.range (a : Core E V A c j k) : 5 ≤ A.length ∧ A.length ≤ 6 := by
  rcases a.shape with h|⟨h,_⟩ <;> omega

theorem Core.swap (a : Core E V A c j k) : Core E V A c k j :=
  ⟨a.nd,a.sub,a.high,a.clean,a.shape.imp_right (fun h => ⟨h.1,h.2.symm⟩)⟩

structure Frame (E : Edges) (V P A B C : List Nat) (c i j k : Nat) : Prop where
  good : Good E V P
  size : P.length = 4
  cp : c ∈ P
  ip : i ∈ P
  jp : j ∈ P
  kp : k ∈ P
  ci : c ≠ i
  cj : c ≠ j
  ck : c ≠ k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  a : Core E V A c j k
  b : Core E V B c k i
  d : Core E V C c i j
  ab : Links E c k A B
  bc : Links E c i B C
  ca : Links E c j C A

theorem Frame.rotate (q : Frame E V P A B C c i j k) : Frame E V P B C A c j k i :=
  ⟨q.good,q.size,q.cp,q.jp,q.kp,q.ip,q.cj,q.ck,q.ci,q.jk,Ne.symm q.ij,Ne.symm q.ik,
   q.b,q.d,q.a,q.bc,q.ca,q.ab⟩
theorem Frame.swap (q : Frame E V P A B C c i j k) : Frame E V P A C B c i k j :=
  ⟨q.good,q.size,q.cp,q.ip,q.kp,q.jp,q.ci,q.ck,q.cj,q.ik,q.ij,Ne.symm q.jk,
   q.a.swap,q.d.swap,q.b.swap,q.ca.flip q.good q.d.sub q.a.sub,
   q.bc.flip q.good q.b.sub q.d.sub,q.ab.flip q.good q.a.sub q.b.sub⟩

theorem Frame.sparse (q : Frame E V P A B C c i j k) (table : No23)
    (xa : x ∈ A) (many : 3 ≤ deg E B c x) : deg E C c x ≤ 1 := by
  let L := nbr E V x c
  let U := hit E c x B
  let W := hit E c x C
  have xv := q.a.sub xa
  have ul : U ⊆ L := by
    intro a ha
    obtain ⟨ab,ne,co⟩ := mem_hit.mp ha
    exact (nbr_mem q.good).mpr ⟨q.b.sub ab,Ne.symm ne,co⟩
  have wl : W ⊆ L := by
    intro b hb
    obtain ⟨bc,ne,co⟩ := mem_hit.mp hb
    exact (nbr_mem q.good).mpr ⟨q.d.sub bc,Ne.symm ne,co⟩
  have gl : Good E L (P.erase c) := q.good.neighbors xv c
  have lc : 15 ≤ L.length := (degree_list q.good c x xv) ▸ q.a.high x xa
  apply Classical.byContradiction
  intro bad
  refine table gl (by rw [List.length_erase_of_mem q.cp,q.size]) lc i
    ((List.mem_erase_of_ne (Ne.symm q.ci)).mpr q.ip) U W
    (List.filter_sublist.nodup q.b.nd) (List.filter_sublist.nodup q.d.nd)
    ul wl (by rw [show U.length=_ from hit_len];exact many)
    (by rw [show W.length=_ from hit_len];omega) ?_
  intro u hu w hw
  obtain ⟨ne,co⟩ := q.bc u (mem_hit.mp hu).1 w (mem_hit.mp hw).1
  have h := gl.uses u (ul hu) w (wl hw) ne
  exact ⟨ne,co.resolve_left (fun e => q.good.colors.not_mem_erase (e ▸ h))⟩

theorem noThreeColours (g : Good E V P) (sz : P.length=4) (cp : c ∈ P) (jp : j ∈ P)
    (kp : k ∈ P) (cj : c ≠ j) (ck : c ≠ k) (jk : j ≠ k) (hd : H.Nodup) (hv : H ⊆ V)
    (lc : Clean E H c) (lj : Clean E H j) (lk : Clean E H k) : H.length ≤ 2 := by
  have a := trim g hd (fun _ h => hv h) lc
  have b := trim a hd (fun _ h => h) lj
  have d := trim b hd (fun _ h => h) lk
  have t := (List.mem_erase_of_ne (Ne.symm cj)).mpr jp
  have r := (List.mem_erase_of_ne (Ne.symm jk)).mpr ((List.mem_erase_of_ne (Ne.symm ck)).mpr kp)
  exact (show Bound 1 2 from step zero) d
    (by rw [List.length_erase_of_mem r,List.length_erase_of_mem t,List.length_erase_of_mem cp,sz])

theorem Frame.cover (q : Frame E V P A B C c i j k)
    (hd : H.Nodup) (ha : H ⊆ A) (yb : y ∈ B) (zc : z ∈ C) :
    H.length ≤ 2 + (deg E H c y + deg E H c z) := by
  let R := avoidTwo E c y z H
  have rd : R.Nodup := List.filter_sublist.nodup hd
  have ra : R ⊆ A := List.filter_sublist.subset.trans ha
  have rv := ra.trans q.a.sub
  have ba := q.ab.flip q.good q.a.sub q.b.sub
  have lk : Clean E R k := by
    apply inStar q.good (q.b.sub yb) rv
    intro u hu
    have e := ba y yb u (ra hu)
    exact ⟨e.1,e.2.resolve_left (of_decide_eq_true (List.mem_filter.mp hu).2).1⟩
  have lj : Clean E R j := by
    apply inStar q.good (q.d.sub zc) rv
    intro u hu
    have e := q.ca z zc u (ra hu)
    exact ⟨e.1,e.2.resolve_left (of_decide_eq_true (List.mem_filter.mp hu).2).2⟩
  have h := noThreeColours q.good q.size q.cp q.jp q.kp q.cj q.ck q.jk rd rv
    (fun u hu v hv => q.a.clean u (ra hu) v (ra hv)) lj lk
  exact Nat.le_trans (leftSize (fun w => ba.out yb (ha w)) (fun w => q.ca.out zc (ha w)))
    (Nat.add_le_add_right h _)

def Many (E : Edges) (c : Nat) (A B : List Nat) := ∀ x ∈ A, 3 ≤ deg E B c x

theorem Frame.five (q : Frame E V P A B C c i j k) (len : A.length = 5)
    (missing : Clean E A j) : Many E c B A := by
  intro y yb
  have ba := q.ab.flip q.good q.a.sub q.b.sub
  let R := hit E k y A
  have rd : R.Nodup := List.filter_sublist.nodup q.a.nd
  have ra : R ⊆ A := List.filter_sublist.subset
  have rv := ra.trans q.a.sub
  have lk : Clean E R k := by
    apply inStar q.good (q.b.sub yb) rv
    exact fun u hu => (mem_hit.mp hu).2
  have h := noThreeColours q.good q.size q.cp q.jp q.kp q.cj q.ck q.jk rd rv
    (fun u hu v hv => q.a.clean u (ra hu) v (ra hv))
    (fun u hu v hv => missing u (ra hu) v (ra hv)) lk
  have s : total A (fun _ => 1) ≤ deg E A c y + deg E A k y := by
    unfold deg
    rw [← total_add]
    apply total_le
    intro u ua
    obtain ⟨ne,e|e⟩ := ba y yb u ua <;> simp [bit,ne,e]
  rw [total_const,len] at s
  rw [show R.length=_ from hit_len] at h
  omega

theorem Frame.turn (q : Frame E V P A B C c i j k) (yb : y ∈ B)
    (few : deg E A c y ≤ 1) : Many E c C A := by
  rcases q.a.shape with len|⟨len,l|l⟩
  · intro z zc
    have h := q.cover q.a.nd (fun _ h => h) yb zc
    omega
  · have h := q.five len l y yb
    omega
  exact q.swap.five len l

theorem Frame.noMany (q : Frame E V P A B C c i j k) (table : No23) :
    ¬Many E c A B := by
  intro ab
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by have := q.a.range;omega : 0<A.length)
  have bc := q.rotate.rotate.turn hx (q.sparse table hx (ab x hx))
  have lb : total A (fun _ => 3) ≤ total A (deg E B c) := total_le ab
  have ub : total B (deg E A c) ≤ total B (fun _ => 1) :=
    total_le (fun y hy => q.rotate.sparse table hy (bc y hy))
  rw [total_const,cross_sum q.good q.a.sub q.b.sub] at lb
  rw [total_const] at ub
  have := q.a.range
  have := q.b.range
  omega

theorem Frame.two (q : Frame E V P A B C c i j k) (table : No23) (xa : x ∈ A) :
    deg E B c x = 2 := by
  have low : ¬ deg E B c x ≤ 1 :=
    fun h => q.rotate.rotate.swap.noMany table (q.rotate.swap.turn xa h)
  have hi : ¬3 ≤ deg E B c x :=
    fun h => q.rotate.noMany table (q.rotate.rotate.turn xa (q.sparse table xa h))
  omega

theorem threeClasses (table : No23) (q : Frame E V P A B C c i j k) : False := by
  have al : A.length = 6 := by
    rcases q.a.shape with l|⟨l,h|h⟩
    · exact l
    · exact (q.rotate.swap.noMany table (q.five l h)).elim
    exact (q.rotate.rotate.noMany table (q.swap.five l h)).elim
  obtain ⟨x,xa⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
  obtain ⟨y,yb,xy,ey⟩ := deg_pos (Nat.lt_of_lt_of_eq (by decide : 0<2) (q.two table xa).symm)
  obtain ⟨z,zc,xz,ez⟩ := deg_pos (Nat.lt_of_lt_of_eq (by decide : 0<2) (q.swap.two table xa).symm)
  have f := q.rotate.swap.two table yb
  have h := q.rotate.rotate.two table zc
  have ey' := (q.good.symm y (q.b.sub yb) x (q.a.sub xa)).trans ey
  have ez' := (q.good.symm z (q.d.sub zc) x (q.a.sub xa)).trans ez
  have b := q.cover (q.a.nd.erase x) (fun _ hw => List.mem_of_mem_erase hw) yb zc
  rw [List.length_erase_of_mem xa,al] at b
  unfold deg at f h b
  rw [total_erase xa] at f h
  rw [show bit E c y x = 1 by simp [bit,Ne.symm xy,ey']] at f
  rw [show bit E c z x = 1 by simp [bit,Ne.symm xz,ez']] at h
  omega

end Schur.Fan
