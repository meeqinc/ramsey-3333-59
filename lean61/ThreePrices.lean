import PairPrice
/-! Three disjoint classes. The weights in PairPrice ensure that a cross edge
pays at most once, even when both endpoints use the class on the other side. -/
namespace Schur.Price
open Reach DoubleHit
variable {E : Edges} {V P A B C : List Nat} {c i j k n : Nat}

theorem minCross (E : Edges) (A : List Nat) (c : Nat) (pos : 0 < B.length) :
    ∃ y ∈ B, B.length * deg E A c y ≤ total B (deg E A c) := by
  obtain ⟨y,hy,m⟩ := peak (fun x => A.length - deg E A c x) pos
  refine ⟨y,hy,?_⟩
  rw [← total_const]
  apply total_le
  intro x hx
  have t := m x hx
  have b (u : Nat) : deg E A c u ≤ A.length := by
    rw [← hit_len]
    exact List.length_filter_le _ _
  have := b y
  have := b x
  omega

def Links (E : Edges) (c k : Nat) (A B : List Nat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ (E x y = c ∨ E x y = k)

theorem Links.flip (g : Good E V P) (av : A ⊆ V) (bv : B ⊆ V)
    (l : Links E c k A B) : Links E c k B A := by
  intro y hy x hx
  rw [g.symm y (bv hy) x (av hx)]
  exact ⟨Ne.symm (l x hx y hy).1,(l x hx y hy).2⟩

theorem Links.out (l : Links E c k A B) {x} (hx : x ∈ A) : x ∉ B :=
  fun h => (l x hx x h).1 rfl

theorem threePrices (g : Good E V P) (p : P.length = 4)
    (cp : c ∈ P) (ip : i ∈ P) (jp : j ∈ P) (kp : k ∈ P)
    (ci : c ≠ i) (cj : c ≠ j) (ck : c ≠ k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ad : A.Nodup) (bd : B.Nodup) (cd : C.Nodup) (av : A ⊆ V) (bv : B ⊆ V) (cv : C ⊆ V)
    (ab : Links E c k A B) (ac : Links E c j A C) (bc : Links E c i B C)
    (range : n=17 ∨ n=18) (sa : n ≤ A.length+14 ∧ A.length≤7)
    (sb : n ≤ B.length+14 ∧ B.length≤7) (sc : n ≤ C.length+14 ∧ C.length≤7) :
    2*(cost n A.length + cost n B.length + cost n C.length) ≤
    total A (deg E A c) + total B (deg E B c) + total C (deg E C c) +
    2*(total A (deg E B c) + total A (deg E C c) + total B (deg E C c)) := by
  have ba := ab.flip g av bv
  have ca := ac.flip g av cv
  have cb := bc.flip g bv cv
  obtain ⟨x,xb,hx⟩ := minCross E A c (by omega : 0 < B.length)
  obtain ⟨y,yc,hy⟩ := minCross E A c (by omega : 0 < C.length)
  obtain ⟨u,ua,hu⟩ := minCross E B c (by omega : 0 < A.length)
  obtain ⟨v,vc,hv⟩ := minCross E B c (by omega : 0 < C.length)
  obtain ⟨w,wa,hw⟩ := minCross E C c (by omega : 0 < A.length)
  obtain ⟨s,sb',hs⟩ := minCross E C c (by omega : 0 < B.length)
  rw [cross_sum g bv av] at hx
  rw [cross_sum g cv av] at hy
  rw [cross_sum g cv bv] at hv
  have p1 := chargePair _ _ _ _ _ _ range sa sb hx hu
  have p2 := chargePair _ _ _ _ _ _ range sa sc hy hw
  have p3 := chargePair _ _ _ _ _ _ range sb sc hv hs
  have a := groupPrice g p cp jp kp cj ck jk ad av (bv xb) (cv yc) (ba.out xb) (ca.out yc)
    (fun t ht => (ba x xb t ht).2) (fun t ht => (ca y yc t ht).2) range sa
  have b := groupPrice g p cp ip kp ci ck ik bd bv (av ua) (cv vc) (ab.out ua) (cb.out vc)
    (fun t ht => (ab u ua t ht).2) (fun t ht => (cb v vc t ht).2) range sb
  have d := groupPrice g p cp ip jp ci cj ij cd cv (av wa) (bv sb') (ac.out wa) (bc.out sb')
    (fun t ht => (ac w wa t ht).2) (fun t ht => (bc s sb' t ht).2) range sc
  rw [Nat.mul_add (wt n A.length)] at a
  rw [Nat.mul_add (wt n B.length)] at b
  rw [Nat.mul_add (wt n C.length)] at d
  omega

theorem priceEnough (n a b c d : Nat) (range : n=17 ∨ n=18)
    (sa : n ≤ a+14 ∧ a≤7) (sb : n ≤ b+14 ∧ b≤7) (sc : n ≤ c+14 ∧ c≤7)
    (size : n=a+b+c+d) :
    16*n < 6*(59-n) + 2*(cost n a + cost n b + cost n c + d*(n-14)) := by
  unfold cost
  rcases range with rfl|rfl
  · simp; omega
  simp
  split <;> split <;> split <;> omega
end Schur.Price
