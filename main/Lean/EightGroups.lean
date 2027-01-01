import EightNear

namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y r : Nat}

structure Eight (G : F59) (c : Nat) : Prop extends CommonPattern G c where
  buf : G.Buffered
  near : ∀ v ∈ G.V, G.Solo v c → 8 ≤ deg G.E (G.exList c) c v
  mixed : MixedSideForbidden 15
  has : ∃ v ∈ G.V, G.Solo v c

theorem Triple.reflect (t : G.Triple c i j k) : G.Triple c i k j :=
  ⟨t.cp,t.ip,t.kp,t.jp,t.ik,t.ij,Ne.symm t.jk,
   fun a ap => by rcases t.covers a ap with h|h|h|h <;> simp[h],
   fun f => by rw [t.eq];omega⟩

theorem singleV (G : F59) (c i) : G.singleList c i ⊆ G.V := List.filter_sublist.subset
theorem singleN (G : F59) (c i) : (G.singleList c i).Nodup := List.filter_sublist.nodup G.good.vertices
def soloSet (G : F59) (c : Nat) := G.V.filter (fun x => !(decide (G.exc c x = 1)))
theorem soloV (G : F59) (c) : G.soloSet c ⊆ G.V := List.filter_sublist.subset
theorem soloN (G : F59) (c) : (G.soloSet c).Nodup := List.filter_sublist.nodup G.good.vertices

def assigned (G : F59) (c i : Nat) :=
  around G.E c (G.soloSet c) (G.singleList c i)
def serves (G : F59) (c i : Nat) := ∃ p, p ∈ G.assigned c i

namespace Eight

theorem soloMem (n : G.Eight c) : v ∈ G.soloSet c ↔ v ∈ G.V ∧ G.Solo v c := by
  have cap := G.excLe c v
  simp only [soloSet,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨vv,h⟩
    exact ⟨vv,G.zeroExc n.cp vv (by omega)⟩
  rintro ⟨vv,s⟩
  have q := (G.excCommon n.cp vv).mpr s
  exact ⟨vv,by omega⟩

theorem noBig (n : G.Eight c) : G.moreList c = [] := by
  cases h : G.moreList c with
  | nil => rfl
  | cons a L =>
    have v : a ∈ G.moreList c := by rw [h];simp
    obtain ⟨vv,t⟩ := G.inMore.mp v
    have := n.noMore vv
    omega

theorem parts (n : G.Eight c) (t : G.Triple c i j k) (f : Nat → Nat) :
    total G.V f = total (G.soloSet c) f + total (G.singleList c i) f +
      total (G.singleList c j) f + total (G.singleList c k) f := by
  have e : total (G.exList c) f + total (G.soloSet c) f = total G.V f :=
    splitSum G.V (fun v => decide (G.exc c v=1)) f
  rw [t.splitSum,n.noBig,total_nil] at e
  omega

theorem degrees (n : G.Eight c) (t : G.Triple c i j k) (v) :
    deg G.E (G.exList c) c v = deg G.E (G.singleList c i) c v +
      deg G.E (G.singleList c j) c v + deg G.E (G.singleList c k) c v := by
  unfold deg;rw [t.splitSum,n.noBig,total_nil,Nat.add_zero]

theorem route (n : G.Eight c) (t : G.Triple c i j k) (vv : v ∈ G.V)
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

theorem choose (n : G.Eight c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (h : 8 ≤ deg G.E (G.exList c) c v)
    (a : 3 ≤ deg G.E (G.singleList c i) c v) :
    8 ≤ deg G.E (G.singleList c i) c v ∧
    deg G.E (G.singleList c j) c v = 0 ∧ deg G.E (G.singleList c k) c v = 0 := by
  rw [n.degrees t] at h
  have l := n.route t vv a
  have r := n.route t.reflect vv a
  omega

theorem pick (n : G.Eight c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (h : 8 ≤ deg G.E (G.exList c) c v) :
    8 ≤ deg G.E (G.singleList c i) c v ∨ 8 ≤ deg G.E (G.singleList c j) c v ∨
    8 ≤ deg G.E (G.singleList c k) c v := by
  have e := n.degrees t v
  have a := n.choose t vv h
  have b := n.choose t.rotate vv h
  have d := n.choose t.rotate.rotate vv h
  omega

theorem only (n : G.Eight c) (t : G.Triple c i j k) (vv : v ∈ G.V)
    (h : 8 ≤ deg G.E (G.exList c) c v)
    (a : 0 < deg G.E (G.singleList c i) c v) :
    deg G.E (G.singleList c i) c v = deg G.E (G.exList c) c v ∧
    deg G.E (G.singleList c j) c v = 0 ∧ deg G.E (G.singleList c k) c v = 0 := by
  have e := n.degrees t v
  rcases n.pick t vv h with b|b|b
  · have q := n.choose t vv h (by omega); omega
  · have q := n.choose t.rotate vv h (by omega); omega
  have q := n.choose t.rotate.rotate vv h (by omega); omega

theorem asg (n : G.Eight c) (t : G.Triple c i j k) (h : v ∈ G.assigned c i) :
    8 ≤ deg G.E (G.singleList c i) c v ∧ deg G.E (G.singleList c j) c v = 0 ∧
      deg G.E (G.singleList c k) c v = 0 := by
  obtain ⟨p,s⟩ := mem_around.mp h
  obtain ⟨vv,u⟩ := n.soloMem.mp p
  have a := n.near v vv u
  have b := n.only t vv a s
  omega

theorem existsFirst (n : G.Eight c) : ∃ i j k, G.Triple c i j k ∧ G.serves c i := by
  obtain ⟨v,vv,s⟩ := n.has
  obtain ⟨i,j,k,t⟩ := G.takeThree n.cp
  have p := n.soloMem.mpr ⟨vv,s⟩
  rcases n.pick t vv (n.near v vv s) with h|h|h
  · exact ⟨i,j,k,t,v,mem_around.mpr ⟨p,by omega⟩⟩
  · exact ⟨j,k,i,t.rotate,v,mem_around.mpr ⟨p,by omega⟩⟩
  exact ⟨k,i,j,t.rotate.rotate,v,mem_around.mpr ⟨p,by omega⟩⟩
end Eight
end Schur.F59
