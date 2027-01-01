import Cuts59
import TwoAcross

/-!
In a colouring on 59 vertices, a colour with five or more high
vertices and at least one low vertex sends two high neighbours to
the same low vertex. No external finite classification is used here.
-/
namespace Schur
namespace DoubleHit
open TwoAcross
variable {E : Edges} {i u v : Nat} {V P H L A B : List Nat}

def lim : Nat → Nat
  | 0 => 0
  | k+1 => lim k + (k+1) + 1

theorem splitLen (L : List Nat) (p : Nat → Bool) :
    (L.filter p).length + (L.filter (fun a => !p a)).length = L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases h : p x <;> simp [h] <;> omega

theorem splitSum (L : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    total (L.filter p) f + total (L.filter (fun a => !p a)) f = total L f := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases h : p x <;> simp [h] <;> omega

theorem inStar (g : Good E V P) (uv : u ∈ V) (sub : A ⊆ V)
    (edge : ∀ a ∈ A, u ≠ a ∧ E u a = i) : Clean E A i := by
  intro a ha b hb ab e
  have x := edge a ha
  have y := edge b hb
  exact g.triangle u uv a (sub ha) b (sub hb) x.1 y.1 ab
    (x.2.trans y.2.symm) (e.trans x.2.symm)

/-- Triangle-free subsets with independence number at most k have at
most 0,2,5,9,14,... vertices. The simple recursion suffices. -/
theorem ramBound (g : Good E V P) {k : Nat} (nd : L.Nodup) (sub : L ⊆ V)
    (bound : ∀ A : List Nat, A.Nodup → A ⊆ L → Clean E A i → A.length ≤ k) :
    L.length ≤ lim k := by
  induction k generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons a L =>
      have b := bound [a] (by simp) (by simp) (by simp [Clean])
      simp at b
  | succ k ih =>
    cases L with
    | nil => simp
    | cons a L =>
      obtain ⟨fresh,ld⟩ := List.nodup_cons.mp nd
      have av := sub (by simp : a ∈ a :: L)
      let p := fun x => E a x == i
      let X := L.filter p
      let Y := L.filter (fun b => !p b)
      have xl : X ⊆ L := List.filter_sublist.subset
      have yl : Y ⊆ L := List.filter_sublist.subset
      have ls : L ⊆ a :: L := fun _ h => List.mem_cons_of_mem _ h
      have xs := xl.trans (ls.trans sub)
      have ys := yl.trans (ls.trans sub)
      have xclean : Clean E X i := by
        apply inStar g av xs
        intro x hx
        exact ⟨fun e => fresh (e.symm ▸ xl hx),beq_iff_eq.mp (List.mem_filter.mp hx).2⟩
      have xlen := bound X (List.filter_sublist.nodup ld) (xl.trans ls) xclean
      have ylen : Y.length ≤ lim k := by
        apply ih (List.filter_sublist.nodup ld) ys
        intro B bd bys bc
        have bv := bys.trans ys
        have ay : ∀ b ∈ B, E a b ≠ i := by
          intro b hb
          have h := bys hb
          simp [p] at h
          exact h.2
        have ad : (a :: B).Nodup := List.nodup_cons.mpr
          ⟨fun ha => fresh (yl (bys ha)),bd⟩
        have abs : a :: B ⊆ a :: L := by
          intro b hb
          rcases List.mem_cons.mp hb with h|h
          · simp [h]
          exact ls (yl (bys h))
        have ac : Clean E (a :: B) i := by
          intro b hb c hc ne
          rcases List.mem_cons.mp hb with rfl|h <;> rcases List.mem_cons.mp hc with rfl|t
          · exact (ne rfl).elim
          · exact ay c t
          · rw [g.symm b (bv h) _ av]
            exact ay b h
          exact bc b h c t ne
        have b := bound _ ad abs ac
        simpa using b
      have len : X.length + Y.length = L.length := splitLen L p
      rw [List.length_cons,lim]
      omega

def hit (E : Edges) (i u : Nat) (A : List Nat) :=
  A.filter (fun x => decide (u ≠ x ∧ E u x = i))

@[simp] theorem mem_hit {x} : x ∈ hit E i u A ↔ x ∈ A ∧ u ≠ x ∧ E u x = i := by
  simp [hit]

theorem hit_len : (hit E i u A).length = deg E A i u := by
  induction A with
  | nil => simp [hit,deg]
  | cons x A ih =>
    unfold hit at ih ⊢
    unfold deg at ih ⊢
    by_cases h : u ≠ x ∧ E u x = i <;> simp [h,bit] at * <;> omega

def avoid (E : Edges) (i : Nat) (A L : List Nat) :=
  L.filter (fun x => decide (deg E A i x = 0))

@[simp] theorem mem_avoid {x} : x ∈ avoid E i A L ↔ x ∈ L ∧ deg E A i x = 0 := by
  simp [avoid]

theorem avoidBound (g : Good E V P) (hp : P.length = 4) (ip : i ∈ P)
    (ld : L.Nodup) (ls : L ⊆ V) (ad : A.Nodup) (asub : A ⊆ V)
    (ac : Clean E A i) (sep : ∀ a ∈ A, ∀ b ∈ L, a ≠ b)
    {k : Nat} (big : 16 ≤ A.length + k) : (avoid E i A L).length ≤ lim k := by
  have sub : avoid E i A L ⊆ L := List.filter_sublist.subset
  apply ramBound (i:=i) g (List.filter_sublist.nodup ld) (sub.trans ls)
  intro B bd bs bc
  have bl := bs.trans sub
  have absub : A ++ B ⊆ V := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact asub h
    exact ls (bl h)
  have abn : (A ++ B).Nodup :=
    List.nodup_append.mpr ⟨ad,bd,fun a ha b hb => sep a ha b (bl hb)⟩
  have cut : ∀ b ∈ B, ∀ a ∈ A, E b a ≠ i := by
    intro b hb a ha e
    have pos := List.length_pos_iff_exists_mem.mpr
      ⟨a,mem_hit.mpr ⟨ha,Ne.symm (sep a ha b (bl hb)),e⟩⟩
    rw [hit_len,(mem_avoid.mp (bs hb)).2] at pos
    omega
  have ok : Clean E (A ++ B) i := by
    intro x hx y hy ne
    rcases List.mem_append.mp hx with a|b <;> rcases List.mem_append.mp hy with c|d
    · exact ac x a y c ne
    · rw [g.symm x (asub a) y (ls (bl d))]
      exact cut y d x a
    · exact cut x b y c
    exact bc x b y d ne
  have t := three (trim g abn (fun _ h => absub h) ok) (by rw [List.length_erase_of_mem ip,hp])
  rw [List.length_append] at t
  omega

theorem singleHit (few : deg E H i u ≤ 1)
    {x y} (hx : x ∈ H) (hy : y ∈ H) (ex : u ≠ x ∧ E u x = i) (ey : u ≠ y ∧ E u y = i) :
    x = y := by
  apply Classical.byContradiction
  intro ne
  have nd : [x,y].Nodup := by simp [ne]
  have sub : [x,y] ⊆ hit E i u H := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact mem_hit.mpr ⟨hx,ex⟩
    exact mem_hit.mpr ⟨hy,ey⟩
  have t := nd.length_le_of_subset sub
  rw [hit_len] at t
  simp at t
  omega

structure Split (E : Edges) (i : Nat) (V P H L : List Nat) : Prop where
  g : Good E V P
  p : P.length = 4
  ip : i ∈ P
  hd : H.Nodup
  ld : L.Nodup
  hs : H ⊆ V
  ls : L ⊆ V
  sep : ∀ a ∈ H, ∀ b ∈ L, a ≠ b
  sum : ∀ x, deg E H i x + deg E L i x = deg E V i x
  high : ∀ x ∈ H, 15 ≤ deg E V i x
  few : ∀ x ∈ L, deg E H i x ≤ 1

namespace Split
variable (s : Split E i V P H L)
include s
theorem count : total H (deg E L i) ≤ L.length := by
  have sw : total H (deg E L i) = total L (deg E H i) := by
    unfold deg
    rw [swap_sum]
    exact total_eq (fun y hy => total_eq (fun x hx => bit_symm s.g i x (s.hs hx) y (s.ls hy)))
  have t := total_le (g:=fun _ => 1) s.few
  rw [total_const,Nat.mul_one] at t
  rw [sw];exact t

theorem cover (uv : u ∈ H) (vv : v ∈ H) (ne : u ≠ v) (e : E u v = i) :
    L ⊆ (avoid E i (hit E i u H) L ++ avoid E i (hit E i v H) L) := by
  intro w hw
  rw [List.mem_append,mem_avoid,mem_avoid]
  by_cases a : deg E (hit E i u H) i w = 0
  · exact Or.inl ⟨hw,a⟩
  refine Or.inr ⟨hw,?_⟩
  apply Classical.byContradiction
  intro b
  rw [← hit_len] at a b
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero a)
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero b)
  obtain ⟨xa,xe⟩ := mem_hit.mp hx
  obtain ⟨yb,ye⟩ := mem_hit.mp hy
  obtain ⟨xh,ux,ex⟩ := mem_hit.mp xa
  obtain ⟨yh,vy,ey⟩ := mem_hit.mp yb
  have eq := singleHit (s.few w hw) xh yh xe ye
  subst y
  exact s.g.triangle u (s.hs uv) v (s.hs vv) x (s.hs xh)
    ne ux vy (e.trans ex.symm) (ey.trans e.symm)

theorem fall {t : Nat} (uv : u ∈ H) (small : deg E L i u ≤ t) :
    (avoid E i (hit E i u H) L).length ≤ lim (t+1) := by
  have hs : hit E i u H ⊆ H := List.filter_sublist.subset
  apply avoidBound (A:=hit E i u H) s.g s.p s.ip s.ld s.ls (List.filter_sublist.nodup s.hd)
    (hs.trans s.hs) (inStar s.g (s.hs uv) (hs.trans s.hs)
      (fun _ h => (mem_hit.mp h).2)) (fun x hx y hy => s.sep x (hs hx) y hy)
  rw [hit_len]
  have := s.high u uv
  have := s.sum u
  omega

theorem shrink (t : Nat) (enough : 15 ≤ H.length+t)
    (lt : L.length < (15-t)*(t+1)) : L.length ≤ lim (t+1) + lim (t+1) := by
  let p := fun x => decide (t < deg E L i x)
  let F := H.filter p
  have cf : total F (fun _ => t+1) ≤ total F (deg E L i) :=
    total_le (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  rw [total_const] at cf
  have cf' : total F (deg E L i) ≤ L.length :=
    Nat.le_trans (Nat.le.intro (splitSum H p (deg E L i))) s.count
  have limF : F.length < 15-t := by
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans cf cf') lt)
  obtain ⟨u,uh,us⟩ : ∃ u ∈ H, deg E L i u ≤ t := by
    apply Classical.byContradiction
    intro bad
    have sub : H ⊆ F := fun x hx =>
      List.mem_filter.mpr ⟨hx,decide_eq_true (Nat.lt_of_not_ge (fun h => bad ⟨x,hx,h⟩))⟩
    have := s.hd.length_le_of_subset sub
    omega
  obtain ⟨v,vh,uv,edge,vs⟩ : ∃ v ∈ H, u ≠ v ∧ E u v = i ∧ deg E L i v ≤ t := by
    apply Classical.byContradiction
    intro bad
    have sub : hit E i u H ⊆ F := by
      intro x hx
      obtain ⟨xh,ne,e⟩ := mem_hit.mp hx
      exact List.mem_filter.mpr ⟨xh,decide_eq_true (Nat.lt_of_not_ge
        (fun h => bad ⟨x,xh,ne,e,h⟩))⟩
    have nd : (hit E i u H).Nodup := List.filter_sublist.nodup s.hd
    have q := nd.length_le_of_subset sub
    rw [hit_len] at q
    have := s.sum u
    have := s.high u uh
    omega
  have q := s.ld.length_le_of_subset (s.cover uh vh uv edge)
  rw [List.length_append] at q
  exact Nat.le_trans q (Nat.add_le_add (s.fall uh us) (s.fall vh vs))

theorem smallHigh (tot : H.length + L.length = 59) (lo : 5 ≤ H.length) :
    12 ≤ H.length := by
  have q : total H (fun _ => 16 - H.length) ≤ total H (deg E L i) := by
    apply total_le
    intro x hx
    have d : deg E H i x ≤ H.length - 1 := by
      rw [← hit_len]
      have sub : hit E i x H ⊆ H.erase x := by
        intro y hy
        obtain ⟨h,ne,_⟩ := mem_hit.mp hy
        exact (List.mem_erase_of_ne (Ne.symm ne)).mpr h
      have nd : (hit E i x H).Nodup := List.filter_sublist.nodup s.hd
      exact Nat.le_trans (nd.length_le_of_subset sub) (Nat.le_of_eq (List.length_erase_of_mem hx))
    have := s.sum x
    have := s.high x hx
    omega
  rw [total_const] at q
  have e := Nat.le_trans q s.count
  apply Classical.byContradiction
  intro bad
  have cases : H.length=5 ∨ H.length=6 ∨ H.length=7 ∨ H.length=8 ∨
      H.length=9 ∨ H.length=10 ∨ H.length=11 := by omega
  rcases cases with h|h|h|h|h|h|h <;> rw [h] at e <;> omega

theorem impossible (n : V.length = 59) (tot : H.length+L.length=59)
    (lo : 5 ≤ H.length) (pos : 0 < L.length) : False := by
  have h := s.smallHigh tot lo
  have a : L.length ≤ 28 := s.shrink 3 (by omega) (by omega)
  have b : L.length ≤ 18 := s.shrink 2 (by omega) (by omega)
  have c : L.length ≤ 10 := s.shrink 1 (by omega) (by omega)
  have d : L.length ≤ 4 := s.shrink 0 (by omega) (by omega)
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  have e : deg E L i x ≤ L.length := by rw [← hit_len];exact List.length_filter_le _ _
  have := s.sum x
  have := s.few x hx
  have := lowerDeg s.g s.p (s.ls hx) s.ip
  omega
end Split

theorem takeTwo (nd : H.Nodup) (len : 1 < H.length) :
    ∃ x ∈ H, ∃ y ∈ H, x ≠ y := by
  cases H with
  | nil => simp at len
  | cons x L =>
    obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < L.length by simp at len;omega)
    exact ⟨x,by simp,y,by simp [hy],fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hy)⟩

end DoubleHit

namespace F59
open DoubleHit
variable (G : F59)
def richSet (i : Nat) := G.V.filter (fun v => decide (G.Meets v i))
def lowSet (i : Nat) := G.V.filter (fun v => !decide (G.Meets v i))
def Twice (i r : Nat) : Prop :=
  ∃ s ∈ G.N r i, G.Meets s i ∧ ∃ t ∈ G.N r i, G.Meets t i ∧ s ≠ t

@[simp] theorem inRichSet {i v} : v ∈ G.richSet i ↔ v ∈ G.V ∧ G.Meets v i := by
  simp [richSet]
@[simp] theorem inLowSet {i v} : v ∈ G.lowSet i ↔ v ∈ G.V ∧ G.d v i ≤ 14 := by
  simp [lowSet];unfold Meets; omega

/-- This implication only uses the elementary three-colour bound.
The integer five includes the case of exactly five high vertices. -/
theorem doubleHit {i} (ip : i ∈ G.P) (hi : 5 ≤ (G.richSet i).length)
    (someLow : ¬G.Common i) : ∃ r ∈ G.V, G.d r i ≤ 14 ∧ G.Twice i r := by
  have hd : (G.richSet i).Nodup := List.filter_sublist.nodup G.good.vertices
  have ld : (G.lowSet i).Nodup := List.filter_sublist.nodup G.good.vertices
  have pos : 0 < (G.lowSet i).length := by
    apply Classical.byContradiction
    intro bad
    apply someLow
    intro v vv
    apply Classical.byContradiction
    intro lo
    have vl : v ∈ G.lowSet i := (G.inLowSet).mpr ⟨vv,by unfold Meets at lo;omega⟩
    exact bad (List.length_pos_iff_exists_mem.mpr ⟨v,vl⟩)
  have tot : (G.richSet i).length + (G.lowSet i).length = 59 :=
    (splitLen G.V (fun v => decide (G.Meets v i))).trans G.n
  apply Classical.byContradiction
  intro bad
  have few : ∀ v ∈ G.lowSet i, deg G.E (G.richSet i) i v ≤ 1 := by
    intro v vl
    obtain ⟨vv,lo⟩ := G.inLowSet.mp vl
    apply Classical.byContradiction
    intro big
    have len : 1 < (hit G.E i v (G.richSet i)).length := by rw [hit_len];omega
    obtain ⟨x,hx,y,hy,ne⟩ := takeTwo (List.filter_sublist.nodup hd) len
    obtain ⟨xh,ex,ec⟩ := mem_hit.mp hx
    obtain ⟨yh,ey,ed⟩ := mem_hit.mp hy
    obtain ⟨xv,mx⟩ := G.inRichSet.mp xh
    obtain ⟨yv,my⟩ := G.inRichSet.mp yh
    exact bad ⟨v,vv,lo,x,(nbr_mem G.good).mpr ⟨xv,Ne.symm ex,ec⟩,mx,
      y,(nbr_mem G.good).mpr ⟨yv,Ne.symm ey,ed⟩,my,ne⟩
  have split : Split G.E i G.V G.P (G.richSet i) (G.lowSet i) :=
    ⟨G.good,G.p,ip,hd,ld,List.filter_sublist.subset,List.filter_sublist.subset,
     fun a ha b hb e => by
       subst b
       have t : 15 ≤ G.d a i := (G.inRichSet.mp ha).2
       have := (G.inLowSet.mp hb).2
       omega,
     fun x => splitSum G.V (fun v => decide (G.Meets v i)) (bit G.E i x),
     fun _ h => (G.inRichSet.mp h).2,few⟩
  exact split.impossible G.n tot hi pos

end F59
end Schur

namespace Schur
namespace F59
variable (G : F59)
theorem numRich (i : Nat) : (G.richSet i).length = G.num i := by
  have q (L : List Nat) :
      (L.filter (fun v => decide (G.Meets v i))).length = total L (fun v => G.flag v i) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      by_cases h : G.Meets a i
      · have e : G.flag a i = 1 := ite_eq_left h
        simp [h,e,ih,Nat.add_comm]
      · have e : G.flag a i = 0 := ite_eq_right h
        simp [h,e,ih]
  exact q G.V

def OneCut : Prop := ∃ i ∈ G.P, ∃ r ∈ G.V, G.d r i ≤ 14 ∧ G.One r ∧
  ∃ s ∈ G.N r i, G.Meets s i

def Multiple : Prop := ∃ i ∈ G.P, ∃ r ∈ G.V, G.d r i ≤ 14 ∧ ¬G.One r ∧ G.Twice i r

theorem numSmall (o : ¬G.OneCut) (m : ¬G.Multiple) {i} (ip : i ∈ G.P)
    (notAll : ¬G.Common i) : G.num i ≤ 4 := by
  rw [← G.numRich]
  apply Classical.byContradiction
  intro big
  obtain ⟨r,rv,lo,two⟩ := G.doubleHit ip (by omega) notAll
  by_cases one : G.One r
  · obtain ⟨s,sn,high,_⟩ := two
    exact o ⟨i,ip,r,rv,lo,one,s,sn,high⟩
  exact m ⟨i,ip,r,rv,lo,one,two⟩

def score (K : List Nat) (v : Nat) := total K (G.flag v)
theorem sumScore (K : List Nat) : total G.V (G.score K) = total K G.num :=
  swap_sum G.V K G.flag
theorem scoreHigh {K : List Nat} {v i} (ik : i ∈ K) (h : G.Meets v i) :
    1 ≤ G.score K v := by
  unfold score
  have e : G.flag v i = 1 := ite_eq_left h
  rw [total_erase ik,e]
  omega

theorem someCommon (o : ¬G.OneCut) (m : ¬G.Multiple) : ∃ i ∈ G.P, G.Common i := by
  apply Classical.byContradiction
  intro bad
  have u := total_le (L:=G.P) (f:=G.num) (g:=fun _ => 4)
    (fun i ip => G.numSmall o m ip (fun h => bad ⟨i,ip,h⟩))
  have z : ∀ v ∈ G.V, 1 ≤ G.score G.P v := by
    intro v vv
    obtain ⟨i,ip,h⟩ := G.findHigh vv
    exact G.scoreHigh ip h
  have b := total_le (f:=fun _ => 1) z
  rw [total_const,G.p] at u
  rw [total_const,G.n,G.sumScore] at b
  omega

theorem onlyCommon (pair : HighPairForbidden) (o : ¬G.OneCut) (m : ¬G.Multiple) :
    G.AllSolo := by
  obtain ⟨i,ip,hi⟩ := G.someCommon o m
  have small : ∀ j ∈ G.P.erase i, G.num j ≤ 4 := by
    intro j hj
    have ji : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ hj)
    have jp := List.mem_of_mem_erase hj
    apply G.numSmall o m jp
    intro b
    have parity := commonEven pair G.good G.p ip jp (Ne.symm ji)
      (fun v vv => ⟨hi v vv,b v vv⟩)
    rw [G.n] at parity
    contradiction
  have count := total_le (g:=fun _ => 4) small
  rw [total_const,List.length_erase_of_mem ip,G.p] at count
  refine ⟨i,ip,?_⟩
  intro v vv
  apply G.oneHigh vv ip
  intro j jp ji h
  have b : G.d v j ≤ total G.V (G.score (G.P.erase i)) := by
    unfold d deg
    apply total_le
    intro x xv
    unfold bit
    split
    · next a =>
      have hx : x ∈ G.N v j := (nbr_mem G.good).mpr ⟨xv,Ne.symm a.1,a.2⟩
      by_cases high : G.Meets x j
      · exact G.scoreHigh ((List.mem_erase_of_ne ji).mpr jp) high
      have notOne : ¬G.One x := fun b =>
        o ⟨j,jp,x,xv,by unfold Meets at high;omega,b,v,G.rev vv hx,h⟩
      obtain ⟨k,kp,ki,kh⟩ := G.someOther xv notOne ip
      exact G.scoreHigh ((List.mem_erase_of_ne ki).mpr kp) kh
    exact Nat.zero_le _
  rw [G.sumScore] at b
  unfold Meets at h
  omega

theorem trichotomy (pair : HighPairForbidden) : G.AllSolo ∨ G.OneCut ∨ G.Multiple := by
  by_cases h : G.OneCut
  · exact Or.inr (Or.inl h)
  by_cases t : G.Multiple
  · exact Or.inr (Or.inr t)
  exact Or.inl (G.onlyCommon pair h t)
end F59

theorem fromDoubleHit (pair : HighPairForbidden) (grid : Charge.Grid14)
    (o : ∀ G : F59, ¬G.OneCut) (m : ∀ G : F59, ¬G.Multiple) : Bound 4 58 :=
  Charge.crossingOnly grid pair (fun G _ => Charge.noAllSolo grid G (G.onlyCommon pair (o G) (m G)))
end Schur
