import CommonMarks
/-! When two types of solo vertices occur and the full neighbours
are high in their colour, a suitable receiver has at least eleven
double-high vertices on the 16-side and nine on the 14-side. -/
namespace Schur
namespace Dense
open TwoAcross DoubleHit Reach
variable {E : Edges} {V P A B : List Nat} {i j k l x y : Nat}

theorem degreeApart (g : Good E V P) (sub : A ⊆ V)
    (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y) (e : E x y = i) :
    deg E A i x + deg E A i y ≤ A.length := by
  have h : deg E A i x + deg E A i y ≤ total A (fun _ => 1) := by
    unfold deg
    rw [← total_add]
    apply total_le
    intro z hz
    unfold bit
    split
    · next a =>
      split
      · next b => exact (g.triangle x xv y yv z (sub hz) ne a.1 b.1
          (e.trans a.2.symm) (b.2.trans e.symm)).elim
      decide
    split <;> decide
  simpa using h

theorem fewSecond (g : Good E V P) (nd : A.Nodup) (sub : A ⊆ V)
    (small : A.length ≤ 10) (xa : x ∈ A) (big : 6 ≤ deg E A i x) (j : Nat) :
    ∃ y ∈ A, deg E A i y ≤ 5 ∧ deg E A j y ≤ 5 := by
  have low (z) (hz : z ∈ hit E i x A) : deg E A i z ≤ 5 := by
    obtain ⟨za,ne,e⟩ := mem_hit.mp hz
    have := degreeApart g sub (sub xa) (sub za) ne e
    omega
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (hit E i x A).length by rw [hit_len];omega)
  have ya := (mem_hit.mp hy).1
  by_cases a : deg E A j y ≤ 5
  · exact ⟨y,ya,low y hy,a⟩
  have common : ∃ z ∈ hit E i x A, z ∈ hit E j y A := by
    apply Classical.byContradiction
    intro dis
    have le := lengthSum (A:=hit E i x A) (B:=hit E j y A)
      (List.filter_sublist.nodup nd) (List.filter_sublist.nodup nd)
      List.filter_sublist.subset List.filter_sublist.subset
      (fun u hu v hv e => dis ⟨u,hu,e.symm ▸ hv⟩)
    rw [hit_len,hit_len] at le
    omega
  obtain ⟨z,hz,t⟩ := common
  obtain ⟨za,ne,e⟩ := mem_hit.mp t
  have := degreeApart g sub (sub ya) (sub za) ne e
  exact ⟨z,za,low z hz,by omega⟩

theorem smallChoice (g : Good E V P) (nd : A.Nodup) (sub : A ⊆ V)
    (pos : 0 < A.length) (small : A.length ≤ 10) (i j : Nat) :
    ∃ x ∈ A, deg E A i x ≤ 5 ∧ deg E A j x ≤ 5 := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  by_cases h : 6 ≤ deg E A i x
  · exact fewSecond g nd sub small hx h j
  by_cases t : 6 ≤ deg E A j x
  · obtain ⟨y,hy,p,q⟩ := fewSecond g nd sub small hx t i
    exact ⟨y,hy,q,p⟩
  exact ⟨x,hx,by omega,by omega⟩

theorem smallAt (g : Good E V P) (p : P.length = 4) (ip : i ∈ P)
    (kp : k ∈ P) (ik : i ≠ k) (nd : A.Nodup) (sub : A ⊆ V)
    (cl : Clean E A k) (xa : x ∈ A) : deg E A i x ≤ 5 := by
  let W := hit E i x A
  have ws : W ⊆ A := List.filter_sublist.subset
  have wv := ws.trans sub
  have wn : W.Nodup := List.filter_sublist.nodup nd
  have clean : Clean E W i := inStar g (sub xa) wv (fun z hz => (mem_hit.mp hz).2)
  rw [← hit_len]
  exact small g p ip kp ik wn (fun _ h => wv h) clean (fun _ a _ b => cl _ (ws a) _ (ws b))

theorem chooseAcross (g : Good E V P) (p : P.length = 4) (ip : i ∈ P) (jp : j ∈ P)
    (kp : k ∈ P) (lp : l ∈ P) (kl : k ≠ l) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (nd : A.Nodup) (bd : B.Nodup) (sub : A ⊆ V) (bs : B ⊆ V)
    (pos : 0 < A.length) (ord : A.length ≤ B.length)
    (edges : Price.Links E k l A B) :
    ∃ x ∈ A, deg E A i x ≤ 5 ∧ deg E A j x ≤ 5 := by
  by_cases z : A.length ≤ 10
  · exact smallChoice g nd sub pos z i j
  have cut : Cut E V P A B k l :=
    ⟨g,p,kp,lp,kl,fun _ h => sub h,fun _ h => bs h,nd,bd,by omega,by omega,
      fun a ha b hb => (edges a ha b hb).1,fun a ha b hb => (edges a ha b hb).2⟩
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  refine ⟨x,hx,?_⟩
  rcases omitted cut with h|h
  · exact ⟨smallAt g p ip kp ik nd sub h.1 hx,smallAt g p jp kp jk nd sub h.1 hx⟩
  exact ⟨smallAt g p ip lp il nd sub h.1 hx,smallAt g p jp lp jl nd sub h.1 hx⟩
end Dense
end Schur

namespace Schur.F59
variable (G : F59) {c i j k r : Nat}

/-- Colour c is full at r, colour i sends to r. The rich side of
colour i inside the two neighbourhoods has cardinalities ≥11 and ≥9. -/
def DenseFork : Prop := ∃ c ∈ G.P, ∃ i ∈ G.P, c ≠ i ∧
    (∀ z ∈ G.V, G.Solo z c ∨ G.Solo z i ∨ (G.Meets z c ∧ G.Meets z i)) ∧
    ∃ r ∈ G.V, G.Solo r c ∧
      (∀ x ∈ G.N r c, G.Meets x c ∧ ¬MarkAt G.E G.V G.P x c) ∧
      (∀ y ∈ G.N r i, G.Meets y c ∧ (G.Solo y c ∨ G.d y i = 15)) ∧
      11 ≤ deg G.E (G.richSet i) c r ∧ 9 ≤ deg G.E (G.richSet i) i r

theorem lowFork (either : ∀ z ∈ G.V, G.Solo z c ∨ G.Solo z i ∨ (G.Meets z c ∧ G.Meets z i))
    {x} (a : x ∈ G.lowSet i) : G.Solo x c := by
  obtain ⟨xv,k⟩ := G.inLowSet.mp a
  rcases either x xv with h|h|h
  · exact h
  · have := h.1;omega
  have b : 15 ≤ G.d x i := h.2
  omega

theorem forkChoose (full : G.NeighboursHigh) (nm : NoMark 59 16)
    (cp : c ∈ G.P) (ip : i ∈ G.P) (ci : c ≠ i)
    (either : ∀ z ∈ G.V, G.Solo z c ∨ G.Solo z i ∨ (G.Meets z c ∧ G.Meets z i))
    (has : ∃ r ∈ G.V, G.Solo r c)
    (ord : (G.lowSet i).length ≤ (G.lowSet c).length) :
    G.DenseFork := by
  obtain ⟨j,k,t⟩ := G.chosenTriple cp ip (Ne.symm ci)
  have flip : ∀ z ∈ G.V, G.Solo z i ∨ G.Solo z c ∨ (G.Meets z i ∧ G.Meets z c) := by
    intro z zv
    rcases either z zv with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    exact Or.inr (Or.inr h.symm)
  have edges : Price.Links G.E j k (G.lowSet i) (G.lowSet c) := by
    intro x ax y byy
    obtain ⟨xv,xi⟩ := G.inLowSet.mp ax
    obtain ⟨yv,yc⟩ := G.inLowSet.mp byy
    have xc := (G.lowFork either ax).1
    have yi := (G.lowFork flip byy).1
    have ne : x ≠ y := by intro e;subst x;omega
    refine ⟨ne,?_⟩
    rcases t.covers _ (G.good.uses x xv y yv ne) with e|e|e|e
    · have h : 15 ≤ G.d y c := full x xv c cp xc y ((nbr_mem G.good).mpr ⟨yv,Ne.symm ne,e⟩)
      omega
    · have h : 15 ≤ G.d x i := full y yv i ip yi x ((nbr_mem G.good).mpr
        ⟨xv,ne,(G.good.symm y yv x xv).trans e⟩)
      omega
    · exact Or.inl e
    exact Or.inr e
  obtain ⟨w,wv,sw⟩ := has
  have pos := List.length_pos_iff_exists_mem.mpr
    ⟨w,G.inLowSet.mpr ⟨wv,Nat.le_of_eq (sw.2 i ip (Ne.symm ci))⟩⟩
  obtain ⟨v,lv,a,b⟩ := Dense.chooseAcross G.good G.p cp ip
    (List.mem_of_mem_erase t.jp) (List.mem_of_mem_erase t.kp) t.jk
    t.rotate.ci t.rotate.rotate.ci t.ij t.ik
    (G.lowNodup i) (G.lowNodup c) (G.lowSub i) (G.lowSub c) pos ord edges
  have vv := G.lowSub i lv
  have solo := G.lowFork either lv
  have vi := solo.2 i ip (Ne.symm ci)
  have vc := solo.1
  refine ⟨c,cp,i,ip,ci,either,v,vv,solo,?_,?_,?_,?_⟩
  · intro x hx
    exact ⟨full v vv c cp vc x hx,nm G.good G.p G.n v vv c cp (Nat.le_of_eq vc.symm) x hx⟩
  · intro y hy
    have yv := ((nbr_mem G.good).mp hy).1
    have nf : G.d y i ≠ 16 := by
      intro f
      have h : 15 ≤ G.d v i := full y yv i ip f v (G.rev vv hy)
      omega
    rcases either y yv with q|q|q
    · exact ⟨show 15 ≤ G.d y c by rw [q.1];decide,Or.inl q⟩
    · exact (nf q.1).elim
    have h : 15 ≤ G.d y i := q.2
    have := G.cap yv ip
    exact ⟨q.1,Or.inr (by omega)⟩
  · have split : deg G.E (G.richSet i) c v + deg G.E (G.lowSet i) c v = G.d v c :=
      DoubleHit.splitSum G.V (fun x => decide (G.Meets x i)) (bit G.E c v)
    omega
  have := G.richSplit i v
  omega

theorem denseOfFork (full : G.NeighboursHigh) (nm : NoMark 59 16)
    (fork : G.Fork) : G.DenseFork := by
  obtain ⟨c,cp,i,ip,ci,_,_,either,has,has'⟩ := fork
  by_cases h : (G.lowSet i).length ≤ (G.lowSet c).length
  · exact G.forkChoose full nm cp ip ci either has h
  refine G.forkChoose full nm ip cp (Ne.symm ci) ?_ has' (by omega)
  intro z zv
  rcases either z zv with a|a|a
  · exact Or.inr (Or.inl a)
  · exact Or.inl a
  exact Or.inr (Or.inr a.symm)

def ClearCommon : Prop := ∃ c ∈ G.P, G.Common c ∧
    (∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c) ∧ G.ThreeWindows

theorem denseOrCommon (side : OneSideForbidden) (nm : NoMark 59 16)
    (full : G.NeighboursHigh) (buf : G.Buffered) (no : ¬G.LocalRows) :
    G.ClearCommon ∨ G.DenseFork := by
  rcases G.commonOrFork full buf nm with ⟨c,cp,h⟩|f
  · exact Or.inl ⟨c,cp,h,G.commonNoMark nm buf cp h no side,G.getWindows side.large no full buf nm⟩
  exact Or.inr (G.denseOfFork full nm f)
end Schur.F59

namespace Schur
theorem fromDense (side : OneSideForbidden) (nm : NoMark 59 16)
    (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (b : ∀ G : F59, ¬G.CrossAt 15 G.Flat)
    (grid : ∀ G : F59, ¬G.LocalRows)
    (common : ∀ G : F59, G.NeighboursHigh → G.Buffered → ¬G.ClearCommon)
    (fork : ∀ G : F59, G.NeighboursHigh → G.Buffered → ¬G.DenseFork) : Bound 4 58 := by
  have bad (G : F59) : False := by
    have full := G.fullOfOnly nm (p G)
    have buf := G.bufferedOfCuts full (x G) (b G)
    exact (G.denseOrCommon side nm full buf (grid G)).elim (common G full buf) (fork G full buf)
  intro E V P g hp
  exact fromThreshold59 side.large (fun G _ => bad G) (fun G _ => bad G) g hp
end Schur
