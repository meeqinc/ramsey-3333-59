import EightFlow
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y : Nat}

theorem separateP (G : F59) (s : v ∈ G.soloSet c) (a : w ∈ G.singleList c i) : v ≠ w := by
  intro e
  have m := (G.inEx.mp (G.singleSub c i a)).2
  subst w
  have u : v ∈ G.soloSet c := s
  simp [soloSet,m] at u

theorem assignedSub (G : F59) (c i) : G.assigned c i ⊆ G.soloSet c :=
  List.filter_sublist.subset
theorem assignedNd (G : F59) (c i) : (G.assigned c i).Nodup :=
  List.filter_sublist.nodup (G.soloN c)
theorem assignedV (G : F59) (c i) : G.assigned c i ⊆ G.V :=
  (G.assignedSub c i).trans (G.soloV c)

namespace Eight

theorem avoid (n : G.Eight c) (t : G.Triple c i j k) (s : v ∈ G.assigned c i)
    (a : w ∈ G.singleList c j) : v ≠ w ∧ G.E v w ≠ c := by
  have z := G.separateP (G.assignedSub c i s) a
  exact ⟨z,fun e => zeroBit (n.asg t s).2.1 a z e⟩

theorem incoming (_n : G.Eight c) (_t : G.Triple c i j k) (a : v ∈ G.singleList c i) :
    hit G.E c v (G.soloSet c) ⊆ G.assigned c i := by
  intro x h
  obtain ⟨s,ne,e⟩ := mem_hit.mp h
  exact link G.good (G.singleV c i a) (G.soloV c s) ne e a s

theorem localCap (n : G.Eight c) (t : G.Triple c i j k)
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

theorem sizes (n : G.Eight c) (t : G.Triple c i j k) (d : G.singleList c k = []) :
    (G.soloSet c).length + (G.singleList c i).length + (G.singleList c j).length = 59 := by
  have q := n.parts t (fun _ => 1)
  simp only [total_const,Nat.mul_one,G.n,d,List.length_nil,Nat.add_zero] at q
  exact q.symm

theorem flow (n : G.Eight c) (t : G.Triple c i j k) (d : G.singleList c k = []) :
    (G.soloSet c).length * 8 ≤ total (G.singleList c i) (deg G.E (G.soloSet c) c) +
      total (G.singleList c j) (deg G.E (G.soloSet c) c) := by
  rw [cross_sum G.good (G.singleV c i) (G.soloV c),
      cross_sum G.good (G.singleV c j) (G.soloV c),← total_add,← total_const]
  apply total_le
  intro v h
  have z := n.near v (G.soloV c h) (n.soloMem.mp h).2
  rw [n.degrees t,d] at z
  simpa [deg] using z

theorem boundedByOther (n : G.Eight c) (t : G.Triple c i j k)
    (cl : Clean G.E (G.singleList c j) c) (a : v ∈ G.singleList c i) :
    deg G.E (G.soloSet c) c v + (G.singleList c j).length ≤ 16 := by
  rw [← hit_len]
  exact twoCleanCap n.cp (List.filter_sublist.nodup (G.soloN c))
    (List.filter_sublist.subset.trans (G.soloV c))
    (G.singleN c j) (G.singleV c j)
    (hitFree (G.singleV c i a) (G.soloV c)) cl
    (fun _ h _ b => n.avoid t (n.incoming t a h) b)

theorem notLarge (n : G.Eight c) (t : G.Triple c i j k) (w : G.serves c i)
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

theorem otherPresent (n : G.Eight c) (t : G.Triple c i j k) (w : G.serves c i) :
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

theorem twoGroups (n : G.Eight c) :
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
end Eight
end Schur.F59
