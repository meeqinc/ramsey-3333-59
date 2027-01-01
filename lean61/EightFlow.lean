import EightGroups

namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable {G : F59} {c i j k v w x y r : Nat} {L M : List Nat}

theorem hitToN (lv : L ⊆ G.V) : hit G.E c v L ⊆ G.N v c := by
  intro a h
  obtain ⟨s,d,e⟩ := mem_hit.mp h
  exact (nbr_mem G.good).mpr ⟨lv s,Ne.symm d,e⟩

theorem hitFree (vv : v ∈ G.V) (lv : L ⊆ G.V) : Clean G.E (hit G.E c v L) c :=
  inStar G.good vv ((show hit G.E c v L ⊆ L from List.filter_sublist.subset).trans lv)
    (fun _ h => (mem_hit.mp h).2)

theorem degCard (L) : deg G.E L i v ≤ L.length := by
  rw [← hit_len]
  exact List.length_filter_le _ _

theorem zeroBit (d : deg G.E L i v = 0) (hx : x ∈ L) (ne : v ≠ x) (e : G.E v x = i) : False := by
  rw [← hit_len,List.length_eq_zero_iff] at d
  have h := mem_hit.mpr ⟨hx,ne,e⟩
  rw [d] at h
  contradiction

theorem cleanCap (G : F59) (cp : c ∈ G.P) (nd : L.Nodup) (lv : L ⊆ G.V)
    (h : Clean G.E L c) : L.length ≤ 16 :=
  three (trim G.good nd (fun _ h => lv h) h) (by rw [List.length_erase_of_mem cp,G.p])

theorem twoCleanCap (cp : c ∈ G.P) (ln : L.Nodup) (lv : L ⊆ G.V)
    (mn : M.Nodup) (mv : M ⊆ G.V) (cl : Clean G.E L c) (cm : Clean G.E M c)
    (link : ∀ a ∈ L, ∀ b ∈ M, a ≠ b ∧ G.E a b ≠ c) : L.length + M.length ≤ 16 := by
  rw [← List.length_append]
  apply cleanCap G cp (List.nodup_append.mpr ⟨ln,mn,fun a ha b hb => (link a ha b hb).1⟩)
    (fun _ h => (List.mem_append.mp h).elim (fun t => lv t) (fun t => mv t))
  intro a ha b hb ne
  rcases List.mem_append.mp ha with h|h <;> rcases List.mem_append.mp hb with u|u
  · exact cl a h b u ne
  · exact (link a h b u).2
  · rw [G.good.symm a (mv h) b (lv u)]
    exact (link b u a h).2
  exact cm a h b u ne

theorem cleanReach (cp : c ∈ G.P) (kp : k ∈ G.P.erase c)
    (nd : L.Nodup) (lv : L ⊆ G.V) (cl : Clean G.E L c)
    (vv : v ∈ G.V) (link : ∀ x ∈ L, v ≠ x ∧ (G.E v x = c ∨ G.E v x = k)) :
    L.length ≤ deg G.E L c v + 5 := by
  have ne : c ≠ k := fun e => G.good.colors.not_mem_erase (e.symm ▸ kp)
  have cap := small G.good G.p cp (List.mem_of_mem_erase kp) ne
    (show (hit G.E k v L).Nodup from List.filter_sublist.nodup nd)
    (fun _ h => lv (mem_hit.mp h).1) (fun _ h _ u => cl _ (mem_hit.mp h).1 _ (mem_hit.mp u).1)
    (hitFree vv lv)
  rw [hit_len] at cap
  have e : total L (fun _ => 1) ≤ deg G.E L c v + deg G.E L k v := by
    unfold deg
    rw [← total_add]
    apply total_le
    intro a ha
    obtain ⟨d,h|h⟩ := link a ha <;> simp [bit,d,h]
  rw [total_const,Nat.mul_one] at e
  omega

namespace Eight
theorem witness (n : G.Eight c) (t : G.Triple c i j k) (w : G.serves c i) :
    ∃ L : List Nat, L.Nodup ∧ L ⊆ G.singleList c i ∧ 8 ≤ L.length ∧ Clean G.E L c := by
  obtain ⟨v,h⟩ := w
  exact ⟨hit G.E c v (G.singleList c i),List.filter_sublist.nodup (G.singleN c i),
    List.filter_sublist.subset,by rw [hit_len];exact (n.asg t h).1,
    hitFree (G.soloV c (mem_around.mp h).1) (G.singleV c i)⟩

theorem sends (n : G.Eight c) (t : G.Triple c i j k) (w : G.serves c i)
    (a : v ∈ G.singleList c j) : 3 ≤ deg G.E (G.singleList c i) c v := by
  obtain ⟨L,nd,sub,len,cl⟩ := n.witness t w
  have l := (t.singleLinks n.buf n.hi).flip G.good (G.singleV c i) (G.singleV c j)
  have b := cleanReach t.cp t.kp nd (sub.trans (G.singleV c i)) cl (G.singleV c j a)
    (fun x h => l v a x (sub h))
  have h := subsetSum nd sub (bit G.E c v)
  change deg G.E L c v ≤ deg G.E (G.singleList c i) c v at h
  omega

theorem notSent (_n : G.Eight c) (_t : G.Triple c i j k) (w : ¬G.serves c i)
    (a : v ∈ G.singleList c i) : deg G.E (G.soloSet c) c v = 0 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,h,nu,e⟩ := deg_pos (Nat.pos_of_ne_zero ne)
  exact w ⟨u,link G.good (G.singleV c i a) (G.soloV c h) nu e a h⟩

theorem entire (n : G.Eight c) (t : G.Triple c i j k) (w : G.serves c i)
    (b : ¬G.serves c j) (a : v ∈ G.singleList c j) :
    G.N v c ⊆ G.singleList c i := by
  have vv := G.singleV c j a
  have z := n.notSent t.rotate b a
  have e : G.d v c = deg G.E (G.soloSet c) c v + deg G.E (G.singleList c i) c v +
      deg G.E (G.singleList c j) c v + deg G.E (G.singleList c k) c v := n.parts t (bit G.E c v)
  have ex := n.degrees t v
  have h : 15 ≤ G.d v c := n.hi v vv
  have r := n.only t vv (by omega) (by have := n.sends t w a;omega)
  have sz := degree_list G.good c v vv
  intro x hx
  apply Classical.byContradiction
  intro miss
  have s : (hit G.E c v (G.singleList c i)).length ≤ ((G.N v c).erase x).length := by
    apply card_subset (List.filter_sublist.nodup (G.singleN c i))
    intro y hy
    have ne : y ≠ x := fun eq => miss (eq ▸ (mem_hit.mp hy).1)
    exact (List.mem_erase_of_ne ne).mpr (hitToN (G.singleV c i) hy)
  rw [hit_len,List.length_erase_of_mem hx] at s
  change G.d v c = (G.N v c).length at sz
  omega

theorem witnessesToward (n : G.Eight c) (ip : i ∈ G.P.erase c)
    (vv : v ∈ G.V) (xv : x ∈ G.V) (vx : v ≠ x) (e : G.E v x = i) :
    2 ≤ deg G.E (G.N x c) i v := by
  have ne : c ≠ i := fun q => G.good.colors.not_mem_erase (q.symm ▸ ip)
  have s := starLower G.good G.p vv (List.mem_of_mem_erase ip) n.cp ne
    ((nbr_mem G.good).mpr ⟨xv,Ne.symm vx,e⟩)
  have d := (n.lowDegrees vv ip).1
  rw [Charge.interchange G.good xv vv]
  change G.d v i ≤ deg G.E (G.N v i) c x + 11 at s
  change 2 ≤ deg G.E (G.N v i) c x
  omega

theorem thirdGone (n : G.Eight c) (t : G.Triple c i j k) (w : G.serves c i)
    (b : ¬G.serves c j) (a : v ∈ G.singleList c j) (u : x ∈ G.singleList c k) : False := by
  have f := n.entire t w b a
  obtain ⟨ne,h|h⟩ := t.rotate.singleLinks n.buf n.hi v a x u
  · exact t.reflect.distinct (f ((nbr_mem G.good).mpr ⟨G.singleV c k u,Ne.symm ne,h⟩))
      (by exact u) rfl
  have xv := G.singleV c k u
  have vv := G.singleV c j a
  have z := n.witnessesToward t.ip xv vv (Ne.symm ne) ((G.good.symm x xv v vv).trans h)
  obtain ⟨y,hy,_,ey⟩ := deg_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) z)
  rcases (t.rotate.rotate.singleLinks n.buf n.hi x u y (f hy)).2 with d|d
  · exact t.ci (d.symm.trans ey)
  exact t.ij (ey.symm.trans d)

theorem notThree (n : G.Eight c) (t : G.Triple c i j k) (w : G.serves c i)
    (a : v ∈ G.singleList c j) (u : x ∈ G.singleList c k) : False := by
  by_cases b : G.serves c j
  · by_cases d : G.serves c k
    · obtain ⟨p,hp⟩ := w
      obtain ⟨z,hz,_,_⟩ := deg_pos (mem_around.mp hp).2
      have low := n.sends t.rotate.reflect b hz
      have high := n.sends t.rotate.rotate d hz
      have r := n.route t.rotate (G.singleV c i hz) low (by omega)
      omega
    exact n.thirdGone t.reflect w d u a
  exact n.thirdGone t w b a u
end Eight
end Schur.F59
