import Weigh

/-!
Inside a triangle-free three-colouring on 16 vertices, no monochromatic
K_{3,3} occurs. A subset with minimum degree 3 in that colour has at
least 8 vertices, and if it has exactly 8, its independence number is
at most 4. This argument makes no use of the two catalogue graphs.
-/
namespace Schur.Reach
open DoubleHit TwoAcross
variable {E : Edges} {V P H L A B : List Nat} {x y z u v i j : Nat}

theorem monoDegree (E : Edges) (i x : Nat) (nd : A.Nodup) (sub : A ⊆ B) :
    deg E A i x ≤ deg E B i x := by
  rw [← hit_len,← hit_len]
  apply card_subset (List.filter_sublist.nodup nd)
  intro y hy
  obtain ⟨h,n,e⟩ := mem_hit.mp hy
  exact mem_hit.mpr ⟨sub h,n,e⟩

theorem allIfFull (nd : L.Nodup) (len : L.length ≤ deg E L i x)
    (hy : y ∈ L) : x ≠ y ∧ E x y = i := by
  by_cases h : x ≠ y ∧ E x y = i
  · exact h
  have s : (hit E i x L).length ≤ (L.erase y).length := by
    apply card_subset (List.filter_sublist.nodup nd)
    intro z hz
    obtain ⟨zl,e⟩ := mem_hit.mp hz
    have ne : z ≠ y := fun b => h (b ▸ e)
    exact (List.mem_erase_of_ne ne).mpr zl
  rw [hit_len,List.length_erase_of_mem hy] at s
  have pos := List.length_pos_iff_exists_mem.mpr ⟨y,hy⟩
  omega

theorem twoSteps (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (xv : x ∈ V) (yv : y ∈ V) (xy : x ≠ y) (ip : i ∈ P) (diff : E x y ≠ i) :
    2 ≤ (hit E i x (nbr E V y (E x y))).length := by
  have jp := g.uses x xv y yv xy
  have big := lower g yv jp (m:=2) p (step (step zero))
  have sub : x ∈ nbr E V y (E x y) :=
    (nbr_mem g).mpr ⟨xv,xy,g.symm y yv x xv⟩
  have q := lower (g.neighbors yv (E x y)) sub
    ((List.mem_erase_of_ne (Ne.symm diff)).mpr ip) (m:=1)
    (by rw [List.length_erase_of_mem jp,p]) (step zero)
  rw [degree_list g _ y yv] at big
  rw [hit_len]
  unfold nbr
  omega

theorem forceOutside (g : Good E V P) (p : P.length = 3) (n : V.length = 16)
    (xv : x ∈ V) (yv : y ∈ V) (xy : x ≠ y) (ip : i ∈ P) (diff : E x y ≠ i)
    (ad : A.Nodup) (al : 3 ≤ A.length) (ax : A ⊆ hit E i x V) (ay : A ⊆ hit E i y V)
    (uh : u ∈ hit E i x V) (ua : u ∉ A) : E y u = E x y := by
  let C := hit E i x (nbr E V y (E x y))
  have big : 2 ≤ C.length := twoSteps g p n xv yv xy ip diff
  have cn : C.Nodup := List.filter_sublist.nodup (g.neighbors yv (E x y)).vertices
  have sub : C ⊆ hit E i x V := by
    intro z hz
    obtain ⟨zn,xz,e⟩ := mem_hit.mp hz
    exact mem_hit.mpr ⟨((nbr_mem g).mp zn).1,xz,e⟩
  have h : (hit E i x V).length ≤ 5 := by
    rw [hit_len,degree_list g i x xv]
    exact (show Bound 2 5 from step (step zero)) (g.neighbors xv i)
      (by rw [List.length_erase_of_mem ip,p])
  apply Classical.byContradiction
  intro bad
  have r : (u::A).length+C.length ≤ (hit E i x V).length := by
    apply lengthSum (List.nodup_cons.mpr ⟨ua,ad⟩) cn _ sub
    · intro z hz t ht e
      subst t
      have c := ((nbr_mem g).mp (mem_hit.mp ht).1).2.2
      rcases List.mem_cons.mp hz with rfl|za
      · exact bad c
      exact diff (c.symm.trans (mem_hit.mp (ay za)).2.2)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|za
    · exact uh
    exact ax za
  rw [List.length_cons] at r
  omega

theorem takeThree (nd : H.Nodup) (len : 3 ≤ H.length) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases H with
  | nil => simp at len
  | cons x L =>
    obtain ⟨fresh,ld⟩ := List.nodup_cons.mp nd
    obtain ⟨y,hy,z,hz,ne⟩ := takeTwo ld (by simp at len;omega)
    exact ⟨x,by simp,y,by simp [hy],z,by simp [hz],fun e => fresh (e.symm ▸ hy),
      fun e => fresh (e.symm ▸ hz),ne⟩

theorem twoColours (g : Good E V P) (bd : B.Nodup) (bs : B ⊆ V) (bl : 3 ≤ B.length) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x ≠ y ∧ x ≠ z ∧ E x y ≠ E x z := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := takeThree bd bl
  by_cases e : E x y = E x z
  · have ne := g.triangle x (bs hx) y (bs hy) z (bs hz) xy xz yz e
    exact ⟨y,hy,x,hx,z,hz,Ne.symm xy,yz,by rw [g.symm y (bs hy) x (bs hx)];exact Ne.symm ne⟩
  exact ⟨x,hx,y,hy,z,hz,xy,xz,e⟩

theorem noBox (g : Good E V P) (p : P.length = 3) (n : V.length = 16) (ip : i ∈ P)
    (ad : A.Nodup) (al : 3 ≤ A.length) (bd : B.Nodup) (bs : B ⊆ V) (bl : 3 ≤ B.length)
    (all : ∀ x ∈ B, A ⊆ hit E i x V) : False := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,dist⟩ := twoColours g bd bs bl
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
  have av := (mem_hit.mp (all x hx ha)).1
  have clean : Clean E B i := by
    refine inStar g av bs ?_
    intro t ht
    have h := mem_hit.mp (all t ht ha)
    exact ⟨Ne.symm h.2.1,(g.symm a av t (bs ht)).trans h.2.2⟩
  have col := clean x hx y hy xy
  have other := clean x hx z hz xz
  let C := hit E i x (nbr E V y (E x y))
  have big : 2 ≤ C.length := twoSteps g p n (bs hx) (bs hy) xy ip col
  have cn : C.Nodup := List.filter_sublist.nodup (g.neighbors (bs hy) (E x y)).vertices
  obtain ⟨u,hu,v,hv,uv⟩ := takeTwo cn big
  have both (w) (hw : w ∈ C) :
      w ∈ V ∧ (x ≠ w ∧ E x w = i) ∧ (y ≠ w ∧ E y w = E x y) ∧ (z ≠ w ∧ E z w = E x z) := by
    obtain ⟨wn,xw,e⟩ := mem_hit.mp hw
    obtain ⟨wv,wy,d⟩ := (nbr_mem g).mp wn
    have miss : w ∉ A := fun h => col (d.symm.trans (mem_hit.mp (all y hy h)).2.2)
    have f := forceOutside g p n (bs hx) (bs hz) xz ip other ad al (all x hx) (all z hz)
      (mem_hit.mpr ⟨wv,xw,e⟩) miss
    have zw : z ≠ w := fun h => other (by rw [h];exact e)
    exact ⟨wv,⟨xw,e⟩,⟨Ne.symm wy,d⟩,⟨zw,f⟩⟩
  obtain ⟨um,⟨xu,eu⟩,⟨yu,du⟩,⟨zu,fu⟩⟩ := both u hu
  obtain ⟨vm,⟨xv,ev⟩,⟨yv,dv⟩,⟨zv,fv⟩⟩ := both v hv
  have ni : E u v ≠ i := fun e => g.triangle x (bs hx) u um v vm xu xv uv
    (eu.trans ev.symm) (e.trans eu.symm)
  have nb : E u v ≠ E x y := fun e => g.triangle y (bs hy) u um v vm yu yv uv
    (du.trans dv.symm) (e.trans du.symm)
  have nc : E u v ≠ E x z := fun e => g.triangle z (bs hz) u um v vm zu zv uv
    (fu.trans fv.symm) (e.trans fu.symm)
  have size : [i,E x y,E x z,E u v].length ≤ P.length := by
    apply card_subset
    · simp [Ne.symm col,Ne.symm other,Ne.symm ni,dist,Ne.symm nb,Ne.symm nc]
    exact List.cons_subset.mpr ⟨ip,List.cons_subset.mpr ⟨g.uses x (bs hx) y (bs hy) xy,
      List.cons_subset.mpr ⟨g.uses x (bs hx) z (bs hz) xz,
        List.cons_subset.mpr ⟨g.uses u um v vm uv,List.nil_subset _⟩⟩⟩⟩
  simp [p] at size

end Schur.Reach

namespace Schur.Reach
open TwoAcross DoubleHit
variable {E : Edges} {V P L A : List Nat} {x y i : Nat}

/-- The complement of an independent subset contains all the neighbours
of each of its vertices. -/
def rest (L A : List Nat) := L.filter (fun x => decide (x ∉ A))
@[simp] theorem mem_rest : x ∈ rest L A ↔ x ∈ L ∧ x ∉ A := by simp [rest]

theorem restLength (nd : L.Nodup) (ad : A.Nodup) (sub : A ⊆ L) :
    A.length+(rest L A).length = L.length := by
  apply Nat.le_antisymm
  · exact lengthSum ad (List.filter_sublist.nodup nd) sub List.filter_sublist.subset
      (fun a ha b hb e => (mem_rest.mp hb).2 (e ▸ ha))
  rw [← List.length_append]
  apply card_subset nd
  intro x hx
  by_cases h : x ∈ A
  · exact List.mem_append.mpr (Or.inl h)
  exact List.mem_append.mpr (Or.inr (mem_rest.mpr ⟨hx,h⟩))

theorem restDegree (nd : L.Nodup) (cl : Clean E A i) (ha : x ∈ A) :
    deg E L i x ≤ deg E (rest L A) i x := by
  rw [← hit_len,← hit_len]
  apply card_subset (List.filter_sublist.nodup nd)
  intro b hb
  obtain ⟨bl,ne,e⟩ := mem_hit.mp hb
  exact mem_hit.mpr ⟨mem_rest.mpr ⟨bl,fun h => cl x ha b h ne e⟩,ne,e⟩

theorem independentGap (nd : L.Nodup) (ad : A.Nodup) (sub : A ⊆ L) (cl : Clean E A i)
    (ha : x ∈ A) : A.length + deg E L i x ≤ L.length := by
  rw [← hit_len]
  apply lengthSum ad (List.filter_sublist.nodup nd) sub List.filter_sublist.subset
  intro a h b k e
  subst b
  obtain ⟨_,ne,f⟩ := mem_hit.mp k
  exact cl x ha a h ne f

theorem twiceMin (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V)
    (pos : 0 < L.length) {d : Nat} (dp : 0 < d)
    (minD : ∀ a ∈ L, d ≤ deg E L i a) : 2*d ≤ L.length := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨y,hy,ne,e⟩ := deg_pos (Nat.lt_of_lt_of_le dp (minD x hx))
  have hs : hit E i x L ⊆ L := List.filter_sublist.subset
  have cl : Clean E (hit E i x L) i :=
    inStar g (sub hx) (hs.trans sub) (fun _ h => (mem_hit.mp h).2)
  have b := independentGap (A:=hit E i x L) nd (List.filter_sublist.nodup nd) hs cl (mem_hit.mpr ⟨hy,ne,e⟩)
  rw [hit_len] at b
  have a := minD x hx
  have c := minD y hy
  omega

theorem strictGap (g : Good E V P) (p : P.length = 3) (n : V.length = 16) (ip : i ∈ P)
    (nd : L.Nodup) (sub : L ⊆ V) (minD : ∀ a ∈ L, 3 ≤ deg E L i a)
    (ad : A.Nodup) (al : 3 ≤ A.length) (asub : A ⊆ L) (cl : Clean E A i) :
    A.length + 4 ≤ L.length := by
  have b := restLength nd ad asub
  have ls : rest L A ⊆ L := List.filter_sublist.subset
  have ld : (rest L A).Nodup := List.filter_sublist.nodup nd
  have bound (x) (hx : x ∈ A) : 3 ≤ deg E (rest L A) i x :=
    Nat.le_trans (minD x (asub hx)) (restDegree nd cl hx)
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
  have size := bound x hx
  have cap : deg E (rest L A) i x ≤ (rest L A).length := by
    rw [← hit_len]
    exact List.filter_sublist.length_le
  apply Classical.byContradiction
  intro small
  refine noBox g p n ip ld (by omega) ad (asub.trans sub) al ?_
  intro y hy z hz
  obtain ⟨ne,e⟩ := allIfFull ld (Nat.le_trans (by omega : (rest L A).length ≤ 3) (bound y hy)) hz
  exact mem_hit.mpr ⟨sub (ls hz),ne,e⟩

theorem minThree (g : Good E V P) (p : P.length = 3) (n : V.length = 16) (ip : i ∈ P)
    (nd : L.Nodup) (sub : L ⊆ V) (pos : 0 < L.length) (minD : ∀ a ∈ L, 3 ≤ deg E L i a) :
    8 ≤ L.length := by
  have lower (x) (hx : x ∈ L) : deg E L i x + 4 ≤ L.length := by
    have hs : hit E i x L ⊆ L := List.filter_sublist.subset
    have cl : Clean E (hit E i x L) i :=
      inStar g (sub hx) (hs.trans sub) (fun _ h => (mem_hit.mp h).2)
    have b := strictGap (A:=hit E i x L) g p n ip nd sub minD (List.filter_sublist.nodup nd)
      (by rw [hit_len];exact minD x hx) hs cl
    rw [hit_len] at b
    exact b
  apply Classical.byContradiction
  intro small
  have reg (x) (hx : x ∈ L) : deg E L i x = 3 := by
    have t := lower x hx
    have m := minD x hx
    omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  have e := minD x hx
  have v := lower x hx
  obtain ⟨m,h⟩ := regular_even g sub reg
  omega
end Schur.Reach
