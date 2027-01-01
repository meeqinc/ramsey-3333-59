import Bridge

/-! Removing the four local configurations on sixty vertices.
    All labels and vertices are naturals. Finiteness is via nodup lists. -/
namespace Schur

theorem card_subset {A B : List Nat} (na : A.Nodup) (sub : ∀ a ∈ A, a ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp na
    have ma := sub a (by simp)
    have less := ih (B:=B.erase a) n (by
      intro b hb
      have ne : b ≠ a := fun e => out (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub b (by simp [hb])))
    rw [List.length_erase_of_mem ma] at less
    have pos := List.length_pos_iff_exists_mem.mpr ⟨a,ma⟩
    rw [List.length_cons]
    omega

structure Four where
  E : Edges
  V : List Nat
  P : List Nat
  good : Good E V P
  n : V.length = 60
  p : P.length = 4

namespace Four
variable (G : Four)
abbrev d (v i : Nat) := deg G.E G.V i v
abbrev N (v i : Nat) := nbr G.E G.V v i
def Full (v : Nat) : Prop := ∃ i ∈ G.P, G.d v i = 16
def Active (i : Nat) : Prop := ∃ v ∈ G.V, G.d v i = 16
def highAt (v i j : Nat) : Prop :=
  15 ≤ G.d v i ∧ 15 ≤ G.d v j ∧ (G.d v i = 16 ∨ G.d v j = 16)
def only (v i j : Nat) : Prop := ∀ k ∈ G.P, 15 ≤ G.d v k → k = i ∨ k = j

def NoA : Prop :=
  ∀ s ∈ G.V, ∀ i ∈ G.P, 15 ≤ G.d s i → ∀ r ∈ G.N s i,
  ∀ j ∈ G.P, ∀ k ∈ G.P, i ≠ j → i ≠ k → j ≠ k → 15 ≤ G.d r j → 15 ≤ G.d r k →
  (G.d s i = 16 ∨ G.d r j = 16 ∨ G.d r k = 16) → False

def NoB : Prop :=
  ∀ i ∈ G.P, ∀ j ∈ G.P, i ≠ j → (∀ v ∈ G.V, G.highAt v i j) → False

def NoD : Prop :=
  (∀ v ∈ G.V, ¬G.Full v) → ∀ s ∈ G.V, ∀ i ∈ G.P, 15 ≤ G.d s i →
    ∀ r ∈ G.N s i, G.d r i ≤ 14 → False

def NoF : Prop :=
  ∀ i ∈ G.P, (∀ v ∈ G.V, ∀ j ∈ G.P, j ≠ i → G.d v j = 15) → False

theorem cap {v i : Nat} (vV : v ∈ G.V) (iP : i ∈ G.P) : G.d v i ≤ 16 :=
  deg_le16 G.good G.p iP vV

theorem size {v : Nat} (vV : v ∈ G.V) (i : Nat) : (G.N v i).length = G.d v i :=
  (degree_list G.good i v vV).symm

theorem nd {v : Nat} (vV : v ∈ G.V) (i : Nat) : (G.N v i).Nodup :=
  (G.good.neighbors vV i).vertices

theorem m {x v i : Nat} (h : x ∈ G.N v i) : x ∈ G.V ∧ x ≠ v ∧ G.E v x = i :=
  (nbr_mem G.good).mp h

theorem rev {x v i : Nat} (vV : v ∈ G.V) (h : x ∈ G.N v i) : v ∈ G.N x i := by
  obtain ⟨a,b,c⟩ := G.m h
  exact (nbr_mem G.good).mpr ⟨vV,Ne.symm b,(G.good.symm x a v vV).trans c⟩

theorem other {i : Nat} (ip : i ∈ G.P) : ∃ j ∈ G.P, j ≠ i := by
  obtain ⟨j,hj⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (G.P.erase i).length by rw [List.length_erase_of_mem ip,G.p]; decide)
  exact ⟨j,List.mem_of_mem_erase hj,fun e => G.good.colors.not_mem_erase (e ▸ hj)⟩

theorem rest {i j : Nat} (ip : i ∈ G.P) (jp : j ∈ G.P) (ij : i ≠ j) :
    ∃ k ∈ G.P, ∃ l ∈ G.P, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  have q := (List.mem_erase_of_ne (Ne.symm ij)).mpr jp
  let R := (G.P.erase i).erase j
  have n : R.length = 2 := by
    unfold R
    rw [List.length_erase_of_mem q,List.length_erase_of_mem ip,G.p]
  have mem : ∀ a ∈ R, a ∈ G.P ∧ a ≠ i ∧ a ≠ j := by
    intro a h
    have h' := List.mem_of_mem_erase h
    exact ⟨List.mem_of_mem_erase h',fun e => G.good.colors.not_mem_erase (e ▸ h'),
      fun e => (G.good.colors.erase i).not_mem_erase (e ▸ h)⟩
  obtain ⟨k,hk⟩ := List.length_pos_iff_exists_mem.mp (show 0 < R.length by omega)
  obtain ⟨l,hl⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (R.erase k).length by rw [List.length_erase_of_mem hk,n]; decide)
  obtain ⟨a,b,c⟩ := mem k hk
  obtain ⟨d,e,f⟩ := mem l (List.mem_of_mem_erase hl)
  have nd : R.Nodup := (G.good.colors.erase i).erase j
  exact ⟨k,a,l,d,b,c,e,f,fun w => nd.not_mem_erase (w.symm ▸ hl)⟩

theorem sum59 {v i j : Nat} (vV : v ∈ G.V) (ip : i ∈ G.P) (jp : j ∈ G.P) (ij : i ≠ j)
    {b : Nat} (h : ∀ k ∈ G.P, k ≠ i → k ≠ j → G.d v k ≤ b) :
    59 ≤ G.d v i + G.d v j + 2*b := by
  have L := sum_degrees G.good v vV
  have q := (List.mem_erase_of_ne (Ne.symm ij)).mpr jp
  rw [G.n,total_erase ip,total_erase q] at L
  have l : ∀ k ∈ (G.P.erase i).erase j, G.d v k ≤ b := by
    intro k hk
    have a := List.mem_of_mem_erase hk
    exact h k (List.mem_of_mem_erase a) (fun e => G.good.colors.not_mem_erase (e ▸ a))
      (fun e => (G.good.colors.erase i).not_mem_erase (e ▸ hk))
  have up := total_le (f:=G.d v) (g:=fun _ => b) l
  rw [total_const,List.length_erase_of_mem q,List.length_erase_of_mem ip,G.p] at up
  unfold d at *
  omega

theorem second {v i : Nat} (vV : v ∈ G.V) (ip : i ∈ G.P) :
    ∃ j ∈ G.P, j ≠ i ∧ 15 ≤ G.d v j := by
  obtain ⟨j,jp,ji⟩ := G.other ip
  apply Classical.byContradiction
  intro bad
  have low : ∀ k ∈ G.P, k ≠ i → G.d v k ≤ 14 := by
    intro k kp ki
    have a : ¬15 ≤ G.d v k := fun w => bad ⟨k,kp,ki,w⟩
    omega
  have := G.sum59 vV ip jp (Ne.symm ji) (b:=14) (fun k kp ki _ => low k kp ki)
  have := low j jp ji
  have := G.cap vV ip
  omega

theorem nofull {v : Nat} (vV : v ∈ G.V) (notF : ¬G.Full v) :
    (∀ i ∈ G.P, G.d v i ≤ 15) ∧
    (∀ i ∈ G.P, ∀ j ∈ G.P, i ≠ j → 29 ≤ G.d v i + G.d v j) := by
  have cap : ∀ i ∈ G.P, G.d v i ≤ 15 := by
    intro i ip
    have := G.cap vV ip
    have : G.d v i ≠ 16 := fun e => notF ⟨i,ip,e⟩
    omega
  refine ⟨cap,?_⟩
  intro i ip j jp ij
  have := G.sum59 vV ip jp ij (b:=15) (fun k kp _ _ => cap k kp)
  omega

/-- If the edges from y to the i-neighbors of x avoid i and j,
    at most ten such neighbors exist. -/
theorem ten {x y i j : Nat} (xV : x ∈ G.V) (yV : y ∈ G.V) (ip : i ∈ G.P)
    (jp : j ∈ G.P) (ij : i ≠ j) (out : y ∉ G.N x i)
    (avoid : ∀ z ∈ G.N x i, G.E y z ≠ i ∧ G.E y z ≠ j) : G.d x i ≤ 10 := by
  let Q := (G.P.erase i).erase j
  have q := (List.mem_erase_of_ne (Ne.symm ij)).mpr jp
  have len : Q.length = 2 := by
    unfold Q
    rw [List.length_erase_of_mem q,List.length_erase_of_mem ip,G.p]
  have use : ∀ z ∈ G.N x i, G.E y z ∈ Q := by
    intro z hz
    have h := G.good.uses y yV z (G.m hz).1 (fun e => out (e.symm ▸ hz))
    exact (List.mem_erase_of_ne (avoid z hz).2).mpr ((List.mem_erase_of_ne (avoid z hz).1).mpr h)
  have small : ∀ c ∈ Q, (fiber (G.E y) c (G.N x i)).length ≤ 5 := by
    intro c hc
    have cp : c ∈ G.P.erase i := List.mem_of_mem_erase hc
    let D := fiber (G.E y) c (G.N x i)
    have mem : ∀ z ∈ D, z ∈ G.N x i ∧ G.E y z = c := fun z hz => inFiber.mp hz
    have v : ∀ z ∈ D, z ∈ G.V := fun z hz => (G.m (mem z hz).1).1
    have g : Good G.E D ((G.P.erase i).erase c) := by
      refine ⟨List.Pairwise.filter _ (G.nd xV i),(G.good.colors.erase i).erase c,
        fun a ha b hb => G.good.symm a (v a ha) b (v b hb), ?_,
        fun a ha b hb w hw => G.good.triangle a (v a ha) b (v b hb) w (v w hw)⟩
      intro a ha b hb ne
      obtain ⟨u,e⟩ := mem a ha
      obtain ⟨w,f⟩ := mem b hb
      have h := G.good.triangle y yV a (v a ha) b (v b hb)
        (fun m => out (m.symm ▸ u)) (fun m => out (m.symm ▸ w)) ne (e.trans f.symm)
      rw [e] at h
      exact (List.mem_erase_of_ne h).mpr ((G.good.neighbors xV i).uses a u b w ne)
    have two : Bound 2 5 := step (step zero)
    exact two g (by rw [List.length_erase_of_mem cp,List.length_erase_of_mem ip,G.p])
  have b := countColors use small
  rw [len,G.size xV] at b
  exact b

theorem absentFull (nd : G.NoD) (nf : ∀ v ∈ G.V, ¬G.Full v) (bad : G.NoF) : False := by
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (show 0<G.V.length by rw [G.n]; decide)
  have low : ∀ x ∈ G.V, ∃ a ∈ G.P, G.d x a = 14 := by
    intro x hx
    have ub := G.nofull hx (nf x hx)
    apply Classical.byContradiction
    intro nope
    have eq : ∀ i ∈ G.P, G.d x i = 15 := by
      intro i hi
      obtain ⟨j,hj,ne⟩ := G.other hi
      have := ub.1 i hi
      have := ub.1 j hj
      have := ub.2 i hi j hj (Ne.symm ne)
      have : G.d x i ≠ 14 := fun e => nope ⟨i,hi,e⟩
      omega
    have t := total_eq (f:=G.d x) (g:=fun _ => 15) eq
    rw [total_const,G.p] at t
    have s : total G.P (G.d x) = G.V.length-1 := sum_degrees G.good x hx
    rw [G.n] at s
    omega
  obtain ⟨i,ip,vi⟩ := low v hv
  have along : ∀ x ∈ G.V, ∀ c ∈ G.P, G.d x c = 14 → ∀ z ∈ G.N x c, G.d z c ≤ 14 := by
    intro x hx c hc d z hz
    have nol : ¬15 ≤ G.d z c := fun h => nd nf z (G.m hz).1 c hc h x (G.rev hx hz) (by omega)
    omega
  have eq : ∀ y ∈ G.V, ∀ j ∈ G.P, j ≠ i → G.d y j = 15 := by
    intro y hy j jp ji
    have up := G.nofull hy (nf y hy)
    by_cases a : G.d y i = 14
    · have := up.2 i ip j jp (Ne.symm ji)
      have := up.1 j jp
      omega
    obtain ⟨k,kp,yk⟩ := low y hy
    have ik : i ≠ k := fun e => a (e.symm ▸ yk)
    have out : y ∉ G.N v i := by
      intro h
      have := along v hv i ip vi y h
      have := up.2 i ip k kp ik
      omega
    have avoid : ∀ z ∈ G.N v i, G.E y z ≠ i ∧ G.E y z ≠ k := by
      intro z hz
      have zV := (G.m hz).1
      have ne : z ≠ y := fun e => out (e ▸ hz)
      have lo := along v hv i ip vi z hz
      constructor
      · intro e
        have := along v hv i ip vi z hz
        have z14 : G.d z i = 14 := by
          have h := G.nofull zV (nf z zV)
          have := h.2 i ip k kp ik
          have := h.1 k kp
          omega
        have := along z zV i ip z14 y (G.rev hy ((nbr_mem G.good).mpr ⟨zV,ne,e⟩))
        have := up.2 i ip k kp ik
        omega
      · intro e
        have := along y hy k kp yk z ((nbr_mem G.good).mpr ⟨zV,ne,e⟩)
        have := (G.nofull zV (nf z zV)).2 i ip k kp ik
        omega
    have := G.ten hv hy ip kp ik out avoid
    omega
  exact bad i ip eq

theorem recv {r s i : Nat} (na : G.NoA) (sv : s ∈ G.V) (ip : i ∈ G.P)
    (d : G.d s i = 16) (h : r ∈ G.N s i) :
    G.Full r ∧ 15 ≤ G.d r i ∧ (∃ j ∈ G.P, j ≠ i ∧ G.highAt r i j ∧ G.only r i j) := by
  have rv := (G.m h).1
  obtain ⟨j,jp,ji,dj⟩ := G.second rv ip
  have lo : ∀ k ∈ G.P, k ≠ i → k ≠ j → G.d r k ≤ 14 := by
    intro k kp ki kj
    have : ¬ 15 ≤ G.d r k := fun dk =>
      na s sv i ip (by omega) r h j jp k kp (Ne.symm ji) (Ne.symm ki) (Ne.symm kj) dj dk (.inl d)
    omega
  have sum := G.sum59 rv ip jp (Ne.symm ji) lo
  have := G.cap rv ip
  have := G.cap rv jp
  have a : G.d r i = 16 ∨ G.d r j = 16 := by omega
  have f : G.Full r := a.elim (fun h => ⟨i,ip,h⟩) (fun h => ⟨j,jp,h⟩)
  refine ⟨f,by omega,j,jp,ji,⟨by omega,dj,a⟩,?_⟩
  intro k kp hk
  by_cases ki : k=i
  · exact .inl ki
  by_cases kj : k=j
  · exact .inr kj
  have := lo k kp ki kj
  omega

/-- Every active color sends to every vertex, from the center itself
    or from a vertex of its 16-element neighborhood. -/
theorem allReceive (na : G.NoA) {i : Nat} (ip : i ∈ G.P) (ai : G.Active i)
    (x : Nat) (xv : x ∈ G.V) :
    ∃ y ∈ G.V, 15 ≤ G.d y i ∧ x ∈ G.N y i := by
  obtain ⟨p,pv,pd⟩ := ai
  by_cases h : x ∈ G.N p i
  · exact ⟨p,pv,by omega,h⟩
  obtain ⟨y,hy,c⟩ := saturation G.good G.p pv ip xv pd h
  have ne : x ≠ y := fun e => h (e.symm ▸ hy)
  exact ⟨y,(G.m hy).1,(G.recv na pv ip pd hy).2.1,(nbr_mem G.good).mpr ⟨xv,ne,c⟩⟩

theorem hitsFull (na : G.NoA) {r s i : Nat} (sv : s ∈ G.V) (ip : i ∈ G.P)
    (ds : 15 ≤ G.d s i) (edge : r ∈ G.N s i) (fr : G.Full r) : 15 ≤ G.d r i := by
  obtain ⟨j,jp,dj⟩ := fr
  by_cases e : j=i
  · subst j;omega
  obtain ⟨k,kp,kj,dk⟩ := G.second (G.m edge).1 jp
  by_cases f : k=i
  · subst k;exact dk
  exact False.elim (na s sv i ip ds r edge j jp k kp (Ne.symm e) (Ne.symm f)
    (Ne.symm kj) (by omega) dk (.inr (.inl dj)))

theorem globalHigh (na : G.NoA) {i : Nat} (ip : i ∈ G.P) (ai : G.Active i)
    {x : Nat} (xv : x ∈ G.V) (fx : G.Full x) : 15 ≤ G.d x i := by
  obtain ⟨s,sv,ds,e⟩ := G.allReceive na ip ai x xv
  exact G.hitsFull na sv ip ds e fx

theorem allOne (na : G.NoA) {i : Nat} (ip : i ∈ G.P) (ai : G.Active i)
    (one : ∀ k ∈ G.P, G.Active k → k=i) : ∀ x ∈ G.V, G.d x i = 16 := by
  have eq : ∀ z ∈ G.V, G.Full z → G.d z i = 16 := by
    rintro z zv ⟨k,kp,d⟩
    exact (one k kp ⟨z,zv,d⟩) ▸ d
  intro x xv
  obtain ⟨p,pv,pd⟩ := ai
  by_cases h : x ∈ G.N p i
  · exact eq x xv (G.recv na pv ip pd h).1
  obtain ⟨y,hy,c⟩ := saturation G.good G.p pv ip xv pd h
  have yv := (G.m hy).1
  have dy := eq y yv (G.recv na pv ip pd hy).1
  have ne : x ≠ y := fun e => h (e.symm ▸ hy)
  exact eq x xv (G.recv na yv ip dy ((nbr_mem G.good).mpr ⟨xv,ne,c⟩)).1

theorem uniqueColor (na : G.NoA) (nb : G.NoB) {i : Nat} (ip : i ∈ G.P)
    (same : ∀ x ∈ G.V, G.d x i = 16) : False := by
  have unique : ∀ x ∈ G.V, ∀ j ∈ G.P, j ≠ i → 15 ≤ G.d x j → G.only x i j := by
    intro x xv j jp ji dj
    have d := same x xv
    have len := G.size xv i
    obtain ⟨z,h⟩ := List.length_pos_iff_exists_mem.mp (show 0<(G.N x i).length by omega)
    have zv := (G.m h).1
    obtain ⟨k,_,_,_,only⟩ := (G.recv na zv ip (same z zv) (G.rev xv h)).2.2
    have e : j=k := (only j jp dj).resolve_left ji
    exact e.symm ▸ only
  obtain ⟨x,xv⟩ := List.length_pos_iff_exists_mem.mp (show 0<G.V.length by rw [G.n];decide)
  obtain ⟨j,jp,ji,dj⟩ := G.second xv ip
  have hit : ∀ z ∈ G.N x j, 15 ≤ G.d z j := by
    intro z hz
    have zv := (G.m hz).1
    exact G.hitsFull na xv jp dj hz ⟨i,ip,same z zv⟩
  apply nb i ip j jp (Ne.symm ji)
  intro y yv
  refine ⟨by rw [same y yv];decide,?_,.inl (same y yv)⟩
  apply Classical.byContradiction
  intro low
  obtain ⟨k,kp,ki,dk⟩ := G.second yv ip
  have jk : j ≠ k := fun e => low (e.symm ▸ dk)
  have out : y ∉ G.N x j := fun h => low (hit y h)
  have avoid : ∀ z ∈ G.N x j, G.E y z ≠ j ∧ G.E y z ≠ k := by
    intro z hz
    have zv := (G.m hz).1
    have ne : z ≠ y := fun e => out (e ▸ hz)
    constructor
    · intro e
      have yz : z ∈ G.N y j := (nbr_mem G.good).mpr ⟨zv,ne,e⟩
      exact low (G.hitsFull na zv jp (hit z hz) (G.rev yv yz) ⟨i,ip,same y yv⟩)
    · intro e
      have yz : z ∈ G.N y k := (nbr_mem G.good).mpr ⟨zv,ne,e⟩
      have kh := G.hitsFull na yv kp dk yz ⟨i,ip,same z zv⟩
      exact jk ((unique z zv j jp ji (hit z hz) k kp kh).resolve_left ki).symm
  have := G.ten xv yv jp kp jk out avoid
  omega

theorem pairInfo (na : G.NoA) {i j : Nat} (ip : i ∈ G.P) (jp : j ∈ G.P)
    (ij : i ≠ j) (ai : G.Active i) (aj : G.Active j) {x : Nat} (xv : x ∈ G.V)
    (fx : G.Full x) : G.highAt x i j ∧ G.only x i j := by
  have a := G.globalHigh na ip ai xv fx
  have b := G.globalHigh na jp aj xv fx
  obtain ⟨si,vi,di,ei⟩ := G.allReceive na ip ai x xv
  obtain ⟨sj,vj,dj,ej⟩ := G.allReceive na jp aj x xv
  have both : G.d x i = 16 ∨ G.d x j = 16 := by
    obtain ⟨k,kp,dk⟩ := fx
    by_cases e : k=i
    · exact .inl (e ▸ dk)
    by_cases f : k=j
    · exact .inr (f ▸ dk)
    exact False.elim (na si vi i ip di x ei j jp k kp ij (Ne.symm e) (Ne.symm f) b
       (by omega) (.inr (.inr dk)))
  refine ⟨⟨a,b,both⟩,?_⟩
  intro k kp dk
  by_cases e : k=i
  · exact .inl e
  by_cases f : k=j
  · exact .inr f
  rcases both with h|h
  · exact False.elim (na sj vj j jp dj x ej i ip k kp (Ne.symm ij) (Ne.symm f)
      (Ne.symm e) a dk (.inr (.inl h)))
  · exact False.elim (na si vi i ip di x ei j jp k kp ij (Ne.symm e)
      (Ne.symm f) b dk (.inr (.inl h)))

theorem disjoint {x y i : Nat} (xv : x ∈ G.V) (h : y ∈ G.N x i) :
    ∀ z ∈ G.N x i, z ∉ G.N y i := by
  intro z hz h'
  obtain ⟨yv,ne,a⟩ := G.m h
  obtain ⟨zv,ne',b⟩ := G.m hz
  obtain ⟨_,diff,c⟩ := G.m h'
  exact G.good.triangle x xv y yv z zv (Ne.symm ne) (Ne.symm ne') (Ne.symm diff)
    (a.trans b.symm) (c.trans a.symm)

def Has (f : Nat → Prop) (n : Nat) :=
  ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x ∈ G.V ∧ f x) ∧ n ≤ S.length

theorem joinHas {f : Nat → Prop} {n : Nat} {x y i j : Nat}
    (xv : x ∈ G.V) (yv : y ∈ G.V) (a : n ≤ G.d x i) (b : n ≤ G.d y j)
    (h : ∀ z ∈ G.N x i, f z) (k : ∀ z ∈ G.N y j, f z)
    (dis : ∀ z ∈ G.N x i, z ∉ G.N y j) : G.Has f (n+n) := by
  refine ⟨G.N x i ++ G.N y j,?_,?_,?_⟩
  · exact List.nodup_append.mpr ⟨G.nd xv i,G.nd yv j,
      fun z hz w hw e => dis z hz (e.symm ▸ hw)⟩
  · intro z hz
    rcases List.mem_append.mp hz with p|p
    · exact ⟨(G.m p).1,h z p⟩
    · exact ⟨(G.m p).1,k z p⟩
  · rw [List.length_append,G.size xv,G.size yv]
    omega

theorem manyFull (na : G.NoA) {i j : Nat} (ip : i ∈ G.P) (jp : j ∈ G.P)
    (ij : i ≠ j) (ai : G.Active i) (aj : G.Active j) : G.Has G.Full 32 := by
  have transfer : ∀ q ∈ G.P, ∀ u ∈ G.V, G.d u q = 16 → ∀ z ∈ G.N u q, G.Full z :=
    fun _ qp _ uv d _ h => (G.recv na uv qp d h).1
  obtain ⟨x,xv,dx⟩ := ai
  obtain ⟨y,yv,dy⟩ := aj
  have p := transfer i ip x xv dx
  have q := transfer j jp y yv dy
  by_cases meet : ∃ z ∈ G.N x i, z ∈ G.N y j
  · obtain ⟨z,hz,hw⟩ := meet
    have zv := (G.m hz).1
    have zinfo := G.pairInfo na ip jp ij ⟨x,xv,dx⟩ ⟨y,yv,dy⟩ zv (p z hz)
    rcases zinfo.1.2.2 with hi|hj
    · exact G.joinHas (n:=16) xv zv (Nat.le_of_eq dx.symm) (Nat.le_of_eq hi.symm)
        p (transfer i ip z zv hi) (G.disjoint xv hz)
    · exact G.joinHas (n:=16) yv zv (Nat.le_of_eq dy.symm) (Nat.le_of_eq hj.symm)
        q (transfer j jp z zv hj) (G.disjoint yv hw)
  · exact G.joinHas (n:=16) xv yv (Nat.le_of_eq dx.symm) (Nat.le_of_eq dy.symm)
       p q (fun z a b => meet ⟨z,a,b⟩)

theorem fewOther (many : G.Has G.Full 32) : ¬G.Has (fun x => ¬G.Full x) 30 := by
  obtain ⟨S,dS,p,s⟩ := many
  rintro ⟨T,dT,q,t⟩
  have nd : (S++T).Nodup :=
    List.nodup_append.mpr ⟨dS,dT,fun x hx y hy e => (q y hy).2 (e ▸ (p x hx).2)⟩
  have sub : ∀ v ∈ S++T, v ∈ G.V := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · exact (p v h).1
    · exact (q v h).1
  have k := card_subset nd sub
  rw [List.length_append,G.n] at k
  omega

theorem twoColors (na : G.NoA) (nb : G.NoB) {i j : Nat} (ip : i ∈ G.P) (jp : j ∈ G.P)
    (ij : i ≠ j) (ai : G.Active i) (aj : G.Active j) : False := by
  have few := G.fewOther (G.manyFull na ip jp ij ai aj)
  have send : ∀ c ∈ G.P, c ≠ i → c ≠ j → ∀ v ∈ G.V, 15 ≤ G.d v c →
      ∀ w ∈ G.N v c, ¬G.Full w := by
    intro c cp ci cj v vv d w wh fw
    have wv := (G.m wh).1
    have hit := G.hitsFull na vv cp d wh fw
    exact ((G.pairInfo na ip jp ij ai aj wv fw).2 c cp hit).elim ci cj
  have low : ∀ c ∈ G.P, c ≠ i → c ≠ j → ∀ v ∈ G.V, 15 ≤ G.d v c →
      ∀ w ∈ G.N v c, G.d w c ≤ 14 := by
    intro c cp ci cj v vv d w wh
    have wv := (G.m wh).1
    have bad : ¬15 ≤ G.d w c := fun h =>
      few (G.joinHas (n:=15) vv wv d h (send c cp ci cj v vv d)
        (send c cp ci cj w wv h) (G.disjoint vv wh))
    omega
  apply nb i ip j jp ij
  intro v vv
  by_cases fv : G.Full v
  · exact (G.pairInfo na ip jp ij ai aj vv fv).1
  obtain ⟨k,kp,l,lp,ki,kj,li,lj,kl⟩ := G.rest ip jp ij
  have pair : ∀ x ∈ G.V, ¬G.Full x → 29 ≤ G.d x k + G.d x l :=
    fun x hx nf => (G.nofull hx nf).2 k kp l lp kl
  have both : ∀ x ∈ G.V, ∀ y ∈ G.V, 15 ≤ G.d x k → 15 ≤ G.d y l → False := by
    intro x hx y hy dx dy
    have dis : ∀ z ∈ G.N x k, z ∉ G.N y l := by
      intro z hz hw
      have := low k kp ki kj x hx dx z hz
      have := low l lp li lj y hy dy z hw
      have := pair z (G.m hz).1 (send k kp ki kj x hx dx z hz)
      omega
    exact few (G.joinHas (n:=15) hx hy dx dy (send k kp ki kj x hx dx)
      (send l lp li lj y hy dy) dis)
  exfalso
  have h := pair v vv fv
  by_cases vk : 15 ≤ G.d v k
  · have s := G.size vv k
    obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (show 0<(G.N v k).length by omega)
    have zv := (G.m hz).1
    have := low k kp ki kj v vv vk z hz
    have := pair z zv (send k kp ki kj v vv vk z hz)
    exact both v vv z zv vk (by omega)
  · have vl : 15 ≤ G.d v l := by omega
    have s := G.size vv l
    obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (show 0<(G.N v l).length by omega)
    have zv := (G.m hz).1
    have := low l lp li lj v vv vl z hz
    have := pair z zv (send l lp li lj v vv vl z hz)
    exact both z zv v vv (by omega) vl

theorem contradiction (na : G.NoA) (nb : G.NoB) (nd : G.NoD) (nf : G.NoF) : False := by
  by_cases a : ∃ x ∈ G.V, G.Full x
  · obtain ⟨x,xv,i,ip,dx⟩ := a
    have ai : G.Active i := ⟨x,xv,dx⟩
    have unique : ∀ j ∈ G.P, G.Active j → j=i := by
      intro j jp aj
      apply Classical.byContradiction
      intro ne
      exact G.twoColors na nb ip jp (Ne.symm ne) ai aj
    exact G.uniqueColor na nb ip (G.allOne na ip ai unique)
  · exact G.absentFull nd (fun x xv fx => a ⟨x,xv,fx⟩) nf

end Four

theorem atMost59 (a : ∀ G : Four, G.NoA) (b : ∀ G : Four, G.NoB)
    (d : ∀ G : Four, G.NoD) (f : ∀ G : Four, G.NoF) : Bound 4 59 := by
  intro E L P g hp
  by_cases ok : L.length ≤ 59
  · exact ok
  let V := L.take 60
  have size : V.length = 60 := by simp only [V,List.length_take]; omega
  have sub : ∀ z ∈ V, z ∈ L := fun _ hz => List.mem_of_mem_take hz
  have gg : Good E V P :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  let G : Four := ⟨E,V,P,gg,size,hp⟩
  exact False.elim (G.contradiction (a G) (b G) (d G) (f G))

theorem fromFourChecks (a : ∀ G : Four, G.NoA) (b : ∀ G : Four, G.NoB)
    (d : ∀ G : Four, G.NoD) (f : ∀ G : Four, G.NoF)
    {c : Nat → Nat} {N : Nat} (h : Valid c 7 N) : N ≤ 12433 :=
  conditionalBase (atMost59 a b d f) h

end Schur
