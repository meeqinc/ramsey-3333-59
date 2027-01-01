import NoPairBox

/-! Every ternary colouring of K15 avoiding a monochromatic triangle has a
unique completion at a fresh vertex. First count missing incidences, using
the kernel-checked K₂,₃ obstruction. No catalogue of labelled colourings. -/
namespace Schur.Lift15
open DoubleHit Charge
variable {E : Edges} {V P L : List Nat} {x y i : Nat}

/-- Equality in a pointwise bound after summation forces every equality. -/
theorem tight {f h : Nat → Nat} (ub : ∀ z ∈ L, f z ≤ h z)
    (eq : total L f = total L h) (hx : x ∈ L) : f x = h x := by
  have a := ub x hx
  have b : total (L.erase x) f ≤ total (L.erase x) h :=
    total_le fun z hz => ub z (List.mem_of_mem_erase hz)
  rw [total_erase hx,total_erase hx h] at eq
  omega

theorem common (g : Good E V P) (p : P.length = 3) (n : 15 ≤ V.length)
    (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y) (ip : i ∈ P) :
    deg E (nbr E V x i) i y ≤ 2 := by
  rw [← hit_len]
  apply Nat.le_of_not_gt
  intro h
  refine Fan.no23 g p n i ip _ [x,y]
    (List.filter_sublist.nodup (g.neighbors xv i).vertices) (by simp [ne])
    ?_ (by simp [xv,yv]) h (by simp) ?_
  · intro u hu
    exact ((nbr_mem g).mp (mem_hit.mp hu).1).1
  intro a ha b hb
  obtain ⟨ax,ya,c⟩ := mem_hit.mp ha
  obtain ⟨av,an,hx⟩ := (nbr_mem g).mp ax
  simp at hb
  rcases hb with rfl|rfl
  · exact ⟨an,(g.symm a av _ xv).trans hx⟩
  · exact ⟨Ne.symm ya,(g.symm a av _ yv).trans c⟩

theorem pairBound (g : Good E V P) (p : P.length = 3) (n : 15 ≤ V.length)
    (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y) (ip : i ∈ P) :
    deg E (nbr E V x i) i y + 2 * bit E i x y ≤ 2 := by
  by_cases e : E x y = i
  · have z : deg E (nbr E V x i) i y = total (nbr E V x i) (fun _ => 0) := by
      apply total_eq
      intro a ha
      obtain ⟨av,ax,c⟩ := (nbr_mem g).mp ha
      by_cases ya : y = a
      · simp [bit,ya]
      have t := g.triangle x xv y yv a av ne (Ne.symm ax) ya (e.trans c.symm)
      rw [e] at t
      simp [bit,t]
    simp [z,bit,e,ne]
  simpa [bit,e] using common g p n xv yv ne ip

theorem second (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (xv : x ∈ V) (ip : i ∈ P) (full : deg E V i x = 5) :
    total (nbr E V x i) (deg E V i) ≤ 23 := by
  let X := nbr E V x i
  have a : total (V.erase x) (fun y => deg E X i y + 2 * bit E i x y) ≤
      total (V.erase x) (fun _ => 2) := by
    apply total_le
    intro y hy
    have ne : x ≠ y := fun e => g.vertices.not_mem_erase (e.symm ▸ hy)
    exact pairBound g p (by omega) xv (List.mem_of_mem_erase hy) ne ip
  rw [total_const,List.length_erase_of_mem xv,n,total_add,total_mul] at a
  have b : total (V.erase x) (bit E i x) = 5 := by
    change total V (bit E i x) = 5 at full
    simpa [total_erase xv (bit E i x),bit] using full
  have d : deg E X i x = 5 := by
    have e : deg E X i x = total X (fun _ => 1) := by
      apply total_eq
      intro v hv
      obtain ⟨_,ne,z⟩ := (nbr_mem g).mp hv
      simp [bit,z,Ne.symm ne]
    rw [e,total_const,Nat.mul_one]
    exact (degree_list g i x xv).symm.trans full
  have eq : total X (deg E V i) = total V (deg E X i) := by
    unfold deg
    rw [swap_sum X V (bit E i)]
    exact total_eq fun y yv => total_eq fun z hz =>
      bit_symm g i z ((nbr_mem g).mp hz).1 y yv
  rw [eq,total_erase xv,d]
  omega

def missing (E : Edges) (V : List Nat) (i x : Nat) := 5 - deg E V i x

theorem missingEq (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (xv : x ∈ V) :
    (missing E V i x = 0 ∧ deg E V i x = 5) ∨
    (missing E V i x = 1 ∧ deg E V i x = 4) := by
  have a := threeDegree g p ip xv
  unfold missing
  omega

def received (E : Edges) (V : List Nat) (i x : Nat) :=
  total (nbr E V x i) (missing E V i) + 2 * missing E V i x

theorem each (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (xv : x ∈ V) : 2 ≤ received E V i x := by
  unfold received
  rcases missingEq g p n ip xv with ⟨_,a⟩ | ⟨e,_⟩
  · have s : total (nbr E V x i) (fun y => deg E V i y + missing E V i y) =
        total (nbr E V x i) (fun _ => 5) := by
      apply total_eq
      intro y hy
      have := missingEq g p n ip ((nbr_mem g).mp hy).1
      omega
    have len : (nbr E V x i).length = 5 := (degree_list g i x xv).symm.trans a
    rw [total_add,total_const,len] at s
    have := second g p n xv ip a
    omega
  omega

theorem receivedSum (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) :
    total V (received E V i) = 6 * total V (missing E V i) := by
  let f := missing E V i
  have m : total V (fun x => total (nbr E V x i) f) = 4 * total V f := by
    let b := fun x y => bit E i x y * f y
    calc
      _ = total V (fun x => total V (b x)) := total_eq fun x xv => weighted g xv i f
      _ = total V (fun y => total V (fun x => b x y)) := swap_sum V V b
      _ = total V (fun y => 4 * f y) := by
        apply total_eq
        intro y yv
        have eq : total V (fun x => b x y) = f y * deg E V i y := by
          unfold deg
          rw [← total_mul]
          exact total_eq fun x xv => by unfold b; rw [bit_symm g i x xv y yv,Nat.mul_comm]
        rw [eq]
        rcases missingEq g p n ip yv with ⟨e,a⟩ | ⟨e,a⟩ <;> simp [f,e,a]
      _ = _ := total_mul V 4 f
  unfold received
  rw [total_add,total_mul,m]
  unfold f
  omega

theorem oneMissing (g : Good E V P) (p : P.length = 3) (xv : x ∈ V)
    (n : V.length = 15) : total P (fun i => missing E V i x) = 1 := by
  have s : total P (fun i => deg E V i x + missing E V i x) = total P (fun _ => 5) :=
    total_eq fun i ip => by have := missingEq g p n ip xv; omega
  rw [total_add, sum_degrees g x xv, total_const,p,n] at s
  omega

theorem fiveMissing (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) : total V (missing E V i) = 5 := by
  have lo (j) (jp : j ∈ P) : 5 ≤ total V (missing E V j) := by
    have a : total V (fun _ => 2) ≤ total V (received E V j) :=
      total_le fun _ xv => each g p n jp xv
    rw [total_const,n,receivedSum g p n jp] at a
    omega
  have eq : total P (fun _ => 5) = total P (fun j => total V (missing E V j)) := by
    rw [swap_sum P V (missing E V), total_const,p,
      total_eq (L:=V) (g:=fun _ => 1) (fun _ h => oneMissing g p h n),total_const,n]
  exact (tight lo eq ip).symm

theorem receivedEq (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (xv : x ∈ V) : received E V i x = 2 := by
  have eq : total V (fun _ => 2) = total V (received E V i) := by
    rw [total_const,n,receivedSum g p n ip,fiveMissing g p n ip]
  exact (tight (fun _ h => each g p n ip h) eq xv).symm

theorem independent (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (ip : i ∈ P) (xv : x ∈ V) (yv : y ∈ V) (ne : x ≠ y)
    (a : missing E V i x = 1) (b : missing E V i y = 1) : E x y ≠ i := by
  intro col
  have mem : y ∈ nbr E V x i := (nbr_mem g).mpr ⟨yv,Ne.symm ne,col⟩
  have s := receivedEq g p n ip xv
  unfold received at s
  rw [total_erase mem,a,b] at s
  omega

theorem uniqueAt (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (xv : x ∈ V) : ∃ i ∈ P, missing E V i x = 1 ∧
    ∀ j ∈ P, missing E V j x = 1 → j = i := by
  have sum := oneMissing g p xv n
  have a : ∃ i ∈ P, missing E V i x = 1 := by
    apply Classical.byContradiction
    intro h
    have z : total P (fun i => missing E V i x) = total P (fun _ => 0) := by
      apply total_eq
      intro i ip
      have t : missing E V i x ≠ 1 := fun w => h ⟨i,ip,w⟩
      have := missingEq g p n ip xv
      omega
    rw [total_const] at z
    omega
  obtain ⟨i,ip,e⟩ := a
  refine ⟨i,ip,e,?_⟩
  intro j jp f
  apply Classical.byContradiction
  intro ne
  have mem := (List.mem_erase_of_ne ne).mpr jp
  rw [total_erase ip, total_erase mem] at sum
  omega

end Schur.Lift15

namespace Schur.Lift15
open Charge
variable {E F : Edges} {V P : List Nat} {a x y i : Nat}

def join (E : Edges) (a : Nat) (f : Nat → Nat) : Edges :=
  fun x y => if x = a then f y else if y = a then f x else E x y

theorem joinGood (g : Good E V P) (fresh : a ∉ V)
    {f : Nat → Nat} (inP : ∀ u ∈ V, f u ∈ P)
    (ok : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → f u = f v → E u v ≠ f u) :
    Good (join E a f) (a :: V) P := by
  have ne : ∀ u ∈ V, u ≠ a := fun _ hu q => fresh (q ▸ hu)
  have old : ∀ u ∈ V, ∀ v ∈ V, join E a f u v = E u v :=
    fun u hu v hv => by simp [join,ne u hu,ne v hv]
  have l (u : Nat) : join E a f a u = f u := by simp [join]
  have r (u : Nat) (hu : u ∈ V) : join E a f u a = f u := by simp [join,ne u hu]
  refine ⟨List.nodup_cons.mpr ⟨fresh,g.vertices⟩,g.colors,?_,?_,?_⟩
  · intro u hu v hv
    rcases List.mem_cons.mp hu with e|h
    · subst u
      rcases List.mem_cons.mp hv with d|j
      · subst v; rfl
      exact (l v).trans (r v j).symm
    rcases List.mem_cons.mp hv with d|j
    · subst v; exact (r u h).trans (l u).symm
    rw [old u h v j,old v j u h,g.symm u h v j]
  · intro u hu v hv uv
    rcases List.mem_cons.mp hu with e|h
    · subst u
      rcases List.mem_cons.mp hv with d|j
      · exact (uv d.symm).elim
      rw [l]; exact inP v j
    rcases List.mem_cons.mp hv with d|j
    · subst v; rw [r u h]; exact inP u h
    rw [old u h v j]; exact g.uses u h v j uv
  intro u hu v hv w hw uv uw vw eq bad
  by_cases e : u=a
  · subst u
    have j := (List.mem_cons.mp hv).resolve_left (Ne.symm uv)
    have k := (List.mem_cons.mp hw).resolve_left (Ne.symm uw)
    rw [l,l] at eq
    rw [old v j w k,l] at bad
    exact ok v j w k vw eq bad
  have h := (List.mem_cons.mp hu).resolve_left e
  by_cases d : v=a
  · subst v
    have k := (List.mem_cons.mp hw).resolve_left (Ne.symm vw)
    rw [r u h,old u h w k] at eq
    rw [l,r u h] at bad
    exact ok u h w k uw bad.symm eq.symm
  have j := (List.mem_cons.mp hv).resolve_left d
  by_cases b : w=a
  · subst w
    rw [old u h v j,r u h] at eq
    rw [r v j,old u h v j] at bad
    exact ok u h v j uv (bad.trans eq).symm eq
  have k := (List.mem_cons.mp hw).resolve_left b
  rw [old u h v j,old u h w k] at eq
  rw [old v j w k,old u h v j] at bad
  exact g.triangle u h v j w k uv uw vw eq bad

def Extension (E F : Edges) (a : Nat) (V P : List Nat) : Prop :=
  Good F (a :: V) P ∧ ∀ u ∈ V, ∀ v ∈ V, F u v = E u v

theorem forced (p : P.length = 3) (n : V.length = 15)
    (e : Extension E F a V P) (xv : x ∈ V) :
    F a x ∈ P ∧ missing E V (F a x) x = 1 := by
  have ax : a ≠ x := fun h => (List.nodup_cons.mp e.1.vertices).1 (h.symm ▸ xv)
  have av : a ∈ a::V := by simp
  have xx : x ∈ a::V := by simp [xv]
  have ip := e.1.uses _ av _ xx ax
  have q := threeDegree e.1 p ip xx
  have size : (a::V).length = 16 := by simp [n]
  have sum : deg F (a::V) (F a x) x = 5 := by omega
  have old : total V (bit F (F a x) x) = total V (bit E (F a x) x) :=
    total_eq fun y hy => by simp only [bit,e.2 x xv y hy]
  have first : bit F (F a x) x a = 1 := by simp [bit,Ne.symm ax,e.1.symm x xx a av]
  rw [deg,total_cons,old,first] at sum
  refine ⟨ip,?_⟩
  unfold missing deg
  omega

/-- Uniqueness on the new edges. Values outside the graph and loops
are immaterial and are not constrained. -/
theorem completion (g : Good E V P) (p : P.length = 3) (n : V.length = 15)
    (fresh : a ∉ V) : ∃ F, Extension E F a V P ∧
      ∀ H, Extension E H a V P → ∀ x ∈ V, H a x = F a x := by
  let f : Nat → Nat := fun x =>
    if h : x ∈ V then Classical.choose (uniqueAt g p n h) else 0
  have b (x) (hx : x ∈ V) : f x ∈ P ∧ missing E V (f x) x = 1 ∧
      ∀ j ∈ P, missing E V j x = 1 → j = f x := by
    simp only [f,dite_eq_left hx]
    exact Classical.choose_spec (uniqueAt g p n hx)
  have c : Good (join E a f) (a :: V) P := by
    apply joinGood g fresh (fun x hx => (b x hx).1)
    intro x hx y hy ne e
    apply independent g p n (b x hx).1 hx hy ne (b x hx).2.1
    rw [e];exact (b y hy).2.1
  refine ⟨join E a f,⟨c,?_⟩,?_⟩
  · intro u hu v hv
    have ua : u ≠ a := fun e => fresh (e ▸ hu)
    have va : v ≠ a := fun e => fresh (e ▸ hv)
    simp [join,ua,va]
  intro H ext x hx
  obtain ⟨ip,q⟩ := forced p n ext hx
  simpa [join] using (b x hx).2.2 _ ip q
end Schur.Lift15
