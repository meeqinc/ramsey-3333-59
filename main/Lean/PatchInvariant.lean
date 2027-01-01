import PatchBanks

/-! A necessary invariant of an induced subgraph. It is safe to keep colliding chart numbers. A collision is never used as evidence of an embedding. -/
namespace Schur.Join.Rect.Patch
open Sixteen Fourteen Board Slots Pentagon Half Reorder
variable {F C : Edges} {n t u c a b z : Nat} {D : List Nat}

def blend (x : UInt64) :=
  let y := x * 0x5851f42d4c957f2d + 0x14057b7ef767814f
  let z := y ^^^ (y >>> 21)
  (z ||| 1) * z

def accumulate (A : List Nat) (f : Nat → UInt64) : UInt64 :=
  A.foldr (fun i s => f i + s) 0

variable {A B : List Nat} {f g : Nat → Nat}
theorem accPerm {G : Nat → UInt64} (p : A.Perm B) : accumulate A G = accumulate B G := by
  induction p with
  | nil => rfl
  | cons x h ih => simp only [accumulate,List.foldr_cons] at *;rw [ih]
  | swap x y t =>
    simp only [accumulate,List.foldr_cons]
    rw [← UInt64.add_assoc,UInt64.add_comm (G y) (G x),UInt64.add_assoc]
  | trans h k ih ik => exact ih.trans ik

theorem accMap {P Q : Nat → UInt64} (p : (A.map g).Perm B)
    (s : ∀ x∈A, P x = Q (g x)) : accumulate A P = accumulate B Q := by
  rw [← accPerm p]
  clear p
  induction A with
  | nil => rfl
  | cons x xs ih =>
    change P x + accumulate xs P = Q (g x) + accumulate (xs.map g) Q
    rw [s x (by simp),ih (fun i hi => s i (List.mem_cons_of_mem _ hi))]

def tone (F : Edges) (x y : Nat) : UInt64 :=
  if x=y then 0 else if F x y = 0 then 1 else if F x y = 1 then 16 else 256

def seed (F : Edges) (A : List Nat) (x : Nat) := blend (accumulate A (tone F x))

def atPoint (F : Edges) (A : List Nat) (w : Nat → UInt64) (x : Nat) :=
  blend (accumulate A (fun y => tone F x y * w y) + w x * 4096)

def key (F : Edges) (A : List Nat) :=
  (accumulate A (seed F A),accumulate A (atPoint F A (seed F A)))

def strongMatch (C F : Edges) (A : List Nat) (g : Nat → Nat) :=
  ∀ i∈A, ∀ j∈A, tone C i j = tone F (g i) (g j)

theorem invariant (p : (A.map g).Perm B) (h : strongMatch C F A g) :
    key C A = key F B := by
  have e (x) (hx : x∈A) : seed C A x = seed F B (g x) :=
    congrArg blend (accMap p (h x hx))
  refine Prod.ext (accMap p e) (accMap p ?_)
  intro x hx
  unfold atPoint
  rw [e x hx]
  congr 2
  exact accMap p fun y hy => by rw [h x hx y hy,e y hy]

theorem image (nd : D.Nodup) (h : Rect.Fits F D c n t) :
    ∃ B ∈ picks (List.range n), B.length = D.length ∧ key (localColors F c) D = key (paint t) B := by
  obtain ⟨f,lo,sep,e⟩ := h
  let v := D.map f
  have vn : v.Nodup := by
    unfold v List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt
    exact sep _ (List.getElem_mem hi) _ (List.getElem_mem hj)
      (fun q => (Nat.ne_of_lt lt) (nd.getElem_inj.mp q))
  have sub : v ⊆ List.range n := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (lo i hi)
  let B := (List.range n).filter v.contains
  have ord : (D.map f).Perm B := by
    apply (List.perm_ext_iff_of_nodup vn (List.filter_sublist.nodup List.nodup_range)).mpr
    intro i
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨fun a => ⟨sub a,a⟩,fun a => a.2⟩
  refine ⟨B,picked _ _,by rw [←ord.length_eq,List.length_map],invariant ord ?_⟩
  intro i hi j hj
  by_cases d : i=j
  · simp [tone,d]
  simp only [tone,d,sep i hi j hj d,localColors,e i hi j hj d,skipLower]

theorem consistent {m v : Nat} (p : Medium F m v c)
    (nd : D.Nodup) (s : D ⊆ nbr F (List.range m) v c) (b : D.length≤14) :
    ∃ j<651, ∃ A∈picks (List.range 14), A.length=D.length ∧
      key (localColors F c) D = key (paint (named j)) A ∧
      test 14 (named j) (localColors F c) D = true := by
  obtain ⟨j,hj,fit⟩ := p D nd s b
  obtain ⟨L,hL,len,k⟩ := image nd fit
  exact ⟨j,hj,L,hL,len,k,placement fit nd⟩

end Schur.Join.Rect.Patch
