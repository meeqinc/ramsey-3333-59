import SixteenTree

/-! The finite ordered result supplies a permutation of a fixed chart.
Transfer it to arbitrary vertex and colour names, with a prescribed
root at slot 0. For K15 remove slot 15 rather than slot 0, matching
the convention in the generators. -/
namespace Schur.Sixteen
open Clebsch TriangleTree
variable {E : Edges} {V P : List Nat} {r k h t n : Nat} {f : Nat → Nat}

structure Placed (E : Edges) (V : List Nat) (k h t n : Nat) (f : Nat → Nat) : Prop where
  member : ∀ a, a < n → f a ∈ V
  distinct : ∀ a b, a < n → b < n → a ≠ b → f a ≠ f b
  covers : ∀ x ∈ V, ∃ a, a < n ∧ f a = x
  colour : ∀ a b, a < n → b < n → a ≠ b → relabel k h (E (f a) (f b)) = paint t a b

theorem covers (size : V.length = n)
    (mem : ∀ a, a < n → f a ∈ V)
    (inj : ∀ a b, a < n → b < n → a ≠ b → f a ≠ f b) :
    ∀ x ∈ V, ∃ a, a < n ∧ f a = x := by
  have m : ((List.range n).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp at hi hj
    simpa using inj i j hi hj (Nat.ne_of_lt lt)
  intro x xv
  by_cases inside : x ∈ (List.range n).map f
  · obtain ⟨a,ha,e⟩ := List.mem_map.mp inside
    exact ⟨a,List.mem_range.mp ha,e⟩
  have cnt : (x :: (List.range n).map f).length ≤ V.length := by
    apply card_subset (List.nodup_cons.mpr ⟨inside,m⟩)
    intro a ha
    rcases List.mem_cons.mp ha with e|v
    · rwa [e]
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp v
    exact mem _ (List.mem_range.mp hb)
  simp [size] at cnt
  omega

theorem place16 (classes : ∀ C, Ordered C → Fits C) (g : Good E V P)
    (p : P.length = 3) (len : V.length = 16) (kp : k ∈ P) (hp : h ∈ P)
    (kh : k ≠ h) (rv : r ∈ V) :
    ∃ t f, (t=U ∨ t=T) ∧ Placed E V k h t 16 f ∧ f 0 = r := by
  obtain ⟨w,root,mem,diff,ord⟩ := coordinates (recolor g p kp hp kh) len rv
  obtain ⟨t,q,typ,zero,edges⟩ := classes _ ord
  let f := fun i => w (slot q i)
  have m : ∀ a, a < 16 → f a ∈ V := fun a _ => mem _ (slot_lt q a)
  have i : ∀ a b, a < 16 → b < 16 → a ≠ b → f a ≠ f b := by
    intro a b au bu ab
    have e := (edges a b au bu ab).1
    rcases Nat.lt_or_gt_of_ne e with o|o
    · exact diff _ _ o (slot_lt q b)
    exact Ne.symm (diff _ _ o (slot_lt q a))
  refine ⟨t,f,typ,⟨m,i,covers len m i,?_⟩,?_⟩
  · exact fun a b au bu ab => (edges a b au bu ab).2
  simp [f,zero,root]

def rot (t : Nat) := if t = U then 0x4965e87d2f3a1cb else 0x27a36b9f5c184ed
def Moving (t : Nat) : Prop := slot (rot t) 15 = 0 ∧
  ∀ a b : Fin 16, a ≠ b → slot (rot t) a.val ≠ slot (rot t) b.val ∧
    paint t (slot (rot t) a.val) (slot (rot t) b.val) = paint t a.val b.val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6144 in
theorem move15 (typ : t=U ∨ t=T) : Moving t := by
  rcases typ with rfl|rfl <;> unfold Moving <;> decide +kernel

theorem place15 (classes : ∀ C, Ordered C → Fits C) (g : Good E V P)
    (p : P.length = 3) (len : V.length = 15) (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h) :
    ∃ t f, (t=U ∨ t=T) ∧ Placed E V k h t 15 f := by
  have nv : V ≠ [] := fun e => by simp [e] at len
  let r := V.max nv + 1
  have new : r ∉ V := by
    intro hr
    have h : r ≤ V.max nv := List.le_max_of_mem hr
    exact Nat.not_succ_le_self _ h
  obtain ⟨G,ext,_⟩ := Lift15.completion g p len new
  obtain ⟨t,w,typ,col,root⟩ := place16 classes ext.1 p (by simp [len]) kp hp kh
    (List.mem_cons_self ..)
  obtain ⟨last,good⟩ := move15 typ
  let f (a : Nat) := w (slot (rot t) a)
  have m : ∀ a, a < 15 → f a ∈ V := by
    intro a au
    have ne := (good ⟨a,by omega⟩ ⟨15,by decide⟩ (fun eq => (Nat.ne_of_lt au) (congrArg Fin.val eq))).1
    change slot (rot t) a ≠ slot (rot t) 15 at ne
    rw [last] at ne
    have e : f a ≠ r := root ▸ col.distinct _ _ (slot_lt _ _) (by decide) ne
    exact (List.mem_cons.mp (col.member _ (slot_lt _ _))).resolve_left e
  have inj : ∀ a b, a < 15 → b < 15 → a ≠ b → f a ≠ f b := by
    intro a b au bu ab
    have neq := (good ⟨a,by omega⟩ ⟨b,by omega⟩ (fun e => ab (congrArg Fin.val e))).1
    exact col.distinct _ _ (slot_lt _ _) (slot_lt _ _) neq
  refine ⟨t,f,typ,m,inj,covers len m inj,?_⟩
  intro a b au bu ab
  obtain ⟨ne,q⟩ := good ⟨a,by omega⟩ ⟨b,by omega⟩ (fun e => ab (congrArg Fin.val e))
  rw [←ext.2 (f a) (m a au) (f b) (m b bu)]
  exact (col.colour _ _ (slot_lt _ _) (slot_lt _ _) ne).trans q
end Schur.Sixteen
