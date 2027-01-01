import TwinIndex

/-! Make the colour order decision on the 14-point chart first.
The 16-point chart is then chosen in that same order. -/
namespace Schur.Join.Twin
open Sixteen Fourteen TriangleTree
variable {E : Edges} {L R : List Nat} {k h h' : Nat}

theorem chooseY (g : Good E L R) (p : R.length = 3) (size : L.length = 14)
    (kp : k ∈ R) (hp : h ∈ R) (kh : k ≠ h)
    (alt : ∀ x ∈ R, relabel k h' x = Contact.reverseT (relabel k h x)) :
    ∃ i ∈ columns, ∃ b : Bool, ∃ f, Placed E L k (if b then h' else h) (named i) 14 f := by
  obtain ⟨a,mem,ne⟩ := enumerate g size
  have t := recolor g p kp hp kh
  let W : Edges := fun x y => relabel k h (E (a x) (a y))
  have em : ∀ x ∈ V, a x ∈ L := fun x hx => mem x (List.mem_range.mp hx)
  have eq : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → a x ≠ a y := fun x hx y hy =>
    ne _ _ (List.mem_range.mp hx) (List.mem_range.mp hy)
  have well : Fourteen.Valid W := by
    refine ⟨List.nodup_range,List.nodup_range,?_,?_,?_⟩
    · exact fun x hx y hy => t.symm _ (em x hx) _ (em y hy)
    · exact fun x hx y hy e => t.uses _ (em x hx) _ (em y hy) (eq x hx y hy e)
    · exact fun x hx y hy z hz r s u =>
        t.triangle _ (em x hx) _ (em y hy) _ (em z hz) (eq x hx y hy r)
          (eq x hx z hz s) (eq y hy z hz u)
  obtain ⟨i,hi,b,f,m,entries⟩ := fits well (doneRoot W well (Fourteen.empty W))
  have aa : ∀ x, x < 14 → (a ∘ f) x ∈ L := fun x hx => mem _ (m.lt _ hx)
  have bb : ∀ x y, x < 14 → y < 14 → x ≠ y → (a ∘ f) x ≠ (a ∘ f) y :=
    fun x y hx hy d => ne _ _ (m.lt _ hx) (m.lt _ hy) (m.ne _ _ hx hy d)
  refine ⟨i,hi,b,a ∘ f,aa,bb,covers size aa bb,?_⟩
  intro x y hx hy xy
  have eq := entries x y hx hy xy
  cases b with
  | false => exact eq
  | true =>
    rw [ite_eq_left rfl,alt _ (g.uses _ (aa x hx) _ (aa y hy) (bb x y hx hy xy))]
    exact eq

variable {G : F59} {c i j r y x : Nat}

theorem yOrder (col : G.Triple c i j k) :
    ∀ v ∈ G.P.erase i, relabel c k v = Contact.reverseT (relabel c j v) := by
  intro v hv
  have cj := col.rotate.ci
  have ck := col.rotate.rotate.ci
  have jk := col.jk
  rcases col.covers v (List.mem_of_mem_erase hv) with rfl|rfl|rfl|rfl
  · simp [relabel,Contact.reverseT]
  · exact (G.good.colors.not_mem_erase hv).elim
  · simp [relabel,Contact.reverseT,Ne.symm cj,jk]
  simp [relabel,Contact.reverseT,Ne.symm ck,Ne.symm jk]

structure Both (G : F59) (c i j k r y x : Nat) (f g : Nat → Nat) : Prop where
  colors : G.Triple c i j k
  center : r ∈ G.V
  solo : G.Solo r c
  rows : Placed G.E (G.N r c) i j x 16 f
  cols : Placed G.E (G.N r i) c j (named y) 14 g

theorem afterY {g : Nat → Nat} (col : G.Triple c i j k) (rv : r ∈ G.V) (s : G.Solo r c)
    (hy : y ∈ columns) (p : Placed G.E (G.N r i) c j (named y) 14 g) :
    ∃ x, (y,x) ∈ rectangles ∧ ∃ f, Both G c i j k r y x f g := by
  have len : (G.N r c).length = 16 := (degree_list G.good c r rv).symm.trans s.1
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (G.N r c).length by omega)
  obtain ⟨x,f,hx,pX,_⟩ := chart16 (G.good.neighbors rv c)
    (by rw [List.length_erase_of_mem col.cp,G.p]) len col.ip col.jp col.ij hv
  refine ⟨x,List.mem_flatMap.mpr ⟨y,hy,?_⟩,f,col,rv,s,pX,p⟩
  rcases hx with rfl|rfl <;> simp

theorem obtainBoth (rv : r ∈ G.V) (cp : c ∈ G.P) (ip : i ∈ G.P.erase c)
    (s : G.Solo r c) :
    ∃ j k y x, (y,x) ∈ rectangles ∧ ∃ f g, Both G c i j k r y x f g := by
  have ic : i ≠ c := fun e => G.good.colors.not_mem_erase (e ▸ ip)
  have ip' := List.mem_of_mem_erase ip
  obtain ⟨j,k,col⟩ := G.chosenTriple cp ip' ic
  have len : (G.N r i).length = 14 := (degree_list G.good i r rv).symm.trans (s.2 i ip' ic)
  obtain ⟨y,hy,b,g,p⟩ := chooseY (G.good.neighbors rv i)
    (by rw [List.length_erase_of_mem ip',G.p]) len
    ((List.mem_erase_of_ne col.ci).mpr cp)
    ((List.mem_erase_of_ne (Ne.symm col.ij)).mpr (List.mem_of_mem_erase col.jp))
    col.rotate.ci (yOrder col)
  cases b with
  | false =>
    obtain ⟨x,hx,f,q⟩ := afterY col rv s hy p
    exact ⟨j,k,y,x,hx,f,g,q⟩
  | true =>
    obtain ⟨x,hx,f,q⟩ := afterY (Contact.flipNames col) rv s hy p
    exact ⟨k,j,y,x,hx,f,g,q⟩
end Schur.Join.Twin
