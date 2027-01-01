import TriangleProfile

/-! Select fifteen vertices including the forbidden subgraph, rename the
colours, and invoke the profile lemma without a catalogue assumption. -/
namespace Schur.TriangleTree
open DoubleHit Reach
variable {F : Graph} {x y h k : Nat} {L P A R U W : List Nat}

def relabel (k h a : Nat) : Nat := if a=k then 0 else if a=h then 1 else 2

theorem inj {a b : Nat} (len : P.length=3) (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h)
    (ap : a ∈ P) (bp : b ∈ P) (e : relabel k h a = relabel k h b) : a = b := by
  by_cases ak : a = k
  · simp [relabel,ak] at e
    split at e <;> simp_all
  by_cases bk : b = k
  · simp [relabel,ak,bk] at e
    split at e <;> contradiction
  by_cases ah : a = h
  · simp [relabel,bk,ah,Ne.symm kh] at e
    simp_all
  by_cases bh : b = h
  · simp [relabel,ak,ah,bh,Ne.symm kh] at e
  apply Classical.byContradiction
  intro ab
  have le : [a,b,k,h].length ≤ P.length := by
    apply card_subset
    · simp [ak,ah,bk,bh,ab,kh]
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  simp [len] at le

theorem recolor (g : Good F L P) (p : P.length=3) (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h) :
    Good (fun a b => relabel k h (F a b)) L [0,1,2] := by
  refine ⟨g.vertices,by decide,?_,?_,?_⟩
  · intro a ha b hb
    rw [g.symm a ha b hb]
  · intro a ha b hb _
    unfold relabel
    split <;> first | decide | split <;> decide
  intro a ha b hb c hc ab ac bc dab e
  have u := inj p kp hp kh (g.uses a ha b hb ab) (g.uses a ha c hc ac) dab
  exact g.triangle a ha b hb c hc ab ac bc u
    (inj p kp hp kh (g.uses b hb c hc bc) (g.uses a ha b hb ab) e)

theorem extend (g : Good F L P) (n : 15 ≤ L.length) (ad : A.Nodup)
    (sub : A ⊆ L) (al : A.length = 5) :
    ∃ B, B.length = 10 ∧ Good F (A ++ B) P := by
  let D := rest L A
  have len : A.length + D.length = L.length := restLength g.vertices ad sub
  have dn : D.Nodup := List.filter_sublist.nodup g.vertices
  have inside {x} (t : x ∈ D.take 10) : x ∈ L ∧ x ∉ A := by
    have u : x ∈ D := List.mem_of_mem_take t
    simpa [D,rest] using u
  refine ⟨D.take 10,by rw [List.length_take];omega,down g ?_ ?_⟩
  · exact List.nodup_append.mpr ⟨ad,(List.take_sublist _ _).nodup dn,
      fun a ha _ hb e => (inside hb).2 (e ▸ ha)⟩
  intro u hu
  exact (List.mem_append.mp hu).elim (fun a => sub a) (fun a => (inside a).1)

def AllCases : Prop := ∀ a b c d e f g j, Fits a b c d e f g j →
    Absent (ordered a b c d e f g j)

theorem reduction (table : AllCases) : Schur.Fan.No23 := by
  intro F L P g p n h hp U W ud wd ul wl un wn cross
  obtain ⟨x,hx,y,hy,xy⟩ := takeTwo wd wn
  have xl := wl hx
  have yl := wl hy
  have nx : x ∉ U := fun e => (cross x e x hx).1 rfl
  have ny : y ∉ U := fun e => (cross y e y hy).1 rfl
  have kp := g.uses x xl y yl xy
  have kh : F x y ≠ h := by
    obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (show 0 < U.length by omega)
    have r := cross a ha x hx
    have s := cross a ha y hy
    exact fun e => g.triangle a (ul ha) x xl y yl r.1 s.1 xy (r.2.trans s.2.symm)
      (e.trans r.2.symm)
  let A := U.take 3
  have al : A.length = 3 := by simp only [A,List.length_take];omega
  have ad : A.Nodup := (List.take_sublist _ _).nodup ud
  have ar : A ⊆ U := List.take_subset .. 
  have dn : (x::y::A).Nodup := List.nodup_cons.mpr
    ⟨fun w => (List.mem_cons.mp w).elim xy (fun e => nx (ar e)),
     List.nodup_cons.mpr ⟨fun e => ny (ar e),ad⟩⟩
  have sub : x::y::A ⊆ L := List.cons_subset.mpr
    ⟨xl,List.cons_subset.mpr ⟨yl,fun {_} a => ul (ar a)⟩⟩
  obtain ⟨B,bl,t⟩ := extend g n dn sub (by simp [al])
  let R := A ++ B
  let G : Graph := fun a b => relabel (F x y) h (F a b)
  have q : Good G (x::y::R) [0,1,2] := recolor t p kp hp kh
  have ll : R.length = 13 := by simp [R,al,bl]
  have eq : G x y = 0 := by simp [G,relabel]
  have shared : 3 ≤ (R.map (pair G x y)).count 4 := by
    rw [countPair,←al]
    apply card_subset ad
    intro a ha
    have e := (g.symm x xl a (ul (ar ha))).trans (cross a (ar ha) x hx).2
    have f := (g.symm y yl a (ul (ar ha))).trans (cross a (ar ha) y hy).2
    exact inFiber.mpr ⟨List.mem_append_left _ ha,by simp [pair,G,relabel,e,f,Ne.symm kh]⟩
  obtain ⟨a,b,c,d,e,f,m,j,hfit,pm⟩ := profile q eq ll shared
  exact byProfile q ll eq pm (table a b c d e f m j hfit)

end Schur.TriangleTree
