import RectWords

/-! Compatibility of several rows at the same zero-column. The placement
of the column vertices is fixed once, before looking at the order in
which rows are presented. -/
namespace Schur.Join.Rect.Slots
open Sixteen Board
abbrev Model := Nat × Map

def models (u : Nat) (s : List Nat) : List Model :=
  [U,T].flatMap fun t => (reserve t u s).map fun p => (t,p)

def singleOK (M : Model) (z : Nat) := (free M.2).any fun i => label M.1 M.2 i == z

def bothOK (M : Model) (a b c : Nat) :=
  (free M.2).any fun i => label M.1 M.2 i == a &&
    (free M.2).any fun j => j != i && label M.1 M.2 j == b && xInk M.1 i j == c

def assign (M : Model) (t : Nat) (r : Nat → Nat) : List Nat → Map → Bool
  | [], _ => true
  | a::xs, l => (free M.2).any fun i => label M.1 M.2 i == r a &&
      (l.all fun e => e.2 != i && xInk M.1 e.2 i == xInk t e.1 a) &&
      assign M t r xs ((a,i)::l)

structure Realizes (M : Model) (t : Nat) (r : Nat → Nat) (D : Nat → Prop)
    (f : Nat → Nat) : Prop where
  pos : ∀ a, D a → f a ∈ free M.2
  symbol : ∀ a, D a → label M.1 M.2 (f a) = r a
  separate : ∀ a, D a → ∀ b, D b → a≠b → f a ≠ f b
  tones : ∀ a, D a → ∀ b, D b → a≠b → xInk M.1 (f a) (f b) = xInk t a b

variable {F : Edges} {t u n m y a b : Nat} {A : List Nat} {M : Model} {D : Nat → Prop}
  {r f : Nat → Nat} {l : Map}
namespace Realizes
variable (h : Realizes M t r D f)
include h

theorem first (z : D a) : singleOK M (r a) = true :=
  List.any_eq_true.mpr ⟨_,h.pos _ z,beq_iff_eq.mpr (h.symbol _ z)⟩

theorem link (z : D a) (w : D b) (ne : a≠b) :
    bothOK M (r a) (r b) (xInk t a b) = true := by
  refine List.any_eq_true.mpr ⟨_,h.pos _ z,Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (h.symbol _ z),List.any_eq_true.mpr ⟨_,h.pos _ w,?_⟩⟩⟩
  simp [h.separate _ w _ z (Ne.symm ne),h.symbol _ w,h.tones _ z _ w ne]

theorem fit (nd : A.Nodup) (d : ∀ a ∈ A, D a)
    (ok : ∀ e ∈ l, D e.1 ∧ e.1 ∉ A ∧ e.2=f e.1) :
    assign M t r A l = true := by
  induction A generalizing l with
  | nil => rfl
  | cons a A ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp nd
    have da := d a (by simp)
    refine List.any_eq_true.mpr ⟨_,h.pos _ da,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (h.symbol _ da),List.all_eq_true.mpr ?_⟩,ih rest
      (fun _ e => d _ (List.mem_cons_of_mem _ e)) ?_⟩⟩
    · intro e he
      obtain ⟨de,ne,eq⟩ := ok e he
      have diff : e.1≠a := fun x => ne (by simp [x])
      simp [eq,h.separate _ de _ da diff,h.tones _ de _ da diff]
    intro e he
    rcases List.mem_cons.mp he with rfl|z
    · exact ⟨da,notin,rfl⟩
    obtain ⟨de,un,eq⟩ := ok _ z
    exact ⟨de,fun v => un (List.mem_cons_of_mem _ v),eq⟩

end Realizes

def inRow (F : Edges) (n y a : Nat) := a<n ∧ word F n a y=0
def entry (F : Edges) (n m u y a : Nat) := code (belt m u y) (word F n a)

theorem joint (p : Base F n m t u) (low : y<m) (right : Big F (size n m) (col n y) 0) :
    ∃ M ∈ models u (belt m u y), ∃ f, Realizes M t (entry F n m u y) (inRow F n y) f := by
  obtain ⟨k,ht,g,g0,g1,g2⟩ := right
  let V := nbr F (List.range (size n m)) (col n y) 0
  have emb : Embedding F V k g := ⟨g0,g1,g2⟩
  have s := columnScene p low
  have h (a) (z : inRow F n y a) := outside s emb (hasRow p z.1 low z.2) (fun j _ => outsideRow z.1 j)
  refine ⟨(k,fill (belt m u y) (g ∘ col n)),List.mem_flatMap.mpr
    ⟨k,by simp [ht],List.mem_map_of_mem (images s emb)⟩,g ∘ row,fun a z => (h a z).1,
    fun a z => (h a z).2,?_,?_⟩
  · intro a ha b hb ne
    exact g1 _ (hasRow p ha.1 low ha.2) _ (hasRow p hb.1 low hb.2) (different ne)
  intro a ha b hb ne
  exact (emb.ink _ (hasRow p ha.1 low ha.2) _ (hasRow p hb.1 low hb.2) (different ne)).symm.trans
    (p.rows _ _ ha.1 hb.1 ne)

theorem allStages (p : Base F n m t u) (low : y<m) (right : Big F (size n m) (col n y) 0) :
    let R := entry F n m u y
    let K := inRow F n y
    ∃ M ∈ models u (belt m u y),
      (∀ i, K i → singleOK M (R i) = true) ∧
      (∀ i, K i → ∀ j, K j → i≠j → bothOK M (R i) (R j) (xInk t i j) = true) ∧
      ∀ B : List Nat, B.Nodup → (∀ i ∈ B, K i) → assign M t R B [] = true := by
  obtain ⟨z,hz,f,h⟩ := joint p low right
  exact ⟨z,hz,fun _ hi => h.first hi,fun _ hi _ hj ne => h.link hi hj ne,
    fun _ nd e => h.fit nd e (by simp)⟩

end Schur.Join.Rect.Slots
