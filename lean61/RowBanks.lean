import RowProgram

/-! Use bit i of a natural number for the word at position i. This
construction works for repeated words as well. A valid link between
two words implies that the bit of the second word survives. -/
namespace Schur.Join.Rect.Slots
abbrev Bank := Std.HashMap Nat Nat
def get (b : Bank) (i : Nat) : Nat := b[i]?.getD 0
def putBits (b : Bank) (i x : Nat) := b.insert i (get b i ||| x)

def gather {α : Type} (l : List α) (f g : α → Nat) :=
  l.foldl (fun b a => putBits b (f a) (g a)) (∅ : Bank)

theorem stored {α : Type} {l : List α} {x : α} {f g : α → Nat} {j : Nat}
    (h : x ∈ l) (set : (g x).testBit j = true) :
    (get (gather l f g) (f x)).testBit j = true := by
  suffices ∀ b : Bank, x ∈ l ∨ (get b (f x)).testBit j = true →
      (get (l.foldl (fun t a => putBits t (f a) (g a)) b) (f x)).testBit j = true
      from this ∅ (.inl h)
  clear h
  induction l with
  | nil => simp
  | cons z l ih =>
    intro b q
    rw [List.foldl_cons]
    apply ih
    rcases q with u|u
    · rcases List.mem_cons.mp u with rfl|r
      · exact .inr (by simp [get,putBits,set])
      exact .inl r
    right
    by_cases e : f z=f x
    · simp [get,putBits,e] at u ⊢; simp [u]
    simp only [get,putBits,Std.HashMap.getElem?_insert,beq_iff_eq,e,↓reduceIte] at u ⊢; exact u

abbrev Words := List (Array Nat)

def notAt (L : Words) (i c : Nat) :=
  bits (((L.zipIdx).filter (fun w => letter w.1 i != c)).map Prod.snd)

def atCode (L : Words) (s : List Nat) :=
  gather L.zipIdx (fun w => code s (letter w.1)) (fun w => 2^w.2)

def key (a c : Nat) := 4*a+c

def pairTable (L : Words) (u : Nat) (s : List Nat) :=
  let b := atCode L s
  gather (doubles u s) (fun w => key w.1 w.2.2) (fun w => get b w.2.1)

structure Group where
  s : List Nat
  notColor : Array Nat
  joint : Bank

def group (L : Words) (m u i : Nat) : Group :=
  let s := belt m u i
  ⟨s,((List.range 4).map (notAt L i)).toArray,pairTable L u s⟩

def permitted (A : Group) (i : Nat) (v : Nat → Nat) (c top : Nat) :=
  if v i = c then A.notColor[c]?.getD top
  else if v i = 0 then (A.notColor[0]?.getD top) ||| get A.joint (key (code A.s v) c)
  else top

variable {m u i j c top : Nat} {L : Words} {p : Array Nat} {v w : Nat → Nat}

theorem safeNot (h : L[j]? = some p) (e : letter p i ≠ c) :
    (notAt L i c).testBit j = true := by
  apply marked
  exact List.mem_map.mpr ⟨(p,j),List.mem_filter.mpr
    ⟨List.mem_zipIdx_iff_getElem?.mpr h,bne_iff_ne.mpr e⟩,rfl⟩

theorem safeColor (h : L[j]? = some p) (e : letter p i ≠ c)
    (t : top.testBit j = true) :
    ((group L m u i).notColor[c]?.getD top).testBit j = true := by
  by_cases f : c<4
  · simpa [group,f,List.getElem?_range] using safeNot h e
  simp [group,show 4 ≤ c by omega,t]

theorem safePair {s : List Nat} {a : Nat} (h : L[j]? = some p)
    (q : (a,code s (letter p),c) ∈ doubles u s) :
    (get (pairTable L u s) (key a c)).testBit j = true := by
  have b : (get (atCode L s) (code s (letter p))).testBit j = true := by
    have z : (p,j) ∈ L.zipIdx := List.mem_zipIdx_iff_getElem?.mpr h
    have e := stored (j:=j) (f:=fun w : Array Nat × Nat => code s (letter w.1))
      (g:=fun w => 2^w.2) z (by simp)
    simpa only [atCode] using e
  have e := stored (j:=j) (f:=fun w : Nat × Nat × Nat => key w.1 w.2.2)
    (g:=fun w => get (atCode L s) w.2.1) q b
  simpa only [pairTable] using e

theorem forColumn (h : L[j]? = some p) (r : Link m u c v (letter p))
    (hi : i<m) (t : top.testBit j = true) :
    (permitted (group L m u i) i v c top).testBit j = true := by
  unfold permitted
  split
  · rename_i e
    exact safeColor h (r.crossing _ hi e) t
  split
  · rename_i _ z
    rw [Nat.testBit_or]
    by_cases eq : letter p i = 0
    · exact Bool.or_eq_true_iff.mpr (.inr (safePair h (r.anchor _ hi z eq)))
    exact Bool.or_eq_true_iff.mpr (.inl (safeColor h eq t))
  exact t

def registry (L : Words) (m u : Nat) :=
  (List.range m).map fun i => (i,group L m u i)

def partners (groups : List (Nat × Group)) (v : Nat → Nat) (c top : Nat) :=
  groups.foldl (fun acc z => acc &&& permitted z.2 z.1 v c top) top

theorem survives (h : L[j]? = some p) (r : Link m u c v (letter p)) :
    (partners (registry L m u) v c (2^L.length-1)).testBit j = true := by
  have t : (2^L.length-1 : Nat).testBit j = true :=
    Nat.testBit_two_pow_sub_one _ _ |>.trans
      (decide_eq_true (List.getElem?_eq_some_iff.mp h).choose)
  suffices ∀ s : List Nat, (∀ i ∈ s, i<m) → ∀ x : Nat, x.testBit j = true →
      ((s.map fun i => (i,group L m u i)).foldl
        (fun acc z => acc &&& permitted z.2 z.1 v c (2^L.length-1)) x).testBit j = true
      from this _ (fun _ a => List.mem_range.mp a) _ t
  intro s
  induction s with
  | nil => intros;assumption
  | cons i s ih =>
    intro b x hx
    rw [List.map_cons,List.foldl_cons]
    exact ih (fun a ha => b _ (List.mem_cons_of_mem i ha)) _
      (by simp only [Nat.testBit_and,hx,forColumn h r (b i (by simp)) t];rfl)

theorem viaLabels {v' w' : Nat → Nat}
    (r : Link m u c v w) (a : ∀ i<m, v' i=v i) (b : ∀ i<m, w' i=w i) : Link m u c v' w' := by
  constructor
  · intro i hi z
    rw [b _ hi]
    exact r.crossing _ hi ((a _ hi).symm.trans z)
  intro i hi l t
  have eq₁ := codeEq (s:=belt m u i) (v:=v') (w:=v)
    (fun j hj => a j (List.mem_range.mp (List.mem_filter.mp hj).1))
  have eq₂ := codeEq (s:=belt m u i) (v:=w') (w:=w)
    (fun j hj => b j (List.mem_range.mp (List.mem_filter.mp hj).1))
  rw [eq₁,eq₂]
  exact r.anchor _ hi ((a _ hi).symm.trans l) ((b _ hi).symm.trans t)

theorem pairBit {F : Edges} {n a b t : Nat} {q : Array Nat}
    (z : Base F n m t u) (right : ∀ y<m, Big F (size n m) (col n y) 0)
    (ha : a<n) (hb : b<n) (ne : a≠b)
    (leftRow : ∀ i<m, letter q i = F (row a) (col n i))
    (rightRow : ∀ i<m, letter p i = F (row b) (col n i))
    (h : L[j]? = some p) :
    (partners (registry L m u) (letter q) (xInk t a b) (2^L.length-1)).testBit j = true :=
  survives h (viaLabels (pairLaw z ha hb ne right) leftRow rightRow)

end Schur.Join.Rect.Slots
