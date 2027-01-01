import RectPaths

/-! A finite producer of complete rows. Select the zero positions,
then assign each other position one of the three remaining colours.
There are no symmetry cuts. The mask for a column is built from
Slots.singles; it is not read from a supplied file. -/
namespace Schur.Join.Rect.Slots
variable {m u k i j : Nat} {v w : Nat → Nat}

def picks : List Nat → List (List Nat)
  | [] => [[]]
  | x::s => let q := picks s; q ++ q.map (x :: ·)

theorem picked (l : List Nat) (Q : Nat → Bool) : l.filter Q ∈ picks l := by
  induction l with
  | nil => simp [picks]
  | cons x s ih =>
    rw [List.filter_cons,picks]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem ih))
    exact List.mem_append.mpr (.inl ih)

def allowedSupport (u k : Nat) (s : List Nat) :=
  s.length == k &&
    (s.all fun i => s.all fun j => i == j || yInk u i j != 0) &&
    (k != 4 || pathTest (yInk u) s)

def masks (m u k : Nat) :=
  (picks (List.range m)).filter (allowedSupport u k)

theorem isZero (h : i ∈ support m v) : i < m ∧ v i = 0 :=
  ⟨List.mem_range.mp (List.mem_filter.mp h).1,beq_iff_eq.mp (List.mem_filter.mp h).2⟩

theorem hasSupport (r : Row m u v) (count : (support m v).length=k)
    (short : k=4 → Path (yInk u) (support m v)) : support m v ∈ masks m u k := by
  refine List.mem_filter.mpr ⟨picked _ _,?_⟩
  unfold allowedSupport
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr count,List.all_eq_true.mpr ?_⟩,?_⟩
  · intro a ha
    refine List.all_eq_true.mpr ?_
    intro b hb
    by_cases d : a=b
    · simp [d]
    obtain ⟨aa,az⟩ := isZero ha
    obtain ⟨bb,bz⟩ := isZero hb
    have e := r.independent _ aa _ bb d (az.trans bz.symm)
    rw [az] at e
    simp [e]
  by_cases e : k=4
  · have t := short e
    simpa [e,Path,pathTest,List.all_eq_true] using t
  simp [e]

def bits (l : List Nat) := l.foldl (fun a b => a ||| 2^b) 0

theorem marked {l : List Nat} (h : i ∈ l) : (bits l).testBit i = true := by
  suffices ∀ a : Nat, i ∈ l ∨ a.testBit i = true →
      (l.foldl (fun a b => a ||| 2^b) a).testBit i = true from this _ (.inl h)
  clear h
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a q
    rw [List.foldl_cons]
    apply ih
    rcases q with r|r
    · rcases List.mem_cons.mp r with rfl|z
      · exact .inr (by simp [Nat.testBit_or])
      exact .inl z
    exact .inr (by simp [Nat.testBit_or,r])

abbrev Cell := List Nat × Nat × List Nat × List Nat
def cell (m u i : Nat) : Cell :=
  let s := belt m u i
  (s,bits (singles u s),
   (List.range i).filter (fun j => yInk u i j == 2),
   (List.range i).filter (fun j => yInk u i j == 3))

def book (m u : Nat) : Array Cell := ((List.range m).map (cell m u)).toArray
def fetch (B : Array Cell) (a : Nat) : Cell := B[a]?.getD ([],0,[],[])

theorem atCell (hi : i<m) : fetch (book m u) i = cell m u i := by
  have d : i < (book m u).size := by simpa [book] using hi
  rw [fetch,Array.getElem?_eq_getElem d]
  simp [book]

def letter (p : Array Nat) (i : Nat) := p[i]?.getD 4
def prefixEq (p : Array Nat) (v : Nat → Nat) := ∀ i < p.size, letter p i = v i

theorem step {p : Array Nat} (a : prefixEq p v) : prefixEq (p.push (v p.size)) v := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases eq : i=p.size
  · simp [letter,eq]
  simpa [letter,Array.getElem?_push,eq] using a i (by omega)

def next (B : Array Cell) (s : List Nat) (p : Array Nat) : List Nat :=
  if s.contains p.size then [0] else
    let tab := (fetch B p.size).2.2
    let two := tab.1.all fun j => letter p j != 2
    let three := tab.2.all fun j => letter p j != 3
    1 :: (if two then [2] else []) ++ (if three then [3] else [])

theorem advance {p : Array Nat} (r : Row m u v) (a : prefixEq p v) (l : p.size<m) :
    v p.size ∈ next (book m u) (support m v) p := by
  have safe (c) (eq : v p.size = c) :
      ((List.range p.size).filter (fun j => yInk u p.size j == c)).all
        (fun j => letter p j != c) = true := by
    refine List.all_eq_true.mpr ?_
    intro j hj
    have lt := List.mem_range.mp (List.mem_filter.mp hj).1
    have s := beq_iff_eq.mp (List.mem_filter.mp hj).2
    rw [a _ lt]
    refine bne_iff_ne.mpr ?_
    intro e
    exact r.independent _ l _ (by omega : j<m) (by omega)
      (eq.trans e.symm) (s.trans eq.symm)
  have val := r.value _ l
  have z : (support m v).contains p.size = true ↔ v p.size = 0 := by
    simp [support,l]
  rw [next,atCell l]
  split
  · rename_i h; simp [z.mp h]
  rename_i h
  have nz := mt z.mpr h
  rcases (show v p.size=1 ∨ v p.size=2 ∨ v p.size=3 by omega) with e|e|e
  · simp [e]
  · simp [cell,safe 2 e,e]
  simp [cell,safe 3 e,e]

def finalCheck (B : Array Cell) (s : List Nat) (p : Array Nat) :=
  s.all fun i =>
    let a := fetch B i
    a.2.1.testBit (code a.1 (letter p))

theorem codeEq {s : List Nat} (h : ∀ i ∈ s, v i = w i) : code s v = code s w := by
  suffices ∀ a : Nat, s.foldl (fun x b => 3*x+(v b-1)) a =
      s.foldl (fun x b => 3*x+(w b-1)) a from this 0
  induction s with
  | nil => intro; rfl
  | cons x s ih =>
    intro a
    rw [List.foldl_cons,List.foldl_cons,h x (by simp)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

theorem endOk {p : Array Nat} (r : Row m u v) (a : prefixEq p v) (l : p.size=m) :
    finalCheck (book m u) (support m v) p = true := by
  refine List.all_eq_true.mpr ?_
  intro i hi
  obtain ⟨e,z⟩ := isZero hi
  have eq : code (belt m u i) (letter p) = code (belt m u i) v := by
    apply codeEq
    intro j hj
    exact a j (by rw [l];exact List.mem_range.mp (List.mem_filter.mp hj).1)
  rw [atCell e]
  change (bits (singles u (belt m u i))).testBit (code (belt m u i) (letter p)) = true
  rw [eq]
  exact marked (r.localAt _ e z)

def grow (B : Array Cell) (s : List Nat) : Nat → Array Nat → List (Array Nat)
  | 0, p => if finalCheck B s p then [p] else []
  | l+1, p => (next B s p).flatMap fun y => grow B s l (p.push y)

def rowList (m u k : Nat) : List (Array Nat) :=
  let B := book m u
  (masks m u k).flatMap fun s => grow B s m #[]

theorem extend (r : Row m u v) {p : Array Nat} (a : prefixEq p v) (l : Nat) (size : p.size+l=m) :
    ∃ b ∈ grow (book m u) (support m v) l p, b.size=m ∧ prefixEq b v := by
  induction l generalizing p with
  | zero =>
    rw [Nat.add_zero] at size
    exact ⟨p,by simp [grow,endOk r a size],size,a⟩
  | succ l ih =>
    obtain ⟨b,hb,len,pre⟩ := ih (step a) (by rw [Array.size_push];omega)
    exact ⟨b,List.mem_flatMap.mpr ⟨_,advance r a (by omega),hb⟩,len,pre⟩

theorem covered (r : Row m u v) (count : (support m v).length=k)
    (short : k=4 → Path (yInk u) (support m v)) :
    ∃ b ∈ rowList m u k, b.size=m ∧ prefixEq b v := by
  have a : prefixEq #[] v := by simp [prefixEq]
  obtain ⟨b,hb,z⟩ := extend r a m (by simp)
  exact ⟨b,List.mem_flatMap.mpr ⟨_,hasSupport r count short,hb⟩,z⟩

theorem listed {F : Edges} {n a t : Nat} (p : Base F n m t u)
    (ha : a<n) (big : Big F (size n m) (row a) 0)
    (right : ∀ i<m, Big F (size n m) (col n i) 0)
    (count : acrossRow F n m a 0=k) :
    ∃ b ∈ rowList m u k, b.size=m ∧ (∀ i<m, letter b i = F (row a) (col n i)) := by
  obtain ⟨b,hb,s,q⟩ := covered (rowLaw p ha big right) ((zeros ha).trans count)
    (fun e => shapeFour p ha big (count.trans e))
  exact ⟨b,hb,s,fun i hi => q i (by omega)⟩

end Schur.Join.Rect.Slots
