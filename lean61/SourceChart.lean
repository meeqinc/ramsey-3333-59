import SourceFixed

/-! Realise a high group in a labelled 15- or 16-vertex chart.
Only the initial, already named vertices are searched. Leftover
vertices occur in chart order. -/
namespace Schur.Join.Source
open Board Encoding Sixteen
variable {D E F : Edges} {s n k t d : Nat} {A : List Nat}
  {K H : Grid} {f : Nat → Nat}

def startOK (D : Edges) (k t s x : Nat) (A : List Nat) : Bool :=
  !A.contains x && (List.range A.length).all fun j =>
    D s (s+1+j) == skip k (paint t x (Board.read A j))

def guesses (D : Edges) (n k t : Nat) : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | s, j+1 => (guesses D n k t (s+1) j).flatMap fun A =>
      ((List.range n).filter fun x => startOK D k t s x A).map fun x => x::A

theorem guessesComplete (nd : A.Nodup) (sub : A ⊆ List.range n)
    (agree : ∀ i j (hi : i < A.length) (hj : j < A.length), i ≠ j →
      D (s+i) (s+j) = skip k (paint t A[i] A[j])) :
    A ∈ guesses D n k t s A.length := by
  induction A generalizing s with
  | nil => simp [guesses]
  | cons x A ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    have tail : A ⊆ List.range n := fun _ h => sub (List.mem_cons_of_mem _ h)
    have q := ih (s:=s+1) nd tail (by
      intro i j a b ne
      have z := agree (i+1) (j+1) (by simpa) (by simpa) (by omega)
      simpa [Nat.add_assoc,Nat.add_comm 1] using z)
    rw [List.length_cons,guesses]
    refine List.mem_flatMap.mpr ⟨A,q,List.mem_map.mpr ⟨x,List.mem_filter.mpr
      ⟨sub List.mem_cons_self,?_⟩,rfl⟩⟩
    unfold startOK
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp [nx],List.all_eq_true.mpr ?_⟩
    intro j h
    have hj := List.mem_range.mp h
    apply beq_iff_eq.mpr
    have a := agree 0 (j+1) (by simp) (by simpa) (by omega)
    simpa [read_at hj,Nat.add_assoc,Nat.add_comm 1] using a

def minimal (n t : Nat) (A : List Nat) :=
  (List.range (Marked.amount n t)).all fun j =>
    decide (rank A ≤ rank (A.map (Marked.act n t false j)))

theorem retained (hl : n=15 ∨ n=16) (ht : t=U ∨ t=T) (m : MinimalAt n t A) :
    minimal n t A = true := by
  refine List.all_eq_true.mpr ?_
  intro j hj
  have u := Marked.move (n:=n) (t:=t) (b:=false) ⟨hl,ht⟩ (List.mem_range.mp hj)
  exact decide_eq_true (m _ u)

def forms (D : Edges) (n k d : Nat) : List (List Cell) :=
  [U,T].flatMap fun t =>
    ((guesses D n k t 0 d).filter (minimal n t)).map fun A =>
      chart n id (fun a b => skip k (paint t (slots n A a) (slots n A b)))

theorem formsComplete (eq : Agrees E D d) (hl : n=15 ∨ n=16)
    (h : SortedChart E n d k) : ∃ L ∈ forms D n k d, TrueOf L E := by
  obtain ⟨t,A,ht,rfl,nd,sub,m,u⟩ := h
  have le : A.length ≤ n := by
    have w := (front_perm nd List.nodup_range sub).length_eq
    rw [front,List.length_append,List.length_range] at w
    omega
  have init := guessesComplete (D:=D) (k:=k) (t:=t) (s:=0) nd sub (by
    intro i j a b ne
    rw [Nat.zero_add,Nat.zero_add,← eq i j a b ne,u.edges i j (by omega) (by omega) ne]
    rw [slots,read_front a,read_front b])
  refine ⟨_,List.mem_flatMap.mpr ⟨t,by simpa using ht,List.mem_map.mpr
    ⟨A,List.mem_filter.mpr ⟨init,retained hl ht m⟩,rfl⟩⟩,?_⟩
  exact chartTrue u.edges

def high (K H : Grid) (f : Nat → Nat) (s n k d : Nat) :=
  overlays K f s (forms (predicted H s) n k d)

theorem highSound (g : OK 59 F) (fit : Fits 59 F (colors K))
    (e : Agrees (part (pull F (complete f)) s) (predicted H s) d)
    (hl : n=15 ∨ n=16) (h : SortedChart (part (pull F (complete f)) s) n d k) :
    HasGrid F (high K H f s n k d) :=
  hasOverlay g fit (formsComplete e hl h)

end Schur.Join.Source
