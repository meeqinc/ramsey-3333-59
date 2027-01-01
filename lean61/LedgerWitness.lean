import LedgerKeys

/-! A coordinate names an obligation, not the SAT file. Permutations
and anchors are supplied as witnesses. A single refuted input may
supply many different coordinates, each checked against its own grid. -/
namespace Schur.Join.Source.Ledger
open Board Encoding Encoding.Augmented

def admitAt (t e x y z a : Nat) (f : Nat → Nat) (M : Mat) (B : List Choice) : Bool :=
  match t with
  | 4 =>
    let m := Orbit.decode e
    checkFixed m (flatX m x) (flatY m y) f a M B
  | 5 =>
    let m := Orbit.decode e
    checkVar m (flatX m x) (flatY m y) z (59 - firstW m z) f M B
  | 6 =>
    let m := Marked.dest e
    checkVar m (markedX e) (markedY e) z (59 - firstW m z) f M B
  | 16 => checkFixed (contactSheet e x) (contactX e) (contactY x y) f a M B
  | _ => false

def admit (k : Key) (a : Nat) (f : Nat → Nat) (M : Mat) (B : List Choice) : Bool :=
  let (t,e,x,y,z) := k
  admitAt t e x y z a f M B

def Justified (k : Key) : Prop :=
  ∃ a f M B, admit k a f M B = true ∧ Refuted M B

def Covered (expected : List Key) : Prop :=
  ∃ actual, same actual expected = true ∧ ∀ k ∈ actual, Justified k

theorem Covered.atKey {L : List Key} (h : Covered L) {k : Key} (hk : k ∈ L) : Justified k := by
  obtain ⟨_,ok,all⟩ := h
  exact all k ((complete ok).subset hk)

theorem soloChecked (s : Covered solo) : CheckedSolo := by
  intro e x y h
  obtain ⟨a,f,M,B,r,j⟩ := s.atKey (needSolo h)
  exact ⟨f,a,M,B,r,j⟩

theorem fourChecked (s : Covered four) : CheckedFour := by
  intro e x y h
  obtain ⟨a,f,M,B,r,j⟩ := s.atKey (needFour h)
  exact ⟨f,a,M,B,r,j⟩

theorem fiveChecked (s : Covered five) : CheckedFive := by
  intro e x y h z w u l
  obtain ⟨_,f,M,B,r,j⟩ := s.atKey (needFive h l u)
  have eq : w = 59 - firstW (Orbit.decode e) z := by have := l.1;omega
  rw [eq]
  exact ⟨f,M,B,r,j⟩

theorem markedChecked {n : Nat} (s : Covered (marked n)) : CheckedMarked n := by
  intro e h z w u l
  obtain ⟨_,f,M,B,r,j⟩ := s.atKey (needMarked h l u)
  have eq : w = 59 - firstW (Marked.dest e) z := by have := l.1;omega
  rw [eq]
  exact ⟨f,M,B,r,j⟩

end Schur.Join.Source.Ledger
