import LiveMarks

/-! Positive references only. A missing, deleted or otherwise empty
clause cannot be used as a hint. The proof of each addition stops at
the first contradiction. -/
namespace Schur.Live
abbrev Store := Array Row
def Active (b : Store) (f : Model) :=
  ∀ q ∈ b, q.isEmpty = false → Holds f q

inductive Cursor where
  | bad
  | more (a : Marks)
  | done (a : Marks)

def Verified (e : Nat) (h : Prop) (f : Model) : Cursor → Prop
  | .bad => True
  | .more a => Safe e a h f
  | .done a => Clean e a ∧ ¬h

@[inline] def useRow (e : Nat) (a : Marks) (q : Row) : Cursor :=
  if q.isEmpty then .bad else
  let u := scan e a q
  if u == 0 then .done a
  else if u == 1 then .bad
  else .more (mark e a (flip (u-2)))

@[inline] def hint (b : Store) (e : Nat) (s : Cursor) (i : Nat) : Cursor :=
  match s with
  | .more a => useRow e a (b[i]?.getD #[])
  | _ => s

def replay (b : Store) (a : Marks) (c ids : Row) : Cursor :=
  ids.foldl (hint b b.size) (.more (deny b.size a c))

variable {a : Marks} {b : Store} {e i : Nat} {f : Model} {h : Prop}
  {c q ids : Row} {s : Cursor}

theorem row_sound (p : Safe e a h f) (live : q.isEmpty = false → Holds f q) :
    Verified e h f (useRow e a q) := by
  unfold useRow
  split
  · exact True.intro
  rename_i hn
  obtain ⟨l,m,v⟩ := live (Bool.eq_false_iff.mpr hn)
  have tr := fun t => scan_lit p t m v
  dsimp only
  split
  · rename_i u
    refine ⟨p.bound,fun t => ?_⟩
    have := tr t
    have := beq_iff_eq.mp u
    omega
  split
  · exact True.intro
  rename_i un
  apply p.put
  intro t
  have w : scan e a q ≠ 1 := fun eq => un (beq_iff_eq.mpr eq)
  rw [(tr t).resolve_right w,Nat.add_sub_cancel]
  exact opposite v

theorem hint_sound (db : Active b f) (p : Verified e h f s) :
    Verified e h f (hint b e s i) := by
  cases s with
  | bad | done => exact p
  | more a =>
    apply row_sound p
    cases eq : b[i]? with
    | none => simp
    | some q => exact db q (Array.mem_iff_getElem?.mpr ⟨i,eq⟩)

theorem replay_sound (db : Active b f) (p : Old b.size a) :
    Verified b.size (¬Holds f c) f (replay b a c ids) := by
  apply Array.foldl_induction (as:=ids) (init:=Cursor.more (deny b.size a c)) (f:=hint b b.size)
    (fun _ s => Verified b.size (¬Holds f c) f s) (denied p)
  exact fun _ _ t => hint_sound db t

theorem learned (db : Active b f) (p : Old b.size a) {next : Marks}
    (q : replay b a c ids = .done next) : Clean b.size next ∧ Holds f c := by
  have e := replay_sound (c:=c) (ids:=ids) db p
  rw [q] at e
  exact ⟨e.1, Classical.byContradiction e.2⟩

end Schur.Live
