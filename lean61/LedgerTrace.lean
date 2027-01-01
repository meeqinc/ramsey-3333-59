import LedgerWitness
import StrictRun

/-! One SAT input, its covered coordinates, and one proof stream.
Both permitted trace presentations use the *same* formula as the
coordinate check, including the choice variables and fuel. -/
namespace Schur.Join.Source.Ledger
open Encoding Encoding.Augmented

structure Coordinate where
  key : Key
  anchor : Nat
  labels : Array Nat

def Coordinate.ok (u : Coordinate) (M : Mat) (B : List Choice) : Bool :=
  admit u.key u.anchor (fun i => u.labels[i]?.getD 59) M B

inductive Trace where
  | blocks (v : List (Array Live.Action))
  | sparse (v : List Live.Action)

def Trace.verify (v : Trace) (M : Mat) (B : List Choice) (mode : Nat) : Bool :=
  match Live.build 59 (domains (reduce 59 5 M)) B mode with
  | none => false
  | some F =>
    match v with
    | .blocks t => Live.check F t 131072
    | .sparse t => Live.Strict.run 131072 (Live.Strict.lookup F) t

theorem Trace.sound {v : Trace} {M : Mat} {B : List Choice} {mode : Nat}
    (h : v.verify M B mode = true) : Refuted M B := by
  unfold verify at h
  split at h
  · contradiction
  · rename_i F ok
    cases v with
    | blocks t => exact Or.inr ⟨mode,5,131072,t,F,ok,h⟩
    | sparse t => exact Live.Strict.refuted ok h

structure Item where
  domains : Mat
  choices : List Choice
  mode : Nat
  rows : List Coordinate
  log : Trace

def Item.ok (a : Item) : Bool :=
  a.rows.all (fun u => u.ok a.domains a.choices) &&
    a.log.verify a.domains a.choices a.mode

def Item.keys (a : Item) : List Key := a.rows.map Coordinate.key

theorem Item.sound {a : Item} (p : a.ok = true) {k : Key} (h : k ∈ a.keys) : Justified k := by
  obtain ⟨rows,logs⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact ⟨u.anchor,fun i => u.labels[i]?.getD 59,a.domains,a.choices,
    List.all_eq_true.mp rows u hu,Trace.sound logs⟩

def verify (inputs : List Item) (wanted : List Key) : Bool :=
  same (inputs.flatMap Item.keys) wanted && inputs.all Item.ok

theorem sound {inputs : List Item} {wanted : List Key} (u : verify inputs wanted = true) :
    Covered wanted := by
  obtain ⟨s,h⟩ := Bool.and_eq_true_iff.mp u
  refine ⟨_,s,?_⟩
  intro k hk
  obtain ⟨a,ha,p⟩ := List.mem_flatMap.mp hk
  exact Item.sound (List.all_eq_true.mp h a ha) p

end Schur.Join.Source.Ledger
