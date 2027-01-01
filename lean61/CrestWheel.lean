import WingAlign

/-! Align two disjoint five-cycles on a common chart. The first rim
is numbered 1..5. On the second rim the order 6,8,10,7,9 follows
the colour-0 pentagon in either chart. -/
namespace Schur.Crest
open Wing Sixteen

def rimAt (second : Bool) (i : Nat) :=
  if second then 2*i%5 + 6 else i%5 + 1

def hook (second : Bool) (d i : Nat) := rimAt second (i-1+d)

def options (t x y : Nat) : List (Nat × Nat) :=
  if y=U then [(0,0)]
  else if t=U ∧ x=U then [(0,0)]
  else if t=U ∨ x=U then [(0,0),(0,1),(0,2)]
  else [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),
        (2,0),(2,1),(2,2),(2,3),(2,4)]

def positioned (s : Bool) (w : List Nat) (a d b : Nat) : Bool :=
  (List.range 5).all fun i =>
    rimAt s (w[slot b (i+1)]?.getD 0 - 1) == slot a (rimAt s (i+d))

def possible (t x y : Nat) (w v : List Nat) :=
  (motions t).any fun a => (options t x y).any fun h =>
    (motions x).any (positioned false w a h.1) &&
    (motions y).any (positioned true v a h.2)

def pairs := [(U,U),(U,T),(T,T)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem allPossible :
    (charts.all fun t => pairs.all fun xy =>
      wheels.all fun w => wheels.all (possible t xy.1 xy.2 w)) = true := by
  decide +kernel

variable {s : Bool} {w v : List Nat} {a b d t x y : Nat}

theorem agree (h : positioned s w a d b = true) (i : Nat) (l : 1≤i) (u : i≤5) :
    rimAt s (w[slot b i]?.getD 0 - 1) = slot a (hook s d i) := by
  have p := List.all_eq_true.mp h (i-1) (List.mem_range.mpr (by omega))
  simpa only [show i-1+1=i by omega,beq_iff_eq,hook] using p

theorem orient (ht : t ∈ charts) (xy : (x,y) ∈ pairs)
    (hw : w ∈ wheels) (hv : v ∈ wheels) :
    ∃ a ∈ motions t, ∃ b ∈ motions x, ∃ c ∈ motions y, ∃ p q,
      (p,q) ∈ options t x y ∧
      positioned false w a p b = true ∧ positioned true v a q c = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp allPossible t ht) _ xy) w hw) v hv
  obtain ⟨a,ha,j⟩ := List.any_eq_true.mp h
  obtain ⟨⟨p,q⟩,r,s⟩ := List.any_eq_true.mp j
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp s
  obtain ⟨b,hb,u⟩ := List.any_eq_true.mp h₁
  obtain ⟨c,hc,v⟩ := List.any_eq_true.mp h₂
  exact ⟨a,ha,b,hb,c,hc,p,q,r,u,v⟩

end Schur.Crest
