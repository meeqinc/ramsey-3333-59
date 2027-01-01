import ContactData

/-! Candidate pentagons and certified changes of both sixteen-point
charts. The palette in each chart changes when j and k switch. -/
namespace Schur.Join.Contact
open Sixteen Fourteen Walk Orbit
variable {x t n a b c d e h : Nat}

def each (n : Nat) (f : Nat → List (List Nat)) := (List.range n).flatMap f

def cycles (x n a : Nat) :=
  each n fun b => if paint x a b == 0 then
    each n fun c => if paint x a c == 2 && paint x b c == 0 then
      each n fun d => if paint x a d == 2 && paint x b d == 2 && paint x c d == 0 then
        each n fun e => if last x 0 a b c d e then [[a,b,c,d,e]] else []
      else []
    else []
  else []

theorem insideN {f : Nat → List (List Nat)} {W : List Nat}
    (p : b < n) (q : W ∈ f b) : W ∈ each n f :=
  List.mem_flatMap.mpr ⟨b,List.mem_range.mpr p,q⟩

theorem takeCycle (hb : b < n) (hc : c < n) (hd : d < n) (he : e < n)
    (ok : word5 x 0 a b c d e) : [a,b,c,d,e] ∈ cycles x n a := by
  simp only [word5,word4,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨ab,ac⟩,bc⟩,ad⟩,bd⟩,cd⟩,endp⟩ := ok
  unfold cycles
  apply insideN hb
  simp only [ab,beq_self_eq_true,ite_true]
  apply insideN hc
  simp only [ac,bc,beq_self_eq_true,Bool.and_self,ite_true]
  apply insideN hd
  simp only [ad,bd,cd,beq_self_eq_true,Bool.and_self,ite_true]
  apply insideN he
  simp [endp]

def reverseX (i : Nat) := 2-i
def reverseT (i : Nat) := if i = 0 then 0 else 3-i

def test (x p : Nat) (π : Nat → Nat) : Bool :=
  permTest 16 (slot p) && decide (∀ a b : Fin 16, a.val ≠ b.val →
    π (paint x (slot p a.val) (slot p b.val)) = paint x a.val b.val)

theorem test_ok {π : Nat → Nat} (ok : test x h π) : Change 16 x 16 x (slot h) π := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨rfl,permTest_ok ok.1,fun i j hi hj ne => ok.2 ⟨i,hi⟩ ⟨j,hj⟩ ne⟩

def label (h : Nat) := h%8
def switch (h : Nat) := h.testBit 3
def px (h : Nat) := h >>> 68
def pt (h : Nat) := (h >>> 4) % 2^64

def valid (x t : Nat) (W : List Nat) (h : Nat) : Bool :=
  let m := label h
  decides m && fx m == x && ft m == t &&
  slot (pt h) 0 == 0 &&
  embeds L W (L.map (slot (pt h))) ((origin m).map (slot (px h))) &&
  test x (px h) (if switch h then reverseX else id) &&
  test t (pt h) (if switch h then reverseT else id)
where decides m := decide (m ∈ indices)

def good (x t : Nat) := (cycles x 16 0).all fun W => (routes x t).any (valid x t W)

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem ten (hx : x=U ∨ x=T) : (cycles x 16 0).length = 10 := by
  rcases hx with rfl|rfl <;> decide +kernel

theorem cert (hx : x=U ∨ x=T) (ht : t=U ∨ t=T) : good x t := by
  rcases hx with rfl|rfl <;> rcases ht with rfl|rfl <;> decide +kernel

theorem getMove {u : Nat → Nat} (hx : x=U ∨ x=T) (ht : t=U ∨ t=T)
    (bound : FixedOn L 16 u) (h : u 1 = 0) (ok : shape x 0 (L.map u)) :
    ∃ h, valid x t (L.map u) h := by
  have cw : L.map u ∈ cycles x 16 0 := by
    rw [← h]
    exact takeCycle (bound.1 2 (by decide)) (bound.1 3 (by decide))
      (bound.1 4 (by decide)) (bound.1 5 (by decide)) ok
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp (cert hx ht) _ cw)
  exact ⟨p,hp⟩
end Schur.Join.Contact
