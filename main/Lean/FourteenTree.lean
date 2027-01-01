import FourteenOrder

/-! Proof trees for three-colour fourteen-vertex classification. Only
suggested decisions, permutations and final table indices are data.
Each edge and every missing alternative are verified in the kernel. -/
namespace Schur.Fourteen
open Sixteen

variable {T : Nat → Nat} {s a b c p : Nat} {C : Edges} {seed order jobs : List Nat}

def matchPair (s p t a b : Nat) :=
  let v := seen s (slot p a) (slot p b)
  v < 3 && paint t a b == label p v

def leaf (T : Nat → Nat) (s p i : Nat) := i < 115 && perm p &&
  decide (∀ a b : Fin 14, a ≠ b → matchPair s p (T i) a.val b.val = true)

theorem leaf_ok {i : Nat} (h : Known C s) (ok : leaf T s p i) : Fits T C := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨f,g⟩ := perm_ok ok.1.2
  refine ⟨i,ok.1.1,_,_,f,g,?_⟩
  intro a b ha hb ne
  have e := ok.2 ⟨a,ha⟩ ⟨b,hb⟩ (fun eq => ne (congrArg Fin.val eq))
  simp only [matchPair,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  exact e.2.trans (congrArg _ (h.seen_eq (f.lt _ ha) (f.lt _ hb) e.1).2.symm)

def force (s a b c : Nat) := edge a b &&
  (c == 0 || blocked s a b 0) && (c == 1 || blocked s a b 1) && (c == 2 || blocked s a b 2)

theorem force_ok (v : Valid C) (h : Known C s) (e : force s a b c) : Known C (put s a b c) := by
  simp only [force,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨q,x⟩,y⟩,z⟩ := e
  apply h.more v q
  have d := colour v q
  have t : C a b = 0 ∨ C a b = 1 ∨ C a b = 2 := by omega
  rcases t with t|t|t
  · exact t.trans (x.resolve_right (by simp [h.unblocked v q t])).symm
  · exact t.trans (y.resolve_right (by simp [h.unblocked v q t])).symm
  · exact t.trans (z.resolve_right (by simp [h.unblocked v q t])).symm

def trail (finish : Nat → Nat → Bool) (s w : Nat) : Nat → Bool
  | 0 => finish s w
  | n+1 =>
    let a := w / 64 % 16
    let b := w / 4 % 16
    let c := w % 4
    force s a b c && trail finish (put s a b c) (w / 1024) n

theorem trail_ok {f : Nat → Nat → Bool} (v : Valid C)
    (finish : ∀ t u, Known C t → f t u → Fits T C)
    (w n : Nat) (h : Known C s) (e : trail f s w n) : Fits T C := by
  induction n generalizing s w with
  | zero => exact finish _ _ h e
  | succ n ih =>
    simp only [trail,Bool.and_eq_true] at e
    exact ih _ (force_ok v h e.1) e.2

inductive Tree
  | mute
  | node (w : Nat) (l m r : Tree)
  | same (w : Nat)
  | chart (w : Nat)
  | pass (w : Nat)

open Tree
def check (T : Nat → Nat) (seed order jobs : List Nat) : Tree → Nat → Bool
  | mute,_ => false
  | pass w,s => trail (fun t _ => jobs.contains t) s (w/128) (w%128)
  | same w,s => trail (prunes seed order) s (w/128) (w%128)
  | chart w,s => trail (fun t u => leaf T t (u/128) (u%128)) s (w/128) (w%128)
  | node w l m r,s =>
    trail (fun t u =>
      let x := u/16
      let y := u%16
      edge x y &&
        (blocked t x y 0 || check T seed order jobs l (put t x y 0)) &&
        (blocked t x y 1 || check T seed order jobs m (put t x y 1)) &&
        (blocked t x y 2 || check T seed order jobs r (put t x y 2))) s (w/128) (w%128)

def Ready (T : Nat → Nat) (seed order jobs : List Nat) : Prop :=
  ∀ x ∈ jobs, Proves T (mask seed) order x

theorem nilReady : Ready T seed order [] := by simp [Ready]
theorem addReady (a : Proves T (mask seed) order s) (b : Ready T seed order jobs) :
    Ready T seed order (s::jobs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|k
  · exact a
  exact b x k
theorem sub {s : Nat} (a : ExtendsToTable T s) : Proves T (mask seed) order s :=
  fun C v _ _ h => a C v h

theorem sound (t : Tree) (next : Ready T seed order jobs)
    (e : check T seed order jobs t s) : Proves T (mask seed) order s := by
  intro C v h m k
  induction t generalizing s with
  | mute => simp [check] at e
  | pass w =>
    simp only [check] at e
    refine trail_ok v ?_ _ _ k e
    intro x _ hx ok
    exact next x (by simpa using ok) C v h m hx
  | same w =>
    simp only [check] at e
    refine trail_ok v ?_ _ _ k e
    exact fun _ _ hx u => False.elim (no_prune v h m hx u)
  | chart w =>
    simp only [check] at e
    refine trail_ok v ?_ _ _ k e
    exact fun _ _ hx u => leaf_ok hx u
  | node w l middle r il im ir =>
    simp only [check] at e
    refine trail_ok v ?_ _ _ k e
    intro x u hx ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨q,i⟩,j⟩,z⟩ := ok
    have d := colour v q
    have t : C (u/16) (u%16) = 0 ∨ C (u/16) (u%16) = 1 ∨ C (u/16) (u%16) = 2 := by omega
    rcases t with t|t|t
    · exact il (by simpa [hx.unblocked v q t] using i) (hx.more v q t)
    · exact im (by simpa [hx.unblocked v q t] using j) (hx.more v q t)
    · exact ir (by simpa [hx.unblocked v q t] using z) (hx.more v q t)

end Schur.Fourteen
