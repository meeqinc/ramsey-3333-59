import LayerWords

/-! A normal representative on a marked side. Each of the permitted
coordinate changes is checked directly. No transitivity, order of an
automorphism group or completeness of a list of changes is required. -/
namespace Schur.Join.Layer
open Sixteen F59 Orbit
variable {G : F59} {c i k r a m : Nat} {L : List Nat} {f : Nat → Nat}

def motions (a : Nat) : List Nat :=
  if a=U then
    [0xedcba9876543210,0xbcde789a6123450,0xe394ac8527bd601,0x493e58ca206db71,
     0xb3827d914aec605,0x283b19d7406cea5,0x4d8653c0bae9217,0x68d40c35b129ea7,
     0x2c9613d0e7b845a,0x69c20d31e548b7a]
  else [0xedcba9876543210,0x4d8635c0b9ea217]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem legal (ha : a=U ∨ a=T) : (motions a).all (fun z => checkMap a z false) := by
  rcases ha with rfl|rfl <;> decide +kernel

theorem allowed (ha : a=U ∨ a=T) (hm : m ∈ motions a) :
    Change 15 a 15 a (slot m) id :=
  checkMap_ok (flip:=false) (List.all_eq_true.mp (legal ha) m hm)

def mask (l : List Nat) := total l (fun x => 2^x)
def rank (a : Nat) (w : Tags) :=
  (typeBit a * 32768 + mask w.own)*32768 + mask w.away
def pull (m : Nat) (l : List Nat) :=
  (List.range 15).filter fun b => l.contains (slot m b)
def Tags.move (w : Tags) (m : Nat) : Tags := ⟨pull m w.own,pull m w.away⟩

def minimal (a : Nat) (w : Tags) :=
  (motions a).all fun m => decide (rank a w ≤ rank a (w.move m))
def catalogue (a : Nat) := (words a 15).filter (minimal a)

theorem newSlots (G : F59) (f : Nat → Nat) (i : Nat)
    (e : Fourteen.Emb 15 (slot m)) :
    slots G (f ∘ slot m) i 15 = pull m (slots G f i 15) := by
  unfold slots pull
  apply List.filter_congr
  intro b hb
  have lim := e.lt b (List.mem_range.mp hb)
  simp [lim]

theorem Frame.motion (p : Frame G c i k r a L f) (hm : m ∈ motions a) :
    Frame G c i k r a L (f ∘ slot m) ∧
    tags G (f ∘ slot m) c i 15 = (tags G f c i 15).move m := by
  have e := allowed p.chart hm
  exact ⟨⟨p.toBase,p.chart,p.keep,p.len,p.nd,p.sub,e.ordinary p.place⟩,
    by simp only [tags,Tags.move,newSlots G f _ e.points]⟩

theorem Frame.reduce (p : Frame G c i k r a L f) :
    ∃ g, Frame G c i k r a L g ∧ tags G g c i 15 ∈ catalogue a := by
  generalize hs : rank a (tags G f c i 15) = s
  induction s using Nat.strongRecOn generalizing f with
  | ind s ih =>
    by_cases z : ∀ m ∈ motions a,
        rank a (tags G f c i 15) ≤ rank a ((tags G f c i 15).move m)
    · refine ⟨f,p,List.mem_filter.mpr ⟨p.ordered (by decide),?_⟩⟩
      exact List.all_eq_true.mpr (fun m hm => decide_eq_true (z m hm))
    simp only [Classical.not_forall,Nat.not_le] at z
    obtain ⟨m,hm,h⟩ := z
    obtain ⟨q,t⟩ := p.motion hm
    rw [hs,←t] at h
    exact ih _ h q rfl

end Schur.Join.Layer
