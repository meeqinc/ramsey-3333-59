import SourceFacts

/-! Read the two exact stars and the three charts in their internal
numbering, then apply the permutation into the SAT instance. -/
namespace Schur.Join.Source
open Board Sixteen Encoding
variable {E F : Edges} {m : Tables} {u v f : Nat → Nat} {nz nw : Nat}

def chart (n : Nat) (idx : Nat → Nat) (hue : Nat → Nat → Nat) : List Cell :=
  (List.range n).flatMap fun a => (List.range a).map fun b =>
    eqCell (idx a) (idx b) (hue a b)

theorem chartTrue {n} {idx : Nat → Nat} {hue}
    (h : ∀ a b, a<n → b<n → a ≠ b → E (idx a) (idx b) = hue a b) :
    TrueOf (chart n idx hue) E := by
  intro z hz
  obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  exact eq_iff.mpr (h a b (List.mem_range.mp ha)
    (Nat.lt_trans (List.mem_range.mp hb) (List.mem_range.mp ha))
    (Ne.symm (Nat.ne_of_lt (List.mem_range.mp hb))))

def fixedCharts (m : Tables) (u v : Nat → Nat) (nz : Nat) :=
  chart m.nx (fun a => 1+a) (fun a b => skip 0 (paint m.X a b)) ++
  chart m.ny (fun a => 1+m.nx+a) (fun a b => skip 1 (paint m.Y a b)) ++
  chart m.nt (link m u v nz) (fun a b => skip 2 (paint m.T a b))

def firstEdges (m : Tables) (nz : Nat) :=
  ((List.range 59).erase 0).map fun a => eqCell 0 a (side m nz a)

def exactSender (m : Tables) (u v : Nat → Nat) (nz : Nat) : List Cell :=
  let images := (List.range m.nt).map (link m u v nz)
  ((List.range 59).erase (firstZ m)).map fun a =>
    ⟨firstZ m,a,if a ∈ images then [2] else [0,1,3]⟩

def clues (m : Tables) (u v : Nat → Nat) (nz : Nat) :=
  firstEdges m nz ++ exactSender m u v nz ++ fixedCharts m u v nz

theorem cluesTrue (p : View E m u v nz nw) : TrueOf (clues m u v nz) E := by
  refine both.mpr ⟨both.mpr ⟨?_,?_⟩,both.mpr ⟨both.mpr ⟨chartTrue p.rows,chartTrue p.columns⟩,
    chartTrue p.sender⟩⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact eq_iff.mpr (p.first a (List.mem_range.mp (List.mem_of_mem_erase ha))
      (fun e => List.nodup_range.not_mem_erase (e ▸ ha)))
  intro z hz
  unfold exactSender at hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have mem := List.mem_of_mem_erase ha
  have ne : a ≠ firstZ m := fun e => List.nodup_range.not_mem_erase (e ▸ ha)
  have yes : E (firstZ m) a = 2 ↔ a ∈ (List.range m.nt).map (link m u v nz) := by
    rw [p.exactT a (List.mem_range.mp mem) ne]
    simp
  simp only [Cell.TrueOf]
  split
  · simp [yes.mpr (by assumption)]
  · rename_i h
    have low := p.caps
    have eq := p.total
    unfold firstW at eq
    have col := List.mem_range.mp (p.good.uses (firstZ m) (List.mem_range.mpr (by omega))
      a mem (Ne.symm ne))
    have := mt yes.mp h
    simp
    omega

def base (m : Tables) (u v : Nat → Nat) (nz : Nat) (f : Nat → Nat) : Grid :=
  add freeGrid (translated (complete f) (clues m u v nz))

theorem fitsBase (g : OK 59 F) (p : View (pull F (complete f)) m u v nz nw) :
    Fits 59 F (colors (base m u v nz f)) :=
  writes g (blank g) (changes (cluesTrue p))

end Schur.Join.Source
