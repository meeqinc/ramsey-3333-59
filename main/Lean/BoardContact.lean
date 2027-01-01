import BoardContactBounds
import ContactSelect

/-! Fix all chart and degree labels in the case with one full receiver
colour. The receiver's other three degrees are forced to be fourteen. -/
namespace Schur.Join.Board
open Contact Sixteen Fourteen
variable {G : F59} {s c r i j k a e y : Nat}

def contactSheet (e y : Nat) := sheets (fx e) (named y) (ft e)
def contactX (e : Nat) := decodeOn L (origin e)
def contactY (y a : Nat) := decodeOn D (word y a)

theorem contactRange (h : (e,y,a) ∈ placements) :
    e ∈ indices ∧ y < 651 ∧ a < baseCount y := by
  obtain ⟨u,hu,p⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,p⟩ := List.mem_flatMap.mp p
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp p
  change (u,v,w) = (e,y,a) at eq
  obtain ⟨rfl,rfl,rfl⟩ := (show u=e ∧ v=y ∧ w=a by simpa using eq)
  exact ⟨hu,List.mem_range.mp hv,List.mem_range.mp (List.mem_filter.mp hw).1⟩

theorem contactChart (inside : (e,y,a) ∈ placements)
    (sat : Situated G s c r i j k e y (word y a)) :
    G.d r c = 14 ∧ G.d r k = 14 ∧
    Realises G s c r i j k (contactSheet e y) (contactX e) (contactY y a) := by
  obtain ⟨he,hy,ha⟩ := contactRange inside
  obtain ⟨f,g,w,h,pl,x,z⟩ := sat.charts
  have col := h.colors
  have size := h.solo.2 j (List.mem_of_mem_erase col.jp) (Ne.symm col.ij)
  have p : Present G s c r i j k (contactSheet e y) f g w :=
    ⟨col,h.sv,h.rv,⟨.inr ⟨.inr rfl,h.ux⟩,.inl ⟨rfl,y,hy,rfl⟩,
      .inr ⟨.inr rfl,h.ut⟩⟩,⟨h.solo.1,size,h.full⟩,h.rows,pl,h.mark,by change 0 < 16; decide,h.root⟩
  refine ⟨h.solo.2 _ col.cp col.ci,
    h.solo.2 _ (List.mem_of_mem_erase col.kp) (Ne.symm col.ik),
    ofNames p ?_ (orderD h.ut).2 ?_ ?_ x z⟩
  · exact List.Perm.of_eq (leftList h.ut).1.symm
  · have all : indices.all fun t => valid 16 (origin t) := by decide +kernel
    exact List.all_eq_true.mp all _ he
  exact List.all_eq_true.mp (ContactBounds.total y (Nat.zero_le _) hy) _ (List.mem_range.mpr ha)

def Solo : Prop :=
  ∀ e y a, (e,y,a) ∈ placements →
    ∀ E, ¬View E (contactSheet e y) (contactX e) (contactY y a) 14 14

theorem solo (test : Solo) : Contact.Absent := by
  intro e y a h G s c r i j k q
  obtain ⟨l,r',p⟩ := contactChart h q
  obtain ⟨E,v⟩ := numbered p
  rw [l,r'] at v
  exact test e y a h E v

end Schur.Join.Board
