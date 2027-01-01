import SourceFixed

/-! An input may number vertices differently from the representatives.
For instance the root of a chart and the ordering of the overlap may
change when a listed automorphism is used. The only required property
of the supplied renaming is injectivity into the board. -/
namespace Schur.Join.Source
open Board Encoding Encoding.Augmented Fourteen
variable {m : Tables} {u v f g : Nat → Nat} {nz nw a : Nat}
  {M : Mat} {B : List Choice} {more : Edges → Prop}

def permOK (f : Nat → Nat) : Bool :=
  (List.range 59).all (fun x => decide (f x < 59)) &&
    decide (((List.range 59).map f).Nodup)

theorem permProof (p : permOK f = true) : Emb 59 f := by
  obtain ⟨bound,nd⟩ := Bool.and_eq_true_iff.mp p
  have h := of_decide_eq_true nd
  unfold List.Nodup at h
  rw [List.pairwise_map,List.pairwise_iff_getElem] at h
  simp only [List.length_range,List.getElem_range] at h
  refine ⟨fun i hi => of_decide_eq_true (List.all_eq_true.mp bound i (List.mem_range.mpr hi)),?_⟩
  intro i j a b ne
  rcases Nat.lt_or_gt_of_ne ne with k|k
  · exact h i j a b k
  exact Ne.symm (h j i b a k)

theorem changeNames (e : Emb 59 f) (t : Blocks m u v nz nw f more) :
    Blocks m u v nz nw g more := by
  intro F _ E p q
  exact contradict p q e t

def checkFixed (m : Tables) (u v f : Nat → Nat) (a : Nat) (M : Mat) (B : List Choice) :=
  permOK f && decide (a<5) && fixedCheck m u v f a M B

theorem checkedFixed (t : checkFixed m u v f a M B = true) (pr : Refuted M B) :
    a<5 ∧ Fixed m u v g a := by
  obtain ⟨h,d⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨p,k⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true k,changeNames (permProof p) (fixedSound d pr)⟩

def CertifiedFixed (m : Tables) (u v : Nat → Nat) : Prop :=
  ∃ f a M B, checkFixed m u v f a M B = true ∧ Refuted M B

def CheckedSolo : Prop :=
  ∀ e y a, (e,y,a) ∈ Contact.placements →
    CertifiedFixed (contactSheet e y) (contactX e) (contactY y a)

open Orbit in
def CheckedFour : Prop :=
  ∀ e a d, (e,a,d) ∈ finalCases 4 →
    let m := decode e
    CertifiedFixed m (flatX m a) (flatY m d)

theorem soloProof (p : CheckedSolo) : SoloInputs := by
  intro e y a h
  obtain ⟨f,z,M,B,w,pr⟩ := p _ _ _ h
  have sol := checkedFixed (g:=shuffle 17 14 id) w pr
  exact ⟨id,⟨fun _ t => t,fun _ _ _ _ ne => ne⟩,z,sol⟩

theorem fourProof (p : CheckedFour) : FourInputs := by
  intro e a d h
  obtain ⟨f,z,M,B,w,pr⟩ := p _ _ _ h
  have sol := checkedFixed (g:=id) w pr
  exact ⟨z,sol.1,id,.inl rfl,sol.2⟩

end Schur.Join.Source
