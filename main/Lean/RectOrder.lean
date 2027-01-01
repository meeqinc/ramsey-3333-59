import RectLabels

/-! The two ways of breaking ties under the stabilizer of row zero.
The second site can be chosen separately for each row chart. -/
namespace Schur.Join.Rect.Reorder
open Board Sixteen Fourteen Profile Pentagon
variable {F : Edges} {w : Flag} {t u a b : Nat} {f g : Nat → Nat} {r : Ranking}
  {strong : Bool}

def Orbit (t i j : Nat) := ∃ f, Auto 16 t f ∧ f 0 = 0 ∧ f i = j

def Second (r : Ranking) (t i : Nat) (F : Edges) (w : Flag) :=
  ∀ j, Orbit t i j → w j → w i ∧ atSite r F i ≤ atSite r F j

theorem bySite (hi : a<16) (d : Next (fun k => k a) (fun E => atSite r E a) t F w) :
    Second r t a F w := by
  rintro j ⟨f,p,z,rfl⟩ k
  have s := d f p z k
  simpa only [atSite,wordAt hi] using s

def useStar (strong : Bool) (F : Edges) : Bool :=
  rowCount F 0 == 4 || (strong && weight F 0 == 4)

def nth (v : List Nat) (i : Nat) := v[i]?.getD 0

def byStar (strong : Bool) (t a : Nat) (r : Ranking) (F : Edges) (i : Nat) :=
  if useStar strong F then nth (labels F t 0) i else atSite r F a

theorem unchanged (p : Auto 16 t f) (fix : f 0 = 0) :
    useStar strong (moved F 16 f id) = useStar strong F := by
  unfold useStar rowCount weight
  rw [rowSum p.points (stay 14 0).points (by decide),rowSum p.points (stay 14 0).points (by decide),fix]

def LeastLabels (t : Nat) (F : Edges) :=
  ∀ f, Auto 16 t f → f 0 = 0 →
    Before 5 (nth (labels F t 0))
      (nth (observed F ((wheel t 0 1).map (row ∘ f)) (supportOnes F 0)))

theorem starTie (x : t=U ∨ t=T) (h : Tie t 5 (byStar strong t a r) F)
    (s : useStar strong F = true) : LeastLabels t F := by
  intro f p z
  have m := h f p z
  simpa only [Before,Initial,byStar,unchanged p z,s,ite_true,relabel x z] using m

theorem rowTie (ha : a<16) (h : Tie t 5 (byStar strong t a r) F)
    (s : useStar strong F = false) : Second r t a F (fun _ => True) := by
  rintro j ⟨f,p,z,rfl⟩ _
  have m := h f p z 0 (by decide) (fun _ e => (Nat.not_lt_zero _ e).elim)
  exact ⟨trivial,by simpa only [byStar,unchanged p z,s,Bool.false_eq_true,ite_false,atSite,wordAt ha] using m⟩

def FamilyFor (strong : Bool) := if strong then Cost else Basic

theorem adaptive (s : Bool) : Stable (FamilyFor s) := by
  cases s
  · exact basic
  exact cost

theorem validWeights (p : FamilyFor strong F w) : Weights F := by
  cases strong
  · exact (show Basic F w from p).1
  exact toWeights p

theorem chooseFamily (s : Bool) (p : Weights F) : ∃ w, FamilyFor s F w := by
  cases s
  · exact fromBasic p
  exact fromCost p

theorem firstHigh (p : FamilyFor strong F w) (z : First r u F w)
    (h : useStar strong F = true) : Big F 31 (row 0) 1 := by
  have h0 : 0<16 := by decide
  cases strong
  · obtain ⟨⟨l,q,v,_,_,_⟩,_⟩ := (show Basic F w from p)
    simp [useStar] at h
    rcases v 0 h0 with ⟨_,b⟩|⟨_,e⟩
    · exact b
    omega
  obtain ⟨_,l,q,v,_,_,b⟩ := (show Cost F w from p)
  have := (b _ h0).mp z.here
  simp [useStar] at h
  rcases v 0 h0 with ⟨_,d⟩|⟨d,e⟩
  · exact d
  omega

end Schur.Join.Rect.Reorder
