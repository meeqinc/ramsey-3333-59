import LayerBands

/-! The six products of bands with a total of at least thirteen.
The two same-band products use only one triangular half, including
the diagonal. The list is allowed to have duplicates. -/
namespace Schur.Join.Layer

abbrev Side := Nat × Tags
abbrev Test := Side × Side

def order (x y : Side) : Test :=
  if rank x.1 x.2 ≤ rank y.1 y.2 then (x,y) else (y,x)

def cross (u v : List Side) := u.flatMap fun x => v.map (order x)
def tri : List Side → List Test
  | [] => []
  | x::l => ((x::l).map (order x)) ++ tri l

theorem cross_size (u v : List Side) : (cross u v).length = u.length*v.length := by
  induction u with
  | nil => simp [cross]
  | cons a u ih =>
    change ((v.map (order a)) ++ cross u v).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem tri_size (u : List Side) : 2*(tri u).length = u.length*(u.length+1) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [tri,List.length_append,List.length_map,Nat.mul_add,ih,List.length_cons,
      Nat.succ_mul u.length (u.length+1+1),Nat.mul_add u.length (u.length+1)]
    omega

def tests : List Test :=
  cross (band 5) (band 8) ++ cross (band 6) (band 7) ++ cross (band 6) (band 8) ++
  tri (band 7) ++ cross (band 7) (band 8) ++ tri (band 8)

theorem count : tests.length = 14639 := by
  obtain ⟨a,b,c,d⟩ := amounts
  have u := tri_size (band 7)
  have v := tri_size (band 8)
  rw [c] at u
  rw [d] at v
  simp only [tests,List.length_append,cross_size,a,b,c,d]
  omega

def Seen (x y : Side) (L : List Test) : Prop := (x,y) ∈ L ∨ (y,x) ∈ L

theorem Seen.swap {x y L} (h : Seen x y L) : Seen y x L := h.symm

theorem ordered (x y : Side) {L} (mem : order x y ∈ L) : Seen x y L := by
  unfold order at mem
  split at mem
  · exact Or.inl mem
  exact Or.inr mem

theorem triangle {x y : Side} {u : List Side} (hx : x ∈ u) (hy : y ∈ u) :
    Seen x y (tri u) := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    rw [tri]
    rcases List.mem_cons.mp hx with rfl|ax
    · exact ordered _ _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,hy,rfl⟩)))
    rcases List.mem_cons.mp hy with rfl|ay
    · exact Seen.swap (ordered _ _ (List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ ax,rfl⟩))))
    exact (ih ax ay).imp (fun e => List.mem_append.mpr (Or.inr e))
      (fun e => List.mem_append.mpr (Or.inr e))

theorem rectangle {x y u v} (hx : x ∈ u) (hy : y ∈ v) : Seen x y (cross u v) :=
  ordered x y (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)

theorem sortedCases {x y : Side} {n m : Nat} (hx : x ∈ band n) (hy : y ∈ band m)
    (lower : 13 ≤ n+m) (lt : n ≤ m) (upper : m ≤ 8) : Seen x y tests := by
  have cases : (n=5 ∧ m=8) ∨ (n=6 ∧ m=7) ∨ (n=6 ∧ m=8) ∨
      (n=7 ∧ m=7) ∨ (n=7 ∧ m=8) ∨ (n=8 ∧ m=8) := by omega
  simp only [Seen,tests,List.mem_append]
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (rectangle hx hy).imp (fun h => (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) (fun h => (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
  · exact (rectangle hx hy).imp (fun h => (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))) (fun h => (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact (rectangle hx hy).imp (fun h => (Or.inl (Or.inl (Or.inl (Or.inr h))))) (fun h => (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact (triangle hx hy).imp (fun h => (Or.inl (Or.inl (Or.inr h)))) (fun h => (Or.inl (Or.inl (Or.inr h))))
  · exact (rectangle hx hy).imp (fun h => (Or.inl (Or.inr h))) (fun h => (Or.inl (Or.inr h)))
  · exact (triangle hx hy).imp (fun h => (Or.inr h)) (fun h => (Or.inr h))

theorem covers {a b : Nat} {w z : Tags} (h : belongs a w b z) :
    Seen (a,w) (b,z) tests := by
  have bounds := sizes h
  obtain ⟨ha,p,hb,q,n,_⟩ := h
  have left := inBand ha p rfl
  have right := inBand hb q rfl
  rcases Nat.le_total w.size z.size with l|l
  · exact sortedCases left right n l bounds.2.2.2
  exact (sortedCases right left (by omega) l bounds.2.1).swap

def ExcludeTests : Prop :=
  ∀ t ∈ tests, ∀ G : F59, ∀ c i k r L M f g,
    Frame G c i k r t.1.1 L f → tags G f c i 15 = t.1.2 →
    Frame G i c k r t.2.1 M g → tags G g i c 15 = t.2.2 → False

theorem excluded (h : ExcludeTests) : Excluded := by
  intro a w b z p G c i k r L M f g x u y v
  rcases covers p with q|q
  · exact h _ q G c i k r L M f g x u y v
  exact h _ q G i c k r M L g f y v x u

theorem finite : tests.length = 14639 ∧ (ExcludeTests → ∀ G : F59, ¬G.HeavyFork) :=
  ⟨count,fun h => gone (excluded h)⟩

end Schur.Join.Layer
