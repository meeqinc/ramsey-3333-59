import JoinTiles
namespace Schur.Join.Orbit
open Sixteen
variable {G : F59} {s c r i j k e b a d : Nat} {q : Route}

theorem follow (bb : b=4 ∨ b=5) (eok : e ∈ kept b) (p : Pair G s c r i j k (decode e) a d)
    (valid : routeOK (decode e) q) :
    Pair G s c r i j k (decode e) (q.ix a d) (q.iy a d) ∨
    Pair G s c r j i k (decode e) (q.ix a d) (q.iy a d) := by
  let m := decode e
  obtain ⟨_,_,tx,ty,_⟩ := which.mp (kept_ok bb eok)
  obtain ⟨f,g,w,h,u,v⟩ := p.charts
  obtain ⟨hx,side⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨tz,root⟩ := Bool.and_eq_true_iff.mp hx
  have cp := checkMap_ok tz
  have rt : (w ∘ slot q.z) m.root = r := (congrArg w (eq_of_beq root)).trans h.atRoot
  cases z : q.flip with
  | false =>
    rw [z] at cp side
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp side
    obtain ⟨x1,x,ax,mx⟩ := across_ok (s:=sx m) (d:=sx m) tx p.x u left
    obtain ⟨y1,y,ay,my⟩ := across_ok (s:=sy m) (d:=sy m) ty p.y v right
    simp only [Route.ix,Route.iy,z,Bool.false_eq_true,ite_false]
    exact Or.inl ⟨x1,y1,f ∘ x,g ∘ y,w ∘ slot q.z,⟨h.colors,h.sv,h.rv,h.shapes,h.sizes,
      ax.ordinary h.rows,ay.ordinary h.columns,cp.ordinary h.mark,h.root,rt⟩,mx,my⟩
  | true =>
    rw [z] at cp side
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp side
    obtain ⟨x1,x,ax,mx⟩ := across_ok (s:=sy m) (d:=sx m) ty p.y v left
    obtain ⟨y1,y,ay,my⟩ := across_ok (s:=sx m) (d:=sy m) tx p.x u right
    simp only [Route.ix,Route.iy,z,ite_true]
    have size : G.d r j = m.nx ∧ G.d r i = m.ny ∧ G.d s c = m.nt :=
      ⟨h.sizes.2.1,h.sizes.1,h.sizes.2.2⟩
    exact Or.inr ⟨x1,y1,g ∘ x,f ∘ y,w ∘ slot q.z,
      ⟨h.colors.rotate.flipLast,h.sv,h.rv,h.shapes,size,
      ax.ordinary h.columns,ay.ordinary h.rows,
      cp.placed h.mark (exchangeNames h.colors.ij),h.root,rt⟩,mx,my⟩

theorem selectedAt (bb : b=4 ∨ b=5) (eok : e ∈ kept b) (passed : tile e)
    (p : Pair G s c r i j k (decode e) a d) :
    ∃ l h, (e,l,h) ∈ finalCases b ∧
      (Pair G s c r i j k (decode e) l h ∨ Pair G s c r j i k (decode e) l h) := by
  have inside {l h} (x : l < xlen (decode e)) (y : h < ylen (decode e)) (v : retained e l h) :
      (e,l,h) ∈ finalCases b := List.mem_flatMap.mpr ⟨e,eok,casesAt_mem x y v⟩
  rcases moveOrKeep passed p.x p.y with h|⟨q,ok,go⟩
  · exact ⟨a,d,inside p.x p.y h,Or.inl p⟩
  rcases follow bb eok p ok with h|h
  · exact ⟨_,_,inside h.x h.y go,Or.inl h⟩
  exact ⟨_,_,inside h.x h.y go,Or.inr h⟩
end Schur.Join.Orbit
