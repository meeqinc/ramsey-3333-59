import ContactTrace

/-! The reductions inside one frame. These statements use an explicit
pass condition at the relevant Y, discharged by ContactPass. -/
namespace Schur.Join.Contact
open Sixteen Orbit
variable {G : F59} {s c r i j k e y a v : Nat}

theorem inResults (he : e ∈ indices) (hy : y < 651) (ha : a < baseCount y)
    (ok : retained e y a) : (e,y,a) ∈ placements :=
  List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr ⟨y,List.mem_range.mpr hy,
    List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr ha,ok⟩,rfl⟩⟩⟩

theorem Situated.change (h : Situated G s c r i j k e y (word y a))
    (he : e ∈ indices) (hy : y < 651) (ok : allAut y) (mv : checkMove e y a v) :
    ∃ b, (e,y,b) ∈ placements ∧ Situated G s c r i j k e y (word y b) := by
  obtain ⟨f,g,w,p,columns,ex,ey⟩ := h.charts
  simp only [checkMove,Bool.and_eq_true,decide_eq_true_eq] at mv
  obtain ⟨⟨⟨⟨hb,kept⟩,hp⟩,hj⟩,emb⟩ := mv
  rw [List.getElem?_eq_getElem hj,Option.getD_some] at emb
  have tested := List.all_eq_true.mp (List.all_eq_true.mp rootCert e he)
    (stabs e)[v >>> 16] (List.getElem_mem hj)
  simp only [rootOK,Bool.and_eq_true,beq_iff_eq] at tested
  obtain ⟨⟨⟨rt,emx⟩,cx⟩,ct⟩ := tested
  have u := project ex emx
  have d := project ey emb
  refine ⟨_,inResults he hy hb kept,⟨_,_,_,⟨p.colors,p.sv,p.rv,p.solo,p.full,p.ux,p.ut,
    (test_ok cx).ordinary p.rows,(test_ok ct).ordinary p.mark,?_⟩,
    (autMove ok hp).ordinary columns,u,d⟩⟩
  rw [Function.comp_apply,rt,p.root]

theorem Situated.select (h : Situated G s c r i j k e y (word y a))
    (he : e ∈ indices) (hy : y < 651) (ha : a < baseCount y) (passed : pass y) :
    ∃ b, (e,y,b) ∈ placements ∧ Situated G s c r i j k e y (word y b) := by
  obtain ⟨p,all⟩ := Bool.and_eq_true_iff.mp passed
  have op := List.all_eq_true.mp (List.all_eq_true.mp all e he) a (List.mem_range.mpr ha)
  rcases Bool.or_eq_true_iff.mp op with kept|mv
  · exact ⟨a,inResults he hy ha kept,h⟩
  exact h.change he hy (Bool.and_eq_true_iff.mp p).1 mv

theorem every (verified : ∀ y < 651, pass y) (cross : G.CrossAt 16 G.One) :
    ∃ s c r i j k e y a, (e,y,a) ∈ placements ∧ Situated G s c r i j k e y (word y a) := by
  obtain ⟨s,c,r,i,j,k,e,he,f,w,p,eq⟩ := fiveFrames cross
  obtain ⟨y,hy,W,inside,h⟩ := p.expand eq
  have check := verified y hy
  obtain ⟨a,ha,present⟩ := h.toBase check inside
  obtain ⟨b,hb,case⟩ := present.select he hy ha check
  exact ⟨s,c,r,i,j,k,e,y,b,hb,case⟩

def Absent : Prop :=
  ∀ e y a, (e,y,a) ∈ placements → ∀ G : F59, ∀ s c r i j k,
    ¬Situated G s c r i j k e y (word y a)
end Schur.Join.Contact
