import AxisMarks
import AxisRule
import SpanShort
import SpanFull

/-! Transport the exception attached to a pentagon in a real neighbourhood
to a chart. When the chart uses a placeholder, only live tests are needed. -/
namespace Schur.Axis
open Wing Span PentStar DoubleHit
variable {E F : Edges} {V A : List Nat} {z r a i m : Nat}
  {q : Window} {w : Nat → Nat} {D : Nat → Prop} {s : Bool}

set_option maxHeartbeats 600000 in
theorem direction (g : Good E V colours) (chart : Good F A (colours.erase (omitColour s)))
    (tile : Tile F A s (q.chart s) (fun b => w (q.vertex s b)))
    (av : A ⊆ V) (len : A.length=16) (ha : a<16) (hi : i<3)
    (perm : ((q.five s a i).map w).Perm (hit F (useColour s i) (w (q.vertex s a)) A))
    (out : ∀ y, outer s y → w y ∉ A)
    (mem : ∀ y, outer s y → w y ∈ V)
    (same : ∀ y, outer s y → here m D (relevant q s a y i) →
      let x := w (q.vertex s a)
      let S := hit F (useColour s i) x A
      (∀ u ∈ S, F x u = E x u) ∧ (∀ u ∈ S, ∀ v ∈ S, F u v = E u v) ∧
      F x (w y) = E x (w y) ∧ ∀ u ∈ S, F (w y) u = E (w y) u) :
    ∃ R, Direction q m (onBoard F w) (enough E V w) D s a i R := by
  let x := w (q.vertex s a)
  let k := useColour s i
  let S := hit F k x A
  let B := nbr E V x k
  by_cases active : ∃ y, outer s y ∧ here m D (relevant q s a y i) ∧ 15 ≤ deg E V k x
  case neg =>
    refine ⟨fun _ => False,fun _ _ _ _ _ h => h.elim,?_⟩
    intro b c d y _ _ _ _ _ _ hy _ _ _ live high
    exact (active ⟨y,hy,live,high⟩).elim
  obtain ⟨y₀,hy₀,l₀,h⟩ := active
  obtain ⟨atX,inside,_,_⟩ := same y₀ hy₀ l₀
  have xa : x ∈ A := tile.member _ ha
  have xv := av xa
  have kp : k ∈ colours := List.mem_range.mpr (useSmall s hi)
  have size : 15 ≤ B.length := Nat.le_trans h (Nat.le_of_eq (degree_list g k x xv))
  have five : S.length=5 := hit_len.trans (Clebsch.regular chart (by cases s <;> decide)
    len xa (useMember s hi))
  have sub : S ⊆ B := by
    intro u hu
    obtain ⟨ua,ne,e⟩ := mem_hit.mp hu
    exact (nbr_mem g).mpr ⟨av ua,Ne.symm ne,(atX u hu).symm.trans e⟩
  have clean : TwoAcross.Clean E S (omitColour s) := by
    intro u hu v hv ne
    rw [←inside u hu v hv]
    exact cleanSide chart _ (mem_hit.mp hu).1 _ (mem_hit.mp hv).1 ne
  obtain ⟨R,law⟩ := large (g.neighbors xv k) (by rw [List.length_erase_of_mem kp];rfl)
    size (v:=x) (fun hx => ((nbr_mem g).mp hx).2.1 rfl)
    ((List.mem_erase_of_ne (useNe s hi)).mpr (by cases s <;> decide))
    (List.filter_sublist.nodup chart.vertices) sub clean five
  refine ⟨fun d => R (w (q.vertex s d)),?_,?_⟩
  · intro b c hb hc ne rb rc
    exact tile.inj b c hb hc ne (law.unique _ _ rb rc)
  intro b c d y hb hc hd bc bd cd hy b5 c5 d5 live _ e
  have sb : w (q.vertex s b) ∈ S := perm.mem_iff.mp (List.mem_map_of_mem b5)
  have sc : w (q.vertex s c) ∈ S := perm.mem_iff.mp (List.mem_map_of_mem c5)
  have sd : w (q.vertex s d) ∈ S := perm.mem_iff.mp (List.mem_map_of_mem d5)
  obtain ⟨_,_,xy,ys⟩ := same y hy live
  have yB : w y ∈ B := (nbr_mem g).mpr ⟨mem y hy,fun e => out y hy (e.symm ▸ xa),xy.symm.trans e⟩
  have ys' : w y ∉ S := fun e => out y hy (mem_hit.mp e).1
  unfold onBoard
  rw [ys _ sb,ys _ sc,ys _ sd,inside _ sb _ sd,inside _ sc _ sd,inside _ sb _ sc]
  exact law.test _ sb _ sc _ sd (tile.inj _ _ hb hc bc) (tile.inj _ _ hb hd bd)
    (tile.inj _ _ hc hd cd) _ yB ys'

theorem fullDirection (c : Canvas E V z r q w) (s : Bool) (ha : a<16) (hi : i<3) :
    ∃ R, Direction q 0 (onBoard E w) (enough E V w) (fun _ => False) s a i R := by
  apply direction c.good (c.good.neighbors (c.centreOf s) (omitColour s)) (c.line s)
    (vertices c.good _ _) (c.groupSize s) ha hi (c.fives s ha i)
    (fun _ hy => c.outside s hy) (fun _ hy => c.member (Nat.lt_succ_of_lt (outerSmall hy)))
  exact fun _ _ _ => ⟨fun _ _ => rfl,fun _ _ _ _ => rfl,rfl,fun _ _ => rfl⟩

theorem shortDirection (c : Frame E F V z r q w) (s : Bool) (ha : a<16) (hi : i<3) :
    ∃ R, Direction q 3 (onBoard F w) (enough E V w) (flag w z) s a i R := by
  have n : (side E V z r s).length=16 := by cases s;exact c.aLen;exact c.bLen
  apply direction c.good (c.small s) (c.line s) (c.inAmbient s) n ha hi (c.fives s ha i)
    (fun _ hy => c.outside s hy) (fun _ hy => c.member (outerSmall hy))
  intro y hy live
  obtain ⟨nx,ny,nu⟩ := c.safe s ha hy i live
  exact ⟨fun _ hu => c.same _ _ nx (nu _ hu),
    fun _ hu _ hv => c.same _ _ (nu _ hu) (nu _ hv),
    c.same _ _ nx ny,fun _ hu => c.same _ _ ny (nu _ hu)⟩

end Schur.Axis
