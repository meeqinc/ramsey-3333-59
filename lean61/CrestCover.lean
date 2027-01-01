import CrestUUU00
import CrestUUT00
import CrestUTT00
import CrestUTT01
import CrestUTT02
import CrestTUU00
import CrestTUT00
import CrestTUT01
import CrestTUT02
import CrestTTT00
import CrestTTT01
import CrestTTT02
import CrestTTT10
import CrestTTT11
import CrestTTT12
import CrestTTT13
import CrestTTT14
import CrestTTT20
import CrestTTT21
import CrestTTT22
import CrestTTT23
import CrestTTT24
import CrestPlace

/-! The six ordered chart families have 1,1,3,1,3 and 13 representatives. -/
namespace Schur.Crest
open Wing Sixteen

theorem complete (u : Triple) (ok : Admitted u) : closed u := by
  rcases u with ⟨t,x,y,p,q⟩
  obtain ⟨m,b,r⟩ := ok
  change t∈charts at m
  change (x,y)∈pairs at b
  change (p,q)∈options t x y at r
  simp only [charts,List.mem_cons,List.not_mem_nil,or_false] at m
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at b
  rcases m with rfl|rfl <;> rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change (p,q) ∈ [(0,0)] at r
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
    rcases r with ⟨rfl,rfl⟩
    · exact doneUUU00
  · change (p,q) ∈ [(0,0)] at r
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
    rcases r with ⟨rfl,rfl⟩
    · exact doneUUT00
  · change (p,q) ∈ [(0,0),(0,1),(0,2)] at r
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact doneUTT00
    · exact doneUTT01
    · exact doneUTT02
  · change (p,q) ∈ [(0,0)] at r
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
    rcases r with ⟨rfl,rfl⟩
    · exact doneTUU00
  · change (p,q) ∈ [(0,0),(0,1),(0,2)] at r
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact doneTUT00
    · exact doneTUT01
    · exact doneTUT02
  · change (p,q) ∈ [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4)] at r
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact doneTTT00
    · exact doneTTT01
    · exact doneTTT02
    · exact doneTTT10
    · exact doneTTT11
    · exact doneTTT12
    · exact doneTTT13
    · exact doneTTT14
    · exact doneTTT20
    · exact doneTTT21
    · exact doneTTT22
    · exact doneTTT23
    · exact doneTTT24
end Schur.Crest
