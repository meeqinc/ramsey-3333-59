import ContactAtlas

/-! Count only the actual retained entries. No assumption of optimality
of the choices of words and simultaneous chart changes is needed. -/
namespace Schur.Join.Contact

def number (e : Nat) :=
  ((List.range 651).map fun y =>
    ((List.range (baseCount y)).filter (retained e y)).length).sum

theorem lengthAt (e : Nat) : (finalAt e).length = number e := by
  simp only [finalAt,atY,number,List.length_flatMap,List.length_map]

set_option maxRecDepth 48000
set_option maxHeartbeats 60000000
theorem num0 : number 0 = 4757 := by decide +kernel
theorem num1 : number 1 = 22371 := by decide +kernel
theorem num2 : number 2 = 22371 := by decide +kernel
theorem num3 : number 3 = 44035 := by decide +kernel
theorem num5 : number 5 = 22371 := by decide +kernel

theorem total : placements.length = 115905 := by
  simp only [placements,List.length_flatMap,indices,List.map_cons,List.map_nil,lengthAt,
    num0,num1,num2,num3,num5]
  decide
end Schur.Join.Contact
