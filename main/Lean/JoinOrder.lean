import JoinWalk

/-! Proposed orders for the two intersections at every sending
vertex in either chart. Checked by the kernel in JoinShape. -/
namespace Schur.Join.Walk
open Sixteen

def ordered (t n j r : Nat) :=
  let z := if n = 15 then
    if t = U then
       if j = 0 then 0xd573ce481bd5920c1a38b7547c6436da32ae92109518aec600da099eb800c7087bd6054321 else 0xabc940ba560e7168de723ed100e5020b1045cb304dc20d4971e568304a72b3961c5a8297a86
    else
       if j = 0 then 0xd573ce481bd9320c15a7b8436c754a5d629ea21081939eb800d90aaec600c7087bd6054321 else 0xabc940b5960e7168de720e5023ed100b1045bc304dc20d4a71e586304972ba361c958297a86
  else
    if t = U then
       if j = 0 then 0xbe462fd573ce481bd592cf3a18b7547c6436da32ae9218f951aec60adf909eb808fc707bd6054321 else 0x9cd83abc94abf657ef618de723ed105ef204fb105cb304dc20d4971e5683f4a72b3961c5a8297a86
    else
       if j = 0 then 0xbe462fd573ce481bd932cfa517b8436c754a5d629ea2193f819eb80afd90aec608fc707bd6054321 else 0xcd8a3abc94bf6957ef618de725ef203ed104fb105bc304dc20d4a71e5863f4972ba361c958297a86
  z >>> (20*r)

end Schur.Join.Walk
