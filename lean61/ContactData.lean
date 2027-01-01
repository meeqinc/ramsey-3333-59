import ContactStart

/-! Proposed transformations, always mapping new slots to old slots.
The choices are checked without trusting the generator. -/
namespace Schur.Join.Contact
open Sixteen

def indices : List Nat := [0,1,2,3,5]
def fx (e : Nat) := if e=0 || e=2 then U else T
def ft (e : Nat) := if e<2 then U else T
def origin (e : Nat) : List Nat :=
    if e=5 then [0,4,13,12,2] else [0,1,11,15,4]

def routes (x t : Nat) : List Nat :=
  if x=U && t=U then
    [0xfedcba9876543210fedcba98765432100,
     0xefbcd89a67234510fedcba98765432100,
     0xdefbc9a678345120fedcba98765432100,
     0xedcbf6a987154320fedcba98765432100,
     0xcdefba6789451230fedcba98765432100,
     0xdcbfe76a98215430fedcba98765432100,
     0xcbfed876a9321540fedcba98765432100,
     0xbcdef6789a512340fedcba98765432100,
     0xbfedc9876a432150fedcba98765432100,
     0xfbcde789a6123450fedcba98765432100]
  else if x=U && t=T then
    [0xfedcba9876543210fedcba98765432102,
     0xefbcd89a67234510fedcba98765432102,
     0xdefbc9a678345120fedcba98765432102,
     0xedcbf6a987154320fedcba98765432102,
     0xcdefba6789451230fedcba98765432102,
     0xdcbfe76a98215430fedcba98765432102,
     0xcbfed876a9321540fedcba98765432102,
     0xbcdef6789a512340fedcba98765432102,
     0xbfedc9876a432150fedcba98765432102,
     0xfbcde789a6123450fedcba98765432102]
  else if x=T && t=U then
    [0xfedcba9876543210fedcba98765432101,
     0xef4a3c89256db701defbc9a6783451201,
     0xdefbc9a678345120fedcba98765432101,
     0xed495b6a138fc702defbc9a6783451201,
     0x58a401f76e2bd93ccdefba67894512301,
     0x27a36b9f5c184edbcdef6789a5123401,
     0xdefbc9a678345120efbcd89a672345101,
     0xfedcba9876543210efbcd89a672345101,
     0x369402d78e1cfa5bcdefba67894512301,
     0x17958cad3b264efbcdef6789a5123401]
  else
    [0xfedcba9876543210fedcba98765432103,
     0xef4a3c89256db701defbc9a6783451203,
     0xdefbc9a678345120fedcba98765432103,
     0xed495b6a138fc702defbc9a6783451203,
     0xb98e0d17a4f326c5a7968dfceb241350b,
     0xd7f53bc94a80621e97a86fdbec142530b,
     0xfedcba9876543210fedcba98765432105,
     0xdefbc9a678345120fedcba98765432105,
     0xca6e0f2794d518b3a7968dfceb241350b,
     0xf7d35cba4960812e97a86fdbec142530b]
end Schur.Join.Contact
