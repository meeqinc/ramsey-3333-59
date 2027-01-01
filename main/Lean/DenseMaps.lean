import PentRows

/-! Candidate permutations. All facts about them are checked in DenseBasis. -/
namespace Schur.Join.Rect.Profile
open Sixteen

def roots (t : Nat) : List Nat :=
  if t=U then
    [0x04965e87d2f3a1cb,
     0x3e7abc42d059f816,
     0x3ef49ca258db7061,
     0x4056978e2d1a3fcb,
     0x493ef258ca706db1,
     0x496502e87dcf3a1b,
     0x69405e2d783fc1ab,
     0x7e3ba4c0d2f95186,
     0x940568e2d7a3fc1b,
     0x94fe3852acd607b1,
     0xa7e3bc0d249518f6,
     0xe394f2ac8507bd61,
     0xe3ba724c0d8f9516,
     0xe7ab30c42d159f86,
     0xfe394ac8527bd601,
     0xfedcba9876543210]
  else
    [0x027a36b9f5c184ed,
     0x20168a9b4c573fde,
     0x271bc356e890afd4,
     0x369402d78e1cfa5b,
     0x4fe3a8c529bd6071,
     0x5ba7ed24c0f81936,
     0x7203ab65f981ce4d,
     0x85b1d47f92ea06c3,
     0x8abf20e13d7546c9,
     0x96304d2e87fc15ab,
     0xab5e72d0c418f396,
     0xb58d17429f0aec63,
     0xba82fe0d31457c69,
     0xef4a3c89256db701,
     0xf4d8635c0b9ea217,
     0xfedcba9876543210]

def centreMoves (t : Nat) : List Nat :=
  if t=U then
    [0xbcdef6789a512340,
     0xbfedc9876a432150,
     0xcbfed876a9321540,
     0xcdefba6789451230,
     0xdcbfe76a98215430,
     0xdefbc9a678345120,
     0xedcbf6a987154320,
     0xefbcd89a67234510,
     0xfbcde789a6123450,
     0xfedcba9876543210]
  else
    [0xdefbc9a678345120,
     0xfedcba9876543210]

def bases (t : Nat) : List (List Nat) :=
  if t=U then
    [[0,6,12,14,10]]
  else
    [[0,6,12,14,10],
     [0,6,13,11,7],
     [0,7,11,13,6],
     [0,9,13,15,10],
     [0,9,14,11,8]]

end Schur.Join.Rect.Profile
