import SigGolfCandidate.Merge011
set_option debug.skipKernelTC false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace SigGolfCandidate.Route16Guard
open ClaudeWCT.WCT9
/-- Stage 2C: the top floor `max 16 (pool-71)` for the root pool `90 - topPathSave leaf` (19/18/17/16 for saves 0..6). -/
def floor (leaf : Nat) : Nat := max 16 (19-CanonicalPolicy.topPathSave leaf)
theorem floor_eq_threshold (leaf : Nat) : floor leaf = max 16 ((90-CanonicalPolicy.topPathSave leaf)-71) := by
  have h := CanonicalPolicy.topPathSave_le_six leaf
  unfold floor;omega
/-- Stage 2C `save_code(s2,t4,t5)`: 54 straight-line words computing `topPathSave leaf` of `x18` into `x29` with `x30` as
scratch (four 64-bit masks for A and B line saves, total 0..6). -/
def saveWords : List (BitVec 32) := [0x3f97e93,0x79818f37,0x662f0f13,0xbf1f13,0xc33f0f13,0xbf1f13,0x60f0f13,0xaf1f13,0x19ef0f13,0x1df5f33,0x1f7f13,0x6f1f13,0x1ee8eb3,0x67e8f37,0xffff0f13,0xbf1f13,0xc00f0f13,0xbf1f13,0xfa0f0f13,0xaf1f13,0xe60f0f13,0x1df5f33,0x1f7f13,0x7f1f13,0x1ee8eb3,0xfc0efe93,0x695f13,0x3ff7f13,0x1ee8eb3,0x79818f37,0x662f0f13,0xbf1f13,0xc35f0f13,0xbf1f13,0xc60f0f13,0xaf1f13,0x19ef0f13,0x1df5f33,0x1f7f13,0x6f1f13,0x1ee8eb3,0x67e8f37,0xffef0f13,0xbf1f13,0x3fbf0f13,0xbf1f13,0x3a0f0f13,0xaf1f13,0xe60f0f13,0x1df5f33,0x1f7f13,0x1f1f13,0x6ede93,0x1ee8eb3]
/-- Stage 2C `floorWords`: `x29 = max 16 (19 - x29)` for `x29 ≤ 6` (branch-free: `max(0, 3 - save) + 16`). -/
def floorWords : List (BitVec 32) := [0x300f13,0x41df0eb3,0x43fedf13,0x1eeff33,0x41ee8eb3,0x10e8e93]
end SigGolfCandidate.Route16Guard
