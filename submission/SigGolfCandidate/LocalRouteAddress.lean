import Mathlib
set_option debug.skipKernelTC false
set_option maxHeartbeats 0
namespace ClaudeWCT.WCT9.CanonicalPolicy

/-- Stage 2C: per-leaf path-setup savings for lower layers 1 (128 leaves, 0..3), 2 (64 leaves, 0..3),
and 3 (64 leaves, 0..2). -/
def lowerSave1Tab : List Nat := [0,1,1,1,1,2,2,1,1,2,2,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,2,2,1,1,2,2,1,1,1,1,0]
def lowerSave2Tab : List Nat := [0,1,1,1,1,2,2,1,1,2,2,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,2,2,1,1,2,2,1,1,1,1,0]
def lowerSave3Tab : List Nat := [0,1,1,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,1,2,1,2,2,1,1,2,2,1,1,2,2,1,1,2,1,2,1,2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,1,1,0]

def lowerPathSave (lay leaf : Nat) : Nat :=
  if lay=1 then lowerSave1Tab.getD (leaf%128) 0
  else if lay=2 then lowerSave2Tab.getD (leaf%64) 0
  else if lay=3 then lowerSave3Tab.getD (leaf%64) 0
  else 0

theorem lowerSave1Tab_le : (List.range 128).all (fun i => decide (lowerSave1Tab.getD i 0 ≤ 3)) = true := by decide +kernel
theorem lowerSave2Tab_le : (List.range 64).all (fun i => decide (lowerSave2Tab.getD i 0 ≤ 3)) = true := by decide +kernel
theorem lowerSave3Tab_le : (List.range 64).all (fun i => decide (lowerSave3Tab.getD i 0 ≤ 2)) = true := by decide +kernel

theorem lowerPathSave_le_three (lay leaf : Nat) : lowerPathSave lay leaf ≤ 3 := by
  unfold lowerPathSave
  split_ifs with h1 h2 h3
  · exact of_decide_eq_true (List.all_eq_true.mp lowerSave1Tab_le (leaf%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  · exact of_decide_eq_true (List.all_eq_true.mp lowerSave2Tab_le (leaf%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  · have := of_decide_eq_true (List.all_eq_true.mp lowerSave3Tab_le (leaf%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))); omega
  · omega

theorem lowerPathSave_three_le_two (leaf : Nat) : lowerPathSave 3 leaf ≤ 2 := by
  unfold lowerPathSave
  simp only [show (3:Nat)≠1 by decide, show (3:Nat)≠2 by decide, ↓reduceIte]
  exact of_decide_eq_true (List.all_eq_true.mp lowerSave3Tab_le (leaf%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))

theorem lowerPathSave_mod128 (lay a b : Nat) (h : a%128=b%128) :
    lowerPathSave lay a = lowerPathSave lay b := by
  have h64 : a%64=b%64 := by omega
  unfold lowerPathSave
  simp only [h, h64]

theorem lowerPathSave_mod64 (lay a b : Nat) (h : a%64=b%64) (hl : lay≠1 := by decide) :
    lowerPathSave lay a = lowerPathSave lay b := by
  unfold lowerPathSave
  simp only [hl, h, if_false]

theorem lowerPathSave_congr (lay a b : Nat) (h64 : a%64=b%64) (h128 : lay=1 → a%128=b%128) :
    lowerPathSave lay a = lowerPathSave lay b := by
  by_cases hl : lay=1
  · exact lowerPathSave_mod128 lay a b (h128 hl)
  · exact lowerPathSave_mod64 lay a b h64 hl

theorem lowerPathSave_one_mod (leaf : Nat) : lowerPathSave 1 leaf = lowerPathSave 1 (leaf%128) :=
  lowerPathSave_mod128 1 _ _ (by omega)

theorem lowerPathSave_two_mod (leaf : Nat) : lowerPathSave 2 leaf = lowerPathSave 2 (leaf%64) :=
  lowerPathSave_mod64 2 _ _ (by omega)

theorem lowerPathSave_three_mod (leaf : Nat) : lowerPathSave 3 leaf = lowerPathSave 3 (leaf%64) :=
  lowerPathSave_mod64 3 _ _ (by omega)

theorem lowerPathSave_top (leaf : Nat) : lowerPathSave 0 leaf=0 := by simp [lowerPathSave]
#print axioms lowerPathSave_mod128
#print axioms lowerPathSave_mod64

/-- Gate a credit increment of at most three so it cannot wrap a bounded machine word. -/
def guardedCredit (r c saved : Nat) : Nat := c + if c<r then saved else 0

theorem guardedCredit_lt (r c saved bound : Nat) (hr : r+2<bound) (hc : c<bound) (hs : saved≤3) :
    guardedCredit r c saved<bound := by
  unfold guardedCredit
  split_ifs <;> omega

theorem residual_guardedCredit (r c saved : Nat) :
    r-guardedCredit r c saved = r-c-saved := by
  unfold guardedCredit
  split_ifs <;> omega
#print axioms residual_guardedCredit
end ClaudeWCT.WCT9.CanonicalPolicy
