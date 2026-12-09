import SigGolfCandidate.Merge011
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
/-! Stronger current-key credit policy. Kept separate so legacy policy libraries retain their statements. -/
namespace ClaudeWCT.WCT9.Policy75Safe23
open SigGolfCandidate.T3 CanonicalPolicy
def lowerOneThresholds : List Nat := [10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,14,14,14,14,17,17,17,20,20,20]
def lowerTwoThresholds : List Nat := [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,13,13,13,13,16,16,16,16,19,19,19,21,21]
def lowerThreeFloor (r : Nat) : Nat :=
  if r ≤ 8 then 8 else if r = 9 then 10 else r
def lowerFloorMax : Nat := 26
def threshold (stage residual : Nat) : Nat :=
  if stage = 0 then max 16 (residual - 67)
  else if stage = 1 then lowerOneThresholds.getD residual 301
  else if stage = 2 then lowerTwoThresholds.getD residual 301
  else if stage = 3 ∧ residual ≤ 26 then lowerThreeFloor residual
  else 301

theorem threshold_top (residual : Nat) : threshold 0 residual = max 16 (residual - 67) := by
  simp [threshold]
theorem threshold_zero : threshold 1 0 = 10 ∧ threshold 2 0 = 8 ∧ threshold 3 0 = 8 := by decide

theorem lower_one_progress : ∀ r : Fin 68,
    threshold 1 r.val ≤ 20 ∧ r.val - threshold 1 r.val < 48 := by decide +kernel
theorem lower_one_floor_lt : ∀ r : Fin 68, threshold 1 r.val < 21 := by decide +kernel
theorem lower_two_progress : ∀ r : Fin 48,
    threshold 2 r.val ≤ 21 ∧ r.val - threshold 2 r.val < 27 := by decide +kernel
theorem lower_two_floor_le : ∀ r : Fin 48, threshold 2 r.val ≤ 21 := by decide +kernel
theorem lower_three_progress (r : Nat) (hr : r < 27) :
    threshold 3 r = lowerThreeFloor r := by simp [threshold, show r ≤ 26 by omega]
theorem lowerThreeFloor_ge (r : Nat) : r ≤ lowerThreeFloor r := by
  unfold lowerThreeFloor
  split_ifs <;> omega
theorem lowerThreeFloor_le (r : Nat) (hr : r < 27) : lowerThreeFloor r ≤ 26 := by
  unfold lowerThreeFloor
  split_ifs <;> omega

theorem accepted_top_residual_pool (pool : Nat) {low : Bool} {answer : Digest} {digits : List Nat}
    (h : producerDecodeAt 0 (max 16 (pool - 67)) low answer = some digits) :
    nextResidual pool 0 low digits < 68 := by
  have hc := producerDecodeAt_credit h
  have hm := Nat.le_max_right 16 (pool - 67)
  unfold nextResidual
  omega

theorem accepted_one_residual (r : Fin 68) {answer : Digest} {low : Bool} {digits : List Nat}
    (h : producerDecodeAt 1 (threshold 1 r.val) low answer = some digits) :
    nextResidual r.val 1 low digits < 48 := by
  have hc := producerDecodeAt_credit h
  have hp := (lower_one_progress r).2
  unfold nextResidual
  omega

theorem accepted_two_residual (r : Fin 48) {answer : Digest} {low : Bool} {digits : List Nat}
    (h : producerDecodeAt 2 (threshold 2 r.val) low answer = some digits) :
    nextResidual r.val 2 low digits < 27 := by
  have hc := producerDecodeAt_credit h
  have hp := (lower_two_progress r).2
  unfold nextResidual
  omega

theorem accepted_three_residual (r : Fin 27) {answer : Digest} {low : Bool} {digits : List Nat}
    (h : producerDecodeAt 3 (threshold 3 r.val) low answer = some digits) :
    nextResidual r.val 3 low digits = 0 := by
  have hc := producerDecodeAt_credit h
  rw [lower_three_progress r.val r.isLt] at hc
  exact Nat.sub_eq_zero_of_le ((lowerThreeFloor_ge _).trans hc)

#print axioms lower_one_progress
#print axioms lower_two_progress
#print axioms accepted_three_residual
end ClaudeWCT.WCT9.Policy75Safe23
