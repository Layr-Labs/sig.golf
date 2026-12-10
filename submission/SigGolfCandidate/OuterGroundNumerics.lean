import SigGolfCandidate.LocalRouteMoment
set_option debug.skipKernelTC false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace OuterGroundNumerics
open ClaudeWCT.Numerics.CanonicalCompression ClaudeWCT.Numerics.TopZero
def mean74 : Nat := ClaudeWCT.Numerics.LocalRoute.Tables.meanInitial
def fixedCost : Nat := 111997
def fixedBound : Nat := powerUp (ceilDiv (zNum*scale) zDen) fixedCost
def outerBound : Nat := mulUp (powerUp (groundM 5) 8) (powerUp (groundM 4) 2)
theorem outer_checked : outerBound=340801063000205250462000243590921102696 := by decide +kernel
theorem full_moment_checked : mulUp (mulUp (mulUp (mulUp fixedBound groundBound) ftsBound) outerBound) mean74<2*scale := by decide +kernel
theorem envelope_ratio_le_two :
    ((fixedBound:ℝ)/scale)*((groundBound:ℝ)/scale)*((ftsBound:ℝ)/scale)*
      ((outerBound:ℝ)/scale)*((mean74:ℝ)/scale)≤2 := by
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have nn (n : Nat) : (0:ℝ)≤(n:ℝ)/scale := div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg scale)
  have h1:=mulUp_ratio_ge fixedBound groundBound
  have h2:=mulUp_ratio_ge (mulUp fixedBound groundBound) ftsBound
  have h3:=mulUp_ratio_ge (mulUp (mulUp fixedBound groundBound) ftsBound) outerBound
  have h4:=mulUp_ratio_ge (mulUp (mulUp (mulUp fixedBound groundBound) ftsBound) outerBound) mean74
  have hh : (mulUp (mulUp (mulUp (mulUp fixedBound groundBound) ftsBound) outerBound) mean74:ℝ)<2*(scale:ℝ) := by
    exact_mod_cast full_moment_checked
  calc
    _ ≤ ((mulUp fixedBound groundBound:ℝ)/scale)*((ftsBound:ℝ)/scale)*((outerBound:ℝ)/scale)*((mean74:ℝ)/scale) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (nn ftsBound)) (nn outerBound)) (nn mean74)
    _ ≤ ((mulUp (mulUp fixedBound groundBound) ftsBound:ℝ)/scale)*((outerBound:ℝ)/scale)*((mean74:ℝ)/scale) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (nn outerBound)) (nn mean74)
    _ ≤ ((mulUp (mulUp (mulUp fixedBound groundBound) ftsBound) outerBound:ℝ)/scale)*((mean74:ℝ)/scale) := mul_le_mul_of_nonneg_right h3 (nn mean74)
    _ ≤ (mulUp (mulUp (mulUp (mulUp fixedBound groundBound) ftsBound) outerBound) mean74:ℝ)/scale := h4
    _ ≤ 2 := (div_le_iff₀ hs).mpr hh.le
#print axioms envelope_ratio_le_two
#print axioms full_moment_checked
end OuterGroundNumerics
