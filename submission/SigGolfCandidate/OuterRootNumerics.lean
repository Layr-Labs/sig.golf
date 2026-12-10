import SigGolfCandidate.OuterGroundNumerics
set_option debug.skipKernelTC false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace OuterRootNumerics
open ClaudeWCT.Numerics.CanonicalCompression ClaudeWCT.Numerics.LocalRoute

def initialAt (pool mask : Nat) : Nat := Tables.initialAt pool mask

theorem root_check_at (pool mask : Nat) (hlo : 84≤pool) (hhi : pool≤90) (hm : mask<48) :
    ClaudeWCT.Numerics.CanonicalCompression.recurrenceCheck ClaudeWCT.Numerics.CanonicalCompression.topDen ClaudeWCT.Numerics.TopZero.topAcceptedHistogram (max 16 (pool-71)) pool
      (Checks.row1 mask) (initialAt pool mask)=true :=
  Checks.root_check_at pool mask hlo hhi hm

#print axioms root_check_at
end OuterRootNumerics
