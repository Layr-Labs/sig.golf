import SigGolfCandidate.OuterRootNumerics
import SigGolfCandidate.OuterSigning
import SigGolfCandidate.LocalRouteIndex
set_option debug.skipKernelTC false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open scoped BigOperators
namespace OuterIndexMean
open Finset ClaudeWCT.Numerics

def meanInitial : Nat := OuterGroundNumerics.mean74
def initialF (rootSave s1 s2 s3 : Nat) : Nat := OuterRootNumerics.initialAt (90-rootSave) (12*s1+3*s2+s3)
def indexInitial (index : Nat) : Nat := LocalRouteUniform.evalIndex initialF index

/-- Stage 2C: weighted sum over all 2^31 indices via root/L1/L2/L3 save histograms. -/
theorem cases_checked : LocalRouteUniform.totalWeighted initialF ≤ 2^31*meanInitial := by decide +kernel

theorem index_initial_sum : (∑ i : Fin (2^31),indexInitial i.val)≤2^31*meanInitial := by
  unfold indexInitial
  rw [LocalRouteUniform.index_uniform]
  exact cases_checked

/-- C47 (B): the layers are routed by `hyperIndex`, an involution of `[0, 2^31)`, so the sum is unchanged. -/
theorem index_initial_sum_hyper :
    (∑ i : Fin (2^31),indexInitial (SigGolfCandidate.T3.hyperIndex i.val))≤2^31*meanInitial := by
  let e : Equiv.Perm (Fin (2^31)) := Function.Involutive.toPerm
    (fun i => ⟨SigGolfCandidate.T3.hyperIndex i.val, SigGolfCandidate.T3.hyperIndex_lt _⟩)
    (fun i => Fin.ext (SigGolfCandidate.T3.hyperIndex_invol i.isLt))
  calc (∑ i : Fin (2^31),indexInitial (SigGolfCandidate.T3.hyperIndex i.val))
      = ∑ i : Fin (2^31),indexInitial (e i).val := rfl
    _ = ∑ i : Fin (2^31),indexInitial i.val := Equiv.sum_comp e (fun i => indexInitial i.val)
    _ ≤ _ := index_initial_sum

theorem index_initial_matches (index : Nat) : indexInitial index=
    OuterRootNumerics.initialAt (OuterSigning.requiredCredit index)
      (12*SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave index 1+
        3*SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave index 2+
          SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave index 3) := by
  unfold indexInitial LocalRouteUniform.evalIndex initialF OuterSigning.requiredCredit OuterSigning.rootPool
  rw [SigGolfCandidate.Research.SharedForest.LocalRoute.own1_index,
    SigGolfCandidate.Research.SharedForest.LocalRoute.own2_index,
    SigGolfCandidate.Research.SharedForest.LocalRoute.own3_index,
    SigGolfCandidate.Research.SharedForest.LocalRoute.root_index index]
#print axioms index_initial_sum
#print axioms index_initial_matches
#print axioms index_initial_sum_hyper
end OuterIndexMean
