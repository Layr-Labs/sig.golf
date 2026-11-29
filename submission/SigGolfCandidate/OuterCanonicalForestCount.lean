import SigGolfCandidate.OuterCanonicalCount
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 100000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace OuterCanonicalForestCount
open SigGolfCandidate.T3.Security.Wots.Mask (queried_length_bind queried_length_pure)
open ClaudeWCT.W9.T3.Security.WPair.Counted (queried_length_ftsCoefs queried_length_free)
open OracleComp OracleSpec SigGolfCandidate.T3 SigGolfCandidate.T3.Correctness ClaudeWCT.WCT9
open SigGolfCandidate.T3.Security SigGolfCandidate.Research.SharedForest
open ClaudeWCT.W9.T3.Security.WPair ClaudeWCT.W9.T3.Security.WPair.Paired
variable {U : Finset HashInput} (hU : ClaudeWCT.W9.T3.Security.CanonGraph.canonInputs ⊆ U) (omega : ClaudeWCT.W9.CanonTable.Omega U)
theorem pair_world (hidden hidden' : ClaudeWCT.W9.CanonTable.HiddenF) (index : Nat) (hindex : index < 2 ^ 31)
    (pair : Fin 4) (s : SigGolfCandidate.Research.SharedForest.Selection) (aWord bWord : Rank) (prev : PairRoot)
    (hprev : prev = ClaudeWCT.W9.T3.Security.CanonGraph.Paired.pairLabel
      (ClaudeWCT.W9.T3.Security.CanonGraph.joinLabels omega.low omega.high) ⟨index, hindex⟩
      ⟨pair.val, by have := pair.isLt; omega⟩) :
    (SourceReplay.queried (wA hU omega hidden) (OuterForestMoment.pair index pair.val s aWord bWord prev)).length =
      (SourceReplay.queried (wA hU omega hidden') (OuterForestMoment.pair index pair.val s aWord bWord prev)).length := by
  have hp := pair.isLt
  have hpadsA : ∀ b, b < 2 → (fun _ => prev) b = ClaudeWCT.W9.T3.Security.CanonGraph.Paired.pads
      (ClaudeWCT.W9.T3.Security.CanonGraph.joinLabels omega.low omega.high) ⟨index, hindex⟩ ⟨2 * pair.val, by omega⟩ b :=
    fun b _ => hprev.trans (ClaudeWCT.W9.T3.Security.CanonGraph.Paired.pads_even _ _ ⟨pair.val, by omega⟩ b).symm
  unfold OuterForestMoment.pair
  simp only [←OuterCanonicalModel.coordinate_eq]
  refine queried_length_bind_rel
    (fun x y => x.1 = y.1 ∧ y.1 = OuterCanonicalModel.nodes (wA hU omega hidden') true index (2 * pair.val)
      (fun _ => prev)) _ _
    (OuterCanonicalCount.coordinate_world hU omega hidden hidden' true index hindex (2 * pair.val) (by omega) _ _ _
      (first_even pair).symm hpadsA)
    ?_ (fun a a' ha => ?_)
  · beta_reduce
    rw [OuterCanonicalModel.coordinate_result, OuterCanonicalModel.coordinate_result]
    dsimp only
    exact ⟨OuterCanonicalWorld.nodes_world hU omega hidden hidden' true index hindex ⟨2 * pair.val, by omega⟩
      (fun _ => prev) (first_even pair).symm hpadsA, rfl⟩
  · beta_reduce at ha ⊢
    rw [queried_length_bind, queried_length_bind, queried_length_pure, queried_length_pure, ha.1]
    exact congrArg (· + 0) (OuterCanonicalCount.coordinate_world hU omega hidden hidden' false index hindex
      (2 * pair.val + 1) (by omega) _ _ _ (first_odd pair).symm
      (fun b hb => by rw [ha.2]; exact nodesPair_first_world hU omega hidden' index hindex pair prev hprev b hb))

#print axioms pair_world
end OuterCanonicalForestCount
