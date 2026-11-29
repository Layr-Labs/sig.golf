import SigGolfCandidate.OuterCanonPairedTables
import SigGolfCandidate.OuterGroundDeterministic
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace OuterCanonBase.Paired
open ClaudeWCT
open OracleComp OracleSpec SigGolfCandidate SigGolfCandidate.T3
open SigGolfCandidate.T3.Correctness (Answers)
open ClaudeWCT.W9.T3M SigGolfCandidate.T3M.SecurityInputs SigGolfCandidate.T3M.SecurityExtraction

def Agrees (answers : Answers) (labels : Labels) : Prop :=
  ∀node,answers (.inl (.inr (cell (secretsOf answers) node labels)))=labels node
theorem wctSeed_secrets (answers : Answers) (a : WctAddr) :
    Extract.wctSeed answers a.1.val a.2.1.val a.2.2.1.val a.2.2.2.val=wctSeedsOf (secretsOf answers) a := by
  rw [secretsOf_wct]
  rfl
section Honest
variable {answers : Answers} {labels : Labels}
/-- C52: the honest chain values read with the pads of the labels (`chainPdL`): every chain node's cell is
`ftsChainInputC .. (chainPdL labels a) value`, so the chain walk with these pads reproduces the labels. -/
theorem wctValueC_eqL (h : Agrees answers labels) (a : WctAddr) (s : Nat) (hs : s ≤ 4) :
    evalWithAnswerFn answers (WCT9.chainC a.1.val a.2.1.val a.2.2.1.val a.2.2.2.val 0 s (chainPdL labels a)
      (Extract.wctSeed answers a.1.val a.2.1.val a.2.2.1.val a.2.2.2.val)) =
      wctValueL (secretsOf answers) labels a s := by
  induction s with
  | zero =>
      rw [WctExtract.eval_chainC_zero, wctSeed_secrets]
      rfl
  | succ s ih =>
      rw [WctExtract.eval_chainC_succ, ih (by omega)]
      have hcell := h (.wctChain (a, ⟨s, by omega⟩))
      simp only [cell] at hcell
      rw [hcell]
      have hnode : (Node.wctChain (a, ⟨(s + 1 - 1) % 4, Nat.mod_lt _ (by decide)⟩) : Node) =
          .wctChain (a, ⟨s, by omega⟩) := by
        congr
        simp only [Nat.add_sub_cancel]
        exact Nat.mod_eq_of_lt (by omega)
      have hs4 : (s + 1 - 1) % 4 = s := by omega
      unfold wctValueL
      rw [if_neg (by omega), hnode, hs4]
/-- Chains 1..5 ignore the pads: the legacy chain values are the label values. -/
theorem wctValue_eq (h : Agrees answers labels) (a : WctAddr) (ht : a.2.2.2.val ≠ 0) (s : Nat) (hs : s ≤ 4) :
    Extract.wctValue answers a.1.val a.2.1.val a.2.2.1.val a.2.2.2.val s = wctValueL (secretsOf answers) labels a s := by
  rw [← wctValueC_eqL h a s hs]
  unfold Extract.wctValue
  rw [WCT9.chainC_of_ne ht]
theorem wctEnd_eq (h : Agrees answers labels) (a : WctAddr) (ht : a.2.2.2.val ≠ 0) :
    Extract.wctValue answers a.1.val a.2.1.val a.2.2.1.val a.2.2.2.val 4 = wctEndLabel labels a := by
  rw [wctValue_eq h a ht 4 le_rfl, wctValueL_three]
/-- C52: the signer's chain ends with an explicit leaf pad (`WCT9.chainEndH`) are the label ends when the pad is
the label pad. -/
theorem chainEndH_eq (h : Agrees answers labels) (L : WctLeafPos) (t : Fin 6) :
    WCT9.chainEndH answers L.index.val L.coord.val L.child.val (pads labels L.index L.coord (L.child.val % 2)).1 t =
      wctEndLabel labels (L.index, L.coord, L.child, t) := by
  have hpd : WCT9.chainPdH answers L.index.val L.coord.val L.child.val (pads labels L.index L.coord (L.child.val % 2)).1 =
      chainPdL labels (L.index, L.coord, L.child, t) := by
    unfold WCT9.chainPdH chainPdL
    exact Prod.ext rfl (wctEnd_eq h (L.index, L.coord, L.child, 1) (by exact Nat.one_ne_zero))
  unfold WCT9.chainEndH
  rw [hpd, ← wctValueL_three (secretsOf answers), ← wctValueC_eqL h _ 4 le_rfl]
  rfl
theorem chainEndsH_eq (h : Agrees answers labels) (L : WctLeafPos) :
    (List.ofFn fun t : Fin 6 => WCT9.chainEndH answers L.index.val L.coord.val L.child.val
      (pads labels L.index L.coord (L.child.val % 2)).1 t) =
      List.ofFn fun t : Fin 6 => wctEndLabel labels (L.index, L.coord, L.child, t) :=
  congrArg List.ofFn (funext fun t => chainEndH_eq h L t)

end Honest
#print axioms chainEndsH_eq
end OuterCanonBase.Paired
