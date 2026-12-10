import SigGolfCandidate.LocalRouteBank
import SigGolfCandidate.LocalRouteIndex
import SigGolfCandidate.LocalRouteMoment
import SigGolfCandidate.OneRegisterMask
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import SigGolfCandidate.Merge001
import SigGolfCandidate.Merge016
import SigGolfCandidate.Merge026
import SigGolfCandidate.Merge028
import SigGolfCandidate.Merge033
import SigGolfCandidate.Merge043
import SigGolfCandidate.Merge045
import SigGolfCandidate.Merge048
import SigGolfCandidate.Merge049
import SigGolfCandidate.Merge050
import SigGolfCandidate.Merge051
import SigGolfCandidate.Merge052
import SigGolfCandidate.Merge053
import SigGolfCandidate.FtsMoment
import SigGolfCandidate.FtsComplete
set_option debug.skipKernelTC true
set_option linter.all false

attribute [local irreducible] SigGolfCandidate.T3.maskedLevel

-- ==== merged from ClaudeWCT_W9_T3_FullCache_NativeBudgetB1_KeygenMomentV6 ====
section

/-! # img-v6 keygen moment (r3-lean-topbytes)

`E[2^(countBlocks keygen / 2^20)] ≤ 2`: every top node (heights 1..11) is a nonce search whose trials are fresh oracle
queries, so `V` of the node is at most `m_h · (rest)` with `z·(2^-h + (1 - 2^-h)·m_h) ≤ m_h`, `z ≤ m_h`
(certificate `ClaudeWCT.Numerics.V6Budgets.keygen_step`, r3k); the deterministic remainder costs 1,3,10
compressions and `z^1003010 · Π_h m_h^(2^(12-h)) ≤ 2` (`keygen_moment`).

Part A: freshness of the trials of ANY top node `2 ≤ heap < 4096` against the leaf loop (private pairs of tag 0,
chains, leaf hashes) and against the other nodes. -/

namespace ClaudeWCT.W9.T3.TopMoment
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling SigGolfCandidate.T3.Cost
open SigGolfCandidate.T3.Freshness (Avoids avoids_pure avoids_bind avoids_foldlM avoids_shortHash_of_ne
  avoids_privateHash_of_ne hasTag_privatePair preserves)
open SigGolfCandidate.T3.QuerySpace (queryHeader queryHeader_padded queryHeader_leafInput)
open SphincsSecurity (bytesLE bytesLE_length bytesLE_injective)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem tweakLow_top {heap : Nat} (h1 : 1 ≤ heap) (h2 : heap < 4096) : tweakLow (nodeTweak 3 0 0 heap) = topNodeWord heap := by
  rw [nodeTweak_top_low]

/-- C40: every top word is below `1015808` (C42: the heap-4/5/6 labels `930564`/`989957` included) except heap 9's
register label ra and (C42) heap 6's label `0x3003003C000C0006`. -/
theorem ne_top_of_low {hdr : BitVec 128} {heap : Nat} (h1 : 1 ≤ heap) (h2 : heap < 4096)
    (hl : 1015808 ≤ tweakLow hdr) (hra : tweakLow hdr ≠ 8198552921648689607)
    (hM : tweakLow hdr ≠ 3459609196449497094) (h5 : tweakLow hdr ≠ 16760288) (hK : tweakLow hdr ≠ 3872399363) :
    hdr ≠ nodeTweak 3 0 0 heap := by
  rintro rfl
  rw [tweakLow_top h1 h2] at hl hra hM h5 hK
  have := topNodeWord_small_or_ra heap
  omega

theorem tweakTag_top {heap : Nat} (h1 : 1 ≤ heap) (h2 : heap < 4096) :
    tweakTag (nodeTweak 3 0 0 heap) = topNodeWord heap / 256 % 256 := by
  have hl := tweakLow_top h1 h2
  unfold tweakLow at hl
  unfold tweakTag
  have : (nodeTweak 3 0 0 heap).toNat / 256 % 256 = (nodeTweak 3 0 0 heap).toNat % 2 ^ 64 / 256 % 256 := by
    rw [show (2 : Nat) ^ 64 = 256 * 2 ^ 56 by norm_num, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2 ^ 56)]
  rw [this, hl]

theorem header0_ne_top (lay tree position index : Nat) {heap : Nat} (h1 : 2 ≤ heap) (h2 : heap < 4096) :
    header 0 lay tree position index ≠ nodeTweak 3 0 0 heap := by
  intro he
  have hm := congrArg tweakMarker he
  have ht := congrArg tweakTag he
  clear he
  rw [header_marker, tweakMarker_top (by omega) h2] at hm
  rw [tweakTag_top (by omega) h2] at ht
  have h0 : tweakTag (header 0 lay tree position index) = 0 := by
    simp [header_tag]
  rw [h0] at ht
  clear h0
  -- C42: case on the reduced heap (`split_ifs` over the longer label chain times out).
  have hred : (heap - 1) % 4095 + 1 = heap := by omega
  unfold topNodeWord at hm ht
  rw [hred] at hm ht
  rcases topWordN_cases heap with ⟨_, hlt⟩ | ⟨_, _⟩ | ⟨_, h⟩
  · have : ∀ n < 32, 2 ≤ n → ¬ (1 = topWordN n % 256 ∧ 0 = topWordN n / 256 % 256) := by decide
    exact this heap hlt h1 ⟨hm, ht⟩
  · omega
  · rw [h] at hm ht
    omega

theorem chainHeader_low_ge (lay : Layer) (tree leaf i step : Nat) :
    1015808 ≤ tweakLow (chainHeader lay tree leaf i step) := by
  have hb := chainHeaderLow_band lay tree leaf i step
  have hf := chainHeaderFlaggedLow_toNat lay tree leaf i step
  have hl : tweakLow (chainHeader lay tree leaf i step) = (chainHeaderFlaggedLow lay tree leaf i step).toNat := by
    unfold tweakLow
    rw [← chainHeader_low, BitVec.extractLsb'_toNat]
    simp
  rw [hl, hf]
  have : (1015808 : Nat) ≤ 193 * 2 ^ 56 := by norm_num
  split_ifs <;> omega

/-- C40: a chain word (below `2 ^ 56`, or in the legacy band) is never ra. -/
theorem chainHeader_low_ne_ra (lay : Layer) (tree leaf i step : Nat) :
    tweakLow (chainHeader lay tree leaf i step) ≠ 8198552921648689607 := by
  have hb := chainHeaderLow_band lay tree leaf i step
  have hf := chainHeaderFlaggedLow_toNat lay tree leaf i step
  have hl : tweakLow (chainHeader lay tree leaf i step) = (chainHeaderFlaggedLow lay tree leaf i step).toNat := by
    unfold tweakLow
    rw [← chainHeader_low, BitVec.extractLsb'_toNat]
    simp
  rw [hl, hf]
  split_ifs <;> omega

/-- C47: a chain word (at least `2 ^ 28` after the spill flag) is never top heap 5's label `0xffbde0`. -/
theorem chainHeader_low_ne_sp (lay : Layer) (tree leaf i step : Nat) :
    tweakLow (chainHeader lay tree leaf i step) ≠ 16760288 := by
  have hb := chainHeaderLow_band lay tree leaf i step
  have hf := chainHeaderFlaggedLow_toNat lay tree leaf i step
  have hl : tweakLow (chainHeader lay tree leaf i step) = (chainHeaderFlaggedLow lay tree leaf i step).toNat := by
    unfold tweakLow
    rw [← chainHeader_low, BitVec.extractLsb'_toNat]
    simp
  rw [hl, hf]
  split_ifs <;> omega

/-- C47: a chain word's low byte is at least 128, so it is never top heap 3's label `K = 0xe6d02003`. -/
theorem chainHeader_low_ne_K (lay : Layer) (tree leaf i step : Nat) :
    tweakLow (chainHeader lay tree leaf i step) ≠ 3872399363 := by
  have hb := chainHeader_firstByte lay tree leaf i step
  unfold tweakLow
  omega

/-- C42: a chain word (in `[2 ^ 28, 2 ^ 48)` or the legacy band) is never heap 6's label `0x3003003C000C0006`. -/
theorem chainHeader_low_ne_M (lay : Layer) (tree leaf i step : Nat) :
    tweakLow (chainHeader lay tree leaf i step) ≠ 3459609196449497094 := by
  have hb := chainHeaderLow_band lay tree leaf i step
  have hf := chainHeaderFlaggedLow_toNat lay tree leaf i step
  have hl : tweakLow (chainHeader lay tree leaf i step) = (chainHeaderFlaggedLow lay tree leaf i step).toNat := by
    unfold tweakLow
    rw [← chainHeader_low, BitVec.extractLsb'_toNat]
    simp
  rw [hl, hf]
  split_ifs <;> omega

theorem leafTweak_low_ge (lay : Layer) (tree leaf : Nat) : 1015808 ≤ tweakLow (leafTweak lay tree leaf) := by
  unfold leafTweak tweakLow
  rw [BitVec.toNat_append]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  have := hyperWord_ge lay.val (tree * 2 ^ height lay + leaf)
  omega

/-- C40: a leaf tweak's low word (a hyper word: a multiple of `2 ^ 16` or in the legacy band) is never ra. -/
theorem leafTweak_low_ne_ra (lay : Layer) (tree leaf : Nat) :
    tweakLow (leafTweak lay tree leaf) ≠ 8198552921648689607 := by
  unfold leafTweak tweakLow
  rw [BitVec.toNat_append]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  have := hyperWord_mod_or_ge lay.val (tree * 2 ^ height lay + leaf)
  omega

/-- C42: a leaf tweak's low word is never heap 6's label `0x3003003C000C0006` (not a multiple of `2 ^ 16`). -/
theorem leafTweak_low_ne_M (lay : Layer) (tree leaf : Nat) :
    tweakLow (leafTweak lay tree leaf) ≠ 3459609196449497094 := by
  unfold leafTweak tweakLow
  rw [BitVec.toNat_append]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  have := hyperWord_mod_or_ge lay.val (tree * 2 ^ height lay + leaf)
  omega

/-- C47: a leaf tweak's low word (a multiple of `2 ^ 16` or in the legacy band) is never top heap 5's label
`0xffbde0` or top heap 3's label `K = 0xe6d02003`. -/
theorem leafTweak_low_ne_new (lay : Layer) (tree leaf : Nat) :
    tweakLow (leafTweak lay tree leaf) ≠ 16760288 ∧ tweakLow (leafTweak lay tree leaf) ≠ 3872399363 := by
  unfold leafTweak tweakLow
  rw [BitVec.toNat_append]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  have := hyperWord_mod_or_ge lay.val (tree * 2 ^ height lay + leaf)
  constructor <;> omega

theorem topTrial_ne_heap {a b : Nat} (n m : Nat) (l r l' r' : Digest) (ha1 : 1 ≤ a) (ha2 : a < 4096)
    (hb1 : 1 ≤ b) (hb2 : b < 4096) (hne : a ≠ b) : topTrial a n l r ≠ topTrial b m l' r' := by
  intro he
  have h2 := topQ_topTrial a n l r
  have h3 := topQ_topTrial b m l' r'
  unfold TopQ at h2 h3
  rw [he] at h2
  exact top_tweak_ne ha1 ha2 hb1 hb2 hne (bytesLE_injective (h2.symm.trans h3))

section AnyHeap
variable (secret : BitVec 256) (target : HashInput) (heap : Nat) (ht : TopQ heap target)
  (h2 : 2 ≤ heap) (h4 : heap < 4096)
include ht h2 h4

theorem gav_privatePair0 (lay tree position index : Nat) :
    Avoids secret target (privatePair 0 lay tree position index) := by
  unfold privatePair
  apply avoids_bind
  · apply avoids_privateHash_of_ne
    obtain ⟨l, t, p, i, hq⟩ := hasTag_privatePair secret 0 lay tree position index
    exact topQ_ne hq (header0_ne_top l t p i h2 h4) ht
  · intro _; exact avoids_pure _ _ _

theorem gav_chain (lay : Layer) (tree leaf i start count : Nat) (value : Digest) :
    Avoids secret target (chain lay tree leaf i start count value) := by
  unfold chain
  apply avoids_foldlM
  intro value step
  apply avoids_shortHash_of_ne
  have hh : queryHeader (pad64 (chainInput lay tree leaf i step value)) =
      bytesLE 16 (chainHeader lay tree leaf i step) := by
    simpa only [chainInput, List.append_assoc] using
      queryHeader_padded zero16 (zero16 ++ bytesLE 16 value) (by simp [zero16])
        (chainHeader lay tree leaf i step)
  exact topQ_ne hh (ne_top_of_low (by omega) h4 (chainHeader_low_ge ..) (chainHeader_low_ne_ra _ _ _ _ _)
    (chainHeader_low_ne_M _ _ _ _ _) (chainHeader_low_ne_sp _ _ _ _ _) (chainHeader_low_ne_K _ _ _ _ _)) ht

/-- Witness stack: top chains (G `value | header | 0 | 0`, F `chainInput`) carry the chain header in bytes `16..32`. -/
theorem gav_topChain (leaf i start count : Nat) (value : Digest) :
    Avoids secret target (topChain leaf i start count value) := by
  unfold topChain
  apply avoids_foldlM
  intro value step
  apply avoids_shortHash_of_ne
  have hh : queryHeader (pad64 (topChainInput leaf i step value)) = bytesLE 16 (chainHeader 0 0 leaf i step) := by
    unfold topChainInput
    split
    · simpa only [List.append_assoc] using
        queryHeader_padded (bytesLE 16 value) (zero16 ++ zero16) (bytesLE_length ..) (chainHeader 0 0 leaf i step)
    · simpa only [chainInput, List.append_assoc] using
        queryHeader_padded zero16 (zero16 ++ bytesLE 16 value) (by simp [zero16]) (chainHeader 0 0 leaf i step)
  exact topQ_ne hh (ne_top_of_low (by omega) h4 (chainHeader_low_ge ..) (chainHeader_low_ne_ra _ _ _ _ _)
    (chainHeader_low_ne_M _ _ _ _ _) (chainHeader_low_ne_sp _ _ _ _ _) (chainHeader_low_ne_K _ _ _ _ _)) ht

theorem gav_leafHash (lay : Layer) (tree leaf : Nat) (ends : List Digest) :
    Avoids secret target (leafHash lay tree leaf ends) := by
  unfold leafHash
  apply avoids_shortHash_of_ne
  exact topQ_ne (queryHeader_leafInput ..) (ne_top_of_low (by omega) h4 (leafTweak_low_ge ..) (leafTweak_low_ne_ra _ _ _)
    (leafTweak_low_ne_M _ _ _) (leafTweak_low_ne_new _ _ _).1 (leafTweak_low_ne_new _ _ _).2) ht

theorem gav_topPairsFrom (first start : Nat) (init : List Digest) :
    Avoids secret target (topPairsFrom first start init) := by
  unfold topPairsFrom topSeedPair
  exact avoids_foldlM _ _ _ _ (fun acc j => avoids_bind (gav_privatePair0 secret target heap ht h2 h4 0 0 _ 0)
    (fun _ => avoids_pure _ _ _)) _

theorem gav_buildLeafTopC (leaf : Nat) (coefs : List Digest) (digits : List Nat) (signatureOnly : Bool) :
    Avoids secret target (buildLeafTopC leaf coefs digits signatureOnly) := by
  unfold buildLeafTopC
  apply avoids_bind
  · apply avoids_foldlM
    intro state i
    refine avoids_bind (gav_topChain secret target heap ht h2 h4 _ _ _ _ _) (fun value => ?_)
    split
    · exact avoids_pure _ _ _
    · exact avoids_bind (gav_topChain secret target heap ht h2 h4 _ _ _ _ _) (fun _ => avoids_pure _ _ _)
  · intro state
    split
    · exact avoids_pure _ _ _
    · exact avoids_bind (gav_leafHash secret target heap ht h2 h4 _ _ _ _) (fun _ => avoids_pure _ _ _)

theorem gav_topTreeStep (st : List Digest × List Digest × Digest) (leaf : Nat) :
    Avoids secret target (topTreeStep st leaf) := by
  unfold topTreeStep topFamilyCoefs
  refine avoids_bind ?_ (fun cc => avoids_bind (gav_buildLeafTopC secret target heap ht h2 h4 _ _ _ _)
    (fun _ => avoids_pure _ _ _))
  split
  · unfold topCoefsK
    exact avoids_bind (gav_topPairsFrom secret target heap ht h2 h4 _ _ _) (fun _ => avoids_pure _ _ _)
  · exact avoids_pure _ _ _

end AnyHeap

theorem expectedValue_uniform_ite' (P : HashOutput → Prop) [DecidablePred P] (B b : ℝ≥0∞) :
    expectedValue ($ᵗ HashOutput : ProbComp HashOutput) (fun a => if P a then B else b) =
      Pr[P | ($ᵗ HashOutput : ProbComp HashOutput)] * B +
        (1 - Pr[P | ($ᵗ HashOutput : ProbComp HashOutput)]) * b := by
  have hc := probEvent_compl ($ᵗ HashOutput : ProbComp HashOutput) P
  rw [probFailure_uniformSample, tsub_zero] at hc
  have hn : Pr[fun a => ¬P a | ($ᵗ HashOutput : ProbComp HashOutput)] =
      1 - Pr[P | ($ᵗ HashOutput : ProbComp HashOutput)] :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (hc ▸ le_add_right le_rfl)) (by
      rw [add_comm]; exact hc)
  have he : (fun a => if P a then B else b) =
      fun a => (if P a then 1 else 0) * B + (if ¬P a then 1 else 0) * b := by
    funext a; by_cases hp : P a <;> simp [hp]
  rw [he, expectedValue_add, expectedValue_mul_const, expectedValue_mul_const, expectedValue_ite_one,
    expectedValue_ite_one, hn]

/-- The trials of every node with heap in `S` are fresh. -/
def FreshS (S : Nat → Prop) (cache : RCache) : Prop :=
  ∀ heap, S heap → ∀ n l r, cache (topTrial heap n l r) = none

theorem FreshS.mono {S S' : Nat → Prop} {cache : RCache} (h : FreshS S cache) (hS : ∀ x, S' x → S x) :
    FreshS S' cache := fun heap hs => h heap (hS heap hs)

/-- The cache after the leaf loop: every node trial is fresh. -/
theorem leafLoop_fresh (secret : BitVec 256) (r : (List Digest × List Digest × Digest) × RCache)
    (hr : r ∈ support (roRun secret ((List.range (2 ^ height 0)).foldlM topTreeStep ([], [], 0)) ∅)) :
    FreshS (fun h => 2 ≤ h ∧ h < 4096) r.2 := by
  intro heap hh n l rr
  rw [preserves secret _ _ (avoids_foldlM _ _ _ _
    (fun st leaf => gav_topTreeStep secret _ heap (topQ_topTrial heap n l rr) hh.1 hh.2 st leaf) _) ∅ r hr]
  rfl

/-- **One node** (height `h ∈ 1..11`): `V ≤ m · B` from a cache where its trials are fresh. -/
theorem V_node {β : Type} (secret : BitVec 256) (z m B : ℝ≥0∞) (h heap : Nat) (h1 : 1 ≤ h) (h11 : h ≤ 11)
    (hh1 : 1 ≤ heap) (hh2 : heap < 4096) (left right : Digest) (next : Digest → M β) (S : Nat → Prop)
    (hstep : z * (((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹ + (1 - ((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹) * m) ≤ m) (hzm : z ≤ m)
    (hS1 : ∀ x, S x → 1 ≤ x ∧ x < 4096)
    (hnext : ∀ v cache, FreshS (fun x => S x ∧ x ≠ heap) cache → V secret z (next v) cache ≤ B)
    (cache : RCache) (hfresh : FreshS S cache) (hheap : S heap) :
    V secret z ((Prod.snd <$> topNodeAt h heap left right) >>= next) cache ≤ m * B := by
  rw [bind_map_left]
  unfold topNodeAt
  have hcap : topNonceCap h - 1 < 2 ^ 64 := by
    unfold topNonceCap
    have : (2 : Nat) ^ topZeroBits h ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (topZeroBits_le h h11)
    have : (104 : Nat) * 2 ^ 9 < 2 ^ 64 := by norm_num
    omega
  refine V_topNonceSearch_bind secret z h heap left right _ (FreshS (fun x => S x ∧ x ≠ heap)) B (m * B)
    ?_ ?_ ?_ ?_ (topNonceCap h - 1) 0 (by omega) cache (hfresh.mono (fun x hx => hx.1))
    (fun k _ _ => hfresh heap hheap k left right)
  · intro σ hσ k ans x hx n l r
    have hx' := hS1 x hx.1
    exact (QueryCache.cacheQuery_of_ne (cache := σ) ans
      (topTrial_ne_heap n k l r left right hx'.1 hx'.2 hh1 hh2 hx.2)).trans (hσ x hx n l r)
  · intro σ hσ k ans
    apply hnext
    intro x hx n l r
    have hx' := hS1 x hx.1
    exact (QueryCache.cacheQuery_of_ne (cache := σ) ans
      (topTrial_ne_heap n k l r left right hx'.1 hx'.2 hh1 hh2 hx.2)).trans (hσ x hx n l r)
  · rw [expectedValue_uniform_ite' (fun a => topZeroOk h (topVal heap a) = true), prob_topAccept h1 h11]
    calc z * (((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹ * B + (1 - ((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹) * (m * B))
        = z * (((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹ + (1 - ((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹) * m) * B := by ring
      _ ≤ m * B := mul_le_mul' hstep le_rfl
  · exact mul_le_mul' hzm le_rfl

/-- **The nodes of one level** (indices `l`, heaps `base + i`): `V ≤ m^|l| · B`. -/
theorem V_nodes {β : Type} (secret : BitVec 256) (z m : ℝ≥0∞) (h : Nat) (h1 : 1 ≤ h) (h11 : h ≤ 11)
    (base : Nat) (nodes : List Digest)
    (hstep : z * (((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹ + (1 - ((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹) * m) ≤ m) (hzm : z ≤ m) :
    ∀ (l : List Nat) (S : Nat → Prop) (next : List Digest → M β) (B : ℝ≥0∞),
      (∀ x, S x → 1 ≤ x ∧ x < 4096) → l.Nodup → (∀ i ∈ l, S (base + i)) →
      (∀ as cache, as.length = l.length → FreshS (fun x => S x ∧ ∀ i ∈ l, x ≠ base + i) cache →
        V secret z (next as) cache ≤ B) →
      ∀ cache, FreshS S cache →
        V secret z ((l.mapM fun i => Prod.snd <$> topNodeAt h (base + i) (nodes.getD (2 * i) 0)
          (nodes.getD (2 * i + 1) 0)) >>= next) cache ≤ m ^ l.length * B := by
  intro l
  induction l with
  | nil =>
      intro S next B _ _ _ hnext cache hfresh
      simp only [List.mapM_nil, pure_bind, List.length_nil, pow_zero, one_mul]
      exact hnext [] cache rfl (hfresh.mono (fun x hx => hx.1))
  | cons i l ih =>
      intro S next B hS1 hnd hin hnext cache hfresh
      rw [List.mapM_cons]
      simp only [bind_assoc, pure_bind]
      have hi := hin i (List.mem_cons_self ..)
      have hb := hS1 _ hi
      have hrest := ih (fun x => S x ∧ x ≠ base + i)
      refine le_trans (V_node secret z m (m ^ l.length * B) h (base + i) h1 h11 hb.1 hb.2 _ _ _ S hstep hzm hS1
        (fun v cache' hc => ?_) cache hfresh hi) (le_of_eq ?_)
      · refine hrest (fun as => next (v :: as)) B (fun x hx => hS1 x hx.1) (List.nodup_cons.mp hnd).2
          (fun j hj => ⟨hin j (List.mem_cons_of_mem _ hj), fun he => (List.nodup_cons.mp hnd).1 (by
            have : j = i := by omega
            exact this ▸ hj)⟩) (fun as c' hlen hc' => ?_) cache' hc
        apply hnext (v :: as) c' (by simp [hlen])
        exact hc'.mono (fun x hx => ⟨⟨hx.1, hx.2 i (List.mem_cons_self ..)⟩,
          fun j hj => hx.2 j (List.mem_cons_of_mem _ hj)⟩)
      · rw [List.length_cons, pow_succ]; ring

theorem buildTopLevel_lt12 (level : Nat) (hl : level ≠ 12) (nodes : List Digest) :
    buildTopLevel level nodes = (List.range (nodes.length / 2)).mapM fun i =>
      Prod.snd <$> topNodeAt level (2 ^ (12 - level) + i) (nodes.getD (2 * i) 0) (nodes.getD (2 * i + 1) 0) := by
  unfold buildTopLevel
  simp only [hl, if_false]

theorem levelShape_append (a : Nat) (ha : 1 ≤ a) (ha12 : a ≤ 12) (levels : List (List Digest)) (as : List Digest)
    (h : LevelShape 12 (a - 1) levels) (has : as.length = 2 ^ (12 - a)) : LevelShape 12 a (levels ++ [as]) := by
  refine ⟨by simp [h.1]; omega, fun j hj => ?_⟩
  by_cases hold : j ≤ a - 1
  · rw [List.getD_append levels [as] [] j (by have := h.1; omega)]
    exact h.2 j hold
  · have he : j = a := by omega
    subst j
    rw [List.getD_append_right levels [as] [] a (by have := h.1; omega)]
    simp only [h.1, show a - (a - 1 + 1) = 0 by omega, List.getD_cons_zero]
    exact has

/-- The per-level factor `m_level ^ (nodes at the level)`. -/
noncomputable def mlev (m : Nat → ℝ≥0∞) (level : Nat) : ℝ≥0∞ := m level ^ (2 ^ (12 - level))

theorem pow_level_facts (a : Nat) (ha : 1 ≤ a) (ha11 : a ≤ 11) :
    2 ^ (12 - (a - 1)) / 2 = 2 ^ (12 - a) ∧ 2 ≤ 2 ^ (12 - a) ∧ 2 ^ (12 - a) + 2 ^ (12 - a) = 2 ^ (13 - a) ∧
      2 ^ (13 - a) ≤ 4096 ∧ 2 ^ (12 - (a - 1)) = 2 ^ (13 - a) := by
  interval_cases a <;> norm_num

/-- **Levels `a .. a+n-1`** (all ≤ 11). -/
theorem V_levels {β : Type} (secret : BitVec 256) (z : ℝ≥0∞) (m : Nat → ℝ≥0∞)
    (hstep : ∀ h, 1 ≤ h → h ≤ 11 →
      z * (((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹ + (1 - ((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹) * m h) ≤ m h)
    (hzm : ∀ h, 1 ≤ h → h ≤ 11 → z ≤ m h) :
    ∀ n a, 1 ≤ a → a + n ≤ 12 → ∀ (levels : List (List Digest)) (next : List (List Digest) → M β) (B : ℝ≥0∞),
      LevelShape 12 (a - 1) levels →
      (∀ ls cache, LevelShape 12 (a - 1 + n) ls → FreshS (fun x => 2 ≤ x ∧ x < 2 ^ (13 - (a + n))) cache →
        V secret z (next ls) cache ≤ B) →
      ∀ cache, FreshS (fun x => 2 ≤ x ∧ x < 2 ^ (13 - a)) cache →
        V secret z ((List.range' a n).foldlM topStepL levels >>= next) cache ≤
          ((List.range' a n).map (mlev m)).prod * B := by
  intro n
  induction n with
  | zero =>
      intro a _ _ levels next B hsh hnext cache hf
      simp only [List.range'_zero, List.foldlM_nil, pure_bind, List.map_nil, List.prod_nil, one_mul]
      exact hnext levels cache (by simpa using hsh) (by simpa using hf)
  | succ n ih =>
      intro a ha han levels next B hsh hnext cache hf
      obtain ⟨p1, p2, p3, p4, p5⟩ := pow_level_facts a ha (by omega)
      have hlen : (levels.getD (a - 1) []).length = 2 ^ (13 - a) := by rw [← p5]; exact hsh.2 (a - 1) le_rfl
      rw [List.range'_succ, List.foldlM_cons, List.map_cons, List.prod_cons]
      unfold topStepL
      rw [buildTopLevel_lt12 a (by omega), hlen, show 2 ^ (13 - a) / 2 = 2 ^ (12 - a) by omega]
      simp only [bind_assoc, pure_bind]
      have hrest := ih (a + 1) (by omega) (by omega)
      refine le_trans (V_nodes secret z (m a) a ha (by omega) (2 ^ (12 - a)) (levels.getD (a - 1) [])
        (hstep a ha (by omega)) (hzm a ha (by omega)) (List.range (2 ^ (12 - a)))
        (fun x => 2 ≤ x ∧ x < 2 ^ (13 - a)) _ (((List.range' (a + 1) n).map (mlev m)).prod * B)
        (fun x hx => ⟨by omega, by omega⟩) (List.nodup_range) (fun i hi => by
          rw [List.mem_range] at hi; exact ⟨by omega, by omega⟩) (fun as c hl hc => ?_) cache hf) (le_of_eq ?_)
      · refine hrest (levels ++ [as]) next B (levelShape_append a ha (by omega) levels as hsh (by simpa using hl))
          (fun ls c' hs hc' => hnext ls c' (by rw [show a - 1 + (n + 1) = a + 1 - 1 + n by omega]; exact hs)
            (by simpa [show a + 1 + n = a + (n + 1) by omega] using hc')) c
          (hc.mono (fun x hx => ⟨⟨hx.1, by
            have : 2 ^ (13 - (a + 1)) = 2 ^ (12 - a) := by congr 1; omega
            omega⟩, fun i hi => by
            rw [List.mem_range] at hi
            have : 2 ^ (13 - (a + 1)) = 2 ^ (12 - a) := by congr 1; omega
            omega⟩))
      · simp only [List.length_range, mlev]; ring

theorem bound_maskedLevel_zero (nodes : List Digest) (level : Nat) :
    CBound (fun _ => True) 0 (maskedLevel nodes level) := by
  have hp (pair : Nat) : CBound (fun _ => True) 0 (pairedMask level pair) := .pure _ 0 trivial
  unfold maskedLevel
  refine (Bound.mapM_list (P := GoodQuery) (List.range (2^(11-level))) _ (fun _ => 0)
    (fun pair _ => (hp pair).bind' (l := 0)
      (fun _ _ => .pure _ 0 trivial) (by decide))).bind' (l := 0)
      (fun _ _ => .pure _ 0 trivial) (by simp)

set_option backward.isDefEq.respectTransparency true in
theorem bound_keygenRest (levels : List (List Digest)) :
    CBound (fun _ => True) 2 (SigGolfCandidate.Research.SharedExpansionV6.keygenRest levels) := by
  unfold SigGolfCandidate.Research.SharedExpansionV6.keygenRest SigGolfCandidate.Research.SharedExpansionV6.payloadTail
  simp only [bind_assoc]
  refine (Bound.mapM_list (P := GoodQuery) (List.range' 0 12) _ (fun _ => 0)
    (fun level _ => bound_maskedLevel_zero (levels.getD level []) level)).bind' (l := 2)
    (fun _ _ => ?_) (by decide +kernel)
  simp only [pure_bind]
  exact (bound_privateMac _).bind' (l := 0) (fun _ _ => .pure _ 0 trivial) (by omega)

/-- The root level: one node hash. -/
theorem V_root {β : Type} (secret : BitVec 256) (z : ℝ≥0∞) (hz : 1 ≤ z) (ls : List (List Digest))
    (hsh : LevelShape 12 11 ls) (next : List (List Digest) → M β) (B : ℝ≥0∞)
    (hnext : ∀ ls' cache, V secret z (next ls') cache ≤ B) (cache : RCache) :
    V secret z (topStepL ls 12 >>= next) cache ≤ z * B := by
  have hlen : (ls.getD 11 []).length = 2 := by simpa using hsh.2 11 le_rfl
  have hb : CBound (fun _ => True) 1 (topStepL ls 12) := by
    unfold topStepL
    refine (bound_buildTopLevel 12 (ls.getD (12 - 1) [])).bind' (l := 0) (fun _ _ => .pure _ 0 trivial) ?_
    rw [show (12 : Nat) - 1 = 11 from rfl, hlen]
    simp [topLevelCost]
  refine le_trans (V_bind_le secret z _ next cache B (fun r _ => hnext _ _)) ?_
  have := V_of_bound hb secret z hz cache
  rw [pow_one] at this
  exact mul_le_mul' this le_rfl

theorem buildTopLevels_split12 (leaves : List Digest) :
    buildTopLevels leaves = ((List.range' 1 11).foldlM topStepL [leaves] >>= fun ls => topStepL ls 12) := by
  unfold buildTopLevels
  rw [show List.range' 1 12 = List.range' 1 11 ++ [12] by decide, List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  rfl

/-- **The keygen `V`-bound** (all node searches, fresh): `V keygen ≤ z^998912 · (Π_ℓ mlev ℓ · (z · z^4097))`. -/
theorem V_keygen (secret : BitVec 256) (z : ℝ≥0∞) (hz : 1 ≤ z) (m : Nat → ℝ≥0∞)
    (hstep : ∀ h, 1 ≤ h → h ≤ 11 →
      z * (((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹ + (1 - ((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹) * m h) ≤ m h)
    (hzm : ∀ h, 1 ≤ h → h ≤ 11 → z ≤ m h) :
    V secret z keygen ∅ ≤ z ^ topLeavesCost * (((List.range' 1 11).map (mlev m)).prod * (z * z ^ 2)) := by
  rw [SigGolfCandidate.Research.SharedExpansionV6.keygen_split]
  unfold buildTopTree
  simp only [bind_assoc]
  have hleaf : Bound GoodQuery (fun st : List Digest × List Digest × Digest => st.1.length = 2 ^ 12) topLeavesCost
      ((List.range (2 ^ height 0)).foldlM topTreeStep ([], [], 0)) :=
    ((Bound.foldlM_range 4096 _ (fun i (st : List Digest × List Digest × Digest) => st.1.length = i)
      topLeafCost ([], [], 0) rfl (fun leaf _ st hst => bound_topTreeStep st leaf hst)).mono
        (fun _ h => h) (fun st h => by simpa using h)).mono_k (by rw [topLeaves_sum])
  refine le_trans (V_bind_le secret z _ _ ∅ _ (fun r hr => ?_)) (mul_le_mul' (V_of_bound hleaf secret z hz ∅) le_rfl)
  have hlen := hleaf.post_of_roRun secret ∅ r hr
  have hf := leafLoop_fresh secret r hr
  rw [buildTopLevels_split12, bind_assoc]
  refine V_levels secret z m hstep hzm 11 1 (by omega) (by omega) [r.1.1] _ (z * z ^ 2)
    ⟨rfl, fun j hj => by
      have : j = 0 := by omega
      subst j; simpa using hlen⟩ (fun ls c hs _ => ?_) r.2 (by simpa using hf)
  exact V_root secret z hz ls (by simpa using hs) _ _ (fun ls' c' => by
    have := V_of_bound (bound_keygenRest ls') secret z hz c'
    exact this) c

section Numeric
open ClaudeWCT.Numerics.V6Budgets
open ClaudeWCT.Numerics.CanonicalCompression (scale)

/-- `z = 2^(1/2^20)` as a real. -/
noncomputable def zR : ℝ := (2 : ℝ) ^ (1 / ((2 ^ 20 : ℕ) : ℝ))
/-- `m_b` (r3k certificate, #938's `keygenM (b-1)` for `p = 2^-b`), `b = 1..11`. -/
noncomputable def mR (i : Fin 11) : ℝ := (keygenM i : ℝ) / 2 ^ 128
/-- Campaign T51: the per-height certificate value: `z` for a height without zero bits (`b_h = 0`), else
`m_{b_h}`. -/
noncomputable def mT (h : Nat) : ℝ :=
  if topZeroBits h = 0 then zR else mR ⟨(topZeroBits h - 1) % 11, Nat.mod_lt _ (by decide)⟩
noncomputable def mE (h : Nat) : ℝ≥0∞ := if 1 ≤ h ∧ h ≤ 11 then ENNReal.ofReal (mT h) else 1

theorem zR_nonneg : 0 ≤ zR := by unfold zR; positivity
theorem zR_le : zR ≤ (keygenZNum : ℝ) / keygenZDen := keygen_z_le

theorem zE_eq : ((2 : ℝ≥0∞) ^ ((1 : ℝ) / 1048576)) = ENNReal.ofReal zR := by
  unfold zR
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  norm_num

theorem inv_two_pow_eq (h : Nat) : ((2 : ℝ≥0∞) ^ h)⁻¹ = ENNReal.ofReal (1 / 2 ^ h) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, one_div]

theorem mT_nonneg (h : Nat) : 0 ≤ mT h := by
  unfold mT mR; split_ifs
  · exact zR_nonneg
  · positivity

theorem mE_step (h : Nat) (h1 : 1 ≤ h) (h11 : h ≤ 11) :
    ENNReal.ofReal zR * (((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹ + (1 - ((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹) * mE h) ≤ mE h ∧
      ENNReal.ofReal zR ≤ mE h := by
  have hm : mE h = ENNReal.ofReal (mT h) := by unfold mE; rw [if_pos ⟨h1, h11⟩]
  rw [hm]
  have hb8 := topZeroBits_le h h11
  by_cases hb : topZeroBits h = 0
  · have ht : mT h = zR := by unfold mT; rw [if_pos hb]
    rw [ht, hb]
    simp
  · have hb1 : 1 ≤ topZeroBits h := by omega
    have hk := keygen_step ⟨topZeroBits h - 1, by omega⟩ zR zR_nonneg zR_le
    simp only [show topZeroBits h - 1 + 1 = topZeroBits h by omega] at hk
    have ht : mT h = mR ⟨topZeroBits h - 1, by omega⟩ := by
      unfold mT; rw [if_neg hb]; congr 2; exact Nat.mod_eq_of_lt (by omega)
    have hq0 : (0 : ℝ) ≤ 1 / 2 ^ topZeroBits h := by positivity
    have hq1 : (1 : ℝ) / 2 ^ topZeroBits h ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hm0 : 0 ≤ mR ⟨topZeroBits h - 1, by omega⟩ := by unfold mR; positivity
    rw [ht, inv_two_pow_eq]
    refine ⟨?_, ENNReal.ofReal_le_ofReal hk.2⟩
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add hq0 (by nlinarith), ← ENNReal.ofReal_mul zR_nonneg]
    exact ENNReal.ofReal_le_ofReal hk.1

theorem levels_prod (m : Nat → ℝ≥0∞) :
    ((List.range' 1 11).map (mlev m)).prod = ∏ i : Fin 11, m (i.val + 1) ^ (2 ^ (11 - i.val)) := by
  simp [List.range'_succ, mlev, Fin.prod_univ_succ, mul_assoc]

/-! Campaign T51 keygen certificate (KEYGEN-T51 section 4): heights 1, 2 (`b = 0`) cost `z` per node, heights
3..11 use #938's `keygenM (b_h - 1)`; fixed work `topLeavesCost + 3 = 1,35,779`. -/
/-- The integer certificate entry of height `i + 1`. -/
def entryT51 (i : Fin 11) : Nat :=
  if topZeroBits (i.val + 1) = 0 then keygenZFix else keygenM ⟨(topZeroBits (i.val + 1) - 1) % 11, Nat.mod_lt _ (by decide)⟩
def keygenListT51 : List (Nat × Nat) :=
  (keygenZFix, 1035779) :: List.ofFn fun i : Fin 11 => (entryT51 i, 2 ^ (11 - i.val))

theorem keygenT51_list_checked : prodUp keygenListT51 * 100000 < 199990 * scale := by decide +kernel

theorem keygenListT51_prod :
    (keygenListT51.map fun e => ((e.1:ℝ)/scale)^e.2).prod =
      ((keygenZFix:ℝ)/scale)^1035779 * ∏ i : Fin 11, ((entryT51 i:ℝ)/scale)^(2^(11-i.val)) := by
  rw [keygenListT51, List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn]
  rfl

theorem mT_le_entry (i : Fin 11) (hzf : zR ≤ (keygenZFix:ℝ)/scale) :
    mT (i.val + 1) ≤ (entryT51 i:ℝ)/scale := by
  unfold mT entryT51 mR
  have hs : (scale:ℝ) = 2^128 := by norm_num [scale]
  split_ifs
  · exact hzf
  · rw [hs]

theorem keygen_moment_T51 (z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ (keygenZNum:ℝ)/keygenZDen)
    (m : Fin 11 → ℝ) (hm0 : ∀ i, 0 ≤ m i) (hm : ∀ i, m i ≤ (entryT51 i:ℝ)/scale) :
    z^1035779 * ∏ i : Fin 11, (m i)^(2^(11-i.val)) ≤ 2 := by
  have hzf := hz.trans keygenZ_fix
  have hprod := prodUp_ratio_ge keygenListT51
  rw [keygenListT51_prod] at hprod
  have hnum : (prodUp keygenListT51:ℝ)/scale < 199990/100000 := by
    have h := keygenT51_list_checked
    have h' : (prodUp keygenListT51:ℝ)*100000 < 199990*(scale:ℝ) := by exact_mod_cast h
    have hs0 : (0:ℝ) < scale := by norm_num [scale]
    generalize (prodUp keygenListT51:ℝ) = P at h' ⊢
    generalize (scale:ℝ) = S at h' hs0 ⊢
    rw [div_lt_iff₀ hs0]; linarith
  have hstep : z^1035779 * ∏ i : Fin 11, (m i)^(2^(11-i.val)) ≤
      ((keygenZFix:ℝ)/scale)^1035779 * ∏ i : Fin 11, ((entryT51 i:ℝ)/scale)^(2^(11-i.val)) := by
    apply mul_le_mul (pow_le_pow_left₀ hz0 hzf _) _ (Finset.prod_nonneg fun i _ => pow_nonneg (hm0 i) _)
      (by positivity)
    exact Finset.prod_le_prod (fun i _ => pow_nonneg (hm0 i) _) (fun i _ => pow_le_pow_left₀ (hm0 i) (hm i) _)
  linarith

/-- **Campaign T51 keygen moment**: `E[2^(countBlocks keygen / 2^20)] ≤ 2` (zero bits `b_h = 0,0,2,2,3,4,5,6,7,8,7`). -/
theorem keygen_moment_v6 (secret : BitVec 256) :
    expectedValue (roRun secret (countBlocks keygen) ∅)
      (fun result => (2 : ℝ≥0∞) ^ ((result.1.2 : ℝ) / 1048576)) ≤ 2 := by
  have hz1 : 1 ≤ ENNReal.ofReal zR := by
    rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    unfold zR; exact Real.one_le_rpow (by norm_num) (by positivity)
  have hV := V_keygen secret (ENNReal.ofReal zR) hz1 mE (fun h h1 h11 => (mE_step h h1 h11).1)
    (fun h h1 h11 => (mE_step h h1 h11).2)
  have hlhs : expectedValue (roRun secret (countBlocks keygen) ∅)
      (fun result => (2 : ℝ≥0∞) ^ ((result.1.2 : ℝ) / 1048576)) = V secret (ENNReal.ofReal zR) keygen ∅ := by
    unfold V
    congr 1
    funext r
    rw [← zE_eq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    ring
  rw [hlhs]
  refine hV.trans ?_
  rw [levels_prod, show topLeavesCost = 1035776 from rfl]
  have hfin : ∀ i : Fin 11, mE (i.val + 1) = ENNReal.ofReal (mT (i.val + 1)) := by
    intro i; unfold mE; rw [if_pos ⟨by omega, by omega⟩]
  simp only [hfin]
  have hzf := zR_le.trans keygenZ_fix
  have hnum := keygen_moment_T51 zR zR_nonneg zR_le (fun i => mT (i.val + 1)) (fun i => mT_nonneg _)
    (fun i => mT_le_entry i hzf)
  have hm0 : ∀ i : Fin 11, 0 ≤ mT (i.val + 1) ^ (2 ^ (11 - i.val)) := fun i => pow_nonneg (mT_nonneg _) _
  have heq : ENNReal.ofReal zR ^ 1035776 * ((∏ i : Fin 11, ENNReal.ofReal (mT (i.val + 1)) ^ (2 ^ (11 - i.val))) *
      (ENNReal.ofReal zR * ENNReal.ofReal zR ^ 2)) =
      ENNReal.ofReal (zR ^ 1035779 * ∏ i : Fin 11, (mT (i.val + 1)) ^ (2 ^ (11 - i.val))) := by
    rw [ENNReal.ofReal_mul (pow_nonneg zR_nonneg _), ENNReal.ofReal_prod_of_nonneg (fun i _ => hm0 i),
      ENNReal.ofReal_pow zR_nonneg]
    simp only [ENNReal.ofReal_pow (mT_nonneg _)]
    ring
  rw [heq]
  calc ENNReal.ofReal (zR ^ 1035779 * ∏ i : Fin 11, (mT (i.val + 1)) ^ (2 ^ (11 - i.val))) ≤ ENNReal.ofReal 2 :=
        ENNReal.ofReal_le_ofReal hnum
    _ = 2 := ENNReal.ofReal_ofNat 2

end Numeric

end ClaudeWCT.W9.T3.TopMoment
end
-- ==== merged from ClaudeWCT_W9_T3_FullCache_NativeBudgetB1_TopCapBad ====
section

/-! # img-v6 top-node cap exhaustion (r3-lean-topbytes)

The 5,239-byte codec drops the zero-test bits of the top path nodes, so an honest signature only survives the codec
when every top node on its path passed its zero test. A node search fails only if all `104·2^h` trials miss, so

`Pr[some keygen top node (heights 1..11) fails its zero test] ≤ Σ_h 2^(12-h)·(1 - 2^-h)^(104·2^h) ≤ 2^-135`

(exact value 2^-143.27; the bound uses `(1 - 2^-h)^(2^h) ≤ 3/8`).

* `Ev_topNonceSearch_fuel`: the value-weighted nonce-search bound with a fuel-indexed bound `b k`.
* `E_node`, `E_nodes`, `E_levels`: additive versions of `V_node`/`V_nodes`/`V_levels` (`KeygenMomentV6`).
* `Ev_buildTopTree_bad`: `E[1_{¬TopLevelsOK}]` over `buildTopTree` from the empty cache is at most `2^-135`. -/

namespace ClaudeWCT.W9.T3.TopMoment
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling SigGolfCandidate.T3.Cost
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Every built top node (heights 1..11) passes its zero test (= `SharedForest.TopTreeOK` on `builtTree`). -/
def TopLevelsOK (levels : List (List Digest)) : Prop :=
  ∀ j : Nat, 1 ≤ j → j ≤ 11 → ∀ i, i < 2 ^ (12 - j) →
    topZeroOk j (SigGolfCandidate.T3.Correctness.treeValue levels j i) = true

/-- The nodes of levels `1..k` pass their zero tests. -/
def OKUpTo (k : Nat) (levels : List (List Digest)) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → ∀ v ∈ levels.getD j [], topZeroOk j v = true

/-- Probability that one node search at height `h` exhausts its cap (T51: acceptance `2^-b_h`, `b_h = topZeroBits h`;
`b_h = 0` never fails). -/
noncomputable def capFail (h : Nat) : ℝ≥0∞ := (1 - ((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹) ^ topNonceCap h

/-- Per-level contribution. -/
noncomputable def elev (level : Nat) : ℝ≥0∞ := ((2 ^ (12 - level) : ℕ) : ℝ≥0∞) * capFail level

theorem topZeroOk_zero (j : Nat) : topZeroOk j 0 = true := by
  unfold topZeroOk; split <;> simp

/-- Value-weighted nonce-search bound, fuel-indexed. -/
theorem Ev_topNonceSearch_fuel {β : Type} (secret : BitVec 256) (h heap : Nat) (left right : Digest)
    (next : Nat × Digest → M β) (F : β × RCache → ℝ≥0∞) (G : RCache → Prop) (w : Digest → ℝ≥0∞) (b : Nat → ℝ≥0∞)
    (hG : ∀ cache, G cache → ∀ k answer, G (cache.cacheQuery (topTrial heap k left right) answer))
    (hnext : ∀ cache, G cache → ∀ k answer,
      Ev secret (next (k, topVal heap answer)) (cache.cacheQuery (topTrial heap k left right) answer) F ≤
        w (topVal heap answer))
    (hstep : ∀ k, expectedValue ($ᵗ HashOutput : ProbComp HashOutput)
      (fun answer => if topZeroOk h (topVal heap answer) then w (topVal heap answer) else b k) ≤ b (k + 1))
    (htail : expectedValue ($ᵗ HashOutput : ProbComp HashOutput) (fun answer => w (topVal heap answer)) ≤ b 0) :
    ∀ fuel n, n + fuel < 2 ^ 64 → ∀ cache, G cache →
      (∀ k, n ≤ k → k ≤ n + fuel → cache (topTrial heap k left right) = none) →
      Ev secret (topNonceSearch h heap left right fuel n >>= next) cache F ≤ b fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro n hn cache hg hfresh
      rw [topNonceSearch_zero_bind, Ev_publicQuery_fresh _ _ _ (hfresh n le_rfl (by omega))]
      exact (expectedValue_mono _ fun answer => hnext cache hg n answer).trans htail
  | succ fuel ih =>
      intro n hn cache hg hfresh
      rw [topNonceSearch_succ_bind, Ev_publicQuery_fresh _ _ _ (hfresh n le_rfl (by omega))]
      refine le_trans (expectedValue_mono _ fun answer => ?_) (hstep fuel)
      split
      · exact hnext cache hg n answer
      · apply ih (n + 1) (by omega) _ (hG cache hg n answer)
        intro k hk1 hk2
        have hne : topTrial heap k left right ≠ topTrial heap n left right := by
          intro he
          have := topTrial_injective heap left right (by omega) (by omega) he
          omega
        exact (QueryCache.cacheQuery_of_ne (cache := cache) answer hne).trans (hfresh k (by omega) (by omega))

theorem Ev_le_one {α : Type} (secret : BitVec 256) (program : M α) (cache : RCache) (F : α × RCache → ℝ≥0∞)
    (hF : ∀ r, F r ≤ 1) : Ev secret program cache F ≤ 1 :=
  Ev_le_of_support secret program cache (fun r _ => hF r)

theorem capFail_step (p B : ℝ≥0∞) (hp : p ≤ 1) (k : Nat) :
    p * B + (1 - p) * (B + (1 - p) ^ (k + 1)) ≤ B + (1 - p) ^ (k + 1 + 1) := by
  rw [mul_add, ← add_assoc, ← add_mul, add_tsub_cancel_of_le hp, one_mul, ← pow_succ']

theorem capFail_tail (p B : ℝ≥0∞) (hp : p ≤ 1) : p * B + (1 - p) * 1 ≤ B + (1 - p) ^ (0 + 1) := by
  rw [mul_one, zero_add, pow_one]
  exact add_le_add (mul_le_of_le_one_left (by positivity) hp) le_rfl

/-- **One node**: if every continuation after a node passing its zero test is bounded by `B` (and `F ≤ 1`), the
node search plus continuation is bounded by `B + capFail h`. -/
theorem E_node {β : Type} (secret : BitVec 256) (h heap : Nat) (h1 : 1 ≤ h) (h11 : h ≤ 11)
    (hh1 : 1 ≤ heap) (hh2 : heap < 4096) (left right : Digest) (next : Digest → M β) (F : β × RCache → ℝ≥0∞)
    (hF : ∀ r, F r ≤ 1) (S : Nat → Prop) (B : ℝ≥0∞)
    (hS1 : ∀ x, S x → 1 ≤ x ∧ x < 4096)
    (hnext : ∀ v cache, topZeroOk h v = true → FreshS (fun x => S x ∧ x ≠ heap) cache →
      Ev secret (next v) cache F ≤ B)
    (cache : RCache) (hfresh : FreshS S cache) (hheap : S heap) :
    Ev secret ((Prod.snd <$> topNodeAt h heap left right) >>= next) cache F ≤ B + capFail h := by
  rw [bind_map_left]
  unfold topNodeAt
  have hcap : topNonceCap h - 1 < 2 ^ 64 := by
    unfold topNonceCap
    have : (2 : Nat) ^ topZeroBits h ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (topZeroBits_le h h11)
    have : (104 : Nat) * 2 ^ 9 < 2 ^ 64 := by norm_num
    omega
  have hcap1 : topNonceCap h - 1 + 1 = topNonceCap h := by
    unfold topNonceCap; have : 0 < 2 ^ topZeroBits h := by positivity
    omega
  set p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ topZeroBits h)⁻¹ with hpdef
  have hp1 : p ≤ 1 := by
    rw [hpdef, ← prob_topAccept h1 h11 heap]; exact probEvent_le_one
  have hres := Ev_topNonceSearch_fuel secret h heap left right (fun x => next x.2) F
    (FreshS (fun x => S x ∧ x ≠ heap)) (fun v => if topZeroOk h v then B else 1)
    (fun k => B + (1 - p) ^ (k + 1)) ?_ ?_ ?_ ?_ (topNonceCap h - 1) 0 (by omega) cache
    (hfresh.mono (fun x hx => hx.1)) (fun k _ _ => hfresh heap hheap k left right)
  · refine hres.trans (le_of_eq ?_)
    unfold capFail
    rw [hcap1]
  · intro σ hσ k ans x hx n l r
    have hx' := hS1 x hx.1
    exact (QueryCache.cacheQuery_of_ne (cache := σ) ans
      (topTrial_ne_heap n k l r left right hx'.1 hx'.2 hh1 hh2 hx.2)).trans (hσ x hx n l r)
  · intro σ hσ k ans
    dsimp only
    split
    · rename_i hok
      apply hnext _ _ hok
      intro x hx n l r
      have hx' := hS1 x hx.1
      exact (QueryCache.cacheQuery_of_ne (cache := σ) ans
        (topTrial_ne_heap n k l r left right hx'.1 hx'.2 hh1 hh2 hx.2)).trans (hσ x hx n l r)
    · exact Ev_le_one secret _ _ F hF
  · intro k
    have he : (fun answer => if topZeroOk h (topVal heap answer) = true then
        (if topZeroOk h (topVal heap answer) = true then B else 1) else B + (1 - p) ^ (k + 1)) =
        fun a => if topZeroOk h (topVal heap a) = true then B else B + (1 - p) ^ (k + 1) := by
      funext a; split <;> simp_all
    rw [he, expectedValue_uniform_ite' (fun a => topZeroOk h (topVal heap a) = true), prob_topAccept h1 h11]
    exact capFail_step p B hp1 k
  · have he : (fun answer => if topZeroOk h (topVal heap answer) = true then B else (1 : ℝ≥0∞)) =
        fun a => if topZeroOk h (topVal heap a) = true then B else 1 := rfl
    rw [he, expectedValue_uniform_ite' (fun a => topZeroOk h (topVal heap a) = true), prob_topAccept h1 h11]
    exact capFail_tail p B hp1

/-- **The nodes of one level** (indices `l`, heaps `base + i`): `B + |l| · capFail h`. -/
theorem E_nodes {β : Type} (secret : BitVec 256) (h : Nat) (h1 : 1 ≤ h) (h11 : h ≤ 11)
    (base : Nat) (nodes : List Digest) (F : β × RCache → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) :
    ∀ (l : List Nat) (S : Nat → Prop) (next : List Digest → M β) (B : ℝ≥0∞),
      (∀ x, S x → 1 ≤ x ∧ x < 4096) → l.Nodup → (∀ i ∈ l, S (base + i)) →
      (∀ as cache, as.length = l.length → (∀ v ∈ as, topZeroOk h v = true) →
        FreshS (fun x => S x ∧ ∀ i ∈ l, x ≠ base + i) cache → Ev secret (next as) cache F ≤ B) →
      ∀ cache, FreshS S cache →
        Ev secret ((l.mapM fun i => Prod.snd <$> topNodeAt h (base + i) (nodes.getD (2 * i) 0)
          (nodes.getD (2 * i + 1) 0)) >>= next) cache F ≤ B + (l.length : ℝ≥0∞) * capFail h := by
  intro l
  induction l with
  | nil =>
      intro S next B _ _ _ hnext cache hfresh
      simp only [List.mapM_nil, pure_bind, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
      exact hnext [] cache rfl (by simp) (hfresh.mono (fun x hx => hx.1))
  | cons i l ih =>
      intro S next B hS1 hnd hin hnext cache hfresh
      rw [List.mapM_cons]
      simp only [bind_assoc, pure_bind]
      have hi := hin i (List.mem_cons_self ..)
      have hb := hS1 _ hi
      have hrest := ih (fun x => S x ∧ x ≠ base + i)
      refine le_trans (E_node secret h (base + i) h1 h11 hb.1 hb.2 _ _ _ F hF S
        (B + (l.length : ℝ≥0∞) * capFail h) hS1 (fun v cache' hok hc => ?_) cache hfresh hi) (le_of_eq ?_)
      · refine hrest (fun as => next (v :: as)) B (fun x hx => hS1 x hx.1) (List.nodup_cons.mp hnd).2
          (fun j hj => ⟨hin j (List.mem_cons_of_mem _ hj), fun he => (List.nodup_cons.mp hnd).1 (by
            have : j = i := by omega
            exact this ▸ hj)⟩) (fun as c' hlen hoks hc' => ?_) cache' hc
        apply hnext (v :: as) c' (by simp [hlen])
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hok
          · exact hoks u hu
        · exact hc'.mono (fun x hx => ⟨⟨hx.1, hx.2 i (List.mem_cons_self ..)⟩,
            fun j hj => hx.2 j (List.mem_cons_of_mem _ hj)⟩)
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

theorem okUpTo_append (a : Nat) (ha : 1 ≤ a) (levels : List (List Digest)) (as : List Digest)
    (hlen : levels.length = a) (h : OKUpTo (a - 1) levels) (has : ∀ v ∈ as, topZeroOk a v = true) :
    OKUpTo a (levels ++ [as]) := by
  intro j hj1 hja v hv
  by_cases hold : j ≤ a - 1
  · rw [List.getD_append levels [as] [] j (by omega)] at hv
    exact h j hj1 hold v hv
  · have he : j = a := by omega
    subst j
    rw [List.getD_append_right levels [as] [] a (by omega)] at hv
    simp only [hlen, Nat.sub_self, List.getD_cons_zero] at hv
    exact has v hv

/-- **Levels `a .. a+n-1`** (all ≤ 11): `B + Σ elev`. -/
theorem E_levels {β : Type} (secret : BitVec 256) (F : β × RCache → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) :
    ∀ n a, 1 ≤ a → a + n ≤ 12 → ∀ (levels : List (List Digest)) (next : List (List Digest) → M β) (B : ℝ≥0∞),
      LevelShape 12 (a - 1) levels → OKUpTo (a - 1) levels →
      (∀ ls cache, LevelShape 12 (a - 1 + n) ls → OKUpTo (a - 1 + n) ls →
        FreshS (fun x => 2 ≤ x ∧ x < 2 ^ (13 - (a + n))) cache → Ev secret (next ls) cache F ≤ B) →
      ∀ cache, FreshS (fun x => 2 ≤ x ∧ x < 2 ^ (13 - a)) cache →
        Ev secret ((List.range' a n).foldlM topStepL levels >>= next) cache F ≤
          B + ((List.range' a n).map elev).sum := by
  intro n
  induction n with
  | zero =>
      intro a _ _ levels next B hsh hok hnext cache hf
      simp only [List.range'_zero, List.foldlM_nil, pure_bind, List.map_nil, List.sum_nil, add_zero]
      exact hnext levels cache (by simpa using hsh) (by simpa using hok) (by simpa using hf)
  | succ n ih =>
      intro a ha han levels next B hsh hok hnext cache hf
      obtain ⟨p1, p2, p3, p4, p5⟩ := pow_level_facts a ha (by omega)
      have hlen : (levels.getD (a - 1) []).length = 2 ^ (13 - a) := by rw [← p5]; exact hsh.2 (a - 1) le_rfl
      have hlevels : levels.length = a := by have := hsh.1; omega
      rw [List.range'_succ, List.foldlM_cons, List.map_cons, List.sum_cons]
      unfold topStepL
      rw [buildTopLevel_lt12 a (by omega), hlen, show 2 ^ (13 - a) / 2 = 2 ^ (12 - a) by omega]
      simp only [bind_assoc, pure_bind]
      have hrest := ih (a + 1) (by omega) (by omega)
      refine le_trans (E_nodes secret a ha (by omega) (2 ^ (12 - a)) (levels.getD (a - 1) []) F hF
        (List.range (2 ^ (12 - a)))
        (fun x => 2 ≤ x ∧ x < 2 ^ (13 - a)) _ (B + ((List.range' (a + 1) n).map elev).sum)
        (fun x hx => ⟨by omega, by omega⟩) (List.nodup_range) (fun i hi => by
          rw [List.mem_range] at hi; exact ⟨by omega, by omega⟩) (fun as c hl hoks hc => ?_) cache hf)
        (le_of_eq ?_)
      · refine hrest (levels ++ [as]) next B (levelShape_append a ha (by omega) levels as hsh (by simpa using hl))
          (by simpa using okUpTo_append a ha levels as hlevels hok hoks)
          (fun ls c' hs hok' hc' => hnext ls c'
            (by rw [show a - 1 + (n + 1) = a + 1 - 1 + n by omega]; exact hs)
            (by rw [show a - 1 + (n + 1) = a + 1 - 1 + n by omega]; exact hok')
            (by simpa [show a + 1 + n = a + (n + 1) by omega] using hc')) c
          (hc.mono (fun x hx => ⟨⟨hx.1, by
            have : 2 ^ (13 - (a + 1)) = 2 ^ (12 - a) := by congr 1; omega
            omega⟩, fun i hi => by
            rw [List.mem_range] at hi
            have : 2 ^ (13 - (a + 1)) = 2 ^ (12 - a) := by congr 1; omega
            omega⟩))
      · simp only [List.length_range, elev]; ring

theorem getD_mem_or_zero (l : List Digest) (i : Nat) : l.getD i 0 ∈ l ∨ l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some v => left; exact List.mem_of_getElem? h

theorem topLevelsOK_of_okUpTo (ls : List (List Digest)) (nodes : List Digest) (hlen : ls.length = 12)
    (hok : OKUpTo 11 ls) : TopLevelsOK (ls ++ [nodes]) := by
  intro j hj1 hj11 i _
  unfold SigGolfCandidate.T3.Correctness.treeValue
  rw [List.getD_append ls [nodes] [] j (by omega)]
  rcases getD_mem_or_zero (ls.getD j []) i with hm | hz
  · exact hok j hj1 hj11 _ hm
  · rw [hz]; exact topZeroOk_zero j

/-- **Cap exhaustion over the keygen top tree** (exact sum form). -/
theorem Ev_buildTopTree_bad_sum (secret : BitVec 256) :
    Ev secret buildTopTree ∅ (fun r => open Classical in if TopLevelsOK r.1 then 0 else 1) ≤
      ((List.range' 1 11).map elev).sum := by
  classical
  unfold buildTopTree
  have hleaf : Bound GoodQuery (fun st : List Digest × List Digest × Digest => st.1.length = 2 ^ 12) topLeavesCost
      ((List.range (2 ^ height 0)).foldlM topTreeStep ([], [], 0)) :=
    ((Bound.foldlM_range 4096 _ (fun i (st : List Digest × List Digest × Digest) => st.1.length = i)
      topLeafCost ([], [], 0) rfl (fun leaf _ st hst => bound_topTreeStep st leaf hst)).mono
        (fun _ h => h) (fun st h => by simpa using h)).mono_k (by rw [topLeaves_sum])
  rw [Ev_bind]
  refine Ev_le_of_support secret _ ∅ (fun r hr => ?_)
  have hlen := hleaf.post_of_roRun secret ∅ r hr
  have hf := leafLoop_fresh secret r hr
  rw [buildTopLevels_split12]
  have hF : ∀ r : List (List Digest) × RCache, (if TopLevelsOK r.1 then (0 : ℝ≥0∞) else 1) ≤ 1 := by
    intro r; split <;> simp
  have h := E_levels secret (fun r : List (List Digest) × RCache => if TopLevelsOK r.1 then (0 : ℝ≥0∞) else 1)
    hF 11 1 (by omega) (by omega) [r.1.1] (fun ls => topStepL ls 12) 0
    ⟨rfl, fun j hj => by
      have : j = 0 := by omega
      subst j; simpa using hlen⟩
    (fun j hj1 hj0 => absurd hj1 (by omega)) (fun ls c hs hok _ => ?_) r.2 (by simpa using hf)
  · simpa using h
  · unfold topStepL
    rw [Ev_bind]
    refine Ev_le_of_support secret _ c (fun q _ => ?_)
    rw [Ev_pure]
    have hl : ls.length = 12 := by have := hs.1; omega
    simp [topLevelsOK_of_okUpTo ls q.1 hl (by simpa using hok)]

/-! ### Numeric tail: `(1 - 2^-h)^(2^h) ≤ 3/8`, so the total is at most `4094 · (3/8)^104 ≤ 2^-135`. -/

theorem capBase_nat (h : Nat) (h1 : 1 ≤ h) (h11 : h ≤ 11) : 8 * (2 ^ h - 1) ^ (2 ^ h) ≤ 3 * (2 ^ h) ^ (2 ^ h) := by
  interval_cases h <;> decide +kernel

theorem capBase_real (h : Nat) (h1 : 1 ≤ h) (h11 : h ≤ 11) : (1 - 1 / 2 ^ h : ℝ) ^ (2 ^ h) ≤ 3 / 8 := by
  have hpos : (0 : ℝ) < 2 ^ h := by positivity
  have e : (1 - 1 / 2 ^ h : ℝ) = ((2 ^ h - 1 : ℕ) : ℝ) / (2 : ℝ) ^ h := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  rw [e, div_pow, div_le_iff₀ (by positivity)]
  have k : ((8 * (2 ^ h - 1) ^ (2 ^ h) : ℕ) : ℝ) ≤ ((3 * (2 ^ h) ^ (2 ^ h) : ℕ) : ℝ) := by
    exact_mod_cast capBase_nat h h1 h11
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at k
  linarith

theorem capFail_le (h : Nat) (h1 : 1 ≤ h) (h11 : h ≤ 11) : capFail h ≤ ENNReal.ofReal ((3 / 8 : ℝ) ^ 104) := by
  unfold capFail topNonceCap
  have hb8 := topZeroBits_le h h11
  generalize topZeroBits h = b at hb8 ⊢
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · simp
  · rw [inv_two_pow_eq]
    have hx : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
    have hx1 : 1 / 2 ^ b ≤ (1 : ℝ) := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx, ← ENNReal.ofReal_pow (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm 104, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) (capBase_real b hb1 (by omega)) 104

theorem elev_sum_le : ((List.range' 1 11).map elev).sum ≤ ENNReal.ofReal (1 / 2 ^ 135) := by
  have h1 : ((List.range' 1 11).map elev).sum ≤
      ((List.range' 1 11).map fun l => ((2 ^ (12 - l) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((3 / 8 : ℝ) ^ 104)).sum := by
    apply List.sum_le_sum
    intro l hl
    rw [List.mem_range'_1] at hl
    exact mul_le_mul' le_rfl (capFail_le l (by omega) (by omega))
  refine h1.trans ?_
  rw [List.sum_map_mul_right]
  have h2 : ((List.range' 1 11).map fun l => ((2 ^ (12 - l) : ℕ) : ℝ≥0∞)).sum = ENNReal.ofReal 4094 := by
    simp [List.range', List.map, List.sum_cons]
    norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Cap exhaustion over the keygen top tree**: `Pr[¬TopLevelsOK] ≤ 2^-135`. -/
theorem Ev_buildTopTree_bad (secret : BitVec 256) :
    Ev secret buildTopTree ∅ (fun r => open Classical in if TopLevelsOK r.1 then 0 else 1) ≤
      ENNReal.ofReal (1 / 2 ^ 135) :=
  (Ev_buildTopTree_bad_sum secret).trans elev_sum_le

end ClaudeWCT.W9.T3.TopMoment
end
-- ==== merged from T3M_Images_Keygen ====
section

set_option maxRecDepth 16384
namespace SigGolfCandidate.T3M.Images
open SigGolfCandidate.Legacy
def keygenCode_0 : List (BitVec 32) := bv_list% 32 [0x293,0x8000e93,0x20f37,0xeb303,0x8eb383,0x6f3023,0x7f3423,0x9000e93,0x20f37,0x20f0f13,0xeb303,0x8eb383,0x6f3023,0x7f3423,0x20f37,0x20f3823,0x20f3c23,0x413,0x493,0x3300d13,0x3300d93,0xf93,0x20b37,0x460b0b13,0x50137,0x913,0x1337,0x2695263,0x21bb7,0xa00b8b93,0x6903b3,0x439393,0x238cb3,0x1bc000ef,0x190913,0xfddff06f,0xc00793,0xa93,0x300000ef,0x3b80006f,0x1013303,0x1813383,0x6f3023,0x7f3423,0x9c37,0x20c0c13,0x40000a13,0x200693,0x100313,0x86a0663,0x993,0x749dc63,0x1337,0xd0130313,0x2069f13,0x1e36333,0x2099393,0x20e37,0x6e3823,0x7e3c23,0x20537,0x4000593,0x20637,0x6060613,0x73,0x13a0e33,0x4e1e13,0x2e0e33,0xe3303,0x8e3383,0x20eb7,0x60e8e93,0xebe03,0x8ebe83,0x1c34333,0x1d3c3b3,0x6c3023,0x7c3423,0x10c0c13,0x198993,0xf8dff06f,0x1a5a13,0x168693,0xf75ff06f,0x8000e93,0x9f37,0xfe0f0f13,0xeb303,0x8eb383,0x6f3023,0x7f3423,0x9000e93,0x9f37,0xeb303,0x8eb383,0x6f3023,0x7f3423,0x9f37,0xfe0f0f13,0x20f3823,0x20f3c23,0x1337,0xe0130313,0x393,0x9e37,0xfe0e0e13,0x6e3823,0x7e3c23,0x9537,0xfe050513,0x85b7,0x4058593,0x9637,0x73,0x100293,0x513,0x73,0xa13,0x11a1e63,0x20eb7,0x1d0e8e93,0xeb303,0x8eb383,0x6bb023,0x7bb423,0x55a0463,0x7340006f,0x14383b3,0x2039313,0x1041f13,0x1e36333,0x10136313,0x20e37,0x1a0e0e13,0x6e3823,0xa90006f,0x1a050513,0x4000593,0x20637,0x1d060613,0x73,0x1a0a13,0xfa1ff06f,0x8067,0x8193,0x1091313,0x13,0x1e50006f,0x13,0x13,0x13,0x13,0x20e37,0x600e0e13,0x6e3823,0xe3c23,0x13,0x71c000ef,0xda9dc63,0x198693,0x788000ef,0x6c0006f,0x1041313,0x20e1f13,0x1e36333,0x136313,0x48393,0x2091f13,0x1e3e3b3,0x20e37,0x6e3823,0x7e3c23,0x20537,0x4000593,0x20637,0x4060613,0x73,0x19fe13,0x4e1e13,0x20eb7,0x40e8e93,0x1de0e33,0x20f37,0x1d0f0f13,0xe3303,0x8e3383,0x6f3023,0x7f3423,0x13b0e33,0xe4883,0x700a93,0x41463,0x7b00006f,0xf8463,0x88a93,0xec9ff0ef,0x20f9a63,0x1303f33,0x1e98e33,0x4e1e13,0x20eb7,0x600e8e93,0x1de0e33,0x20eb7,0x1d0e8e93,0xeb303,0x8eb383,0x6e3023,0x7e3423,0x10b8b93,0x198993,0xf2dff06f,0x40f9263,0x1d0593,0x459593,0x3f58593,0xfc05f593,0x20537,0x60050513,0x20637,0x3c060613,0x197e93,0x73,0x4e9e93,0x41d60eb3,0x10eb303,0x18eb383,0x6cb023,0x7cb423,0x18067,0x7ac0006f,0xfff78313,0x6a1a33,0xa0a0663,0xa0c13,0x1a1313,0x86c5c63,0x5c1e13,0x2e0e33,0x20f37,0x200f0f13,0xe3303,0x8e3383,0x6f3023,0x7f3423,0x20f37,0x230f0f13,0x10e3303,0x18e3383,0x6f3023,0x7f3423,0x2049e13,0x1cae333,0x6710006f,0xfe6f3023,0xfe0f3423]

def keygenCode_1 : List (BitVec 32) := bv_list% 32 [0x1c7e93,0x4e9e93,0x20537,0x20050513,0x4000593,0x20637,0x24060613,0x73,0x73c0006f,0x2e0e33,0x41d60eb3,0x10eb303,0x18eb383,0x6e3023,0x7e3423,0x13,0x1c0c13,0xf69ff06f,0x7080006f,0xf59ff06f,0x8067,0x50137,0x1013303,0x1813383,0x40600333,0x130313,0xa603023,0xa703423,0x80c37,0x20c0c13,0x1a37,0xa0a13,0xb13,0xb93,0x1a5d13,0x4a1a93,0x50137,0x10113,0x2a8ab3,0x1337,0xd0130313,0x20b1393,0x736333,0x20b9393,0x20e37,0xe0e13,0x6e3823,0x7e3c23,0x20537,0x50513,0x4000593,0x20637,0x6060613,0x3310006f,0xab303,0x63383,0x734333,0x6c3023,0x8ab303,0x863383,0x734333,0x6c3423,0x10ab303,0x1063383,0x734333,0x6c3823,0x18ab303,0x1863383,0x734333,0x6c3c23,0x20a8a93,0x20c0c13,0x1b8b93,0xf7abece3,0x1a5a13,0x1b0b13,0xc00313,0xf46b68e3,0x20e37,0xe0e13,0xeb7,0x80e8e93,0xeb303,0x6e3023,0x8eb303,0x6e3423,0x10eb303,0x26e3023,0x18eb303,0x26e3423,0x20e3823,0x20e3c23,0x1337,0xe0130313,0x6e3823,0xe3c23,0x20537,0x50513,0x4000593,0x70637,0x60613,0x73,0x100313,0x2031313,0x6e3c23,0x70637,0x2060613,0x73,0xfff00913,0x395913,0xa09b7,0x98993,0x70b37,0xb0b13,0x80cb7,0xc8c93,0xb3b83,0x12bfbb3,0x8b3c03,0x806b7,0x2068693,0x713,0x6e783,0xe787b3,0x377b833,0x37787b3,0x381813,0x3d7d893,0x1180833,0x127f7b3,0xf80833,0x3d85713,0x1287833,0x1070733,0x46e783,0xe787b3,0x377b833,0x37787b3,0x381813,0x3d7d893,0x1180833,0x127f7b3,0xf80833,0x3d85713,0x1287833,0x1070733,0x868693,0xf9369ee3,0x3d75793,0x1277733,0xf70733,0x12747b3,0x17b793,0xfff78793,0xf77733,0x1870733,0xecb023,0x10b0b13,0xb3b83,0x12bfbb3,0x8b3c03,0x806b7,0x2068693,0x713,0x6e783,0xe787b3,0x377b833,0x37787b3,0x381813,0x3d7d893,0x1180833,0x127f7b3,0xf80833,0x3d85713,0x1287833,0x1070733,0x46e783,0xe787b3,0x377b833,0x37787b3,0x381813,0x3d7d893,0x1180833,0x127f7b3,0xf80833,0x3d85713,0x1287833,0x1070733,0x868693,0xf9369ee3,0x3d75793,0x1277733,0xf70733,0x12747b3,0x17b793,0xfff78793,0xf77733,0x1870733,0xecb423,0x10b0b13,0xb3b83,0x12bfbb3,0x8b3c03,0x806b7,0x2068693,0x713,0x6e783,0xe787b3,0x377b833,0x37787b3,0x381813,0x3d7d893,0x1180833,0x127f7b3,0xf80833,0x3d85713,0x1287833,0x1070733,0x46e783,0xe787b3,0x377b833,0x37787b3,0x381813,0x3d7d893,0x1180833,0x127f7b3,0xf80833,0x3d85713,0x1287833,0x1070733,0x868693,0xf9369ee3,0x3d75793,0x1277733,0xf70733,0x12747b3,0x17b793,0xfff78793,0xf77733,0x1870733,0xecb823,0x10b0b13,0xb3b83,0x12bfbb3,0x8b3c03,0x806b7,0x2068693,0x713,0x6e783,0xe787b3,0x377b833,0x37787b3,0x381813,0x3d7d893,0x1180833,0x127f7b3]

def keygenCode_2 : List (BitVec 32) := bv_list% 32 [16255027,64509715,19429427,17237811,4646787,15173555,58177587,58165171,3676179,64477331,18352179,19396531,16255027,64509715,19429427,17237811,8816275,0xf9369ee3,64444307,19363635,16189235,19351475,1554323,0xfff78793,16217907,25626419,15514659,1049235,1299,115]++List.replicate 45 19++bv_list% 32 [12583827,264803,1049491,7603299,915,6521747,7639859,19071795,134711,437128723,33772435,8272931,33755923,16995091,0x2f80006f,0x13,0x13,0x13,0x13,605028463,8622995,7562035,134865811,7562035,0x885ff06f,0x650006f,0x600f13,65603379,34019091,1533715,3731,132407,15022115,343075,67110291,67438099,115,67449347,4993059,75837955,4994083,84226563,4995107,92615171,4996131,34343955,1052435,34545427,31917875,2002579,0x1000f13,0xfbee98e3,2451,32871,19,0x3d0006f,1939,136503,0xc050513,136631,0xff050513,2067,3091,531,1555,429715,2031379,985187,15222835,16534579,12730931,66576147,1447443,31876659,66543379,1546131,31975347,1513235,2023059,0xfc0e96e3,1187603,32000051,2236179,32000051,7479059,32000051,4737075,343811,31999795,8732419,32262067,0xf8b512e3,134967,485439523,486489123,32871,19,5245587,28315411,0x85e9c6e3,4197011,0x1480006f]++bv_list% 32 [0x6041263,0x19f313,0x393,0x4731c63,0x3400393,0x533c863,0x10e3303,0x46e3023,0x18e3303,0x46e3423,0x40e3823,0x40e3c23,0x60e3023,0x60e3423,0x30e0513,0x4000593,0x20e0613,0xfffa8313,0x3300393,0x99463,0xa8313,0x6a1463,0x30e0613,0x73,0xf10ff06f,0x20e3023,0x20e3423,0xe0513,0x4000593,0x30e0613,0x73,0xef4ff06f] ++ bv_list% 32 [0x100a13,0x100693,0x851ff06f,0x1a5a13,0x168693,0x84dff06f,0xc00e13,0x9c68063,0xffd68713,0x300e13,0x7c6ca63,0x71663,0x100713,0x80006f,0x170713,0x4000e13,0x40ee0e33,0xfff00813,0x1c81833,0xb00e13,0x1c69663,0x1ff00813,0x4840006f,0x6800893,0xe898b3,0x41d60f33,0x18f3f03,0x10f7f33,0x20f0663,0x20e37,0x220e3f03,0x1f0f13,0x11f7e63,0x23ee3023,0x20537,0x20050513,0x4000593,0x73,0xfcdff06f,0x20e37,0x220e3023,0x4c1e13,0x2e0e33,0x41d60eb3,0x10eb303,0x18eb383,0x6e3023]
def keygenCode_3 : List (BitVec 32) := bv_list% 32 [0x7e3423,0x83dff06f] ++ bv_list% 32 [0x3000f13,0xefe9cc63,0x600a93,0x3200f13,0xefe9c663,0x500a93,0xee4ff06f] ++ List.replicate 3 19 ++ bv_list% 32 [0x141f13,0x1e40433,0x840433,0x803f33,0x1f0f13,0x1cf1f13,0x8f1f33,0x1e36333,0x640413,0x345413,0xe08ff06f,0x141f13,0x1e40433,0x840433,0x803f33,0x1f0f13,0x1cf1f13,0x8f1f33,0x1e36333,0x640413,0x345413,0xcf5ff06f] ++ List.replicate 222 19
def keygenCode_4 : List (BitVec 32) := bv_list% 32 [0xb1c63,0x63023,0x63423,0x63823,0x63c23,0xcc4ff06f,0x73,0xcbcff06f] ++ bv_list% 32 [0x900713,0x2381813,0xb79ff06f] ++ bv_list% 32 [0xc00c337,0xf30313,0x1031313,0x330313,0x1231313,0x630313,0xbb4ff06f] ++ List.replicate 75 19 ++ bv_list% 32 [3148435,2579093091,4197011,2555375727,787347,267645715,8590099,8639379,6546355,7735,4043181587,29618995,4395795,4445075,29619123,6546355,15927,859704851,29618995,2298643,2347923,29619123,6546355,24119,1432227347,29618995,1250067,1299347,29619123,6546355,50566035,2706370671] ++ bv_list% 32 [0x397f13,0x40f1263,0x21c37,0x295f13,0x1f7e93,0x1f00713,0x2ef0733,0x1d70733,0x175713,0x2071713,0x176713,0xe8c63,0x1f0c3203,0x4c3023,0x1f8c3203,0x4c3423,0x10c0c13,0xf70ff06f,0x993,0x8067,0x397f13,0x6f1f13,0x1e686b3,0x713,0x793,0x215b7,0x1f058513,0xfbcff06f]
def keygenCode : List (BitVec 32) :=
  [keygenCode_0, keygenCode_1, keygenCode_2, keygenCode_3, keygenCode_4].foldl (· ++ ·) []
    ++ bv_list% 32 [0x1830333,0xfff30193,0x11b193,0x43b7,0x85f38393,0x403001b3,0x71f1b3,0x330333,0xff930193,0x19663,0x7f337,0x968ff06f,0x80006f,0x960ff06f,0xff830193,0x19863,0x337,0x30313,0x94cff06f,0xff730193,0x2019463,0x71c72337,0xc7130313,0xb31313,0x63830313,0xb31313,0x71c30313,0xa31313,0x1c730313,0x920ff06f,0xff630193,0x19863,0x80337,0xc0130313,0x90cff06f,0xff530193,0x19863,0x3337,0xf5030313,0x8f8ff06f,0xff430193,0x19863,0x3337,0xe9030313,0x8e4ff06f,0xff330193,0x19863,0x3337,0xed030313,0x8d0ff06f,0xff230193,0x19863,0x3337,0xef030313,0x8bcff06f,0xff130193,0x19863,0x3337,0xf2030313,0x8a8ff06f,0x40006f,0xffc30193,0x19863,0xd3337,0xc0430313,0x890ff06f,0xffb30193,0x19863,0xffc337,0xde030313,0x87cff06f,0xffa30193,0x19e63,0xca5ff06f,0x13,0x13,0x13,0x13,0x85cff06f,0xffe30193,0x19863,0xf2337,0xb0230313,0x848ff06f,0x300006f,0xffa7393,0xffb38393,0x38863,0x538393,0x39463,0x500393,0x839393,0x736333,0x809e393,0x736333,0xe31fe06f,0xffd30193,0x19c63,0x73337,0x68130313,0xd31313,0x330313,0xffdfe06f,0x40006f,0xff030193,0x19863,0x3337,0xeb030313,0xfe5fe06f,0xfef30193,0x19863,0x3337,0xee030313,0xfd1fe06f,0xfee30193,0x19863,0x3337,0xf3030313,0xfbdfe06f,0xfed30193,0x19863,0x3337,0xfb030313,0xfa9fe06f,0xfec30193,0x19863,0x3337,0xf6030313,0xf95fe06f,0xfeb30193,0x19863,0x3337,0xff030313,0xf81fe06f,0xfea30193,0x19863,0x3337,0xfc030313,0xf6dfe06f,0xfe930193,0x19863,0x3337,0xf8030313,0xf59fe06f,0xfe830193,0x19863,0x3337,0xf1030313,0xf45fe06f,0xfe730193,0x19863,0x3337,0xec030313,0xf31fe06f,0xfe630193,0x19863,0x3337,0xf4030313,0xf1dfe06f,0xfe530193,0x19863,0x3337,0xf0030313,0xf09fe06f,0xfe430193,0x19863,0x3337,0xf9030313,0xef5fe06f,0xfe330193,0x19863,0x3337,0xf7030313,0xee1fe06f,0xfe230193,0x19863,0x3337,0xfa030313,0xecdfe06f,0xfe130193,0x19863,0x3337,0xfd030313,0xeb9fe06f,0xeb5fe06f]
def keygenData : List (BitVec 8) := [
]
def keygenImage : Riscv.Image := ⟨keygenCode, keygenData⟩
def keygenWords : Nat := 1184
end SigGolfCandidate.T3M.Images
end
-- ==== merged from ClaudeWCT_W9_T3M_Submission ====
section

namespace ClaudeWCT.W9.T3M
open SigGolfCandidate.Legacy
structure Images where
  sign : Riscv.Image
  expand : Riscv.Image
  verify : Riscv.Image
def submission (I : Images) : Submission where
  sizes := ⟨5310, 22012, 131072⟩
  layout := ⟨0x66A0, 0x80, 0xa0, 0x80000, 0x7000, 0x10A0⟩
  image
    | .keygen => SigGolfCandidate.T3M.Images.keygenImage
    | .sign => I.sign
    | .expand => I.expand
    | .verify => I.verify
variable (I : Images)
@[simp] theorem submission_sizes : (submission I).sizes = ⟨5310, 22012, 131072⟩ := rfl
@[simp] theorem submission_layout : (submission I).layout = ⟨0x66A0, 0x80, 0xa0, 0x80000, 0x7000, 0x10A0⟩ := rfl
theorem message_after_witness : (submission I).layout.message = (submission I).layout.witness + 22016 := by
  rw [submission_layout]
@[simp] theorem submission_keygen : (submission I).image .keygen = SigGolfCandidate.T3M.Images.keygenImage := rfl
@[simp] theorem submission_sign : (submission I).image .sign = I.sign := rfl
@[simp] theorem submission_expand : (submission I).image .expand = I.expand := rfl
@[simp] theorem submission_verify : (submission I).image .verify = I.verify := rfl
end ClaudeWCT.W9.T3M

namespace ClaudeWCT.W9.T3M.Paired
open SigGolfCandidate.Legacy

def submission (I : Images) : Submission where
  sizes := ⟨5186, 22012, 131072⟩
  layout := ⟨0x66A0, 0x80, 0xa0, 0x80000, 0x7000, 0x10A0⟩
  image := (ClaudeWCT.W9.T3M.submission I).image

variable (I : Images)
@[simp] theorem submission_sizes : (submission I).sizes = ⟨5186, 22012, 131072⟩ := rfl
@[simp] theorem submission_layout : (submission I).layout = ⟨0x66A0, 0x80, 0xa0, 0x80000, 0x7000, 0x10A0⟩ := rfl
@[simp] theorem submission_image : (submission I).image = (ClaudeWCT.W9.T3M.submission I).image := rfl
@[simp] theorem submission_keygen : (submission I).image .keygen = SigGolfCandidate.T3M.Images.keygenImage := rfl
@[simp] theorem submission_sign : (submission I).image .sign = I.sign := rfl
@[simp] theorem submission_expand : (submission I).image .expand = I.expand := rfl
@[simp] theorem submission_verify : (submission I).image .verify = I.verify := rfl

end ClaudeWCT.W9.T3M.Paired
end
-- ==== merged from ClaudeWCT_W9_T3M_Final_Pending ====
section

section
namespace ClaudeWCT.W9.T3.SourceReplay
open OracleComp OracleSpec
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload digestSearch admissible
open SigGolfCandidate.T3.SourceReplay (HashOnly hashOnly_pure hashOnly_bind hashOnly_map hashOnly_mapM
  hashOnly_foldlM hashOnly_shortHash hashOnly_privatePair hashOnly_nodeHash fixedAnswers fixed_replay)
open ClaudeWCT.WCT9 (Signature Witness)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
@[aesop safe apply] theorem hashOnly_chain (index coord selected i start count : Nat) (value : Digest) :
    HashOnly (ClaudeWCT.WCT9.chain index coord selected i start count value) := by
  unfold ClaudeWCT.WCT9.chain; hashes
@[aesop safe apply] theorem hashOnly_chainC (index coord selected i start count : Nat) (pd : Digest × Digest)
    (value : Digest) : HashOnly (ClaudeWCT.WCT9.chainC index coord selected i start count pd value) := by
  unfold ClaudeWCT.WCT9.chainC; hashes
@[aesop safe apply] theorem hashOnly_leafHash (index coord selected : Nat) (ends : List Digest) :
    HashOnly (ClaudeWCT.WCT9.leafHash index coord selected ends) := by
  unfold ClaudeWCT.WCT9.leafHash; hashes
@[aesop safe apply] theorem hashOnly_forestPk (index : Nat) (pairs : List (Digest × Digest)) :
    HashOnly (ClaudeWCT.WCT9.forestPk index pairs) := by
  unfold ClaudeWCT.WCT9.forestPk; hashes
@[aesop safe apply] theorem hashOnly_ite' {α : Type} {c : Prop} [Decidable c] {p q : M α}
    (hp : HashOnly p) (hq : HashOnly q) : HashOnly (if c then p else q) := by
  split
  · exact hp
  · exact hq
@[aesop safe apply] theorem hashOnly_ftsSeedPair (index coord pair : Nat) :
    HashOnly (ClaudeWCT.WCT9.ftsSeedPair index coord pair) := by
  unfold ClaudeWCT.WCT9.ftsSeedPair; exact hashOnly_privatePair _ _ _ _ _
@[aesop safe apply] theorem hashOnly_lowerSeedPair (lay : Layer) (tree pair : Nat) :
    HashOnly (ClaudeWCT.WCT9.lowerSeedPair lay tree pair) := by
  unfold ClaudeWCT.WCT9.lowerSeedPair; exact hashOnly_privatePair _ _ _ _ _
theorem hashOnly_packedSecret (pairQuery : Nat → M (Digest × Digest)) (h : ∀ p, HashOnly (pairQuery p))
    (q : Nat) (carry : Digest) : HashOnly (ClaudeWCT.WCT9.packedSecret pairQuery q carry) := by
  unfold ClaudeWCT.WCT9.packedSecret
  split
  · exact hashOnly_bind (h _) fun _ => hashOnly_pure _
  · exact hashOnly_pure _
@[aesop safe apply] theorem hashOnly_packedSecret_fts (index coord q : Nat) (carry : Digest) :
    HashOnly (ClaudeWCT.WCT9.packedSecret (ClaudeWCT.WCT9.ftsSeedPair index coord) q carry) :=
  hashOnly_packedSecret _ (hashOnly_ftsSeedPair index coord) q carry
@[aesop safe apply] theorem hashOnly_packedSecret_lower (lay : Layer) (tree q : Nat) (carry : Digest) :
    HashOnly (ClaudeWCT.WCT9.packedSecret (ClaudeWCT.WCT9.lowerSeedPair lay tree) q carry) :=
  hashOnly_packedSecret _ (hashOnly_lowerSeedPair lay tree) q carry
@[aesop safe apply] theorem hashOnly_ftsCoefs (index coord : Nat) :
    HashOnly (ClaudeWCT.WCT9.ftsCoefs index coord) := by
  unfold ClaudeWCT.WCT9.ftsCoefs
  exact hashOnly_foldlM _ _ (fun acc j =>
    hashOnly_bind (hashOnly_ftsSeedPair index coord j) fun _ => hashOnly_pure _) _
@[aesop safe apply] theorem hashOnly_leafHashP (index coord selected : Nat) (pad : Digest) (ends : List Digest) :
    HashOnly (ClaudeWCT.WCT9.leafHashP index coord selected pad ends) := by
  unfold ClaudeWCT.WCT9.leafHashP; exact SigGolfCandidate.T3.SourceReplay.hashOnly_shortHash _
@[aesop safe apply] theorem hashOnly_buildChildF (index coord selected : Nat) (word : ClaudeWCT.WCT9.Rank)
    (coefs : List Digest) (padL : Digest) :
    HashOnly (ClaudeWCT.WCT9.buildChildF index coord selected word coefs padL) := by
  unfold ClaudeWCT.WCT9.buildChildF
  refine hashOnly_bind (hashOnly_foldlM _ _ (fun state i => ?_) _) fun state => ?_
  · exact hashOnly_bind (hashOnly_chain _ _ _ _ _ _ _) fun _ =>
      hashOnly_bind (hashOnly_chain _ _ _ _ _ _ _) fun _ => hashOnly_pure _
  · exact hashOnly_bind (hashOnly_leafHashP _ _ _ _ _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_wctNodeHash (coord index heap : Nat) (left right : Digest) :
    HashOnly (ClaudeWCT.WCT9.wctNodeHash coord index heap left right) := by
  unfold ClaudeWCT.WCT9.wctNodeHash; exact hashOnly_nodeHash _ _ _ _ _ _
/-- C1: the paired leaf / node / child (either half) only make public hash queries. -/
@[aesop safe apply] theorem hashOnly_ftsHash (heap : Nat) (input : HashInput) :
    HashOnly (ClaudeWCT.WCT9.ftsHash heap input) := by
  rw [ClaudeWCT.WCT9.ftsHash_eq]
  split
  · unfold ClaudeWCT.WCT9.highHash
    exact hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_publicHash _) fun _ => hashOnly_pure _
  · exact SigGolfCandidate.T3.SourceReplay.hashOnly_shortHash _
@[aesop safe apply] theorem hashOnly_leafHashH (heap index coord selected : Nat) (pad : Digest) (ends : List Digest) :
    HashOnly (ClaudeWCT.WCT9.leafHashH heap index coord selected pad ends) := by
  unfold ClaudeWCT.WCT9.leafHashH; exact hashOnly_ftsHash _ _
@[aesop safe apply] theorem hashOnly_wctNodeHashH (coord index heap : Nat) (left right : Digest) :
    HashOnly (ClaudeWCT.WCT9.wctNodeHashH coord index heap left right) := by
  unfold ClaudeWCT.WCT9.wctNodeHashH; exact hashOnly_ftsHash _ _
@[aesop safe apply] theorem hashOnly_buildChildH (heap index coord selected : Nat) (word : ClaudeWCT.WCT9.Rank)
    (coefs : List Digest) (padL : Digest) :
    HashOnly (ClaudeWCT.WCT9.buildChildH heap index coord selected word coefs padL) := by
  unfold ClaudeWCT.WCT9.buildChildH
  refine hashOnly_bind (hashOnly_foldlM _ _ (fun state i => ?_) _) fun state => ?_
  · exact hashOnly_bind (hashOnly_chainC _ _ _ _ _ _ _ _) fun _ =>
      hashOnly_bind (hashOnly_chainC _ _ _ _ _ _ _ _) fun _ => hashOnly_pure _
  · exact hashOnly_bind (hashOnly_chainC _ _ _ _ _ _ _ _) fun _ =>
      hashOnly_bind (hashOnly_chainC _ _ _ _ _ _ _ _) fun _ =>
      hashOnly_bind (hashOnly_leafHashH _ _ _ _ _ _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_wctTopHash (coord index heap : Nat) (left pad right : Digest) :
    HashOnly (ClaudeWCT.WCT9.wctTopHash coord index heap left pad right) := by
  unfold ClaudeWCT.WCT9.wctTopHash ClaudeWCT.WCT9.highHash
  exact hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_publicHash _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_wctHeapNode (coord index heap : Nat) (padR left right : Digest) :
    HashOnly (ClaudeWCT.WCT9.wctHeapNode coord index heap padR left right) := by
  unfold ClaudeWCT.WCT9.wctHeapNode
  exact hashOnly_ite' (hashOnly_wctTopHash _ _ _ _ _ _) (hashOnly_wctNodeHash _ _ _ _ _)
@[aesop safe apply] theorem hashOnly_heapBuild (index coord : Nat) (padR : Digest) (leaves : List Digest) :
    HashOnly (ClaudeWCT.WCT9.heapBuild index coord padR leaves) := by
  unfold ClaudeWCT.WCT9.heapBuild
  exact hashOnly_foldlM _ _ (fun nodes heap =>
    hashOnly_bind (hashOnly_wctHeapNode coord index heap padR _ _) fun _ => hashOnly_pure _) _
@[aesop safe apply] theorem hashOnly_buildCoordinateF (index : Nat) (coord : ClaudeWCT.WCT9.Coord)
    (selected : ClaudeWCT.WCT9.Child) (word : ClaudeWCT.WCT9.Rank) (prev : Digest × Digest) :
    HashOnly (ClaudeWCT.WCT9.buildCoordinateF index coord selected word prev) := by
  unfold ClaudeWCT.WCT9.buildCoordinateF
  refine hashOnly_bind (hashOnly_ftsCoefs index coord.val) fun coefs => ?_
  refine hashOnly_bind (hashOnly_foldlM _ _ (fun state j => ?_) _) fun state => ?_
  · refine hashOnly_bind (hashOnly_buildChildF index coord.val j word _ prev.1) fun r => ?_
    rcases r with ⟨root, values⟩
    exact hashOnly_pure _
  · exact hashOnly_bind (hashOnly_heapBuild index coord.val prev.2 state.1) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_buildLeafP (lay : Layer) (tree leaf : Nat) (digits : List Nat)
    (carry : Digest) : HashOnly (ClaudeWCT.WCT9.buildLeafP lay tree leaf digits carry) := by
  unfold ClaudeWCT.WCT9.buildLeafP
  refine hashOnly_bind (hashOnly_foldlM _ _ (fun state i => ?_) _) fun state => ?_
  · refine hashOnly_bind (hashOnly_packedSecret_lower _ _ _ _) fun r => ?_
    rcases r with ⟨seed, carry'⟩
    exact hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_chain _ _ _ _ _ _ _) fun _ =>
      hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_chain _ _ _ _ _ _ _) fun _ => hashOnly_pure _
  · exact hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_leafHash _ _ _ _) fun _ => hashOnly_pure _
/-! C2/C3: the half-selecting hashes of the current scheme make the same single query as `shortHash`. -/
@[aesop safe apply] theorem hashOnly_halfHash (high : Bool) (input : HashInput) :
    HashOnly (ClaudeWCT.WCT9.halfHash high input) := by
  rw [ClaudeWCT.WCT9.halfHash_eq]
  exact hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_publicHash _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_chainW (lay : Layer) (tree leaf i start count : Nat) (value : Digest) :
    HashOnly (ClaudeWCT.WCT9.chainW lay tree leaf i start count value) := by
  unfold ClaudeWCT.WCT9.chainW
  exact hashOnly_foldlM _ _ (fun _ _ => hashOnly_halfHash _ _) _
@[aesop safe apply] theorem hashOnly_lowerLeafHash (lay : Layer) (tree leaf : Nat) (ends : List Digest) :
    HashOnly (ClaudeWCT.WCT9.lowerLeafHash lay tree leaf ends) := by
  unfold ClaudeWCT.WCT9.lowerLeafHash ClaudeWCT.WCT9.leafHashW ClaudeWCT.WCT9.lowerHash
  exact hashOnly_halfHash _ _
@[aesop safe apply] theorem hashOnly_lowerNodeHash (lay tree heap : Nat) (left right : Digest) :
    HashOnly (ClaudeWCT.WCT9.lowerNodeHash lay tree heap left right) := by
  unfold ClaudeWCT.WCT9.lowerNodeHash ClaudeWCT.WCT9.lowerHash
  exact hashOnly_halfHash _ _
@[aesop safe apply] theorem hashOnly_lowerNodeHashN (lay tree heap n : Nat) (left right : Digest) :
    HashOnly (ClaudeWCT.WCT9.lowerNodeHashN lay tree heap n left right) := by
  unfold ClaudeWCT.WCT9.lowerNodeHashN ClaudeWCT.WCT9.lowerHash
  exact hashOnly_halfHash _ _
theorem hashOnly_lowerNonceSearch (lay tree heap : Nat) (left right : Digest) :
    ∀ fuel n, HashOnly (ClaudeWCT.WCT9.lowerNonceSearch lay tree heap left right fuel n) := by
  intro fuel
  induction fuel with
  | zero => intro n; unfold ClaudeWCT.WCT9.lowerNonceSearch
            exact hashOnly_bind (hashOnly_lowerNodeHashN _ _ _ _ _ _) fun _ => hashOnly_pure _
  | succ fuel ih =>
      intro n; unfold ClaudeWCT.WCT9.lowerNonceSearch
      refine hashOnly_bind (hashOnly_lowerNodeHashN _ _ _ _ _ _) fun _ => ?_
      split
      · exact hashOnly_pure _
      · exact ih _
@[aesop safe apply] theorem hashOnly_lowerNodeAt (lay tree heap : Nat) (left right : Digest) :
    HashOnly (ClaudeWCT.WCT9.lowerNodeAt lay tree heap left right) := by
  unfold ClaudeWCT.WCT9.lowerNodeAt
  split
  · exact hashOnly_map _ (hashOnly_lowerNodeHash _ _ _ _ _)
  · exact hashOnly_lowerNonceSearch _ _ _ _ _ _ _
@[aesop safe apply] theorem hashOnly_lowerNodeG (lay tree heap : Nat) (left right : Digest) :
    HashOnly (ClaudeWCT.WCT9.lowerNodeG lay tree heap left right) := by
  unfold ClaudeWCT.WCT9.lowerNodeG
  exact hashOnly_map _ (hashOnly_lowerNodeAt _ _ _ _ _)
@[aesop safe apply] theorem hashOnly_lowerLevel (lay tree h level : Nat) (nodes : List Digest) :
    HashOnly (ClaudeWCT.WCT9.lowerLevel lay tree h level nodes) := by
  unfold ClaudeWCT.WCT9.lowerLevel; hashes
@[aesop safe apply] theorem hashOnly_buildLeafPF (lay : Layer) (tree leaf : Nat) (digits : List Nat)
    (carry : List Digest) : HashOnly (ClaudeWCT.WCT9.buildLeafPF lay tree leaf digits carry) := by
  unfold ClaudeWCT.WCT9.buildLeafPF
  refine hashOnly_bind ?_ fun cc => ?_
  · unfold ClaudeWCT.WCT9.lowerCoefs ClaudeWCT.WCT9.lowerFamCoefs
    split
    · exact hashOnly_bind (hashOnly_bind (hashOnly_foldlM _ _ (fun acc j =>
        hashOnly_bind (hashOnly_lowerSeedPair _ _ _) fun _ => hashOnly_pure _) _) fun _ => hashOnly_pure _)
        fun _ => hashOnly_pure _
    · exact hashOnly_pure _
  rcases cc with ⟨coefs, carry'⟩
  refine hashOnly_bind (hashOnly_foldlM _ _ (fun state i => ?_) _) fun state => ?_
  · exact hashOnly_bind (hashOnly_chainW _ _ _ _ _ _ _) fun _ =>
      hashOnly_bind (hashOnly_chainW _ _ _ _ _ _ _) fun _ => hashOnly_pure _
  · exact hashOnly_bind (hashOnly_lowerLeafHash _ _ _ _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_buildLevelsBelow (tag lay tree h : Nat) (leaves : List Digest) :
    HashOnly (ClaudeWCT.WCT9.buildLevelsBelow tag lay tree h leaves) := by
  unfold ClaudeWCT.WCT9.buildLevelsBelow; hashes
@[aesop safe apply] theorem hashOnly_buildTreeP (lay : Layer) (tree selected : Nat) (digits : List Nat) :
    HashOnly (ClaudeWCT.WCT9.buildTreeP lay tree selected digits) := by
  unfold ClaudeWCT.WCT9.buildTreeP
  refine hashOnly_bind (hashOnly_foldlM _ _ (fun state leaf => ?_) _) fun state => ?_
  · refine hashOnly_bind (hashOnly_buildLeafPF lay tree leaf _ _) fun r => ?_
    rcases r with ⟨⟨root, values⟩, carry⟩
    exact hashOnly_pure _
  · exact hashOnly_bind (hashOnly_buildLevelsBelow _ _ _ _ _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_digestSearch (rho : Digest) (message : Message) (counter fuel : Nat) :
    HashOnly (ClaudeWCT.WCT9.digestSearch rho message counter fuel) := by
  induction fuel generalizing counter with
  | zero => unfold ClaudeWCT.WCT9.digestSearch; hashes
  | succ fuel ih => unfold ClaudeWCT.WCT9.digestSearch; hashes
@[aesop safe apply] theorem hashOnly_openingStep (index : Nat) (output : HashOutput)
    (state : List ClaudeWCT.WCT9.Opening × List (Digest × Digest)) (coord : ClaudeWCT.WCT9.Coord) :
    HashOnly (ClaudeWCT.WCT9.openingStep index output state coord) := by
  unfold ClaudeWCT.WCT9.openingStep; hashes
@[aesop safe apply] theorem hashOnly_forestRows (index : Nat) (output : HashOutput) :
    HashOnly (ClaudeWCT.WCT9.forestRows index output) := by
  unfold ClaudeWCT.WCT9.forestRows; hashes
@[aesop safe apply] theorem hashOnly_signForest (index : Nat) (output : HashOutput) :
    HashOnly (ClaudeWCT.WCT9.signForest index output) := by
  unfold ClaudeWCT.WCT9.signForest; hashes
@[aesop safe apply] theorem hashOnly_recoverCoordinate (sig : Signature) (index : Nat) (output : HashOutput)
    (coord : ClaudeWCT.WCT9.Coord) (prev : Digest × Digest) :
    HashOnly (ClaudeWCT.WCT9.recoverCoordinate sig index output coord prev) := by
  unfold ClaudeWCT.WCT9.recoverCoordinate; hashes
@[aesop safe apply] theorem hashOnly_recoverFts (sig : Signature) (index : Nat) (output : HashOutput) :
    HashOnly (ClaudeWCT.WCT9.recoverFts sig index output) := by
  unfold ClaudeWCT.WCT9.recoverFts ClaudeWCT.WCT9.recoverFtsFrom; hashes
@[aesop safe apply] theorem hashOnly_encodingHash (lay : Layer) (input : HashInput) :
    HashOnly (ClaudeWCT.WCT9.encodingHash lay input) := by
  exact (ClaudeWCT.WCT9.allQueries_encodingHash_iff lay input _).mpr (hashOnly_shortHash input)
@[aesop safe apply] theorem hashOnly_verificationHash (lay : Layer) (high : Bool) (input : HashInput) :
    HashOnly (ClaudeWCT.WCT9.verificationHash lay high input) := by
  exact (ClaudeWCT.WCT9.allQueries_verificationHash_iff lay high input _).mpr (hashOnly_shortHash input)
@[aesop safe apply] theorem hashOnly_layerCounterSearch (lay : Layer) (tree leaf : Nat)
    (msg : ClaudeWCT.WCT9.LayerMsg) (counter fuel : Nat) :
    HashOnly (ClaudeWCT.WCT9.layerCounterSearch lay tree leaf msg counter fuel) := by
  induction fuel generalizing counter with
  | zero => unfold ClaudeWCT.WCT9.layerCounterSearch; hashes
  | succ fuel ih => unfold ClaudeWCT.WCT9.layerCounterSearch; hashes
@[aesop safe apply] theorem hashOnly_signLayersBC (cache : Cache) (index n : Nat) (msg : ClaudeWCT.WCT9.LayerMsg) :
    HashOnly (ClaudeWCT.WCT9.signLayersBC cache index n msg) := by
  induction n generalizing msg with
  | zero => unfold ClaudeWCT.WCT9.signLayersBC; hashes
  | succ n ih => unfold ClaudeWCT.WCT9.signLayersBC; hashes
@[aesop safe apply] theorem hashOnly_recoverLayerPair (sig : Signature) (index : Nat) (lay : Layer)
    (digits : List Nat) : HashOnly (ClaudeWCT.WCT9.recoverLayerPair sig index lay digits) := by
  unfold ClaudeWCT.WCT9.recoverLayerPair; hashes
@[aesop safe apply] theorem hashOnly_recoverLayerPair0 (sig : Signature) (index : Nat) (lay : Layer)
    (digits : List Nat) : HashOnly (ClaudeWCT.WCT9.recoverLayerPair0 sig index lay digits) := by
  unfold ClaudeWCT.WCT9.recoverLayerPair0; hashes
@[aesop safe apply] theorem hashOnly_recoverLayerPairW (sig : Signature) (index : Nat) (lay : Layer)
    (digits : List Nat) : HashOnly (ClaudeWCT.WCT9.recoverLayerPairW sig index lay digits) := by
  unfold ClaudeWCT.WCT9.recoverLayerPairW; hashes
@[aesop safe apply] theorem hashOnly_recoverLayerPairV (sig : Signature) (nonces : List Nat) (index : Nat)
    (lay : Layer) (digits : List Nat) :
    HashOnly (ClaudeWCT.WCT9.recoverLayerPairV sig nonces index lay digits) := by
  unfold ClaudeWCT.WCT9.recoverLayerPairV; hashes
@[aesop safe apply] theorem hashOnly_recoverLayerPairGuardV (sig : Signature) (nonces : List Nat) (index : Nat)
    (lay : Layer) (answer : Digest) (digits : List Nat) :
    HashOnly (ClaudeWCT.WCT9.recoverLayerPairGuardV sig nonces index lay answer digits) := by
  unfold ClaudeWCT.WCT9.recoverLayerPairGuardV ClaudeWCT.WCT9.lowerGuardedRun
  hashes
@[aesop safe apply] theorem hashOnly_expandLayersBC (sig : Signature) (index n : Nat)
    (msg : ClaudeWCT.WCT9.LayerMsg) : HashOnly (ClaudeWCT.WCT9.expandLayersBC sig index n msg) := by
  induction n generalizing msg with
  | zero => unfold ClaudeWCT.WCT9.expandLayersBC; hashes
  | succ n ih => unfold ClaudeWCT.WCT9.expandLayersBC; hashes
@[aesop safe apply] theorem hashOnly_verifyTop (sig : Signature) (index : Nat) (answer : Digest) :
    HashOnly (ClaudeWCT.WCT9.verifyTop sig index answer) := by
  unfold ClaudeWCT.WCT9.verifyTop
  exact ClaudeWCT.W9.T3M.allQ_topDecodeRun _ _ _
    (fun _ _ => SigGolfCandidate.T3.SourceReplay.hashOnly_layChain _ _ _ _ _ _ _) fun _ =>
      hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_leafHash _ _ _ _) fun _ =>
        hashOnly_foldlM _ _ (fun _ _ => hashOnly_nodeHash _ _ _ _ _ _) _
@[aesop safe apply] theorem hashOnly_recoverLayerPairGuard (sig : Signature) (index : Nat) (lay : Layer)
    (answer : Digest) (digits : List Nat) :
    HashOnly (ClaudeWCT.WCT9.recoverLayerPairGuard sig index lay answer digits) := by
  unfold ClaudeWCT.WCT9.recoverLayerPairGuard ClaudeWCT.WCT9.lowerGuardedRun
  hashes
@[aesop safe apply] theorem hashOnly_verifyLayersBC (w : Witness) (index n : Nat)
    (msg : ClaudeWCT.WCT9.LayerMsg) : HashOnly (ClaudeWCT.WCT9.verifyLayersBC w index n msg) := by
  induction n generalizing msg with
  | zero => unfold ClaudeWCT.WCT9.verifyLayersBC; hashes
  | succ n ih => unfold ClaudeWCT.WCT9.verifyLayersBC; hashes
-- img-v6: `searchLimit lay = (lay.val + 3)/2 * 2^20` would let aesop's whnf unfold `Nat.mul` 2^20 times.
attribute [local irreducible] ClaudeWCT.WCT9.searchLimit in
@[aesop safe apply] theorem hashOnly_signPayloadWith (limit : Nat) (cache : Cache) (message : Message) :
    HashOnly (ClaudeWCT.WCT9.signPayloadWith limit cache message) := by
  unfold ClaudeWCT.WCT9.signPayloadWith; hashes
attribute [local irreducible] ClaudeWCT.WCT9.searchLimit in
@[aesop safe apply] theorem hashOnly_signWith (limit : Nat) (cache : Cache) (message : Message) :
    HashOnly (ClaudeWCT.WCT9.signWith limit cache message) := by
  unfold ClaudeWCT.WCT9.signWith; hashes
attribute [local irreducible] ClaudeWCT.WCT9.searchLimit in
@[aesop safe apply] theorem hashOnly_expandWith (limit : Nat) (message : Message) (pk : Digest)
    (sig : Signature) : HashOnly (ClaudeWCT.WCT9.expandWith limit message pk sig) := by
  unfold ClaudeWCT.WCT9.expandWith; hashes
@[aesop safe apply] theorem hashOnly_verifyWith (limit : Nat) (message : Message) (pk : Digest)
    (w : Witness) : HashOnly (ClaudeWCT.WCT9.verifyWith limit message pk w) := by
  unfold ClaudeWCT.WCT9.verifyWith; hashes
@[aesop safe apply] theorem hashOnly_signPayload (cache : Cache) (message : Message) :
    HashOnly (ClaudeWCT.WCT9.Rev3.signPayload cache message) :=
  hashOnly_signPayloadWith _ cache message
@[aesop safe apply] theorem hashOnly_sign (cache : Cache) (message : Message) :
    HashOnly (ClaudeWCT.WCT9.Rev3.sign cache message) :=
  hashOnly_signWith _ cache message
theorem hashOnly_topFold (sig : Signature) (index : Nat) (digits : List Nat) :
    HashOnly (ClaudeWCT.WCT9.topFold sig index digits) := by
  unfold ClaudeWCT.WCT9.topFold ClaudeWCT.WCT9.topEnds
  refine hashOnly_bind (hashOnly_mapM _ _ fun i => SigGolfCandidate.T3.SourceReplay.hashOnly_layChain _ _ _ _ _ _ _)
    fun ends => ?_
  refine hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_leafHash _ _ _ _) fun value => ?_
  exact hashOnly_foldlM _ _ (fun v j => by unfold ClaudeWCT.WCT9.topStep; exact hashOnly_nodeHash _ _ _ _ _ _) _
theorem hashOnly_topNonceSearch (h heap : Nat) (l r : Digest) :
    ∀ fuel n, HashOnly (SigGolfCandidate.T3.topNonceSearch h heap l r fuel n)
  | 0, n => by
      unfold SigGolfCandidate.T3.topNonceSearch SigGolfCandidate.T3.topNodeHashN
      exact hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_projHash _ _) fun _ => hashOnly_pure _
  | fuel + 1, n => by
      unfold SigGolfCandidate.T3.topNonceSearch
      refine hashOnly_bind (by unfold SigGolfCandidate.T3.topNodeHashN
                               exact SigGolfCandidate.T3.SourceReplay.hashOnly_projHash _ _) fun _ => ?_
      split
      · exact hashOnly_pure _
      · exact hashOnly_topNonceSearch h heap l r fuel (n + 1)
theorem hashOnly_topFoldN (sig : Signature) (index : Nat) (digits : List Nat) :
    HashOnly (ClaudeWCT.WCT9.topFoldN sig index digits) := by
  unfold ClaudeWCT.WCT9.topFoldN ClaudeWCT.WCT9.topEnds
  refine hashOnly_bind (hashOnly_mapM _ _ fun i => SigGolfCandidate.T3.SourceReplay.hashOnly_layChain _ _ _ _ _ _ _)
    fun ends => ?_
  refine hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_leafHash _ _ _ _) fun value => ?_
  exact hashOnly_foldlM _ _ (fun v j => by
    unfold ClaudeWCT.WCT9.topStepN SigGolfCandidate.T3.topNodeAt
    exact hashOnly_bind (hashOnly_topNonceSearch _ _ _ _ _ _) fun _ => hashOnly_pure _) _
@[aesop safe apply] theorem hashOnly_verifyTopN (sig : Signature) (nonces : List Nat) (index : Nat) (answer : Digest) :
    HashOnly (ClaudeWCT.WCT9.verifyTopN sig nonces index answer) := by
  unfold ClaudeWCT.WCT9.verifyTopN
  exact ClaudeWCT.W9.T3M.allQ_topDecodeRun _ _ _
    (fun _ _ => SigGolfCandidate.T3.SourceReplay.hashOnly_layChain _ _ _ _ _ _ _) fun _ =>
      hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_leafHash _ _ _ _) fun _ =>
        hashOnly_foldlM _ _ (fun _ j => by
          dsimp only
          split
          · unfold SigGolfCandidate.T3.topNodeHashN
            exact SigGolfCandidate.T3.SourceReplay.hashOnly_projHash _ _
          · exact hashOnly_nodeHash _ _ _ _ _ _) _
theorem hashOnly_topNode (index : Nat) (v o : Digest) : HashOnly (ClaudeWCT.WCT9.topNode index v o) := by
  unfold ClaudeWCT.WCT9.topNode; exact hashOnly_nodeHash _ _ _ _ _ _
theorem hashOnly_expandLayersT (sig : Signature) (index : Nat) (o : Digest) (n : Nat)
    (msg : ClaudeWCT.WCT9.LayerMsg) : HashOnly (ClaudeWCT.WCT9.expandLayersT sig index o n msg) := by
  induction n generalizing msg with
  | zero => unfold ClaudeWCT.WCT9.expandLayersT; exact hashOnly_pure _
  | succ n ih =>
    unfold ClaudeWCT.WCT9.expandLayersT
    refine hashOnly_bind (hashOnly_layerCounterSearch _ _ _ _ _ _) fun r => ?_
    rcases r with _ | ⟨counter, digits⟩
    · exact hashOnly_pure _
    · exact hashOnly_ite' (hashOnly_bind (hashOnly_topFold _ _ _) fun _ =>
          hashOnly_bind (hashOnly_topNode _ _ _) fun _ => hashOnly_pure _)
        (hashOnly_bind (hashOnly_recoverLayerPair _ _ _ _) fun _ => hashOnly_bind (ih _) fun r => by
          rcases r with _ | ⟨v, root, cs⟩ <;> exact hashOnly_pure _)
theorem hashOnly_searchTop (index : Nat) (v sib pk : Digest) (fuel c : Nat) :
    HashOnly (ClaudeWCT.WCT9.searchTop index v sib pk fuel c) := by
  induction fuel generalizing c with
  | zero => unfold ClaudeWCT.WCT9.searchTop; exact hashOnly_pure _
  | succ fuel ih =>
    unfold ClaudeWCT.WCT9.searchTop
    exact hashOnly_bind (hashOnly_topNode _ _ _) fun _ => hashOnly_ite' (hashOnly_pure _) (ih _)
theorem hashOnly_expandS (limit : Nat) (message : Message) (pk : Digest) (sig : Signature) :
    HashOnly (ClaudeWCT.WCT9.expandS limit message pk sig) := by
  unfold ClaudeWCT.WCT9.expandS
  refine hashOnly_bind (hashOnly_digestSearch _ _ _ _) fun r => ?_
  rcases r with _ | ⟨counter, output⟩
  · exact hashOnly_pure _
  refine hashOnly_bind (hashOnly_recoverFts _ _ _) fun root => ?_
  refine hashOnly_bind (hashOnly_expandLayersT _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨v, root', cs⟩
  · exact hashOnly_pure _
  refine hashOnly_ite' (hashOnly_pure _) (hashOnly_bind (hashOnly_searchTop _ _ _ _ _ _) fun r => ?_)
  rcases r with _ | c <;> exact hashOnly_pure _
@[aesop safe apply] theorem hashOnly_expand (message : Message) (pk : Digest) (sig : Signature) :
    HashOnly (ClaudeWCT.WCT9.Rev3.expand message pk sig) := by
  unfold ClaudeWCT.WCT9.Rev3.expand
  exact hashOnly_map _ (hashOnly_expandS _ message pk sig)
@[aesop safe apply] theorem hashOnly_verify (message : Message) (pk : Digest) (w : Witness) :
    HashOnly (ClaudeWCT.WCT9.Rev3.verify message pk w) :=
  hashOnly_verifyWith _ message pk w
theorem sign_replay (secret : BitVec 256) (hash : QueryImpl SphincsSecurity.HashSpec Id)
    (cache : Cache) (message : Message) :
    simulateQ (unifFwdAnswerImpl hash) (realize secret (ClaudeWCT.WCT9.Rev3.sign cache message)) =
      pure (evalWithAnswerFn (fixedAnswers secret hash) (ClaudeWCT.WCT9.Rev3.sign cache message)) :=
  fixed_replay secret hash _ (hashOnly_sign cache message)
theorem expand_replay (secret : BitVec 256) (hash : QueryImpl SphincsSecurity.HashSpec Id)
    (message : Message) (pk : Digest) (sig : Signature) :
    simulateQ (unifFwdAnswerImpl hash) (realize secret (ClaudeWCT.WCT9.Rev3.expand message pk sig)) =
      pure (evalWithAnswerFn (fixedAnswers secret hash) (ClaudeWCT.WCT9.Rev3.expand message pk sig)) :=
  fixed_replay secret hash _ (hashOnly_expand message pk sig)
theorem verify_replay (secret : BitVec 256) (hash : QueryImpl SphincsSecurity.HashSpec Id)
    (message : Message) (pk : Digest) (w : Witness) :
    simulateQ (unifFwdAnswerImpl hash) (realize secret (ClaudeWCT.WCT9.Rev3.verify message pk w)) =
      pure (evalWithAnswerFn (fixedAnswers secret hash) (ClaudeWCT.WCT9.Rev3.verify message pk w)) :=
  fixed_replay secret hash _ (hashOnly_verify message pk w)
end ClaudeWCT.W9.T3.SourceReplay
end
section
namespace ClaudeWCT.W9.T3.NonceSampling
open OracleComp OracleSpec ENNReal
open SphincsSecurity.Seeded
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload digestSearch admissible
open ClaudeWCT.W9.T3.QuerySpace
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
abbrev NonceOutputs := Message → HashOutput
abbrev SearchOutputs := SearchKey → HashOutput
abbrev QueryKey := Message ⊕ SearchKey
@[irreducible] noncomputable def nonceSampler : SampleableType NonceOutputs :=
  Derivation.outputSampler Message
@[irreducible] noncomputable def combinedSampler : SampleableType (QueryKey → HashOutput) :=
  Derivation.outputSampler QueryKey
noncomputable local instance : SampleableType NonceOutputs := nonceSampler
noncomputable local instance : SampleableType SearchOutputs := Presampling.tableSampler
noncomputable local instance : SampleableType (QueryKey → HashOutput) := combinedSampler
def nonceInputs (secret : BitVec 256) (message : Message) : HashInput :=
  privateInput secret (.inr (.inl message))
theorem nonceInputs_injective (secret : BitVec 256) : Function.Injective (nonceInputs secret) := by
  intro a b he
  exact Sum.inl.inj (Sum.inr.inj (privateInput_injective secret he))
theorem nonceInputs_length (secret : BitVec 256) (message : Message) :
    (nonceInputs secret message).length = 128 := by
  simp only [nonceInputs, privateInput_nonce, List.length_append, SphincsSecurity.bytesLE_length,
    zero16, List.length_replicate]
theorem nonceInputs_ne_searchQuery (secret : BitVec 256) (message : Message) (key : SearchKey) :
    nonceInputs secret message ≠ searchQuery key := by
  intro he
  have hl := congrArg List.length he
  rw [nonceInputs_length, searchQuery_length] at hl
  omega
def combinedInputs (secret : BitVec 256) : QueryKey → HashInput :=
  Sum.elim (nonceInputs secret) searchQuery
theorem combinedInputs_injective (secret : BitVec 256) : Function.Injective (combinedInputs secret) := by
  intro a b he
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (nonceInputs_injective secret he)
    | inr b => exact False.elim (nonceInputs_ne_searchQuery secret a b he)
  | inr a =>
    cases b with
    | inl b => exact False.elim (nonceInputs_ne_searchQuery secret b a he.symm)
    | inr b => exact congrArg Sum.inr (searchQuery_injective he)
noncomputable def preparedCache (secret : BitVec 256)
    (nonceOutputs : NonceOutputs) (searchOutputs : SearchOutputs) : QueryCache SphincsSecurity.HashSpec :=
  cacheTable ∅ (combinedInputs secret) (Sum.elim nonceOutputs searchOutputs)
theorem preparedCache_nonce (secret : BitVec 256) (nonceOutputs : NonceOutputs)
    (searchOutputs : SearchOutputs) (message : Message) :
    preparedCache secret nonceOutputs searchOutputs (nonceInputs secret message) = some (nonceOutputs message) :=
  cacheTable_apply ∅ (combinedInputs secret) (combinedInputs_injective secret)
    (Sum.elim nonceOutputs searchOutputs) (.inl message)
theorem preparedCache_search (secret : BitVec 256) (nonceOutputs : NonceOutputs)
    (searchOutputs : SearchOutputs) (key : SearchKey) :
    preparedCache secret nonceOutputs searchOutputs (searchQuery key) = some (searchOutputs key) :=
  cacheTable_apply ∅ (combinedInputs secret) (combinedInputs_injective secret)
    (Sum.elim nonceOutputs searchOutputs) (.inr key)
theorem combined_uniform :
    𝒮[($ᵗ (QueryKey → HashOutput) : ProbComp _)] =
    𝒮[do
      let nonces ← ($ᵗ NonceOutputs : ProbComp _)
      let searches ← ($ᵗ SearchOutputs : ProbComp _)
      pure (Sum.elim nonces searches)] := by
  classical
  let : Fintype SearchOutputs := @Pi.instFintype SearchKey (fun _ => HashOutput)
    (Classical.decEq SearchKey) inferInstance (fun _ => inferInstance)
  let : Fintype NonceOutputs := @Pi.instFintype Message (fun _ => HashOutput)
    (Classical.decEq Message) inferInstance (fun _ => inferInstance)
  let split : (QueryKey → HashOutput) ≃ NonceOutputs × SearchOutputs :=
    Equiv.sumArrowEquivProdArrow Message SearchKey HashOutput
  have he := evalSPMF_map_bijective_uniform_cross
    (α := NonceOutputs × SearchOutputs) (β := QueryKey → HashOutput) split.symm split.symm.bijective
  have hp := evalDist_independent_uniform_pair (α := NonceOutputs) (β := SearchOutputs)
  rw [evalSPMF_map, ← hp] at he
  simpa only [evalSPMF_bind, evalSPMF_pure, map_bind, map_pure, split,
    Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk] using he.symm
theorem presample_combined {α : Type} (secret : BitVec 256) (program : M α) :
    𝒮[(simulateQ SphincsSecurity.romImpl (realize secret program)).run' ∅] =
    𝒮[do
      let outputs ← ($ᵗ (QueryKey → HashOutput) : ProbComp _)
      (simulateQ SphincsSecurity.romImpl (realize secret program)).run'
        (cacheTable ∅ (combinedInputs secret) outputs)] := by
  let : SampleableType (QueryKey → SphincsSecurity.HashOutput) := combinedSampler
  let preparation : OracleComp SphincsSecurity.OracleWorld (QueryKey → HashOutput) :=
    liftM (queryTable (R := SphincsSecurity.HashOutput) (combinedInputs secret))
  have hprep : (simulateQ SphincsSecurity.romImpl preparation).run ∅ =
      (simulateQ randomOracle (queryTable (R := SphincsSecurity.HashOutput) (combinedInputs secret))).run ∅ := by
    exact congrArg (fun run => run.run (∅ : QueryCache SphincsSecurity.HashSpec))
      (QueryImpl.simulateQ_add_liftM_right (unifFwdImpl SphincsSecurity.HashSpec)
        (randomOracle (spec := SphincsSecurity.HashSpec))
        (queryTable (R := SphincsSecurity.HashOutput) (combinedInputs secret)))
  rw [evalDist_presample_computation (realize secret program) preparation ∅, hprep,
    evalSPMF_bind, evalDist_queryTable_fresh (R := SphincsSecurity.HashOutput)
      (combinedInputs secret) (combinedInputs_injective secret) ∅ (fun _ => rfl)]
  simp only [evalSPMF_map, bind_map_left]
  rw [evalSPMF_bind]
  congr 1
theorem presample_source {α : Type} (secret : BitVec 256) (program : M α) :
    𝒮[(simulateQ SphincsSecurity.romImpl (realize secret program)).run' ∅] =
    𝒮[do
      let nonceOutputs ← ($ᵗ NonceOutputs : ProbComp _)
      let searchOutputs ← ($ᵗ SearchOutputs : ProbComp _)
      (simulateQ SphincsSecurity.romImpl (realize secret program)).run'
        (preparedCache secret nonceOutputs searchOutputs)] := by
  rw [presample_combined, evalSPMF_bind, combined_uniform]
  simp only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind]
  rfl
end ClaudeWCT.W9.T3.NonceSampling
end
section
namespace ClaudeWCT.W9.T3.Completeness
open OracleComp OracleSpec ENNReal
open ClaudeWCT.WCT9 (Signature Witness)
open ClaudeWCT.WCT9.Rev3 (sign expand verify signPayload)
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload digestSearch admissible
open SigGolfCandidate.T3.SourceReplay (HashOnly hashOnly_pure hashOnly_bind hashOnly_foldlM hashOnly_keygen
  fixedAnswers fixed_replay)
open ClaudeWCT.W9.T3.SourceReplay (hashOnly_sign hashOnly_expand hashOnly_verify)
open ClaudeWCT.W9.T3.QuerySpace (SearchKey searchQuery)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def honestProgram (message : Message) : M Bool := do
  let keys ← keygen
  let sig ← sign keys.2 message
  match sig with
  | none => pure false
  | some sig =>
    let witness ← expand message keys.1 sig
    match witness with
    | none => pure false
    | some witness => verify message keys.1 witness
noncomputable def everyMessageProgram : M Bool :=
  (Finset.univ : Finset Message).toList.foldlM (fun accepted message => do
    let result ← honestProgram message
    pure (accepted && result)) true
theorem hashOnly_honestProgram (message : Message) : HashOnly (honestProgram message) := by
  unfold honestProgram
  apply hashOnly_bind hashOnly_keygen
  intro keys
  apply hashOnly_bind (hashOnly_sign keys.2 message)
  intro sig
  cases sig with
  | none => exact hashOnly_pure false
  | some sig =>
    apply hashOnly_bind (hashOnly_expand message keys.1 sig)
    intro witness
    cases witness with
    | none => exact hashOnly_pure false
    | some witness => exact hashOnly_verify message keys.1 witness
theorem hashOnly_everyMessageProgram : HashOnly everyMessageProgram := by
  apply hashOnly_foldlM
  intro accepted message
  exact hashOnly_bind (hashOnly_honestProgram message) fun _ => hashOnly_pure _
theorem everyMessageProgram_true (answers : SigGolfCandidate.T3.Correctness.Answers)
    (hall : ∀ message, evalWithAnswerFn answers (honestProgram message) = true) :
    evalWithAnswerFn answers everyMessageProgram = true := by
  have hf : ∀ messages : List Message, ∀ accepted : Bool,
      evalWithAnswerFn answers (messages.foldlM (fun accepted message => do
        let result ← honestProgram message
        pure (accepted && result)) accepted) = accepted := by
    intro messages
    induction messages with
    | nil => intro accepted; rfl
    | cons message messages ih =>
      intro accepted
      simp only [List.foldlM_cons, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hall, Bool.and_true]
      exact ih accepted
  exact hf _ true
noncomputable local instance : SampleableType (SearchKey → HashOutput) :=
  Presampling.tableSampler
theorem failure_le_bad_table (secret : BitVec 256) (program : M Bool)
    (good : (SearchKey → HashOutput) → Prop)
    (hzero : ∀ outputs, good outputs →
      Pr[fun value => value = false |
        (simulateQ SphincsSecurity.romImpl (realize secret program)).run'
          (Presampling.preparedCache outputs)] = 0) :
    Pr[fun value => value = false |
      (simulateQ SphincsSecurity.romImpl (realize secret program)).run' ∅] ≤
    Pr[fun outputs => ¬good outputs | ($ᵗ (SearchKey → HashOutput) : ProbComp _)] := by
  have hp := congrArg (fun law => probEvent law (fun value : Bool => value = false))
    (Presampling.presample_source secret program)
  simp only [probEvent_evalSPMF] at hp
  rw [hp]
  apply probEvent_bind_le_probEvent
  intro outputs _ hgood
  exact hzero outputs (not_not.mp hgood)
theorem prepared_failure_zero (secret : BitVec 256) (program : M Bool)
    (outputs : SearchKey → HashOutput)
    (hgood : ∀ f : QueryImpl SphincsSecurity.HashSpec Id,
      (Presampling.preparedCache outputs).AgreesWithFn f →
      simulateQ (unifFwdAnswerImpl f) (realize secret program) = (pure true : ProbComp Bool)) :
    Pr[fun value => value = false |
      (simulateQ SphincsSecurity.romImpl (realize secret program)).run'
        (Presampling.preparedCache outputs)] = 0 :=
  SigGolfCandidate.T3.Completeness.failure_zero_of_fixed_replay secret program _ hgood
noncomputable local instance : SampleableType NonceSampling.NonceOutputs := NonceSampling.nonceSampler
end ClaudeWCT.W9.T3.Completeness
end
section
namespace ClaudeWCT.W9.T3.Freshness
open OracleComp OracleSpec
open SphincsSecurity (bytesLE bytesLE_length bytesLE_injective)
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload digestSearch admissible
open SigGolfCandidate.T3.Freshness (Avoids avoidsQuery SearchQ SearchHdr RowHdr searchQ_ne header_not_search
  hasTag_not_search hasTag_privatePair)
open ClaudeWCT.WCT9 (FtsQuery FtsInput FtsSeed)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
theorem ftsChain_not_search (index coord selected t step : Nat) :
    ¬ SearchHdr (ClaudeWCT.WCT9.ftsChainHeader index coord selected t step) := by
  have := ClaudeWCT.WCT9.ftsChainHeaderP_byte1 index coord selected t step 0
  -- C51: coordinate 8's chain tag `98 + t` can be the digest's 101; byte 0 (the step `< 4`) separates them.
  have h0 := ClaudeWCT.WCT9.ftsChainHeaderP_firstByte index coord selected t step 0
  have hlt := ClaudeWCT.WCT9.ftsChainLow_lt index coord selected t step
  have hn := ClaudeWCT.WCT9.ftsChainHeader_toNat index coord selected t step
  unfold ClaudeWCT.WCT9.ftsChainHeader at hn
  unfold SearchHdr RowHdr tweakMarker tweakLow tweakTag tweakHigh ClaudeWCT.WCT9.ftsChainHeader
  rw [hn] at this h0 ⊢
  split_ifs at this h0 <;> omega
theorem ftsLeaf_not_search (index coord selected : Nat) :
    ¬ SearchHdr (ClaudeWCT.WCT9.ftsLeafHeader index coord selected) := by
  unfold SearchHdr RowHdr
  rw [ClaudeWCT.WCT9.ftsLeafHeader_tweakMarker, ClaudeWCT.WCT9.ftsLeafHeader_tweakTag]
  rintro (⟨h, -⟩ | ⟨-, h, -⟩)
  · exact absurd h (by decide)
  · split_ifs at h <;> omega
theorem ftsNode_not_search {coord : Nat} (hk : coord < 9) (index heap : Nat) :
    ¬ SearchHdr (ClaudeWCT.WCT9.wctNodeHeader coord index heap) := by
  have hhi : tweakHigh (ClaudeWCT.WCT9.wctNodeHeader coord index heap) =
      ((ClaudeWCT.WCT9.wctNodeHeader coord index heap).extractLsb' 64 64).toNat := by
    unfold tweakHigh
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := (ClaudeWCT.WCT9.wctNodeHeader coord index heap).isLt
    omega
  unfold SearchHdr RowHdr
  rintro (⟨hm, -⟩ | ⟨hm, ht, hh⟩)
  · exact ClaudeWCT.WCT9.wctNodeHeader_tweakMarker_ne_digest coord index heap hm
  simp only [ClaudeWCT.WCT9.wctNodeHeader_tweakMarker, ClaudeWCT.WCT9.wctNodeHeader_tweakTag hk, if_pos hk] at hm ht
  by_cases hn : SigGolfCandidate.T3.FtsNew heap
  · simp only [if_pos hn] at hm; obtain ⟨_, _⟩ := hn; omega
  simp only [if_neg hn] at hm ht
  by_cases hs : SigGolfCandidate.T3.ftsSwap8 coord heap
  · -- C47: coordinate 8's swapped heaps (marker 0, tag 0): the high word is the node word, never 1.
    rw [hhi, ClaudeWCT.WCT9.wctNodeHeader_high hk, if_neg hn, if_pos hs] at hh
    have h16 := ClaudeWCT.WCT9.ftsNodeLow2_low16 index coord
    have hl := ClaudeWCT.WCT9.ftsNodeLow2_lt index coord
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at hh
    omega
  simp only [if_neg hs] at ht
  split_ifs at hm ht <;> omega
theorem avoidsQuery_of_fts (secret : BitVec 256) (target : HashInput)
    (ht : SearchQ target) (index : Nat) (q : Spec.Domain)
    (hq : FtsQuery index q) : avoidsQuery secret target q := by
  rcases q with (coin | input) | (tweak | other)
  · exact hq.elim
  · rcases ClaudeWCT.WCT9.FtsInput.hdrBlock (show FtsInput index input from hq) with
      ⟨coord, selected, t, step, -, hblock⟩ | ⟨coord, selected, -, -, hblock⟩ | ⟨coord, heap, hk, -, -, hblock⟩ | hblock
    · exact searchQ_ne hblock (ftsChain_not_search index coord selected t step) ht
    · exact searchQ_ne hblock (ftsLeaf_not_search index coord selected) ht
    · exact searchQ_ne hblock (ftsNode_not_search hk index heap) ht
    · exact searchQ_ne hblock (header_not_search 15 0 index 0 0 (by decide)) ht
  · obtain ⟨coord, pair, -, -, rfl⟩ := (show FtsSeed index tweak from hq)
    exact hasTag_not_search (hasTag_privatePair secret 8 coord index 0 pair) (by decide) ht
  · exact hq.elim
theorem avoids_signForest (secret : BitVec 256) (target : HashInput)
    (ht : SearchQ target) (index : Nat) (output : HashOutput) :
    Avoids secret target (ClaudeWCT.WCT9.signForest index output) :=
  ClaudeWCT.WCT9.Wots.allQueriesSatisfy_mono (ClaudeWCT.WCT9.signForest_queries index output)
    (fun q hq => avoidsQuery_of_fts secret target ht index q hq)
end ClaudeWCT.W9.T3.Freshness
end
section
namespace ClaudeWCT.W9.T3.BudgetClosure
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open ClaudeWCT.WCT9 (Signature Witness digestAttemptLimit)
open ClaudeWCT.WCT9.Rev3 (sign expand verify signPayload)
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload digestSearch admissible
open SigGolfCandidate.T3.Sampling (RCache roRun V)
open SigGolfCandidate.T3.Budgets (signingZ signingZ_pow)
open ClaudeWCT.W9.T3.PairRows (AllSearchesFreshBC)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
def honestSignCount (message : Message) : M (Option Signature × Nat) := do
  let keys ← keygen
  Cost.countBlocks (sign keys.2 message)
theorem honestSignCount_realize (secret : BitVec 256) (message : Message) :
    realize secret (honestSignCount message) = (do
      let keys ← realize secret keygen
      Cost.World.countBlocks (realize secret (sign keys.2 message))) := by
  rw [honestSignCount, Cost.realize_bind]
  congr 1
  funext keys
  exact Cost.realize_count secret _
end ClaudeWCT.W9.T3.BudgetClosure
end
section
namespace ClaudeWCT.W9.T3.ExpansionClosure
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open ClaudeWCT.WCT9 (Signature Witness)
open ClaudeWCT.WCT9.Rev3 (sign expand verify signPayload)
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload digestSearch admissible
open SigGolfCandidate.T3.Sampling (RCache roRun)
open SigGolfCandidate.T3.Cost (countBlocks)
open SigGolfCandidate.T3.ExpansionClosure (jointCounts eval_joint_cost_le)
open SigGolfCandidate.T3.SourceReplay (hashOnly_pure hashOnly_bind hashOnly_keygen)
open ClaudeWCT.W9.T3.SourceReplay (hashOnly_sign hashOnly_expand)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def honestJointCounts (message : Message) : M (Nat × Nat) :=
  jointCounts keygen (fun keys => sign keys.2 message) (fun keys sig => expand message keys.1 sig)
theorem hashOnly_honestJointCounts (message : Message) :
    SigGolfCandidate.T3.SourceReplay.HashOnly (honestJointCounts message) := by
  unfold honestJointCounts jointCounts
  apply hashOnly_bind hashOnly_keygen
  intro keys
  apply hashOnly_bind (SigGolfCandidate.T3.CountedReplay.hashOnly_countBlocks _ (hashOnly_sign keys.2 message))
  intro signed
  cases signed.1 with
  | none => exact hashOnly_pure _
  | some sig =>
    apply hashOnly_bind
      (SigGolfCandidate.T3.CountedReplay.hashOnly_countBlocks _ (hashOnly_expand message keys.1 sig))
    intro expanded
    exact hashOnly_pure _
end ClaudeWCT.W9.T3.ExpansionClosure
end
section
namespace ClaudeWCT.W9.T3M.Final
open SigGolfCandidate.Legacy OracleComp OracleSpec ENNReal OracleComp.EvalDist
open SigGolfCandidate.T3 (keygen Cache Digest realize)
open ClaudeWCT.WCT9 (Signature Witness)
open ClaudeWCT.WCT9.Rev3 (sign expand verify)
open SigGolfCandidate.T3M (mrealize countBoth countCalls cacheB cacheDec isHash)
open ClaudeWCT.W9.T3M (Images submission)
def verifyCycleBound : Nat := 6997
def claimedC : Nat := 7082
def DigestCapOk (hash : Hash) (m : Message) (w : Bytes 22012) : Prop :=
  ∀ N, evalWithAnswerFn hash (mrealize 0 (digestP m w)) = some N → WCT9.capOk N = true
variable (I : Images)
def KeygenRunCounts : Prop := ∀ sk : SecretKey,
  (fun r => (r.value, r.hashCalls, r.hashCompressions)) <$> (submission I).run .keygen sk =
    (fun p => (some ((p.1.1 : PublicKey), cacheB p.1.2), p.2.1, p.2.2)) <$> countBoth (mrealize sk keygen)
def KeygenRunWith : Prop := ∀ (hash : Hash) (sk : SecretKey),
  ((submission I).runWith hash .keygen sk).value =
      some (((evalWithAnswerFn hash (mrealize sk keygen)).1 : PublicKey),
        cacheB (evalWithAnswerFn hash (mrealize sk keygen)).2) ∧
    ((submission I).runWith hash .keygen sk).finished = true ∧
    ((submission I).runWith hash .keygen sk).cycles < CYCLE_LIMIT ∧
    ((submission I).runWith hash .keygen sk).hashCalls = (evalWithAnswerFn hash (countBoth (mrealize sk keygen))).2.1 ∧
    ((submission I).runWith hash .keygen sk).hashCompressions =
      (evalWithAnswerFn hash (countBoth (mrealize sk keygen))).2.2
def SignRefines : Prop := ∀ (sk : SecretKey) (cache : Bytes 131072) (m : Message),
  (fun r => (r.value, r.hashCalls, r.hashCompressions)) <$> (submission I).run .sign (sk, cache, m) =
    (fun p => (p.1.map sigBC, p.2.1, p.2.2)) <$> countBoth (mrealize sk (sign (cacheDec cache) m))
def SignTerminates : Prop := ∀ (hash : Hash) (sk : SecretKey) (cache : Bytes 131072) (m : Message),
  ((submission I).runWith hash .sign (sk, cache, m)).finished = true ∧
    ((submission I).runWith hash .sign (sk, cache, m)).cycles < CYCLE_LIMIT
def ExpandRefines : Prop := ∀ (m : Message) (pk : PublicKey) (s : Bytes 5310),
  (fun r => (r.value, r.hashCalls, r.hashCompressions)) <$> (submission I).run .expand (m, pk, s) =
    (fun p => (p.1.map (fun x => witEnc x.1 x.2), p.2.1, p.2.2)) <$>
      countBoth (mrealize 0 (expandN m pk (sigDecC s)))
def ExpandTerminates : Prop := ∀ (hash : Hash) (m : Message) (pk : PublicKey) (s : Bytes 5310),
  ((submission I).runWith hash .expand (m, pk, s)).finished = true ∧
    ((submission I).runWith hash .expand (m, pk, s)).cycles < CYCLE_LIMIT
def VerifyRefines : Prop := ∀ (m : Message) (pk : PublicKey) (w : Bytes 22012),
  (fun r => (r.value, r.hashCalls)) <$> (submission I).run .verify (m, pk, w) =
    (fun p => (if p.1 then some () else none, p.2)) <$> countCalls (mrealize 0 (verifyP m pk w))
def VerifyTerminates : Prop := ∀ (hash : Hash) (m : Message) (pk : PublicKey) (w : Bytes 22012),
  ((submission I).runWith hash .verify (m, pk, w)).finished = true ∧
    ((submission I).runWith hash .verify (m, pk, w)).cycles < CYCLE_LIMIT
def VerifyAcceptCycles : Prop := ∀ (hash : Hash) (m : Message) (pk : PublicKey) (w : Bytes 22012),
  SigGolfCandidate.T3M.Verify.HashOk hash → DigestCapOk hash m w →
  ((submission I).runWith hash .verify (m, pk, w)).value.isSome = true →
    ((submission I).runWith hash .verify (m, pk, w)).cycles ≤ verifyCycleBound
structure Pending : Prop where
  admissible : (submission I).Admissible
  keygen_run_counts : KeygenRunCounts I
  keygen_runWith : KeygenRunWith I
  sign_refines : SignRefines I
  sign_terminates : SignTerminates I
  expand_refines : ExpandRefines I
  expand_terminates : ExpandTerminates I
  verify_refines : VerifyRefines I
  verify_terminates : VerifyTerminates I
  verify_accept_cycles : VerifyAcceptCycles I
def SourceCompleteness : Prop := ∀ secret : BitVec 256,
  1 - 1 / (2 : ℝ≥0∞) ^ 128 ≤
    Pr[= true | (simulateQ SphincsSecurity.romImpl
      (realize secret ClaudeWCT.W9.T3.Completeness.everyMessageProgram)).run' ∅]
def SignMoment : Prop := ∀ (secret : BitVec 256) (message : SigGolfCandidate.T3.Message),
  expectedValue (SigGolfCandidate.T3.Sampling.roRun secret
      (ClaudeWCT.W9.T3.BudgetClosure.honestSignCount message) ∅)
    (fun result => (2 : ℝ≥0∞) ^ ((result.1.2 : ℝ) / 131072)) ≤ 2
def ExpandMoment : Prop := ∀ (secret : BitVec 256) (message : SigGolfCandidate.T3.Message),
  expectedValue (SigGolfCandidate.T3.Sampling.roRun secret
      (ClaudeWCT.W9.T3.ExpansionClosure.honestJointCounts message) ∅)
    (fun result => (2 : ℝ≥0∞) ^ ((result.1.2 : ℝ) / 1048576)) ≤ 2
/-- img-v6 keygen budget (nonce trials make keygen's compressions random): the spec moment
`E[2^(countBlocks keygen / 2^20)] ≤ 2` in the random-oracle model (COMPUTED 1.99933317; proved separately). -/
def KeygenMoment : Prop := ∀ (secret : BitVec 256),
  expectedValue (SigGolfCandidate.T3.Sampling.roRun secret (SigGolfCandidate.T3.Cost.countBlocks keygen) ∅)
    (fun result => (2 : ENNReal) ^ ((result.1.2 : ℝ) / 1048576)) ≤ 2
structure SourceFacts : Prop where
  source_completeness : SourceCompleteness
  honest_sign_exponential_budget : SignMoment
  honest_expand_exponential_budget : ExpandMoment
  honest_keygen_exponential_budget : KeygenMoment
  hashOnly_keygen : AllQueriesSatisfy keygen isHash
  hashOnly_sign : ∀ (cache : Cache) (message : SigGolfCandidate.T3.Message),
    AllQueriesSatisfy (sign cache message) isHash
  hashOnly_expand : ∀ (message : SigGolfCandidate.T3.Message) (pk : Digest) (sig : Signature),
    AllQueriesSatisfy (expand message pk sig) isHash
  hashOnly_verify : ∀ (message : SigGolfCandidate.T3.Message) (pk : Digest) (w : Witness),
    AllQueriesSatisfy (verify message pk w) isHash
  securityP : SecurityP
end ClaudeWCT.W9.T3M.Final
end


namespace ClaudeWCT.W9.T3.Freshness.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.T3.Cost ClaudeWCT.WCT9
open SigGolfCandidate.Research.SharedForest
open SigGolfCandidate.T3.Freshness (Avoids avoidsQuery SearchQ searchQ_ne)
open SphincsSecurity (bytesLE bytesLE_length)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

/-- The shared forest adds padded heaps 4..7 (E8: and the FTS ground trials of heaps 8..15, nonce in the pad); all
remaining query domains are unchanged. -/
def FtsQuery (index : Nat) (query : Query) : Prop :=
  ClaudeWCT.WCT9.FtsQuery index query ∨
    ∃ (coord heap : Nat) (left pad right : Digest), coord<9 ∧ 2≤heap ∧ heap<32 ∧
      query=.inl (.inr (pad64 (wctTopInput coord index heap left pad right)))

theorem lift_bound {index : Nat} {α : Type} {Post : α → Prop} {k : Nat} {oa : M α}
    (h : Bound (ClaudeWCT.WCT9.FtsQuery index) Post k oa) : Bound (FtsQuery index) Post k oa :=
  h.mono (fun _ hq => Or.inl hq) (fun _ hp => hp)

theorem avoidsQuery (secret : BitVec 256) (target : HashInput) (ht : SearchQ target)
    (index : Nat) (query : Query) (hq : FtsQuery index query) :
    SigGolfCandidate.T3.Freshness.avoidsQuery secret target query := by
  rcases hq with hlegacy|⟨coord,heap,left,pad,right,hcoord,_,_,rfl⟩
  · exact Freshness.avoidsQuery_of_fts secret target ht index query hlegacy
  · have hblock : SigGolfCandidate.T3M.Extract.hdrBlock
        (pad64 (wctTopInput coord index heap left pad right)) = bytesLE 16 (wctNodeHeader coord index heap) := by
      unfold wctTopInput
      rw [List.append_assoc (bytesLE 16 left ++ _),
        hdrBlock_pad64_prefix _ _ _ (bytesLE_length _ _)]
    exact searchQ_ne hblock (Freshness.ftsNode_not_search hcoord index heap) ht

theorem bound_sharedOuterHash (coord index heap : Nat) (left right : Digest)
    (hc : coord<9) (hl : 2≤heap) (hh : heap<4) :
    Bound (FtsQuery index) (fun _ => True) 1 (sharedOuterHash coord index heap left right) := by
  have hq : FtsQuery index (.inl (.inr (pad64 (wctTopInput coord index heap left 0 right)))) :=
    Or.inr ⟨coord,heap,left,0,right,hc,hl,by omega,rfl⟩
  unfold sharedOuterHash
  split
  · exact bound_shortHashP _ 1 hq (by simp [pad64_length,wctTopInput_length])
  · exact bound_highHashP _ 1 hq (by simp [pad64_length,wctTopInput_length])

theorem bound_ftsNodeHashNQ (coord index heap n : Nat) (left right : Digest) (hc : coord<9) (hl : 2≤heap)
    (hh : heap<32) : Bound (FtsQuery index) (fun _ => True) 1 (ftsNodeHashN coord index heap n left right) := by
  have hq : FtsQuery index (.inl (.inr
      (pad64 (wctTopInput coord index heap left (BitVec.ofNat 128 (n % 2 ^ 64)) right)))) :=
    Or.inr ⟨coord,heap,left,_,right,hc,hl,hh,rfl⟩
  have e : ftsNodeHashN coord index heap n left right =
      ClaudeWCT.WCT9.ftsHash heap (wctTopInput coord index heap left (BitVec.ofNat 128 (n % 2 ^ 64)) right) := rfl
  rw [e, ClaudeWCT.WCT9.ftsHash_eq]
  split
  · exact bound_highHashP _ 1 hq (by simp [pad64_length,wctTopInput_length])
  · exact bound_shortHashP _ 1 hq (by simp [pad64_length,wctTopInput_length])

theorem bound_ftsNonceSearchQ (coord index heap : Nat) (left right : Digest) (hc : coord<9) (hl : 2≤heap)
    (hh : heap<32) :
    ∀ fuel n, Bound (FtsQuery index) (fun _ => True) (fuel + 1) (ftsNonceSearch coord index heap left right fuel n)
  | 0, n => by
      unfold ftsNonceSearch
      exact (bound_ftsNodeHashNQ coord index heap n left right hc hl hh).bind' (l := 0)
        (fun _ _ => .pure _ 0 trivial) (by omega)
  | fuel + 1, n => by
      unfold ftsNonceSearch
      refine (bound_ftsNodeHashNQ coord index heap n left right hc hl hh).bind' (l := fuel + 1)
        (fun v _ => ?_) (by omega)
      split
      · exact .pure _ _ trivial
      · exact bound_ftsNonceSearchQ coord index heap left right hc hl hh fuel (n + 1)

/-- E8: a shared node costs `sharedNodeCost` queries (the ground cap on heaps `8..15`). -/
theorem bound_sharedNode (first : Bool) (coord index heap : Nat) (pads : Nat → PairRoot)
    (left right : Digest) (hc : coord<9) (hl : 2≤heap) (hh : heap<128) :
    Bound (FtsQuery index) (fun _ => True) (sharedNodeCost coord heap)
      (sharedNode first coord index heap pads left right) := by
  unfold sharedNodeCost
  by_cases hg : ftsGround coord heap
  · rw [if_pos hg]
    have h8 := ftsGround_ge8 hg
    have e : sharedNode first coord index heap pads left right = ftsNodeG coord index heap left right := by
      simp only [sharedNode, if_neg (show ¬ heap < 4 by omega), if_neg (show ¬ heap < 8 by omega)]
    rw [e]
    unfold ftsNodeG ftsNodeAt
    rw [if_neg (ftsZeroBits_pos hg)]
    refine Bound.map _ ((bound_ftsNonceSearchQ coord index heap left right hc hl
      (by unfold ftsGround at hg; omega) _ 0).mono_k ?_)
      (fun _ _ => trivial)
    have : 0 < 2 ^ ftsZeroBits coord heap := Nat.two_pow_pos _
    unfold ftsNonceCap; omega
  · rw [if_neg hg]
    unfold sharedNode
    split
    · exact bound_sharedOuterHash coord index heap left right hc hl (by assumption)
    · split
      · have hq : FtsQuery index (.inl (.inr
            (pad64 (wctTopInput coord index heap left (pads (heap/2-2)).2 right)))) :=
          Or.inr ⟨coord,heap,left,(pads (heap/2-2)).2,right,hc,hl,by omega,rfl⟩
        split
        · exact bound_highHashP _ 1 hq (by simp [pad64_length,wctTopInput_length])
        · exact bound_shortHashP _ 1 hq (by simp [pad64_length,wctTopInput_length])
      · rw [ftsNodeG_of_zero (ftsZeroBits_off hg)]
        exact lift_bound (ftsBound_nodeHashH index coord heap left right hc hl hh)

theorem bound_heapSegQ (first : Bool) (index coord : Nat) (pads : Nat → PairRoot) (hcoord : coord<9) (a n c : Nat)
    (ha : 2 ≤ a) (hn : a + n ≤ 128)
    (hc : ∀ heap, a ≤ heap → heap < a + n → sharedNodeCost coord heap ≤ c) (init : Array Digest) :
    Bound (FtsQuery index) (fun _ => True) (n * c) ((List.range' a n).reverse.foldlM
      (fun (nodes : Array Digest) heap => do
        let value ← sharedNode first coord index heap pads
          (nodes.getD (2 * heap) 0) (nodes.getD (2 * heap + 1) 0)
        pure (nodes.set! heap value)) init) := by
  apply (Bound.foldlM_list (P := FtsQuery index) (List.range' a n).reverse _ (fun _ _ => True) (fun _ => c) init
    trivial (fun i hi nodes _ => ?_)).mono_k (by simp)
  have hm := List.getElem_mem hi
  rw [List.mem_reverse, List.mem_range'_1] at hm
  exact (bound_sharedNode first coord index _ pads _ _ hcoord (by omega) (by omega)).bind' (l := 0)
    (fun value _ => .pure (nodes.set! _ value) 0 trivial) (by have := hc _ hm.1 hm.2; omega)

set_option maxHeartbeats 1000000 in
theorem bound_heapAllQ (first : Bool) (index coord : Nat) (pads : Nat → PairRoot) (hcoord : coord<9) (a m : Nat)
    (ham : a + m = 8) (ha : 2 ≤ a) (init : Array Digest) :
    Bound (FtsQuery index) (fun _ => True) (m + 8 * ftsCapOf coord + 112 * ftsCapOf coord)
      ((List.range' a (m + (8 + 112))).reverse.foldlM
      (fun (nodes : Array Digest) heap => do
        let value ← sharedNode first coord index heap pads
          (nodes.getD (2 * heap) 0) (nodes.getD (2 * heap + 1) 0)
        pure (nodes.set! heap value)) init) := by
  have hsplit : (List.range' a (m + (8 + 112))).reverse =
      (List.range' (8 + 8) 112).reverse ++ ((List.range' 8 8).reverse ++ (List.range' a m).reverse) := by
    rw [← List.range'_append_1 (s := a) (m := m) (n := 8 + 112), ham,
      ← List.range'_append_1 (s := 8) (m := 8) (n := 112), List.reverse_append,
      List.reverse_append, List.append_assoc]
  rw [hsplit]
  simp only [List.foldlM_append]
  have one : ∀ heap, ¬ ftsGround coord heap → sharedNodeCost coord heap ≤ 1 := fun heap h => by
    unfold sharedNodeCost; rw [if_neg h]
  refine (bound_heapSegQ first index coord pads hcoord (8 + 8) 112 (ftsCapOf coord) (by omega) (by omega)
    (fun h _ _ => sharedNodeCost_le coord h) _).bind' (l := 8 * ftsCapOf coord + m) (fun nodes _ => ?_) (by omega)
  refine (bound_heapSegQ first index coord pads hcoord 8 8 (ftsCapOf coord) (by omega) (by omega)
    (fun h _ _ => sharedNodeCost_le coord h) _).bind' (l := m) (fun nodes _ => ?_) le_rfl
  exact (bound_heapSegQ first index coord pads hcoord a m 1 ha (by omega)
    (fun h h1 h2 => one h (by unfold ftsGround; omega)) _).mono_k (by omega)

theorem bound_sharedHeap (first : Bool) (index coord : Nat) (pads : Nat → PairRoot)
    (leaves : List Digest) (hc : coord<9) :
    Bound (FtsQuery index) (fun _ => True) ((if first then 124 else 126) + 120 * (ftsCapOf coord - 1))
      (sharedHeap first index coord pads leaves) := by
  have hcap : 1 ≤ ftsCapOf coord := by
    unfold ftsCapOf ftsNonceCap; have := Nat.two_pow_pos (ftsZeroBits coord 8); omega
  cases first
  · exact (bound_heapAllQ false index coord pads hc 2 6 rfl le_rfl _).mono_k
      (by simp only [Bool.false_eq_true, if_false]; omega)
  · exact (bound_heapAllQ true index coord pads hc 4 4 rfl (by omega) _).mono_k (by simp only [if_true]; omega)

theorem bound_buildSharedCoordinate (first : Bool) (index coord : Nat)
    (hcoord : coord<9) (selected : Child) (word : Rank) (pads : Nat → PairRoot) :
    Bound (FtsQuery index) (fun _ => True) ((if first then 3473 else 3475) + ftsCoordExtra)
      (buildSharedCoordinate first index coord selected word pads) := by
  have hc := ftsCapOf_le coord
  unfold buildSharedCoordinate
  refine (lift_bound (ftsBound_ftsCoefs index coord hcoord)).bind'
    (l:=3328+((if first then 124 else 126) + ftsCoordExtra)) (fun coefs _ => ?_) ?_
  · refine (Bound.foldlM_range_le 128 _ (fun _ _ => True) (fun _ => 26) ([],[])
      trivial (fun j hj state _ => ?_) (fun _ _ => trivial) (by simp)).bind'
      (l:=(if first then 124 else 126) + ftsCoordExtra) (fun state _ => ?_) le_rfl
    · refine (lift_bound (ftsBound_buildChildH index (128 + j) coord (rawChild first j) word coefs
        (pads (j/64)).1 hcoord (rawChild_lt first j hj))).bind' (l:=0)
        (fun child _ => .pure _ 0 trivial) (by simp [ClaudeWCT.WCT9.childCost])
    · exact (bound_sharedHeap first index coord pads state.1 hcoord).bind' (l:=0)
        (fun nodes _ => .pure (nodes,state.2) 0 trivial) (by unfold ftsCoordExtra; omega)
  · cases first <;> decide

theorem bound_buildPair (index pair : Nat) (hpair : pair<4) (s : SigGolfCandidate.Research.SharedForest.Selection)
    (aWord bWord : Rank) (prev : PairRoot) :
    Bound (FtsQuery index) (fun _ => True) (6948 + 2 * ftsCoordExtra) (buildPair index pair s aWord bWord prev) := by
  unfold buildPair
  refine (bound_buildSharedCoordinate true index (2*pair) (by omega)
    (firstChild s) aWord (fun _ => prev)).bind' (l:=3475 + ftsCoordExtra) (fun a _ => ?_)
      (by simp only [if_true]; omega)
  exact (bound_buildSharedCoordinate false index (2*pair+1) (by omega)
    (secondChild s) bWord (nodesPair a.1)).bind' (l:=0)
    (fun b _ => .pure _ 0 trivial) (by simp only [Bool.false_eq_true, if_false]; omega)

theorem bound_buildSingleton (index : Nat) (selected : Child) (word : Rank) (prev : PairRoot) :
    Bound (FtsQuery index) (fun _ => True) (3475 + ftsCoordExtra) (buildSingleton index selected word prev) := by
  unfold buildSingleton
  exact (bound_buildSharedCoordinate false index 8 (by decide) selected word (fun _ => prev)).bind'
    (l:=0) (fun built _ => .pure _ 0 trivial) (by simp only [Bool.false_eq_true, if_false]; omega)

theorem bound_buildForest (index : Nat) (selected : ForestSelection) (words : ForestWords) :
    Bound (FtsQuery index) (fun _ => True) (31267 + 9 * ftsCoordExtra) (buildForest index selected words) := by
  unfold buildForest
  refine (Bound.foldlM_list (P:=FtsQuery index) (List.finRange 4) _ (fun _ _ => True)
    (fun _ => 6948 + 2 * ftsCoordExtra) ([],ftsStart) trivial (fun i hi state _ => ?_)).bind'
    (l:=3475 + ftsCoordExtra) (fun state _ => ?_) (by simp [ftsCoordExtra])
  · exact (bound_buildPair index _ ((List.finRange 4)[i]'hi).isLt _ _ _ state.2).bind'
      (l:=0) (fun built _ => .pure _ 0 trivial) (by decide)
  · exact (bound_buildSingleton index selected.singleton words.singleton state.2).bind'
      (l:=0) (fun last _ => .pure _ 0 trivial) (by decide)

theorem buildForest_queries (index : Nat) (selected : ForestSelection) (words : ForestWords) :
    AllQueriesSatisfy (buildForest index selected words) (FtsQuery index) :=
  allQueriesSatisfy_of_bound (bound_buildForest index selected words)

theorem avoids_buildForest (secret : BitVec 256) (target : HashInput)
    (ht : SearchQ target) (index : Nat) (selected : ForestSelection) (words : ForestWords) :
    Avoids secret target (buildForest index selected words) :=
  ClaudeWCT.WCT9.Wots.allQueriesSatisfy_mono (buildForest_queries index selected words)
    (fun query hq => avoidsQuery secret target ht index query hq)

namespace GroundFresh
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling
open SigGolfCandidate.T3.Freshness (Avoids avoids_pure avoids_bind avoids_foldlM avoids_mapM avoids_map
  avoids_shortHash_of_ne avoids_privateHash_of_ne hasTag_privatePair hasTag_privateNonce HasTag preserves)
open SigGolfCandidate.T3.QuerySpace (queryHeader queryHeader_padded queryHeader_leafInput)
open SphincsSecurity (bytesLE bytesLE_length bytesLE_injective)

/-! ## U16b ground trials: the oracle inputs of the lower-node nonce searches -/

/-- Oracle input of trial `n` of the lower node `(lay, tree, heap)`. -/
def gTrial (lay tree heap n : Nat) (left right : Digest) : HashInput :=
  pad64 (ClaudeWCT.WCT9.lowerNodeInputN lay tree heap n left right)

/-- The ground parameters: a lower layer, a 32-bit tree, a ground heap. -/
structure GP (lay tree heap : Nat) : Prop where
  l1 : 1 ≤ lay
  l4 : lay < 4
  t : tree < 2 ^ 32
  h2 : 2 ≤ heap
  h16 : heap < 32

/-- The input carries the lower node tweak of `(lay, tree, heap)`. -/
def GQ (lay tree heap : Nat) (x : HashInput) : Prop :=
  queryHeader x = bytesLE 16 (ClaudeWCT.WCT9.lowerTweak lay tree heap)

theorem gQ_gTrial {lay : Nat} (h0 : lay ≠ 0) (tree heap n : Nat) (left right : Digest) :
    GQ lay tree heap (gTrial lay tree heap n left right) := by
  unfold GQ gTrial ClaudeWCT.WCT9.lowerNodeInputN
  rw [ClaudeWCT.WCT9.merkleTweak_lower h0]
  simpa only [List.append_assoc] using
    queryHeader_padded (bytesLE 16 left) (nonceBytes n ++ bytesLE 16 right) (bytesLE_length ..)
      (ClaudeWCT.WCT9.lowerTweak lay tree heap)

theorem gq_ne {input target : HashInput} {hdr : BitVec 128} {lay tree heap : Nat}
    (h : queryHeader input = bytesLE 16 hdr) (hn : hdr ≠ ClaudeWCT.WCT9.lowerTweak lay tree heap)
    (ht : GQ lay tree heap target) : input ≠ target := by
  rintro rfl
  exact hn (bytesLE_injective (h.symm.trans ht))

theorem lowerTweak_marker' {heap : Nat} (hh : heap < 128) (lay tree : Nat)
    (hp : ¬ ClaudeWCT.WCT9.LowerPair (lay - 1) tree heap) :
    tweakMarker (ClaudeWCT.WCT9.lowerTweak lay tree heap) = 128 + heap :=
  ClaudeWCT.WCT9.lowerTweak_marker hh lay tree hp

/-- C41: a header with marker `< 128` whose low word is outside both layer-1 pair label bands is no ground header
(a packed lower node word has marker `128 + heap`, a pair label lies in a pair band). -/
theorem ne_ground_of_marker {hdr : BitVec 128} {lay tree heap : Nat} (hh : heap < 128)
    (hm : tweakMarker hdr < 128)
    (hl : ¬ ((4096 ≤ tweakLow hdr ∧ tweakLow hdr < 8192) ∨
      (2 ^ 17 ≤ tweakLow hdr ∧ tweakLow hdr < 2 ^ 18 ∧ tweakLow hdr % 32 = 0))) :
    hdr ≠ ClaudeWCT.WCT9.lowerTweak lay tree heap := by
  rintro rfl
  have := ClaudeWCT.WCT9.lowerTweak_cases hh lay tree
  unfold tweakMarker at hm
  unfold tweakLow at hl
  omega

/-- C41: a legacy header (marker 1, tag byte `tag`) with `tag % 256 < 16` is outside both pair label bands. -/
theorem header_ne_ground (tag l t p i : Nat) (htag : tag % 256 < 16) {lay tree heap : Nat} (hh : heap < 128) :
    header tag l t p i ≠ ClaudeWCT.WCT9.lowerTweak lay tree heap := by
  have hm := header_marker tag l t p i
  have ht := header_tag tag l t p i
  refine ne_ground_of_marker hh (by omega) ?_
  unfold tweakMarker at hm
  unfold tweakTag at ht
  unfold tweakLow
  omega

theorem hasTag_ne_ground {tag : Nat} (htag : tag % 256 < 16) {input target : HashInput} (hi : HasTag tag input)
    {lay tree heap : Nat} (hh : heap < 128) (ht : GQ lay tree heap target) : input ≠ target := by
  obtain ⟨l, tr, p, ix, h⟩ := hi
  exact gq_ne h (header_ne_ground _ _ _ _ _ htag hh) ht

theorem leafTweak_ne_ground (l : Layer) (t lf : Nat) {lay tree heap : Nat} (hh : heap < 128) :
    leafTweak l t lf ≠ ClaudeWCT.WCT9.lowerTweak lay tree heap := by
  -- C41: a leaf tweak's low word is a hyper word (`≥ 2 ^ 28`), above the pair label bands.
  refine ne_ground_of_marker hh (by have := leafTweak_marker l t lf; omega) ?_
  have hy := hyperWord_ge l.val (t * 2 ^ height l + lf)
  rw [leafTweak_low]
  omega

theorem topTweak_ne_ground (heap' : Nat) {lay tree heap : Nat} (hh : heap < 128) :
    nodeTweak 3 0 0 heap' ≠ ClaudeWCT.WCT9.lowerTweak lay tree heap :=
  -- C40/C41: the top word is `0`, in `[1, 4096)`, 14336, 520192, ra or a window pointer; a lower word is a pair label
  -- or `≥ 2 ^ 28` (below `2 ^ 48` or in the legacy band).
  ClaudeWCT.W9.T3M.Extract.nodeTweak_top_ne_lowerTweak rfl hh _ _ _ _

theorem chainHeader_ne_ground (l : Layer) (t lf i step : Nat) (hs : step < 7) {lay tree heap : Nat}
    (hh : heap < 128) : chainHeader l t lf i step ≠ ClaudeWCT.WCT9.lowerTweak lay tree heap :=
  fun he => ClaudeWCT.WCT9.lowerTweak_ne_chainHeader hh lay tree l t lf i step (by omega) he.symm

theorem lowerTweak_ne_ground {lay tree heap lay' tree' heap' : Nat} (hp : GP lay tree heap)
    (h1' : 1 ≤ lay') (h4' : lay' < 4) (ht' : tree' < 2 ^ 32) (hh' : heap' < 128)
    (hne : ¬ (lay' = lay ∧ tree' = tree ∧ heap' = heap)) :
    ClaudeWCT.WCT9.lowerTweak lay' tree' heap' ≠ ClaudeWCT.WCT9.lowerTweak lay tree heap := fun he =>
  hne (ClaudeWCT.WCT9.lowerTweak_injective h1' h4' hp.l1 hp.l4 ht' hp.t hh' (by have := hp.h16; omega) he)

theorem digestHeader_ne_ground (c : BitVec 32) {lay tree heap : Nat} (hh : heap < 128) :
    digestHeader c ≠ ClaudeWCT.WCT9.lowerTweak lay tree heap := by
  -- C41: no lower node word (pair label or packed word) is the digest label 26240.
  intro he
  have hl := ClaudeWCT.WCT9.lowerTweak_low_ne_digest hh lay tree
  rw [← he] at hl
  exact hl (digestHeader_lowNat c)



theorem gav_halfHash_of_ne (secret : BitVec 256) (target : HashInput) (high : Bool) (input : HashInput) (hne : pad64 input ≠ target) :
    Avoids secret target (ClaudeWCT.WCT9.halfHash high input) := by
  rw [ClaudeWCT.WCT9.halfHash_eq]
  apply avoids_bind
  · exact (allQueriesSatisfy_query_iff _ _).mpr hne
  · intro _; exact avoids_pure _ _ _


theorem chainInputW_header (l : Layer) (t lf i step : Nat) (value : Digest) :
    queryHeader (pad64 (ClaudeWCT.WCT9.chainInputW l t lf i step value)) = bytesLE 16 (chainHeader l t lf i step) := by
  unfold ClaudeWCT.WCT9.chainInputW
  split
  · simpa only [List.append_assoc] using
      queryHeader_padded (bytesLE 16 value) (zero16 ++ zero16) (by simp [bytesLE_length]) (chainHeader l t lf i step)
  · simpa only [SigGolfCandidate.T3.chainInput, List.append_assoc] using
      queryHeader_padded zero16 (zero16 ++ bytesLE 16 value) (by simp [zero16]) (chainHeader l t lf i step)


theorem maxDigit_le7 (l : Layer) (i : Nat) : maxDigit l i ≤ 7 := by unfold maxDigit; split_ifs <;> omega


theorem merkleNodeInputN_header (l t h n : Nat) (left right : Digest) :
    queryHeader (pad64 (ClaudeWCT.WCT9.lowerNodeInputN l t h n left right)) =
      bytesLE 16 (ClaudeWCT.WCT9.merkleTweak l t h) := by
  simpa only [ClaudeWCT.WCT9.lowerNodeInputN, List.append_assoc] using
    queryHeader_padded (bytesLE 16 left) (nonceBytes n ++ bytesLE 16 right) (bytesLE_length ..)
      (ClaudeWCT.WCT9.merkleTweak l t h)


theorem merkleNodeInput_header (l t h : Nat) (left right : Digest) :
    queryHeader (pad64 (ClaudeWCT.WCT9.merkleNodeInput l t h left right)) =
      bytesLE 16 (ClaudeWCT.WCT9.merkleTweak l t h) := by
  simpa only [ClaudeWCT.WCT9.merkleNodeInput, List.append_assoc] using
    queryHeader_padded (bytesLE 16 left) (zero16 ++ bytesLE 16 right) (bytesLE_length ..)
      (ClaudeWCT.WCT9.merkleTweak l t h)


section Avoid
variable (secret : BitVec 256) (target : HashInput) (lay tree heap : Nat) (ht : GQ lay tree heap target)
  (hp : GP lay tree heap)
include ht hp

theorem gav_privatePair (tag l t p i : Nat) (htag : tag % 256 < 16) :
    Avoids secret target (privatePair tag l t p i) := by
  unfold privatePair
  apply avoids_bind
  · exact avoids_privateHash_of_ne secret target _
      (hasTag_ne_ground htag (hasTag_privatePair ..) (by have := hp.h16; omega) ht)
  · intro _; exact avoids_pure _ _ _

theorem gav_privateMac (region : Region) : Avoids secret target (privateMac region) := by
  unfold privateMac privateMacKey
  simp only [bind_assoc, pure_bind]
  exact avoids_bind (avoids_privateHash_of_ne secret target _
      (hasTag_ne_ground (by decide) (hasTag_privatePair secret 14 0 0 0 0) (by have := hp.h16; omega) ht)) fun _ =>
    avoids_bind (avoids_privateHash_of_ne secret target _
      (hasTag_ne_ground (by decide) (hasTag_privatePair secret 14 0 0 0 1) (by have := hp.h16; omega) ht)) fun _ =>
    avoids_pure _ _ _

theorem gav_privateNonce (message : Message) : Avoids secret target (privateNonce message) := by
  unfold privateNonce
  apply avoids_bind
  · exact avoids_privateHash_of_ne secret target _
      (hasTag_ne_ground (by decide) (hasTag_privateNonce ..) (by have := hp.h16; omega) ht)
  · intro _; exact avoids_pure _ _ _

theorem gav_topChain (leaf i start count : Nat) (value : Digest) (hs : start + count ≤ 7) :
    Avoids secret target (topChain leaf i start count value) := by
  unfold topChain
  refine ClaudeWCT.W9.T3.LayerBudget.Envelopes.avoids_foldlM_range'_inv _ (fun _ _ => True) count start
    (fun k a hk hk' _ => ⟨?_, fun _ _ => trivial⟩) value trivial
  unfold projHash
  apply avoids_bind
  · apply (allQueriesSatisfy_query_iff _ _).mpr
    have hh : queryHeader (pad64 (topChainInput leaf i k a)) = bytesLE 16 (chainHeader 0 0 leaf i k) := by
      unfold topChainInput
      split
      · simpa only [List.append_assoc] using
          queryHeader_padded (bytesLE 16 a) (zero16 ++ zero16) (bytesLE_length ..) (chainHeader 0 0 leaf i k)
      · simpa only [SigGolfCandidate.T3.chainInput, List.append_assoc] using
          queryHeader_padded zero16 (zero16 ++ bytesLE 16 a) (by simp [zero16]) (chainHeader 0 0 leaf i k)
    exact gq_ne hh (chainHeader_ne_ground 0 0 leaf i k (by omega) (by have := hp.h16; omega)) ht
  · intro _; exact avoids_pure _ _ _

theorem gav_leafHash (l : Layer) (t lf : Nat) (ends : List Digest) : Avoids secret target (SigGolfCandidate.T3.leafHash l t lf ends) := by
  unfold SigGolfCandidate.T3.leafHash
  apply avoids_shortHash_of_ne
  exact gq_ne (queryHeader_leafInput ..) (leafTweak_ne_ground l t lf (by have := hp.h16; omega)) ht

theorem gav_topPairsFrom (first start : Nat) (init : List Digest) :
    Avoids secret target (topPairsFrom first start init) := by
  unfold topPairsFrom topSeedPair
  exact avoids_foldlM _ _ _ _ (fun acc j => avoids_bind (gav_privatePair secret target lay tree heap ht hp 0 0 0 _ 0 (by decide))
    (fun _ => avoids_pure _ _ _)) _

theorem gav_buildLeafTopC (leaf : Nat) (coefs : List Digest) (signatureOnly : Bool) :
    Avoids secret target (buildLeafTopC leaf coefs [] signatureOnly) := by
  have hmax : ∀ i, maxDigit 0 i ≤ 7 := fun i => by unfold maxDigit; split_ifs <;> omega
  unfold buildLeafTopC
  apply avoids_bind
  · apply avoids_foldlM
    intro state i
    refine avoids_bind (gav_topChain secret target lay tree heap ht hp _ _ _ _ _ (by simp)) (fun value => ?_)
    split
    · exact avoids_pure _ _ _
    · exact avoids_bind (gav_topChain secret target lay tree heap ht hp _ _ _ _ _ (by simp [hmax]))
        (fun _ => avoids_pure _ _ _)
  · intro state
    split
    · exact avoids_pure _ _ _
    · exact avoids_bind (gav_leafHash secret target lay tree heap ht hp _ _ _ _) (fun _ => avoids_pure _ _ _)

theorem gav_topTreeStep (st : List Digest × List Digest × Digest) (leaf : Nat) :
    Avoids secret target (topTreeStep st leaf) := by
  unfold topTreeStep topFamilyCoefs
  refine avoids_bind ?_ (fun cc => avoids_bind (gav_buildLeafTopC secret target lay tree heap ht hp _ _ _)
    (fun _ => avoids_pure _ _ _))
  split
  · unfold topCoefsK
    exact avoids_bind (gav_topPairsFrom secret target lay tree heap ht hp _ _ _) (fun _ => avoids_pure _ _ _)
  · exact avoids_pure _ _ _

theorem gav_topNodeHashN (heap' n : Nat) (left right : Digest) :
    Avoids secret target (topNodeHashN heap' n left right) := by
  unfold topNodeHashN projHash
  apply avoids_bind
  · apply (allQueriesSatisfy_query_iff _ _).mpr
    apply gq_ne _ (topTweak_ne_ground heap' (by have := hp.h16; omega)) ht
    simpa only [topNodeInput, List.append_assoc] using
      (queryHeader_padded (bytesLE 16 left) (nonceBytes n ++ bytesLE 16 right) (bytesLE_length ..)
        (nodeTweak 3 0 0 heap'))
  · intro _; exact avoids_pure _ _ _

theorem gav_topNonceSearch (h heap' : Nat) (left right : Digest) :
    ∀ fuel n, Avoids secret target (topNonceSearch h heap' left right fuel n)
  | 0, n => by
      unfold topNonceSearch
      exact avoids_bind (gav_topNodeHashN secret target lay tree heap ht hp _ _ _ _) fun _ => avoids_pure _ _ _
  | fuel+1, n => by
      unfold topNonceSearch
      refine avoids_bind (gav_topNodeHashN secret target lay tree heap ht hp _ _ _ _) fun _ => ?_
      split
      · exact avoids_pure _ _ _
      · exact gav_topNonceSearch h heap' left right fuel (n+1)

theorem gav_buildTopLevel (level : Nat) (nodes : List Digest) : Avoids secret target (buildTopLevel level nodes) := by
  unfold buildTopLevel
  refine avoids_mapM _ _ _ _ fun i => ?_
  split
  · unfold nodeHash projHash
    apply avoids_bind
    · apply (allQueriesSatisfy_query_iff _ _).mpr
      apply gq_ne _ (topTweak_ne_ground (2 ^ (12 - level) + i) (by have := hp.h16; omega)) ht
      simpa only [List.append_assoc] using
        (queryHeader_padded (bytesLE 16 (nodes.getD (2*i) 0)) (zero16 ++ bytesLE 16 (nodes.getD (2*i+1) 0))
          (bytesLE_length ..) (nodeTweak 3 0 0 (2 ^ (12 - level) + i)))
    · intro _; exact avoids_pure _ _ _
  · exact avoids_map _ (gav_topNonceSearch secret target lay tree heap ht hp _ _ _ _ _ _)

theorem gav_buildTopLevels (leaves : List Digest) : Avoids secret target (buildTopLevels leaves) := by
  unfold buildTopLevels
  exact avoids_foldlM _ _ _ _ (fun levels level => avoids_bind
    (gav_buildTopLevel secret target lay tree heap ht hp _ _) fun _ => avoids_pure _ _ _) _

theorem gav_buildTopTree : Avoids secret target buildTopTree := by
  unfold buildTopTree
  exact avoids_bind (avoids_foldlM _ _ _ _ (fun st leaf => gav_topTreeStep secret target lay tree heap ht hp st leaf) _)
    fun st => gav_buildTopLevels secret target lay tree heap ht hp _

section
attribute [local irreducible] SigGolfCandidate.T3.keygenPayload
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2000000 in
theorem gav_keygen : Avoids secret target SigGolfCandidate.T3.keygen := by
  unfold SigGolfCandidate.T3.keygen SigGolfCandidate.T3.keygenPayload
  refine avoids_bind (avoids_bind (gav_buildTopTree secret target lay tree heap ht hp) fun levels =>
    avoids_bind (avoids_mapM _ _ _ _ fun level => ?_) fun _ => avoids_pure _ _ _) fun pr => ?_
  · unfold maskedLevel
    refine avoids_bind (avoids_mapM _ _ _ _ fun pair => ?_) fun _ => avoids_pure _ _ _
    unfold pairedMask
    exact avoids_bind (avoids_pure _ _ _) fun _ => avoids_pure _ _ _
  · exact avoids_bind (gav_privateMac secret target lay tree heap ht hp _) fun _ => avoids_pure _ _ _
end

theorem gav_digestSearch (rho : Digest) (message : Message) :
    ∀ fuel counter, Avoids secret target
      (SigGolfCandidate.Research.SharedForest.sharedDigestSearch rho message counter fuel)
  | 0, counter => by unfold SigGolfCandidate.Research.SharedForest.sharedDigestSearch; exact avoids_pure _ _ _
  | fuel+1, counter => by
      unfold SigGolfCandidate.Research.SharedForest.sharedDigestSearch
      refine avoids_bind ?_ fun output => ?_
      · unfold digest publicHash
        apply (allQueriesSatisfy_query_iff _ _).mpr
        change pad64 (digestInput rho message _) ≠ target
        exact gq_ne (queryHeader_padded _ _ (bytesLE_length ..) _)
          (digestHeader_ne_ground _ (by have := hp.h16; omega)) ht
      · split
        · exact avoids_pure _ _ _
        · exact gav_digestSearch rho message fuel (counter+1)

theorem gav_ftsQuery (index : Nat) (q : Spec.Domain)
    (hq : ClaudeWCT.W9.T3.Freshness.Paired.FtsQuery index q) :
    SigGolfCandidate.T3.Freshness.avoidsQuery secret target q := by
  have hh : heap < 128 := by have := hp.h16; omega
  rcases hq with hlegacy|⟨coord,heap',left,pad,right,hcoord,_,_,rfl⟩
  · rcases q with (coin | input) | (tweak | other)
    · exact hlegacy.elim
    · rcases ClaudeWCT.WCT9.FtsInput.hdrBlock (show ClaudeWCT.WCT9.FtsInput index input from hlegacy) with
        ⟨coord, selected, t, step, -, hblock⟩ | ⟨coord, selected, -, -, hblock⟩ | ⟨coord, heap', hk, -, -, hblock⟩ | hblock
      · exact gq_ne hblock (fun he => ClaudeWCT.WCT9.lowerTweak_ne_ftsChainHeaderP hh lay tree index coord selected
          t step 0 he.symm) ht
      · exact gq_ne hblock (ne_ground_of_marker hh (by
          rw [ClaudeWCT.WCT9.ftsLeafHeader_tweakMarker]; omega) (by
          have := ClaudeWCT.W9.T3M.Extract.ftsLeafLow_ge18 index coord selected
          have := ClaudeWCT.WCT9.ftsLeafLow_lt index coord selected
          unfold tweakLow; rw [ClaudeWCT.WCT9.ftsLeafHeader_toNat]; omega)) ht
      · exact gq_ne hblock (fun he => ClaudeWCT.WCT9.lowerTweak_ne_wctNodeHeader hh lay tree hk index heap' he.symm) ht
      · exact gq_ne hblock (header_ne_ground _ _ _ _ _ (by decide) hh) ht
    · obtain ⟨coord, pair, -, -, rfl⟩ := (show ClaudeWCT.WCT9.FtsSeed index tweak from hlegacy)
      exact hasTag_ne_ground (by decide) (hasTag_privatePair secret 8 coord index 0 pair) hh ht
    · exact hlegacy.elim
  · have hblock : SigGolfCandidate.T3M.Extract.hdrBlock
        (pad64 (ClaudeWCT.WCT9.wctTopInput coord index heap' left pad right)) =
        bytesLE 16 (ClaudeWCT.WCT9.wctNodeHeader coord index heap') := by
      unfold ClaudeWCT.WCT9.wctTopInput
      rw [List.append_assoc (bytesLE 16 left ++ _),
        ClaudeWCT.WCT9.hdrBlock_pad64_prefix _ _ _ (bytesLE_length _ _)]
    exact gq_ne hblock (fun he => ClaudeWCT.WCT9.lowerTweak_ne_wctNodeHeader hh lay tree hcoord index heap' he.symm) ht

theorem gav_buildForest (index : Nat) (selected : SigGolfCandidate.Research.SharedForest.ForestSelection)
    (words : SigGolfCandidate.Research.SharedForest.ForestWords) :
    Avoids secret target (SigGolfCandidate.Research.SharedForest.buildForest index selected words) :=
  ClaudeWCT.WCT9.Wots.allQueriesSatisfy_mono
    (ClaudeWCT.W9.T3.Freshness.Paired.buildForest_queries index selected words)
    (fun query hq => gav_ftsQuery secret target lay tree heap ht hp index query hq)

/-- E8 stage 2: the FTS ground check (`FtsComplete.ftsCheck`) avoids every lower ground trial. -/
theorem gav_ftsCheck : Avoids secret target ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.ftsCheck := by
  have hc : ∀ (first : Bool) (index coord : Nat), coord < 9 → ∀ (sel : Child) (word : Rank) (pads : Nat → PairRoot),
      Avoids secret target (SigGolfCandidate.Research.SharedForest.buildSharedCoordinate first index coord sel word
        pads) :=
    fun first index coord hcoord sel word pads => ClaudeWCT.WCT9.Wots.allQueriesSatisfy_mono
      (ClaudeWCT.WCT9.allQueriesSatisfy_of_bound
        (ClaudeWCT.W9.T3.Freshness.Paired.bound_buildSharedCoordinate first index coord hcoord sel word pads))
      (fun query hq => gav_ftsQuery secret target lay tree heap ht hp index query hq)
  have hpair : ∀ index pair, pair < 4 → ∀ st,
      Avoids secret target (ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.ftsPairCheck index pair st) := by
    intro index pair hpair st
    unfold ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.ftsPairCheck
    exact avoids_bind (hc _ _ _ (by omega) _ _ _) fun _ => avoids_bind (hc _ _ _ (by omega) _ _ _) fun _ =>
      avoids_pure _ _ _
  unfold ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.ftsCheck
  refine avoids_foldlM _ _ _ _ (fun acc index => ?_) _
  unfold ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.ftsCheckStep
    ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.ftsForestCheck
  exact avoids_bind (avoids_bind (hpair _ 0 (by decide) _) fun _ => avoids_bind (hpair _ 1 (by decide) _) fun _ =>
    avoids_bind (hpair _ 2 (by decide) _) fun _ => avoids_bind (hpair _ 3 (by decide) _) fun _ =>
    avoids_bind (hc _ _ _ (by decide) _ _ _) fun _ => avoids_pure _ _ _) fun _ => avoids_pure _ _ _

theorem gav_chainW (l : Layer) (t lf i start count : Nat) (value : Digest) (hs : start + count ≤ 7) :
    Avoids secret target (ClaudeWCT.WCT9.chainW l t lf i start count value) := by
  unfold ClaudeWCT.WCT9.chainW
  refine ClaudeWCT.W9.T3.LayerBudget.Envelopes.avoids_foldlM_range'_inv _ (fun _ _ => True) count start
    (fun k a hk hk' _ => ⟨?_, fun _ _ => trivial⟩) value trivial
  exact gav_halfHash_of_ne secret target _ _
    (gq_ne (chainInputW_header ..) (chainHeader_ne_ground l t lf i k (by omega) (by have := hp.h16; omega)) ht)

theorem gav_chainPrefixes (l : Layer) (t lf i : Nat) :
    ∀ count start (value : Digest), start + count ≤ 7 →
      Avoids secret target (SigGolfCandidate.Research.SharedForest.chainPrefixes l t lf i start count value)
  | 0, start, value, _ => by unfold SigGolfCandidate.Research.SharedForest.chainPrefixes; exact avoids_pure _ _ _
  | count+1, start, value, hs => by
      unfold SigGolfCandidate.Research.SharedForest.chainPrefixes
      refine avoids_bind ?_ fun next => avoids_bind (gav_chainPrefixes l t lf i count (start+1) next (by omega))
        fun _ => avoids_pure _ _ _
      exact gav_halfHash_of_ne secret target _ _
        (gq_ne (chainInputW_header ..) (chainHeader_ne_ground l t lf i start (by omega) (by have := hp.h16; omega)) ht)

theorem gav_lowerLeafHash (l : Layer) (t lf : Nat) (ends : List Digest) :
    Avoids secret target (ClaudeWCT.WCT9.lowerLeafHash l t lf ends) := by
  rw [ClaudeWCT.WCT9.lowerLeafHash_eq]
  unfold ClaudeWCT.WCT9.lowerHash
  exact gav_halfHash_of_ne secret target _ _
    (gq_ne (queryHeader_leafInput ..) (leafTweak_ne_ground l t lf (by have := hp.h16; omega)) ht)

theorem gav_lowerCoefs (l : Layer) (t lf : Nat) (carry : List Digest) :
    Avoids secret target (ClaudeWCT.WCT9.lowerCoefs l t lf carry) := by
  unfold ClaudeWCT.WCT9.lowerCoefs ClaudeWCT.WCT9.lowerFamCoefs ClaudeWCT.WCT9.lowerSeedPair
  split
  · exact avoids_bind (avoids_bind (avoids_foldlM _ _ _ _ (fun state j =>
      avoids_bind (gav_privatePair secret target lay tree heap ht hp 0 _ _ _ _ (by decide)) fun _ => avoids_pure _ _ _) _)
      fun _ => avoids_pure _ _ _) fun _ => avoids_pure _ _ _
  · exact avoids_pure _ _ _

theorem gav_buildLeafPF (l : Layer) (t lf : Nat) (carry : List Digest) :
    Avoids secret target (ClaudeWCT.WCT9.buildLeafPF l t lf [] carry) := by
  unfold ClaudeWCT.WCT9.buildLeafPF
  refine avoids_bind (gav_lowerCoefs secret target lay tree heap ht hp _ _ _ _) fun cc => ?_
  rcases cc with ⟨coefs, carry'⟩
  refine avoids_bind (avoids_foldlM _ _ _ _ (fun state i => ?_) _)
    (fun state => avoids_bind (gav_lowerLeafHash secret target lay tree heap ht hp _ _ _ _) fun _ => avoids_pure _ _ _)
  simp only [List.getD_nil]
  exact avoids_bind (gav_chainW secret target lay tree heap ht hp _ _ _ _ _ _ _ (by omega)) fun value =>
    avoids_bind (gav_chainW secret target lay tree heap ht hp _ _ _ _ _ _ _ (by have := maxDigit_le7 l i; omega))
      fun _ => avoids_pure _ _ _

theorem gav_buildLeafPrefixes (l : Layer) (t lf : Nat) (carry : List Digest) :
    Avoids secret target (SigGolfCandidate.Research.SharedForest.buildLeafPrefixes l t lf carry) := by
  unfold SigGolfCandidate.Research.SharedForest.buildLeafPrefixes
  refine avoids_bind (gav_lowerCoefs secret target lay tree heap ht hp _ _ _ _) fun cc => ?_
  rcases cc with ⟨coefs, carry'⟩
  exact avoids_bind (avoids_mapM _ _ _ _
    (fun i => gav_chainPrefixes secret target lay tree heap ht hp _ _ _ _ _ _ _ (by have := maxDigit_le7 l i; omega)))
    fun prefixes => avoids_bind (gav_lowerLeafHash secret target lay tree heap ht hp _ _ _ _) fun _ => avoids_pure _ _ _

/-- A lower node of another `(lay', tree', heap')` never queries a ground trial of `(lay, tree, heap)`. -/
theorem gav_lowerNodeAt (l t h : Nat) (left right : Digest) (h1 : 1 ≤ l) (h4 : l < 4) (htr : t < 2 ^ 32)
    (hh : h < 128) (hne : ¬ (l = lay ∧ t = tree ∧ h = heap)) :
    Avoids secret target (ClaudeWCT.WCT9.lowerNodeAt l t h left right) := by
  have hT : ClaudeWCT.WCT9.merkleTweak l t h ≠ ClaudeWCT.WCT9.lowerTweak lay tree heap := by
    rw [ClaudeWCT.WCT9.merkleTweak_lower (by omega)]
    exact lowerTweak_ne_ground hp h1 h4 htr hh hne
  have hN : ∀ n, Avoids secret target (ClaudeWCT.WCT9.lowerNodeHashN l t h n left right) := fun n =>
    gav_halfHash_of_ne secret target _ _ (gq_ne (merkleNodeInputN_header ..) hT ht)
  have hS : ∀ fuel n, Avoids secret target (ClaudeWCT.WCT9.lowerNonceSearch l t h left right fuel n) := by
    intro fuel
    induction fuel with
    | zero => intro n; unfold ClaudeWCT.WCT9.lowerNonceSearch; exact avoids_bind (hN n) fun _ => avoids_pure _ _ _
    | succ fuel ih =>
        intro n; unfold ClaudeWCT.WCT9.lowerNonceSearch
        refine avoids_bind (hN n) fun _ => ?_
        split
        · exact avoids_pure _ _ _
        · exact ih (n+1)
  unfold ClaudeWCT.WCT9.lowerNodeAt
  split
  · exact avoids_map _ (gav_halfHash_of_ne secret target _ _
      (gq_ne (merkleNodeInput_header ..) hT ht))
  · exact hS _ _

/-- The leaf loop of a prepared lower tree (any tree). -/
theorem gav_treeLeaves (l : Layer) (t selected : Nat) :
    Avoids secret target ((List.range (2 ^ height l)).foldlM
      (fun (state : List Digest × List (List Digest) × List Digest) leaf => do
        let ((root, prefixes), carry) ←
          if leaf = selected then SigGolfCandidate.Research.SharedForest.buildLeafPrefixes l t leaf state.2.2
          else do
            let ((root, _), carry) ← ClaudeWCT.WCT9.buildLeafPF l t leaf [] state.2.2
            pure ((root, []), carry)
        pure (state.1 ++ [root], if leaf = selected then prefixes else state.2.1, carry))
      ([], [], [])) := by
  refine avoids_foldlM _ _ _ _ (fun state leaf => ?_) _
  dsimp only
  split
  · refine avoids_bind (gav_buildLeafPrefixes secret target lay tree heap ht hp _ _ _ _) fun r => ?_
    rcases r with ⟨⟨root, prefixes⟩, carry⟩
    exact avoids_pure _ _ _
  · refine avoids_bind (gav_buildLeafPF secret target lay tree heap ht hp _ _ _ _) fun r => ?_
    rcases r with ⟨⟨root, prefixes⟩, carry⟩
    simp only [pure_bind]
    exact avoids_pure _ _ _

/-- A lower level of another tree (heaps below 128). -/
theorem gav_lowerLevel_other (l t h level : Nat) (nodes : List Digest) (h1 : 1 ≤ l) (h4 : l < 4)
    (htr : t < 2 ^ 32) (h7 : h ≤ 7) (hlev : level < h) (hl1 : 1 ≤ level) (hlen : nodes.length / 2 ≤ 2 ^ (h - level))
    (hne : ¬ (l = lay ∧ t = tree)) :
    Avoids secret target (ClaudeWCT.WCT9.lowerLevel l t h level nodes) := by
  unfold ClaudeWCT.WCT9.lowerLevel ClaudeWCT.WCT9.lowerNodeG
  refine ClaudeWCT.W9.T3.LayerBudget.Envelopes.avoids_mapM_mem _ _ fun i hi => avoids_map _ ?_
  have hi : i < nodes.length / 2 := List.mem_range.mp hi
  have hp6 : 2 ^ (h - level) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
  have : (2 : Nat) ^ 6 = 64 := by norm_num
  exact gav_lowerNodeAt secret target lay tree heap ht hp _ _ _ _ _ h1 h4 htr (by omega) (fun h' => hne ⟨h'.1, h'.2.1⟩)

/-- All lower levels of another tree. -/
theorem gav_buildLevelsBelow_other (l t h : Nat) (h1 : 1 ≤ l) (h4 : l < 4) (htr : t < 2 ^ 32) (h7 : h ≤ 7)
    (leaves : List Digest) (hlen : leaves.length ≤ 2 ^ h) (hne : ¬ (l = lay ∧ t = tree)) :
    Avoids secret target (ClaudeWCT.WCT9.buildLevelsBelow 3 l t h leaves) := by
  unfold ClaudeWCT.WCT9.buildLevelsBelow
  refine ClaudeWCT.W9.T3.LayerBudget.Envelopes.avoids_foldlM_range'_inv _
    (fun k (levels : List (List Digest)) => levels.length = k ∧
      ∀ j < k, (levels.getD j []).length ≤ 2 ^ (h - j)) (h - 1) 1 ?_ [leaves]
    ⟨rfl, fun j hj => by rw [show j = 0 by omega]; simpa using hlen⟩
  intro k levels hk hk' ⟨hlk, hshape⟩
  have hnodes := hshape (k - 1) (by omega)
  rw [show h - (k - 1) = h - k + 1 by omega, Nat.pow_succ] at hnodes
  refine ⟨avoids_bind (gav_lowerLevel_other secret target lay tree heap ht hp l t h k _ h1 h4 htr h7 (by omega)
    (by omega) (by omega) hne) fun _ => avoids_pure _ _ _, fun b hb => ?_⟩
  rw [mem_support_bind_iff] at hb
  obtain ⟨nodes, hn, hb⟩ := hb
  simp only [support_pure, Set.mem_singleton_iff] at hb
  subst hb
  have hlenN : nodes.length = (levels.getD (k - 1) []).length / 2 := by
    unfold ClaudeWCT.WCT9.lowerLevel at hn
    rw [ClaudeWCT.W9.T3.LayerBudget.Envelopes.length_of_mem_support_mapM _ _ _ hn, List.length_range]
  refine ⟨by simp [hlk], fun j hj => ?_⟩
  by_cases hjk : j < k
  · rw [List.getD_append _ _ _ _ (by omega)]
    exact hshape j hjk
  · rw [show j = k by omega, List.getD_append_right _ _ _ _ (by omega), hlk, Nat.sub_self, List.getD_cons_zero,
      hlenN]
    omega

end Avoid

/-! ## Cost moment of a ground node search -/

/-- The node value read from an answer. -/
def gVal (lay heap : Nat) (answer : HashOutput) : Digest := ClaudeWCT.WCT9.lowerHalf lay heap answer

theorem lowerNodeHashN_eq (lay tree heap n : Nat) (left right : Digest) :
    ClaudeWCT.WCT9.lowerNodeHashN lay tree heap n left right =
      (publicQuery (gTrial lay tree heap n left right) >>= fun answer => pure (gVal lay heap answer)) := by
  unfold ClaudeWCT.WCT9.lowerNodeHashN ClaudeWCT.WCT9.lowerHash
  rw [ClaudeWCT.WCT9.halfHash_eq]
  rfl

theorem lowerNonceSearch_zero_bind {β : Type} (lay tree heap : Nat) (left right : Digest) (n : Nat)
    (next : Nat × Digest → M β) :
    (ClaudeWCT.WCT9.lowerNonceSearch lay tree heap left right 0 n >>= next) =
      (publicQuery (gTrial lay tree heap n left right) >>= fun answer => next (n, gVal lay heap answer)) := by
  simp only [ClaudeWCT.WCT9.lowerNonceSearch, lowerNodeHashN_eq, bind_assoc, pure_bind]

theorem lowerNonceSearch_succ_bind {β : Type} (lay tree heap : Nat) (left right : Digest) (fuel n : Nat)
    (next : Nat × Digest → M β) :
    (ClaudeWCT.WCT9.lowerNonceSearch lay tree heap left right (fuel + 1) n >>= next) =
      (publicQuery (gTrial lay tree heap n left right) >>= fun answer =>
        if ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap answer) then next (n, gVal lay heap answer)
        else (ClaudeWCT.WCT9.lowerNonceSearch lay tree heap left right fuel (n + 1) >>= next)) := by
  simp only [ClaudeWCT.WCT9.lowerNonceSearch, lowerNodeHashN_eq, bind_assoc, pure_bind]
  congr 1
  funext answer
  split <;> simp only [pure_bind]

theorem lowerNodeInputN_length (lay tree heap n : Nat) (left right : Digest) :
    (ClaudeWCT.WCT9.lowerNodeInputN lay tree heap n left right).length = 64 := by
  simp [ClaudeWCT.WCT9.lowerNodeInputN, nonceBytes, SphincsSecurity.bytesLE_length]

theorem gTrial_length (lay tree heap n : Nat) (left right : Digest) : (gTrial lay tree heap n left right).length = 64 := by
  simp [gTrial, pad64, lowerNodeInputN_length]

theorem gTrial_injective (lay tree heap : Nat) (left right : Digest) {k n : Nat} (hk : k < 2 ^ 64) (hn : n < 2 ^ 64)
    (he : gTrial lay tree heap k left right = gTrial lay tree heap n left right) : k = n := by
  unfold gTrial at he
  have he' : ClaudeWCT.WCT9.lowerNodeInputN lay tree heap k left right =
      ClaudeWCT.WCT9.lowerNodeInputN lay tree heap n left right := by
    unfold pad64 at he
    rw [lowerNodeInputN_length, lowerNodeInputN_length] at he
    exact List.append_cancel_right he
  unfold ClaudeWCT.WCT9.lowerNodeInputN at he'
  simp only [List.append_assoc] at he'
  have h1 := List.append_inj he' (by simp [SphincsSecurity.bytesLE_length])
  have h2 := List.append_inj h1.2 (by simp [SphincsSecurity.bytesLE_length])
  have h3 := List.append_inj h2.2 (by simp [nonceBytes, SphincsSecurity.bytesLE_length])
  have h4 := SphincsSecurity.bytesLE_injective h3.1
  have h5 := congrArg BitVec.toNat h4
  simp only [BitVec.toNat_ofNat] at h5
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)),
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn] at h5
  exact h5

/-- Trials of different heaps of one lower tree differ. -/
theorem gTrial_ne_heap {lay tree a b : Nat} (n m : Nat) (l r l' r' : Digest) (h1 : 1 ≤ lay) (h4 : lay < 4)
    (ht : tree < 2 ^ 32) (ha : a < 128) (hb : b < 128) (hne : a ≠ b) :
    gTrial lay tree a n l r ≠ gTrial lay tree b m l' r' := by
  intro he
  have h2 := gQ_gTrial (show lay ≠ 0 by omega) tree a n l r
  have h3 := gQ_gTrial (show lay ≠ 0 by omega) tree b m l' r'
  unfold GQ at h2 h3
  rw [he] at h2
  have := ClaudeWCT.WCT9.lowerTweak_injective h1 h4 h1 h4 ht ht ha hb (bytesLE_injective (h2.symm.trans h3))
  exact hne this.2.2

/-- **Cost moment of a lower-node nonce search** (copy of `V_topNonceSearch_bind`). -/
theorem V_lowerNonceSearch_bind {β : Type} (secret : BitVec 256) (z : ℝ≥0∞) (lay tree heap : Nat) (left right : Digest)
    (next : Nat × Digest → M β) (G : RCache → Prop) (B b : ℝ≥0∞)
    (hG : ∀ cache, G cache → ∀ k answer, G (cache.cacheQuery (gTrial lay tree heap k left right) answer))
    (hnext : ∀ cache, G cache → ∀ k answer,
      V secret z (next (k, gVal lay heap answer)) (cache.cacheQuery (gTrial lay tree heap k left right) answer) ≤ B)
    (hstep : z * expectedValue ($ᵗ HashOutput : ProbComp HashOutput)
      (fun answer => if ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap answer) then B else b) ≤ b)
    (htail : z * B ≤ b) :
    ∀ fuel n, n + fuel < 2 ^ 64 → ∀ cache, G cache →
      (∀ k, n ≤ k → k ≤ n + fuel → cache (gTrial lay tree heap k left right) = none) →
      V secret z (ClaudeWCT.WCT9.lowerNonceSearch lay tree heap left right fuel n >>= next) cache ≤ b := by
  intro fuel
  induction fuel with
  | zero =>
      intro n hn cache hg hfresh
      rw [lowerNonceSearch_zero_bind, V_publicQuery, gTrial_length]
      have hf := expectedValue_fresh (gTrial lay tree heap n left right) cache (hfresh n le_rfl (by omega))
        (fun r => V secret z (next (n, gVal lay heap r.1)) r.2)
      refine le_trans (le_of_eq (congrArg (fun t => z ^ (64 / 64) * t) hf)) ?_
      simp only [show (64 : Nat) / 64 = 1 by decide, pow_one]
      refine le_trans (mul_le_mul' le_rfl ?_) htail
      refine (expectedValue_mono _ fun answer => hnext cache hg n answer).trans ?_
      rw [expectedValue_const (by simp)]
  | succ fuel ih =>
      intro n hn cache hg hfresh
      rw [lowerNonceSearch_succ_bind, V_publicQuery, gTrial_length]
      have hf := expectedValue_fresh (gTrial lay tree heap n left right) cache (hfresh n le_rfl (by omega))
        (fun r => V secret z (if ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap r.1) then next (n, gVal lay heap r.1)
          else (ClaudeWCT.WCT9.lowerNonceSearch lay tree heap left right fuel (n + 1) >>= next)) r.2)
      refine le_trans (le_of_eq (congrArg (fun t => z ^ (64 / 64) * t) hf)) ?_
      simp only [show (64 : Nat) / 64 = 1 by decide, pow_one]
      refine le_trans (mul_le_mul' le_rfl (expectedValue_mono _ fun answer => ?_)) hstep
      split
      · exact hnext cache hg n answer
      · apply ih (n + 1) (by omega) _ (hG cache hg n answer)
        intro k hk1 hk2
        have hne : gTrial lay tree heap k left right ≠ gTrial lay tree heap n left right := by
          intro he
          have := gTrial_injective lay tree heap left right (by omega) (by omega) he
          omega
        exact (QueryCache.cacheQuery_of_ne (cache := cache) answer hne).trans (hfresh k (by omega) (by omega))

/-- Offset of the kept half of a lower node answer. -/
def gOff (lay heap : Nat) : Nat := if ClaudeWCT.WCT9.lowerHigh lay heap then 128 else 0

theorem gVal_toNat (lay heap : Nat) (a : HashOutput) :
    (gVal lay heap a).toNat = a.toNat / 2 ^ gOff lay heap % 2 ^ 128 := by
  unfold gVal gOff ClaudeWCT.WCT9.lowerHalf ClaudeWCT.WCT9.halfOf
  cases ClaudeWCT.WCT9.lowerHigh lay heap <;> simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem lowerZeroBits_le3 (lay heap : Nat) : ClaudeWCT.WCT9.lowerZeroBits lay heap ≤ 4 := by
  unfold ClaudeWCT.WCT9.lowerZeroBits; split_ifs <;> omega

theorem lowerZeroOk_gVal_iff (lay heap : Nat) (a : HashOutput) :
    ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap a) = true ↔
      a.toNat / 2 ^ (gOff lay heap + (128 - ClaudeWCT.WCT9.lowerZeroBits lay heap)) %
        2 ^ ClaudeWCT.WCT9.lowerZeroBits lay heap = 0 := by
  have hb := lowerZeroBits_le3 lay heap
  unfold ClaudeWCT.WCT9.lowerZeroOk
  generalize ClaudeWCT.WCT9.lowerZeroBits lay heap = b at hb ⊢
  have hv := (gVal lay heap a).isLt
  have hlt : (gVal lay heap a).toNat / 2 ^ (128 - b) < 2 ^ b := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [beq_iff_eq, ← Nat.mod_eq_of_lt hlt, gVal_toNat,
    ClaudeWCT.W9.T3.TopMoment.window_of_half _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]

theorem gOff_add_le (lay heap : Nat) : gOff lay heap + 128 ≤ 256 := by
  unfold gOff; split <;> omega

/-- **Acceptance probability** of a ground trial: exactly `2^-b`. -/
theorem prob_gAccept (lay heap : Nat) :
    Pr[fun a : HashOutput => ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap a) = true |
      ($ᵗ HashOutput : ProbComp HashOutput)] = ((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹ := by
  have hb := lowerZeroBits_le3 lay heap
  simp only [lowerZeroOk_gVal_iff]
  exact ClaudeWCT.W9.T3.TopMoment.prob_window _ _ _ (by have := gOff_add_le lay heap; omega) (by positivity)

/-- The trials of every ground heap in `S` of the lower tree `(lay, tree)` are fresh. -/
def FreshG (lay tree : Nat) (S : Nat → Prop) (cache : RCache) : Prop :=
  ∀ heap, S heap → ∀ n l r, cache (gTrial lay tree heap n l r) = none

theorem FreshG.mono {lay tree : Nat} {S S' : Nat → Prop} {cache : RCache} (h : FreshG lay tree S cache)
    (hS : ∀ x, S' x → S x) : FreshG lay tree S' cache := fun heap hs => h heap (hS heap hs)

theorem bound_lowerNodeHash (lay tree heap : Nat) (left right : Digest) :
    SigGolfCandidate.T3.Cost.CBound (fun _ => True) 1 (ClaudeWCT.WCT9.lowerNodeHash lay tree heap left right) := by
  unfold ClaudeWCT.WCT9.lowerNodeHash ClaudeWCT.WCT9.lowerHash
  apply ClaudeWCT.WCT9.Cost.bound_halfHash <;>
    simp [ClaudeWCT.WCT9.merkleNodeInput, pad64, SphincsSecurity.bytesLE_length, zero16]

theorem lowerNonceCap_le' (lay heap : Nat) : ClaudeWCT.WCT9.lowerNonceCap lay heap ≤ 2048 := by
  unfold ClaudeWCT.WCT9.lowerNonceCap ClaudeWCT.WCT9.lowerZeroBits
  split_ifs <;> norm_num

/-- **One lower node** (any heap of a lower tree): `V ≤ f · B`, with `f = z` off the ground and a geometric retry
bound `f` on the ground (its trials fresh). -/
theorem V_gnode {β : Type} (secret : BitVec 256) (z f B : ℝ≥0∞) (hz : 1 ≤ z) (lay tree heap : Nat)
    (h1 : 1 ≤ lay) (h4 : lay < 4) (ht : tree < 2 ^ 32) (hh : heap < 128) (left right : Digest)
    (next : Digest → M β) (S : Nat → Prop) (hS : ∀ x, S x → 2 ≤ x ∧ x < 32)
    (hfac0 : ClaudeWCT.WCT9.lowerZeroBits lay heap = 0 → z ≤ f)
    (hstep : ClaudeWCT.WCT9.lowerZeroBits lay heap ≠ 0 →
      z * (((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹ +
        (1 - ((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹) * f) ≤ f ∧ z ≤ f)
    (hnext : ∀ v cache, FreshG lay tree (fun x => S x ∧ x ≠ heap) cache → V secret z (next v) cache ≤ B)
    (cache : RCache) (hfresh : FreshG lay tree S cache)
    (hheap : ClaudeWCT.WCT9.lowerZeroBits lay heap ≠ 0 → S heap) :
    V secret z ((Prod.snd <$> ClaudeWCT.WCT9.lowerNodeAt lay tree heap left right) >>= next) cache ≤ f * B := by
  have hpres : ∀ (c : RCache) k ans, FreshG lay tree (fun x => S x ∧ x ≠ heap) c →
      FreshG lay tree (fun x => S x ∧ x ≠ heap) (c.cacheQuery (gTrial lay tree heap k left right) ans) := by
    intro c k ans hc x hx n l r
    have hx' := hS x hx.1
    exact (QueryCache.cacheQuery_of_ne (cache := c) ans
      (gTrial_ne_heap n k l r left right h1 h4 ht (by omega) hh hx.2)).trans (hc x hx n l r)
  by_cases hb : ClaudeWCT.WCT9.lowerZeroBits lay heap = 0
  · rw [ClaudeWCT.WCT9.lowerNodeAt_of_zero hb, Functor.map_map]
    simp only [id_map']
    refine le_trans (V_bind_le secret z _ next cache B (fun r hr => hnext _ _ ?_)) ?_
    · intro x hx n l rr
      have hx' := hS x hx.1
      have hT : ClaudeWCT.WCT9.merkleTweak lay tree heap ≠ ClaudeWCT.WCT9.lowerTweak lay tree x := by
        rw [ClaudeWCT.WCT9.merkleTweak_lower (by omega)]
        exact lowerTweak_ne_ground ⟨h1, h4, ht, hx'.1, hx'.2⟩ h1 h4 ht hh (fun h' => hx.2 h'.2.2.symm)
      have hav : Avoids secret (gTrial lay tree x n l rr) (ClaudeWCT.WCT9.lowerNodeHash lay tree heap left right) := by
        unfold ClaudeWCT.WCT9.lowerNodeHash ClaudeWCT.WCT9.lowerHash
        exact gav_halfHash_of_ne secret _ _ _
          (gq_ne (merkleNodeInput_header ..) hT (gQ_gTrial (by omega) tree x n l rr))
      rw [preserves secret _ _ hav cache r hr]
      exact hfresh x hx.1 n l rr
    · have hV := V_of_bound (bound_lowerNodeHash lay tree heap left right) secret z hz cache
      rw [pow_one] at hV
      exact mul_le_mul' (hV.trans (hfac0 hb)) le_rfl
  · obtain ⟨hst, hzf⟩ := hstep hb
    rw [bind_map_left]
    unfold ClaudeWCT.WCT9.lowerNodeAt
    rw [if_neg hb]
    have hcap : ClaudeWCT.WCT9.lowerNonceCap lay heap - 1 < 2 ^ 64 := by
      have := lowerNonceCap_le' lay heap
      omega
    refine V_lowerNonceSearch_bind secret z lay tree heap left right (fun x : Nat × Digest => next x.2)
      (FreshG lay tree (fun x => S x ∧ x ≠ heap)) B
      (f * B) (fun c hc k a => hpres c k a hc) (fun c hc k a => hnext (gVal lay heap a) _ (hpres c k a hc)) ?_ ?_
      (ClaudeWCT.WCT9.lowerNonceCap lay heap - 1) 0 (by omega) cache (hfresh.mono (fun x hx => hx.1))
      (fun k _ _ => hfresh heap (hheap hb) k left right)
    · rw [ClaudeWCT.W9.T3.TopMoment.expectedValue_uniform_ite'
        (fun a => ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap a) = true), prob_gAccept]
      calc z * (((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹ * B +
            (1 - ((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹) * (f * B))
          = z * (((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹ +
            (1 - ((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹) * f) * B := by ring
        _ ≤ f * B := mul_le_mul' hst le_rfl
    · exact mul_le_mul' hzf le_rfl

/-- Per-heap factor hypotheses for the lower tree `(lay, tree)`. -/
def FacOK (z : ℝ≥0∞) (lay : Nat) (fac : Nat → ℝ≥0∞) : Prop :=
  ∀ heap, (ClaudeWCT.WCT9.lowerZeroBits lay heap = 0 → z ≤ fac heap) ∧
    (ClaudeWCT.WCT9.lowerZeroBits lay heap ≠ 0 →
      z * (((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹ +
        (1 - ((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹) * fac heap) ≤ fac heap ∧ z ≤ fac heap)

theorem lowerZeroBits_ground {lay heap : Nat} (h : ClaudeWCT.WCT9.lowerZeroBits lay heap ≠ 0) : 2 ≤ heap ∧ heap < 32 := by
  unfold ClaudeWCT.WCT9.lowerZeroBits at h
  split_ifs at h with h1 <;> omega

/-- **The nodes of one level** (indices `l`, heaps `base + i`): `V ≤ Π fac · B`. -/
theorem V_gnodes {β : Type} (secret : BitVec 256) (z : ℝ≥0∞) (hz : 1 ≤ z) (lay tree : Nat) (fac : Nat → ℝ≥0∞)
    (hfac : FacOK z lay fac) (h1 : 1 ≤ lay) (h4 : lay < 4) (ht : tree < 2 ^ 32) (base : Nat) (nodes : List Digest) :
    ∀ (l : List Nat) (S : Nat → Prop) (next : List Digest → M β) (B : ℝ≥0∞),
      (∀ x, S x → 2 ≤ x ∧ x < 32) → l.Nodup → (∀ i ∈ l, base + i < 128) →
      (∀ i ∈ l, ClaudeWCT.WCT9.lowerZeroBits lay (base + i) ≠ 0 → S (base + i)) →
      (∀ as cache, as.length = l.length → FreshG lay tree (fun x => S x ∧ ∀ i ∈ l, x ≠ base + i) cache →
        V secret z (next as) cache ≤ B) →
      ∀ cache, FreshG lay tree S cache →
        V secret z ((l.mapM fun i => ClaudeWCT.WCT9.lowerNodeG lay tree (base + i) (nodes.getD (2 * i) 0)
          (nodes.getD (2 * i + 1) 0)) >>= next) cache ≤ (l.map fun i => fac (base + i)).prod * B := by
  intro l
  induction l with
  | nil =>
      intro S next B _ _ _ _ hnext cache hfresh
      simp only [List.mapM_nil, pure_bind, List.map_nil, List.prod_nil, one_mul]
      exact hnext [] cache rfl (hfresh.mono (fun x hx => hx.1))
  | cons i l ih =>
      intro S next B hS hnd h128 hin hnext cache hfresh
      rw [List.mapM_cons]
      simp only [bind_assoc, pure_bind]
      have hrest := ih (fun x => S x ∧ x ≠ base + i)
      unfold ClaudeWCT.WCT9.lowerNodeG
      refine le_trans (V_gnode secret z (fac (base + i)) ((l.map fun i => fac (base + i)).prod * B) hz lay tree (base + i)
        h1 h4 ht (h128 i (List.mem_cons_self ..)) _ _ _ S hS (hfac (base + i)).1 (hfac (base + i)).2
        (fun v cache' hc => ?_) cache hfresh (hin i (List.mem_cons_self ..))) (le_of_eq ?_)
      · refine hrest (fun as => next (v :: as)) B (fun x hx => hS x hx.1) (List.nodup_cons.mp hnd).2
          (fun j hj => h128 j (List.mem_cons_of_mem _ hj))
          (fun j hj hb => ⟨hin j (List.mem_cons_of_mem _ hj) hb, fun he => (List.nodup_cons.mp hnd).1 (by
            have : j = i := by omega
            exact this ▸ hj)⟩) (fun as c' hlen hc' => ?_) cache' hc
        apply hnext (v :: as) c' (by simp [hlen])
        exact hc'.mono (fun x hx => ⟨⟨hx.1, hx.2 i (List.mem_cons_self ..)⟩,
          fun j hj => hx.2 j (List.mem_cons_of_mem _ hj)⟩)
      · rw [List.map_cons, List.prod_cons]; ring

/-- The per-level factor of a lower tree of height `h`. -/
noncomputable def levFac (fac : Nat → ℝ≥0∞) (h a : Nat) : ℝ≥0∞ :=
  ((List.range (2 ^ (h - a))).map fun i => fac (2 ^ (h - a) + i)).prod

theorem levelShape_appendL (h a : Nat) (ha : 1 ≤ a) (levels : List (List Digest)) (as : List Digest)
    (hs : SigGolfCandidate.T3.Cost.LevelShape h (a - 1) levels) (has : as.length = 2 ^ (h - a)) :
    SigGolfCandidate.T3.Cost.LevelShape h a (levels ++ [as]) := by
  refine ⟨by simp [hs.1]; omega, fun j hj => ?_⟩
  by_cases hold : j ≤ a - 1
  · rw [List.getD_append levels [as] [] j (by have := hs.1; omega)]
    exact hs.2 j hold
  · have he : j = a := by omega
    subst j
    rw [List.getD_append_right levels [as] [] a (by have := hs.1; omega)]
    simp only [hs.1, show a - (a - 1 + 1) = 0 by omega, List.getD_cons_zero]
    exact has

/-- **Levels `a .. a+n-1` of a lower tree** (height `h ≤ 7`). -/
theorem V_glevels {β : Type} (secret : BitVec 256) (z : ℝ≥0∞) (hz : 1 ≤ z) (lay tree h : Nat) (fac : Nat → ℝ≥0∞)
    (hfac : FacOK z lay fac) (h1 : 1 ≤ lay) (h4 : lay < 4) (ht : tree < 2 ^ 32) (h7 : h ≤ 7) :
    ∀ n a, 1 ≤ a → a + n ≤ h → ∀ (levels : List (List Digest)) (next : List (List Digest) → M β) (B : ℝ≥0∞),
      SigGolfCandidate.T3.Cost.LevelShape h (a - 1) levels →
      (∀ ls cache, SigGolfCandidate.T3.Cost.LevelShape h (a - 1 + n) ls →
        FreshG lay tree (fun x => 2 ≤ x ∧ x < 32 ∧ x < 2 ^ (h - (a - 1 + n))) cache → V secret z (next ls) cache ≤ B) →
      ∀ cache, FreshG lay tree (fun x => 2 ≤ x ∧ x < 32 ∧ x < 2 ^ (h - (a - 1))) cache →
        V secret z ((List.range' a n).foldlM (fun levels level => do
            let nodes ← ClaudeWCT.WCT9.lowerLevel lay tree h level (levels.getD (level - 1) [])
            pure (levels ++ [nodes])) levels >>= next) cache ≤
          ((List.range' a n).map (levFac fac h)).prod * B := by
  intro n
  induction n with
  | zero =>
      intro a _ _ levels next B hsh hnext cache hf
      simp only [List.range'_zero, List.foldlM_nil, pure_bind, List.map_nil, List.prod_nil, one_mul]
      exact hnext levels cache (by simpa using hsh) (by simpa using hf)
  | succ n ih =>
      intro a ha han levels next B hsh hnext cache hf
      have hlen : (levels.getD (a - 1) []).length = 2 ^ (h - (a - 1)) := hsh.2 (a - 1) le_rfl
      have hp : 2 ^ (h - (a - 1)) = 2 ^ (h - a) * 2 := by
        rw [show h - (a - 1) = h - a + 1 by omega, pow_succ]
      have hpa : 2 ^ (h - a) ≤ 64 := by
        calc 2 ^ (h - a) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 64 := by norm_num
      rw [List.range'_succ, List.foldlM_cons, List.map_cons, List.prod_cons]
      unfold ClaudeWCT.WCT9.lowerLevel
      rw [hlen, hp, Nat.mul_div_cancel _ (by norm_num)]
      simp only [bind_assoc, pure_bind]
      have hrest := ih (a + 1) (by omega) (by omega)
      refine le_trans (V_gnodes secret z hz lay tree fac hfac h1 h4 ht (2 ^ (h - a)) (levels.getD (a - 1) [])
        (List.range (2 ^ (h - a))) (fun x => 2 ≤ x ∧ x < 32 ∧ x < 2 ^ (h - (a - 1))) _
        (((List.range' (a + 1) n).map (levFac fac h)).prod * B)
        (fun x hx => ⟨hx.1, hx.2.1⟩) List.nodup_range
        (fun i hi => by rw [List.mem_range] at hi; omega)
        (fun i hi hb => by
          rw [List.mem_range] at hi
          have := lowerZeroBits_ground hb
          exact ⟨this.1, this.2, by omega⟩)
        (fun as c hl hc => ?_) cache hf) (le_of_eq ?_)
      · refine hrest (levels ++ [as]) next B
          (levelShape_appendL h a ha levels as hsh (by simpa using hl))
          (fun ls c' hs hc' => hnext ls c' (by rw [show a - 1 + (n + 1) = a + 1 - 1 + n by omega]; exact hs)
            (by rw [show a - 1 + (n + 1) = a + 1 - 1 + n by omega]; exact hc')) c
          (hc.mono (fun x hx => by
            rw [show a + 1 - 1 = a by omega] at hx
            refine ⟨⟨hx.1, hx.2.1, by omega⟩, fun i _ => by omega⟩))
      · simp only [levFac]; ring

open SigGolfCandidate.T3.Cost (CBound Bound LevelShape) in
/-- Leaf loop bound of a prepared lower tree. -/
theorem bound_treeLeaves (l : Layer) (t selected : Nat) :
    CBound (fun st : List Digest × List (List Digest) × List Digest => st.1.length = 2 ^ height l)
      (∑ leaf ∈ Finset.range (2 ^ height l), ClaudeWCT.WCT9.Cost.leafCostP l leaf)
      ((List.range (2 ^ height l)).foldlM
      (fun (state : List Digest × List (List Digest) × List Digest) leaf => do
        let ((root, prefixes), carry) ←
          if leaf = selected then SigGolfCandidate.Research.SharedForest.buildLeafPrefixes l t leaf state.2.2
          else do
            let ((root, _), carry) ← ClaudeWCT.WCT9.buildLeafPF l t leaf [] state.2.2
            pure ((root, []), carry)
        pure (state.1 ++ [root], if leaf = selected then prefixes else state.2.1, carry))
      ([], [], [])) := by
  refine (Bound.foldlM_range (2 ^ height l) _
    (fun i (state : List Digest × List (List Digest) × List Digest) => state.1.length = i)
    (ClaudeWCT.WCT9.Cost.leafCostP l) ([], [], []) rfl (fun leaf _ state hstate => ?_)).mono
      (fun _ h => h) (fun _ h => h)
  by_cases hs : leaf = selected
  · simp only [if_pos hs]
    refine (SigGolfCandidate.Research.SharedForest.bound_buildLeafPrefixes l t leaf state.2.2).bind' (l := 0)
      (fun result _ => .pure _ 0 (by simp [hstate])) (by omega)
  · simp only [if_neg hs]
    refine (ClaudeWCT.WCT9.Cost.bound_buildLeafPF l t leaf [] (SigGolfCandidate.T3.Cost.validDigits_nil l)
      state.2.2).bind' (l := 0) (fun result _ => ?_) (by omega)
    exact .pure _ 0 (by simp [hstate])

/-- **One prepared lower tree**: `V ≤ z^(leaf cost) · Π_levels levFac`, from a cache where its ground trials are
fresh. -/
theorem V_buildTreePrefixes (secret : BitVec 256) (z : ℝ≥0∞) (hz : 1 ≤ z) (l : Layer) (hl : l ≠ 0) (t selected : Nat)
    (ht : t < 2 ^ 32) (fac : Nat → ℝ≥0∞) (hfac : FacOK z l.val fac) (cache : RCache)
    (hfresh : FreshG l.val t (fun x => 2 ≤ x ∧ x < 32) cache) :
    V secret z (SigGolfCandidate.Research.SharedForest.buildTreePrefixes l t selected) cache ≤
      z ^ (∑ leaf ∈ Finset.range (2 ^ height l), ClaudeWCT.WCT9.Cost.leafCostP l leaf) *
        ((List.range' 1 (height l - 1)).map (levFac fac (height l))).prod := by
  have hl1 : 1 ≤ l.val := by have := l.isLt; fin_cases l <;> simp_all
  have hl4 : l.val < 4 := l.isLt
  have hh7 : height l ≤ 7 := by fin_cases l <;> simp_all [height]
  have hh6 : 6 ≤ height l := by fin_cases l <;> simp_all [height]
  unfold SigGolfCandidate.Research.SharedForest.buildTreePrefixes
  have hleaf := bound_treeLeaves l t selected
  refine le_trans (V_bind_le secret z _ _ cache _ (fun st hst => ?_)) (mul_le_mul' (V_of_bound hleaf secret z hz cache) le_rfl)
  have hlen := hleaf.post_of_roRun secret cache st hst
  have hf : FreshG l.val t (fun x => 2 ≤ x ∧ x < 32 ∧ x < 2 ^ (height l - (1 - 1))) st.2 := by
    intro x hx n a b
    rw [preserves secret _ _ (gav_treeLeaves secret _ l.val t x (gQ_gTrial (by omega) t x n a b)
      ⟨hl1, hl4, ht, hx.1, hx.2.1⟩ l t selected) cache st hst]
    exact hfresh x ⟨hx.1, hx.2.1⟩ n a b
  unfold ClaudeWCT.WCT9.buildLevelsBelow
  have h := V_glevels secret z hz l.val t (height l) fac hfac hl1 hl4 ht hh7 (height l - 1) 1 le_rfl (by omega)
    [st.1.1] (fun levels => pure (SigGolfCandidate.Research.SharedForest.PreparedLower.mk levels st.1.2.1)) 1
    ⟨rfl, fun j hj => by
      have : j = 0 := by omega
      subst j; simpa using hlen⟩ (fun ls c _ _ => by simp) st.2 hf
  simpa using h

/-- A whole prepared lower tree of another `(lay', tree')`. -/
theorem gav_buildTreePrefixes_other (secret : BitVec 256) (target : HashInput) (lay tree heap : Nat)
    (ht : GQ lay tree heap target) (hp : GP lay tree heap) (l : Layer) (hl : l ≠ 0) (t selected : Nat)
    (htr : t < 2 ^ 32) (hne : ¬ (l.val = lay ∧ t = tree)) :
    Avoids secret target (SigGolfCandidate.Research.SharedForest.buildTreePrefixes l t selected) := by
  have hl1 : 1 ≤ l.val := by have := l.isLt; fin_cases l <;> simp_all
  have hh7 : height l ≤ 7 := by fin_cases l <;> simp_all [height]
  unfold SigGolfCandidate.Research.SharedForest.buildTreePrefixes
  refine ClaudeWCT.W9.T3.LayerBudget.Envelopes.avoids_bind_support
    (gav_treeLeaves secret target lay tree heap ht hp l t selected) fun st hs => ?_
  have hlen := (bound_treeLeaves l t selected).post_of_support st hs
  exact avoids_bind (gav_buildLevelsBelow_other secret target lay tree heap ht hp l.val t (height l) hl1 l.isLt htr hh7
    _ (by rw [hlen]) hne) fun _ => avoids_pure _ _ _

/-- The ground trials of the three signing trees are fresh. -/
def PrepFresh (index : Nat) (cache : RCache) : Prop :=
  ∀ l : Layer, l ≠ 0 → FreshG l.val (route index l).2 (fun x => 2 ≤ x ∧ x < 32) cache

theorem route_tree_lt32 (index : Nat) (lay : Layer) (h : index < 2 ^ 31) : (route index lay).2 < 2 ^ 32 := by
  have : (route index lay).2 ≤ index := by unfold route; exact Nat.div_le_self _ _
  omega

theorem freshG_after_other (secret : BitVec 256) (index : Nat) (hidx : index < 2 ^ 31) (l l' : Layer) (hl : l ≠ 0)
    (hl' : l' ≠ 0) (hne : l' ≠ l) (cache : RCache)
    (hc : FreshG l'.val (route index l').2 (fun x => 2 ≤ x ∧ x < 32) cache) (selected : Nat)
    (r : SigGolfCandidate.Research.SharedForest.PreparedLower × RCache)
    (hr : r ∈ support (roRun secret (SigGolfCandidate.Research.SharedForest.buildTreePrefixes l (route index l).2
      selected) cache)) :
    FreshG l'.val (route index l').2 (fun x => 2 ≤ x ∧ x < 32) r.2 := by
  intro x hx n a b
  have hl1 : 1 ≤ l'.val := by have := l'.isLt; fin_cases l' <;> simp_all
  rw [preserves secret _ _ (gav_buildTreePrefixes_other secret _ l'.val (route index l').2 x
    (gQ_gTrial (by omega) _ x n a b) ⟨hl1, l'.isLt, route_tree_lt32 index l' hidx, hx.1, hx.2⟩ l hl _ selected
    (route_tree_lt32 index l hidx) (fun h => hne (Fin.ext h.1.symm))) cache r hr]
  exact hc x hx n a b

/-- **The prepared roots**: three lower trees, each `V`-bounded by its leaf cost and its level factors. -/
theorem V_prepareRoots (secret : BitVec 256) (z : ℝ≥0∞) (hz : 1 ≤ z) (index : Nat) (hidx : index < 2 ^ 31)
    (fac : Nat → Nat → ℝ≥0∞) (hfac : ∀ l : Layer, l ≠ 0 → FacOK z l.val (fac l.val)) (cache : RCache)
    (hfresh : PrepFresh index cache) :
    V secret z (SigGolfCandidate.Research.SharedForest.prepareRoots index) cache ≤
      (z ^ (∑ leaf ∈ Finset.range (2 ^ height 1), ClaudeWCT.WCT9.Cost.leafCostP 1 leaf) *
        ((List.range' 1 (height 1 - 1)).map (levFac (fac 1) (height 1))).prod) *
      ((z ^ (∑ leaf ∈ Finset.range (2 ^ height 2), ClaudeWCT.WCT9.Cost.leafCostP 2 leaf) *
        ((List.range' 1 (height 2 - 1)).map (levFac (fac 2) (height 2))).prod) *
      ((z ^ (∑ leaf ∈ Finset.range (2 ^ height 3), ClaudeWCT.WCT9.Cost.leafCostP 3 leaf) *
        ((List.range' 1 (height 3 - 1)).map (levFac (fac 3) (height 3))).prod) * 1)) := by
  unfold SigGolfCandidate.Research.SharedForest.prepareRoots
  refine le_trans (V_bind_le secret z _ _ cache _ (fun one h1 => ?_))
    (mul_le_mul' (V_buildTreePrefixes secret z hz 1 (by decide) _ _ (route_tree_lt32 index 1 hidx) _ (hfac 1 (by decide))
      cache (hfresh 1 (by decide))) le_rfl)
  refine le_trans (V_bind_le secret z _ _ one.2 _ (fun two h2 => ?_))
    (mul_le_mul' (V_buildTreePrefixes secret z hz 2 (by decide) _ _ (route_tree_lt32 index 2 hidx) _ (hfac 2 (by decide))
      one.2 (freshG_after_other secret index hidx 1 2 (by decide) (by decide) (by decide) cache
        (hfresh 2 (by decide)) _ one h1)) le_rfl)
  refine le_trans (V_bind_le secret z _ _ two.2 _ (fun three h3 => ?_))
    (mul_le_mul' (V_buildTreePrefixes secret z hz 3 (by decide) _ _ (route_tree_lt32 index 3 hidx) _ (hfac 3 (by decide))
      two.2 (freshG_after_other secret index hidx 2 3 (by decide) (by decide) (by decide) one.2
        (freshG_after_other secret index hidx 1 3 (by decide) (by decide) (by decide) cache
          (hfresh 3 (by decide)) _ one h1) _ two h2)) le_rfl)
  simp

/-! ## U16b sign factors -/

open ClaudeWCT.Numerics.CanonicalCompression (scale zNum zDen) in
/-- Ground node factor `m_b` (`b = 1, 2, 3`). -/
noncomputable def mG (b : Nat) : ℝ≥0∞ := ENNReal.ofReal ((ClaudeWCT.Numerics.TopZero.groundM b : ℝ) / scale)

/-- Per-heap sign factor of the lower tree of layer `lay`: `z` off the ground, `m_b` on it. -/
noncomputable def facS (lay heap : Nat) : ℝ≥0∞ :=
  if ClaudeWCT.WCT9.lowerZeroBits lay heap = 0 then SigGolfCandidate.T3.Budgets.signingZ
  else mG (ClaudeWCT.WCT9.lowerZeroBits lay heap)

open ClaudeWCT.Numerics.CanonicalCompression (scale zNum zDen) in
theorem signingZ_toReal_le : SigGolfCandidate.T3.Budgets.signingZ.toReal ≤ (zNum : ℝ) / zDen := by
  have hz := ENNReal.toReal_mono (by unfold zDen; finiteness) ClaudeWCT.W9.T3.CanonicalSearch.signing_z_ratio
  rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hz

theorem signingZ_ne_top : SigGolfCandidate.T3.Budgets.signingZ ≠ ⊤ := by
  unfold SigGolfCandidate.T3.Budgets.signingZ SigGolfCandidate.Budget.zOf; finiteness

theorem inv_two_pow_eq' (h : Nat) : ((2 : ℝ≥0∞) ^ h)⁻¹ = ENNReal.ofReal (1 / 2 ^ h) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, one_div]

open ClaudeWCT.Numerics.CanonicalCompression (scale zNum zDen) in
theorem facS_ok (lay : Nat) : FacOK SigGolfCandidate.T3.Budgets.signingZ lay (facS lay) := by
  intro heap
  refine ⟨fun hb => by unfold facS; rw [if_pos hb], fun hb => ?_⟩
  unfold facS
  rw [if_neg hb]
  have hb3 := lowerZeroBits_le3 lay heap
  generalize ClaudeWCT.WCT9.lowerZeroBits lay heap = b at hb hb3 ⊢
  set zr := SigGolfCandidate.T3.Budgets.signingZ.toReal with hzr
  have hz0 : 0 ≤ zr := ENNReal.toReal_nonneg
  have hzE : SigGolfCandidate.T3.Budgets.signingZ = ENNReal.ofReal zr := (ENNReal.ofReal_toReal signingZ_ne_top).symm
  have hk := ClaudeWCT.Numerics.TopZero.groundM_step b (by omega) (by omega) zr signingZ_toReal_le
  have hq0 : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  have hq1 : (1 : ℝ) / 2 ^ b ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hm0 : (0 : ℝ) ≤ (ClaudeWCT.Numerics.TopZero.groundM b : ℝ) / scale := by positivity
  unfold mG
  rw [hzE, inv_two_pow_eq']
  refine ⟨?_, ENNReal.ofReal_le_ofReal hk.2⟩
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add hq0 (by nlinarith), ← ENNReal.ofReal_mul hz0]
  exact ENNReal.ofReal_le_ofReal hk.1

theorem levFac_const (fac : Nat → ℝ≥0∞) (h a : Nat) (c : ℝ≥0∞) (hc : ∀ i < 2 ^ (h - a), fac (2 ^ (h - a) + i) = c) :
    levFac fac h a = c ^ (2 ^ (h - a)) := by
  unfold levFac
  rw [List.map_congr_left (fun i hi => hc i (List.mem_range.mp hi)), List.map_const', List.prod_replicate,
    List.length_range]

theorem lzb_eq (lay heap : Nat) : ClaudeWCT.WCT9.lowerZeroBits lay heap =
    if lay = 0 ∨ heap < 2 ∨ 32 ≤ heap then 0 else if 16 ≤ heap then 1 else if 8 ≤ heap then 2
    else if 4 ≤ heap then 3 else 4 := rfl

theorem facS_of (lay heap k : Nat) (hk : ClaudeWCT.WCT9.lowerZeroBits lay heap = k) :
    facS lay heap = if k = 0 then SigGolfCandidate.T3.Budgets.signingZ else mG k := by
  unfold facS; rw [hk]

theorem levFac_of (lay h a k : Nat) (hk : ∀ i < 2 ^ (h - a), ClaudeWCT.WCT9.lowerZeroBits lay (2 ^ (h - a) + i) = k) :
    levFac (facS lay) h a = (if k = 0 then SigGolfCandidate.T3.Budgets.signingZ else mG k) ^ (2 ^ (h - a)) :=
  levFac_const _ h a _ (fun i hi => facS_of lay _ k (hk i hi))

theorem levFac_one :
    ((List.range' 1 (height 1 - 1)).map (levFac (facS 1) (height 1))).prod =
      SigGolfCandidate.T3.Budgets.signingZ ^ 96 * (mG 1 ^ 16 * mG 2 ^ 8 * mG 3 ^ 4 * mG 4 ^ 2) := by
  have hh : height (1 : Layer) = 7 := rfl
  rw [hh, show 7 - 1 = 6 from rfl]
  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  rw [levFac_of 1 7 1 0 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
    levFac_of 1 7 2 0 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
    levFac_of 1 7 3 1 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
    levFac_of 1 7 4 2 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
    levFac_of 1 7 5 3 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
    levFac_of 1 7 6 4 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl)]
  norm_num
  ring

theorem levFac_23 (lay : Nat) (hl : lay = 2 ∨ lay = 3) :
    ((List.range' 1 5).map (levFac (facS lay) 6)).prod =
      SigGolfCandidate.T3.Budgets.signingZ ^ 32 * (mG 1 ^ 16 * mG 2 ^ 8 * mG 3 ^ 4 * mG 4 ^ 2) := by
  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  rw [levFac_of lay 6 1 0 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; rcases hl with rfl | rfl <;> interval_cases i <;> rfl),
    levFac_of lay 6 2 1 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; rcases hl with rfl | rfl <;> interval_cases i <;> rfl),
    levFac_of lay 6 3 2 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; rcases hl with rfl | rfl <;> interval_cases i <;> rfl),
    levFac_of lay 6 4 3 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; rcases hl with rfl | rfl <;> interval_cases i <;> rfl),
    levFac_of lay 6 5 4 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; rcases hl with rfl | rfl <;> interval_cases i <;> rfl)]
  norm_num
  ring

theorem levFac_two :
    ((List.range' 1 (height 2 - 1)).map (levFac (facS 2) (height 2))).prod =
      SigGolfCandidate.T3.Budgets.signingZ ^ 32 * (mG 1 ^ 16 * mG 2 ^ 8 * mG 3 ^ 4 * mG 4 ^ 2) := levFac_23 2 (Or.inl rfl)

theorem levFac_three :
    ((List.range' 1 (height 3 - 1)).map (levFac (facS 3) (height 3))).prod =
      SigGolfCandidate.T3.Budgets.signingZ ^ 32 * (mG 1 ^ 16 * mG 2 ^ 8 * mG 3 ^ 4 * mG 4 ^ 2) := levFac_23 3 (Or.inr rfl)

theorem leafSum_one : ∑ leaf ∈ Finset.range (2 ^ height 1), ClaudeWCT.WCT9.Cost.leafCostP 1 leaf = 40272 := by
  rw [Finset.sum_congr rfl (fun leaf _ => ClaudeWCT.WCT9.Cost.leafCostP_lower (by decide) leaf)]
  decide

theorem leafSum_two : ∑ leaf ∈ Finset.range (2 ^ height 2), ClaudeWCT.WCT9.Cost.leafCostP 2 leaf = 20136 := by
  rw [Finset.sum_congr rfl (fun leaf _ => ClaudeWCT.WCT9.Cost.leafCostP_lower (by decide) leaf)]
  decide

theorem leafSum_three : ∑ leaf ∈ Finset.range (2 ^ height 3), ClaudeWCT.WCT9.Cost.leafCostP 3 leaf = 20136 := by
  rw [Finset.sum_congr rfl (fun leaf _ => ClaudeWCT.WCT9.Cost.leafCostP_lower (by decide) leaf)]
  decide

/-- The 90 ground node factors of the three signing trees (N7g B widths (4,3,2,1) × 3): 48 with `b = 1`, 24 with
`b = 2`, 12 with `b = 3`, 6 with `b = 4` (with `ftsE`: 64/80/12/6). -/
noncomputable def groundE : ℝ≥0∞ := mG 1 ^ 48 * mG 2 ^ 24 * mG 3 ^ 12 * mG 4 ^ 6

/-- **E11 prepared-roots moment**: `V prepareRoots ≤ z^80704 · Π m_b` (80704 = 80821 − 90). -/
theorem V_prepareRoots_U16 (secret : BitVec 256) (index : Nat) (hidx : index < 2 ^ 31) (cache : RCache)
    (hfresh : PrepFresh index cache) :
    V secret SigGolfCandidate.T3.Budgets.signingZ (SigGolfCandidate.Research.SharedForest.prepareRoots index) cache ≤
      SigGolfCandidate.T3.Budgets.signingZ ^ 80704 * groundE := by
  refine (V_prepareRoots secret _ (SigGolfCandidate.Budget.one_le_zOf _) index hidx facS
    (fun l _ => facS_ok l.val) cache hfresh).trans ?_
  rw [levFac_one, levFac_two, levFac_three, leafSum_one, leafSum_two, leafSum_three]
  apply le_of_eq
  unfold groundE
  ring

/-- E8: the 72 FTS ground node factors (P1: 16 with `b = 1` on coordinates 0, 1; 56 with `b = 2`); Y5: and the 64
heap-16..31 nodes of coordinates 0..3 (`b = 1`). -/
noncomputable def ftsE : ℝ≥0∞ := mG 1 ^ 80 * mG 2 ^ 56

theorem facFH_ok (b : Nat) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.FacFH SigGolfCandidate.T3.Budgets.signingZ b (mG b) := by
  unfold ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.FacFH
  set zr := SigGolfCandidate.T3.Budgets.signingZ.toReal with hzr
  have hz0 : 0 ≤ zr := ENNReal.toReal_nonneg
  have hzE : SigGolfCandidate.T3.Budgets.signingZ = ENNReal.ofReal zr := (ENNReal.ofReal_toReal signingZ_ne_top).symm
  have hk := ClaudeWCT.Numerics.TopZero.groundM_step b hb1 (by omega) zr signingZ_toReal_le
  have hq0 : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  have hq1 : (1 : ℝ) / 2 ^ b ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hm0 : (0 : ℝ) ≤ (ClaudeWCT.Numerics.TopZero.groundM b : ℝ) / ClaudeWCT.Numerics.CanonicalCompression.scale := by
    positivity
  unfold mG
  rw [hzE, inv_two_pow_eq']
  refine ⟨?_, ENNReal.ofReal_le_ofReal hk.2⟩
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add hq0 (by nlinarith), ← ENNReal.ofReal_mul hz0]
  exact ENNReal.ofReal_le_ofReal hk.1

theorem facF_ok (c : Nat) :
    ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.FacF SigGolfCandidate.T3.Budgets.signingZ c
      (mG (ClaudeWCT.WCT9.ftsZeroBits c 8)) := by
  have hb1 : 1 ≤ ClaudeWCT.WCT9.ftsZeroBits c 8 := by
    unfold ClaudeWCT.WCT9.ftsZeroBits; rw [if_pos (by decide)]; split <;> omega
  have hb3 : ClaudeWCT.WCT9.ftsZeroBits c 8 ≤ 3 := by
    unfold ClaudeWCT.WCT9.ftsZeroBits; split_ifs <;> omega
  exact facFH_ok _ hb1 hb3

/-- Y5: the level-4 factors, `m_1` on coordinates 0..3 and `z` (plain) on 4..8. -/
theorem facG_ok (c : Nat) :
    ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.FacG SigGolfCandidate.T3.Budgets.signingZ c
      (if c < 4 then mG 1 else SigGolfCandidate.T3.Budgets.signingZ) := by
  unfold ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.FacG
  split
  · rename_i hc
    have h1 : ClaudeWCT.WCT9.ftsZeroBits c 16 = 1 := by
      unfold ClaudeWCT.WCT9.ftsZeroBits; split_ifs <;> omega
    exact ⟨fun _ => h1 ▸ facFH_ok 1 le_rfl (by norm_num), (facFH_ok 1 le_rfl (by norm_num)).2⟩
  · rename_i hc
    exact ⟨fun h => absurd h hc, le_rfl⟩

/-- **E8 forest moment**: `V buildForest ≤ z^31131 · ftsE` (31131 = 31267 − 72 − 64), its ground trials fresh. -/
theorem V_buildForest_U16 (secret : BitVec 256) (index : Nat) (hidx : index < 2 ^ 31)
    (selected : SigGolfCandidate.Research.SharedForest.ForestSelection)
    (words : SigGolfCandidate.Research.SharedForest.ForestWords) (cache : RCache)
    (hf : ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.AllFFresh cache) :
    V secret SigGolfCandidate.T3.Budgets.signingZ
      (SigGolfCandidate.Research.SharedForest.buildForest index selected words) cache ≤
      SigGolfCandidate.T3.Budgets.signingZ ^ 31131 * ftsE := by
  refine (ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.V_buildForest secret _ (SigGolfCandidate.Budget.one_le_zOf _)
    index hidx selected words (fun c => mG (ClaudeWCT.WCT9.ftsZeroBits c 8))
    (fun c => if c < 4 then mG 1 else SigGolfCandidate.T3.Budgets.signingZ) (fun c _ => facF_ok c)
    (fun c _ => facG_ok c) cache
    (ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.freshF_of_all hidx hf)).trans
    (le_of_eq ((ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.forestCB_eq _
      (fun c => mG (ClaudeWCT.WCT9.ftsZeroBits c 8))
      (fun c => if c < 4 then mG 1 else SigGolfCandidate.T3.Budgets.signingZ)).trans ?_))
  unfold ftsE
  simp only [ClaudeWCT.WCT9.ftsZeroBits, show (8 ≤ 8 ∧ 8 < 16) from ⟨le_rfl, by decide⟩, if_true]
  norm_num
  ring

/-- Every ground trial (any lower tree with a 32-bit index) is fresh. -/
def AllGFresh (cache : RCache) : Prop :=
  ∀ lay tree heap, GP lay tree heap → ∀ n l r, cache (gTrial lay tree heap n l r) = none

@[simp] theorem allGFresh_empty : AllGFresh ∅ := fun _ _ _ _ _ _ _ => rfl

theorem preserves_allG {α : Type} (secret : BitVec 256) (program : M α)
    (h : ∀ target lay tree heap, GQ lay tree heap target → GP lay tree heap → Avoids secret target program)
    (cache : RCache) (hc : AllGFresh cache) (result : α × RCache)
    (hr : result ∈ support (roRun secret program cache)) : AllGFresh result.2 := by
  intro lay tree heap hp n l r
  rw [preserves secret _ program (h _ lay tree heap (gQ_gTrial (by have := hp.l1; omega) tree heap n l r) hp)
    cache result hr]
  exact hc lay tree heap hp n l r

theorem prepFresh_of_all (index : Nat) (hidx : index < 2 ^ 31) (cache : RCache) (hc : AllGFresh cache) :
    PrepFresh index cache := by
  intro l hl x hx n a b
  have hl1 : 1 ≤ l.val := by have := l.isLt; fin_cases l <;> simp_all
  exact hc l.val _ x ⟨hl1, l.isLt, route_tree_lt32 index l hidx, hx.1, hx.2⟩ n a b

theorem keygen_allGFresh (secret : BitVec 256) (result : (Digest × Cache) × RCache)
    (hr : result ∈ support (roRun secret SigGolfCandidate.T3.keygen ∅)) : AllGFresh result.2 :=
  preserves_allG secret SigGolfCandidate.T3.keygen (fun target lay tree heap ht hp => gav_keygen secret target lay tree heap ht hp)
    ∅ allGFresh_empty result hr

theorem privateMac_allGFresh (secret : BitVec 256) (region : Region) (cache : RCache) (hc : AllGFresh cache)
    (result : _ × RCache) (hr : result ∈ support (roRun secret (privateMac region) cache)) : AllGFresh result.2 :=
  preserves_allG secret _ (fun target lay tree heap ht hp => gav_privateMac secret target lay tree heap ht hp region)
    cache hc result hr

theorem privateNonce_allGFresh (secret : BitVec 256) (message : Message) (cache : RCache) (hc : AllGFresh cache)
    (result : _ × RCache) (hr : result ∈ support (roRun secret (privateNonce message) cache)) : AllGFresh result.2 :=
  preserves_allG secret _ (fun target lay tree heap ht hp => gav_privateNonce secret target lay tree heap ht hp message)
    cache hc result hr

theorem digestSearch_allGFresh (secret : BitVec 256) (rho : Digest) (message : Message) (counter fuel : Nat)
    (cache : RCache) (hc : AllGFresh cache) (result : _ × RCache)
    (hr : result ∈ support (roRun secret
      (SigGolfCandidate.Research.SharedForest.sharedDigestSearch rho message counter fuel) cache)) :
    AllGFresh result.2 :=
  preserves_allG secret _ (fun target lay tree heap ht hp =>
    gav_digestSearch secret target lay tree heap ht hp rho message fuel counter) cache hc result hr

theorem buildForest_allGFresh (secret : BitVec 256) (index : Nat)
    (selected : SigGolfCandidate.Research.SharedForest.ForestSelection)
    (words : SigGolfCandidate.Research.SharedForest.ForestWords) (cache : RCache) (hc : AllGFresh cache)
    (result : _ × RCache) (hr : result ∈ support (roRun secret
      (SigGolfCandidate.Research.SharedForest.buildForest index selected words) cache)) : AllGFresh result.2 :=
  preserves_allG secret _ (fun target lay tree heap ht hp =>
    gav_buildForest secret target lay tree heap ht hp index selected words) cache hc result hr

/-! ## U16b lower cap exhaustion (completeness) -/

open ClaudeWCT.W9.T3.TopMoment (Ev Ev_bind Ev_pure Ev_le_of_support Ev_publicQuery_fresh Ev_mono Ev_le_one) in
/-- Value-weighted lower nonce-search bound, fuel-indexed (copy of `Ev_topNonceSearch_fuel`). -/
theorem Ev_lowerNonceSearch_fuel {β : Type} (secret : BitVec 256) (lay tree heap : Nat) (left right : Digest)
    (next : Nat × Digest → M β) (F : β × RCache → ℝ≥0∞) (G : RCache → Prop) (w : Digest → ℝ≥0∞) (b : Nat → ℝ≥0∞)
    (hG : ∀ cache, G cache → ∀ k answer, G (cache.cacheQuery (gTrial lay tree heap k left right) answer))
    (hnext : ∀ cache, G cache → ∀ k answer,
      Ev secret (next (k, gVal lay heap answer)) (cache.cacheQuery (gTrial lay tree heap k left right) answer) F ≤
        w (gVal lay heap answer))
    (hstep : ∀ k, expectedValue ($ᵗ HashOutput : ProbComp HashOutput)
      (fun answer => if ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap answer) then w (gVal lay heap answer)
        else b k) ≤ b (k + 1))
    (htail : expectedValue ($ᵗ HashOutput : ProbComp HashOutput) (fun answer => w (gVal lay heap answer)) ≤ b 0) :
    ∀ fuel n, n + fuel < 2 ^ 64 → ∀ cache, G cache →
      (∀ k, n ≤ k → k ≤ n + fuel → cache (gTrial lay tree heap k left right) = none) →
      Ev secret (ClaudeWCT.WCT9.lowerNonceSearch lay tree heap left right fuel n >>= next) cache F ≤ b fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro n hn cache hg hfresh
      rw [lowerNonceSearch_zero_bind, Ev_publicQuery_fresh _ _ _ (hfresh n le_rfl (by omega))]
      exact (expectedValue_mono _ fun answer => hnext cache hg n answer).trans htail
  | succ fuel ih =>
      intro n hn cache hg hfresh
      rw [lowerNonceSearch_succ_bind, Ev_publicQuery_fresh _ _ _ (hfresh n le_rfl (by omega))]
      refine le_trans (expectedValue_mono _ fun answer => ?_) (hstep fuel)
      split
      · exact hnext cache hg n answer
      · apply ih (n + 1) (by omega) _ (hG cache hg n answer)
        intro k hk1 hk2
        have hne : gTrial lay tree heap k left right ≠ gTrial lay tree heap n left right := by
          intro he
          have := gTrial_injective lay tree heap left right (by omega) (by omega) he
          omega
        exact (QueryCache.cacheQuery_of_ne (cache := cache) answer hne).trans (hfresh k (by omega) (by omega))

/-- Probability that one ground search with `b` zero bits exhausts its cap `128 · 2^b`. -/
noncomputable def capFailG (b : Nat) : ℝ≥0∞ := (1 - ((2 : ℝ≥0∞) ^ b)⁻¹) ^ (128 * 2 ^ b)

/-- Per-heap cap failure (0 off the ground). -/
noncomputable def capFailH (lay heap : Nat) : ℝ≥0∞ :=
  if ClaudeWCT.WCT9.lowerZeroBits lay heap = 0 then 0 else capFailG (ClaudeWCT.WCT9.lowerZeroBits lay heap)

theorem lowerZeroOk_of_zero {lay heap : Nat} (hb : ClaudeWCT.WCT9.lowerZeroBits lay heap = 0) (v : Digest) :
    ClaudeWCT.WCT9.lowerZeroOk lay heap v = true := by
  unfold ClaudeWCT.WCT9.lowerZeroOk
  rw [hb]
  have := v.isLt
  simp only [Nat.sub_zero, beq_iff_eq]
  exact Nat.div_eq_of_lt this

open ClaudeWCT.W9.T3.TopMoment (Ev Ev_bind Ev_pure Ev_le_of_support Ev_publicQuery_fresh Ev_mono Ev_le_one
  capFail_step capFail_tail) in
/-- **One lower node**: if every continuation after a node passing its zero test is bounded by `B` (and `F ≤ 1`),
the node plus continuation is bounded by `B + capFailH`. -/
theorem E_gnode {β : Type} (secret : BitVec 256) (lay tree heap : Nat) (h1 : 1 ≤ lay) (h4 : lay < 4)
    (ht : tree < 2 ^ 32) (hh : heap < 128) (left right : Digest) (next : Digest → M β) (F : β × RCache → ℝ≥0∞)
    (hF : ∀ r, F r ≤ 1) (S : Nat → Prop) (hS : ∀ x, S x → 2 ≤ x ∧ x < 32) (B : ℝ≥0∞)
    (hnext : ∀ v cache, ClaudeWCT.WCT9.lowerZeroOk lay heap v = true →
      FreshG lay tree (fun x => S x ∧ x ≠ heap) cache → Ev secret (next v) cache F ≤ B)
    (cache : RCache) (hfresh : FreshG lay tree S cache)
    (hheap : ClaudeWCT.WCT9.lowerZeroBits lay heap ≠ 0 → S heap) :
    Ev secret ((Prod.snd <$> ClaudeWCT.WCT9.lowerNodeAt lay tree heap left right) >>= next) cache F ≤
      B + capFailH lay heap := by
  have hpres : ∀ (c : RCache) k ans, FreshG lay tree (fun x => S x ∧ x ≠ heap) c →
      FreshG lay tree (fun x => S x ∧ x ≠ heap) (c.cacheQuery (gTrial lay tree heap k left right) ans) := by
    intro c k ans hc x hx n l r
    have hx' := hS x hx.1
    exact (QueryCache.cacheQuery_of_ne (cache := c) ans
      (gTrial_ne_heap n k l r left right h1 h4 ht (by omega) hh hx.2)).trans (hc x hx n l r)
  by_cases hb : ClaudeWCT.WCT9.lowerZeroBits lay heap = 0
  · rw [ClaudeWCT.WCT9.lowerNodeAt_of_zero hb, Functor.map_map]
    simp only [id_map']
    rw [Ev_bind]
    refine Ev_le_of_support secret _ cache (fun r hr => le_trans (hnext _ _ (lowerZeroOk_of_zero hb _) ?_)
      (le_add_right le_rfl))
    intro x hx n l rr
    have hx' := hS x hx.1
    have hT : ClaudeWCT.WCT9.merkleTweak lay tree heap ≠ ClaudeWCT.WCT9.lowerTweak lay tree x := by
      rw [ClaudeWCT.WCT9.merkleTweak_lower (by omega)]
      exact lowerTweak_ne_ground ⟨h1, h4, ht, hx'.1, hx'.2⟩ h1 h4 ht hh (fun h' => hx.2 h'.2.2.symm)
    have hav : Avoids secret (gTrial lay tree x n l rr) (ClaudeWCT.WCT9.lowerNodeHash lay tree heap left right) := by
      unfold ClaudeWCT.WCT9.lowerNodeHash ClaudeWCT.WCT9.lowerHash
      exact gav_halfHash_of_ne secret _ _ _
        (gq_ne (merkleNodeInput_header ..) hT (gQ_gTrial (by omega) tree x n l rr))
    rw [preserves secret _ _ hav cache r hr]
    exact hfresh x hx.1 n l rr
  · rw [bind_map_left]
    unfold ClaudeWCT.WCT9.lowerNodeAt
    rw [if_neg hb]
    have hcap : ClaudeWCT.WCT9.lowerNonceCap lay heap - 1 < 2 ^ 64 := by
      have := lowerNonceCap_le' lay heap
      omega
    have hcap1 : ClaudeWCT.WCT9.lowerNonceCap lay heap - 1 + 1 = 128 * 2 ^ ClaudeWCT.WCT9.lowerZeroBits lay heap := by
      unfold ClaudeWCT.WCT9.lowerNonceCap; have : 0 < 2 ^ ClaudeWCT.WCT9.lowerZeroBits lay heap := by positivity
      omega
    set p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ ClaudeWCT.WCT9.lowerZeroBits lay heap)⁻¹ with hpdef
    have hp1 : p ≤ 1 := by
      rw [hpdef, ← prob_gAccept lay heap]; exact probEvent_le_one
    have hres := Ev_lowerNonceSearch_fuel secret lay tree heap left right (fun x : Nat × Digest => next x.2) F
      (FreshG lay tree (fun x => S x ∧ x ≠ heap))
      (fun v => if ClaudeWCT.WCT9.lowerZeroOk lay heap v then B else 1)
      (fun k => B + (1 - p) ^ (k + 1)) (fun c hc k a => hpres c k a hc) ?_ ?_ ?_
      (ClaudeWCT.WCT9.lowerNonceCap lay heap - 1) 0 (by omega) cache
      (hfresh.mono (fun x hx => hx.1)) (fun k _ _ => hfresh heap (hheap hb) k left right)
    · refine hres.trans (le_of_eq ?_)
      unfold capFailH capFailG
      rw [if_neg hb, hcap1]
    · intro σ hσ k ans
      dsimp only
      split
      · rename_i hok
        exact hnext _ _ hok (hpres σ k ans hσ)
      · exact Ev_le_one secret _ _ F hF
    · intro k
      have he : (fun answer => if ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap answer) = true then
          (if ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap answer) = true then B else 1)
          else B + (1 - p) ^ (k + 1)) =
          fun a => if ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap a) = true then B else B + (1 - p) ^ (k + 1) := by
        funext a; split <;> simp_all
      rw [he, ClaudeWCT.W9.T3.TopMoment.expectedValue_uniform_ite'
        (fun a => ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap a) = true), prob_gAccept]
      exact capFail_step p B hp1 k
    · have he : (fun answer => if ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap answer) = true then B
          else (1 : ℝ≥0∞)) = fun a => if ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap a) = true then B else 1 := rfl
      rw [he, ClaudeWCT.W9.T3.TopMoment.expectedValue_uniform_ite'
        (fun a => ClaudeWCT.WCT9.lowerZeroOk lay heap (gVal lay heap a) = true), prob_gAccept]
      exact capFail_tail p B hp1

/-- The zero bits of a level are those of its first heap (`2^k ≤ heap < 2^(k+1)`, `k ≤ 6`). -/
theorem lzb_level (lay k i : Nat) (hk : k ≤ 6) (hi : i < 2 ^ k) :
    ClaudeWCT.WCT9.lowerZeroBits lay (2 ^ k + i) = ClaudeWCT.WCT9.lowerZeroBits lay (2 ^ k) := by
  rw [lzb_eq, lzb_eq]
  interval_cases k <;> simp only [Nat.reducePow] at hi ⊢ <;> split_ifs <;> omega

/-- Zero test of a value at lower level `j` of a tree of height `h`. -/
def LevelOK (lay h j : Nat) (v : Digest) : Prop :=
  v.toNat / 2 ^ (128 - ClaudeWCT.WCT9.lowerZeroBits lay (2 ^ (h - j))) = 0

/-- The values of levels `0..k` pass their zero tests. -/
def OKUpToG (lay h k : Nat) (levels : List (List Digest)) : Prop :=
  ∀ j, j ≤ k → ∀ v ∈ levels.getD j [], LevelOK lay h j v

theorem levelOK_of_ok {lay h a i : Nat} (hk : h - a ≤ 6) (hi : i < 2 ^ (h - a)) {v : Digest}
    (hv : ClaudeWCT.WCT9.lowerZeroOk lay (2 ^ (h - a) + i) v = true) : LevelOK lay h a v := by
  unfold LevelOK
  unfold ClaudeWCT.WCT9.lowerZeroOk at hv
  rw [lzb_level lay _ i hk hi] at hv
  simpa using hv

theorem levelOK_zero (lay h : Nat) (hh : 5 ≤ h) (v : Digest) : LevelOK lay h 0 v := by
  unfold LevelOK
  rw [Nat.sub_zero, ClaudeWCT.WCT9.lowerZeroBits_of_ge32 lay (by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh)]
  exact Nat.div_eq_of_lt v.isLt

open ClaudeWCT.W9.T3.TopMoment (Ev Ev_bind Ev_pure Ev_le_of_support) in
/-- **The nodes of one level**: `B + Σ capFailH`. -/
theorem E_gnodes {β : Type} (secret : BitVec 256) (lay tree : Nat) (h1 : 1 ≤ lay) (h4 : lay < 4)
    (ht : tree < 2 ^ 32) (base : Nat) (nodes : List Digest) (F : β × RCache → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) :
    ∀ (l : List Nat) (S : Nat → Prop) (next : List Digest → M β) (B : ℝ≥0∞),
      (∀ x, S x → 2 ≤ x ∧ x < 32) → l.Nodup → (∀ i ∈ l, base + i < 128) →
      (∀ i ∈ l, ClaudeWCT.WCT9.lowerZeroBits lay (base + i) ≠ 0 → S (base + i)) →
      (∀ as cache, as.length = l.length →
        (∀ k, k < l.length → ClaudeWCT.WCT9.lowerZeroOk lay (base + l.getD k 0) (as.getD k 0) = true) →
        FreshG lay tree (fun x => S x ∧ ∀ i ∈ l, x ≠ base + i) cache → Ev secret (next as) cache F ≤ B) →
      ∀ cache, FreshG lay tree S cache →
        Ev secret ((l.mapM fun i => ClaudeWCT.WCT9.lowerNodeG lay tree (base + i) (nodes.getD (2 * i) 0)
          (nodes.getD (2 * i + 1) 0)) >>= next) cache F ≤ B + (l.map fun i => capFailH lay (base + i)).sum := by
  intro l
  induction l with
  | nil =>
      intro S next B _ _ _ _ hnext cache hfresh
      simp only [List.mapM_nil, pure_bind, List.map_nil, List.sum_nil, add_zero]
      exact hnext [] cache rfl (fun k hk => by simp at hk) (hfresh.mono (fun x hx => hx.1))
  | cons i l ih =>
      intro S next B hS hnd h128 hin hnext cache hfresh
      rw [List.mapM_cons]
      simp only [bind_assoc, pure_bind]
      have hrest := ih (fun x => S x ∧ x ≠ base + i)
      unfold ClaudeWCT.WCT9.lowerNodeG
      refine le_trans (E_gnode secret lay tree (base + i) h1 h4 ht (h128 i (List.mem_cons_self ..)) _ _ _ F hF S hS
        (B + (l.map fun i => capFailH lay (base + i)).sum) (fun v cache' hok hc => ?_) cache hfresh
        (hin i (List.mem_cons_self ..))) (le_of_eq ?_)
      · refine hrest (fun as => next (v :: as)) B (fun x hx => hS x hx.1) (List.nodup_cons.mp hnd).2
          (fun j hj => h128 j (List.mem_cons_of_mem _ hj))
          (fun j hj hb => ⟨hin j (List.mem_cons_of_mem _ hj) hb, fun he => (List.nodup_cons.mp hnd).1 (by
            have : j = i := by omega
            exact this ▸ hj)⟩) (fun as c' hlen hoks hc' => ?_) cache' hc
        apply hnext (v :: as) c' (by simp [hlen])
        · intro k hk
          cases k with
          | zero => simpa using hok
          | succ k => simpa using hoks k (by simp at hk; omega)
        · exact hc'.mono (fun x hx => ⟨⟨hx.1, hx.2 i (List.mem_cons_self ..)⟩,
            fun j hj => hx.2 j (List.mem_cons_of_mem _ hj)⟩)
      · rw [List.map_cons, List.sum_cons]; ring

theorem okUpToG_append (lay h a : Nat) (ha : 1 ≤ a) (levels : List (List Digest)) (as : List Digest)
    (hlen : levels.length = a) (hok : OKUpToG lay h (a - 1) levels) (has : ∀ v ∈ as, LevelOK lay h a v) :
    OKUpToG lay h a (levels ++ [as]) := by
  intro j hj v hv
  by_cases hold : j ≤ a - 1
  · rw [List.getD_append levels [as] [] j (by omega)] at hv
    exact hok j hold v hv
  · have he : j = a := by omega
    subst j
    rw [List.getD_append_right levels [as] [] a (by omega)] at hv
    simp only [hlen, Nat.sub_self, List.getD_cons_zero] at hv
    exact has v hv

/-- Per-level cap failure. -/
noncomputable def levCap (lay h a : Nat) : ℝ≥0∞ :=
  ((List.range (2 ^ (h - a))).map fun i => capFailH lay (2 ^ (h - a) + i)).sum

theorem mem_getD_of_lt {as : List Digest} {v : Digest} (hv : v ∈ as) : ∃ k, k < as.length ∧ as.getD k 0 = v := by
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hv
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk, he]⟩

open ClaudeWCT.W9.T3.TopMoment (Ev Ev_bind Ev_pure Ev_le_of_support) in
/-- **Levels `a .. a+n-1` of a lower tree** (additive cap-failure version of `V_glevels`). -/
theorem E_glevels {β : Type} (secret : BitVec 256) (lay tree h : Nat) (h1 : 1 ≤ lay) (h4 : lay < 4)
    (ht : tree < 2 ^ 32) (h7 : h ≤ 7) (F : β × RCache → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) :
    ∀ n a, 1 ≤ a → a + n ≤ h → ∀ (levels : List (List Digest)) (next : List (List Digest) → M β) (B : ℝ≥0∞),
      SigGolfCandidate.T3.Cost.LevelShape h (a - 1) levels → OKUpToG lay h (a - 1) levels →
      (∀ ls cache, SigGolfCandidate.T3.Cost.LevelShape h (a - 1 + n) ls → OKUpToG lay h (a - 1 + n) ls →
        FreshG lay tree (fun x => 2 ≤ x ∧ x < 32 ∧ x < 2 ^ (h - (a - 1 + n))) cache → Ev secret (next ls) cache F ≤ B) →
      ∀ cache, FreshG lay tree (fun x => 2 ≤ x ∧ x < 32 ∧ x < 2 ^ (h - (a - 1))) cache →
        Ev secret ((List.range' a n).foldlM (fun levels level => do
            let nodes ← ClaudeWCT.WCT9.lowerLevel lay tree h level (levels.getD (level - 1) [])
            pure (levels ++ [nodes])) levels >>= next) cache F ≤
          B + ((List.range' a n).map (levCap lay h)).sum := by
  intro n
  induction n with
  | zero =>
      intro a _ _ levels next B hsh hok hnext cache hf
      simp only [List.range'_zero, List.foldlM_nil, pure_bind, List.map_nil, List.sum_nil, add_zero]
      exact hnext levels cache (by simpa using hsh) (by simpa using hok) (by simpa using hf)
  | succ n ih =>
      intro a ha han levels next B hsh hok hnext cache hf
      have hlen : (levels.getD (a - 1) []).length = 2 ^ (h - (a - 1)) := hsh.2 (a - 1) le_rfl
      have hlevels : levels.length = a := by have := hsh.1; omega
      have hp : 2 ^ (h - (a - 1)) = 2 ^ (h - a) * 2 := by
        rw [show h - (a - 1) = h - a + 1 by omega, pow_succ]
      have hpa : 2 ^ (h - a) ≤ 64 := by
        calc 2 ^ (h - a) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 64 := by norm_num
      rw [List.range'_succ, List.foldlM_cons, List.map_cons, List.sum_cons]
      unfold ClaudeWCT.WCT9.lowerLevel
      rw [hlen, hp, Nat.mul_div_cancel _ (by norm_num)]
      simp only [bind_assoc, pure_bind]
      have hrest := ih (a + 1) (by omega) (by omega)
      refine le_trans (E_gnodes secret lay tree h1 h4 ht (2 ^ (h - a)) (levels.getD (a - 1) []) F hF
        (List.range (2 ^ (h - a))) (fun x => 2 ≤ x ∧ x < 32 ∧ x < 2 ^ (h - (a - 1))) _
        (B + ((List.range' (a + 1) n).map (levCap lay h)).sum)
        (fun x hx => ⟨hx.1, hx.2.1⟩) List.nodup_range
        (fun i hi => by rw [List.mem_range] at hi; omega)
        (fun i hi hb => by
          rw [List.mem_range] at hi
          have := lowerZeroBits_ground hb
          exact ⟨this.1, this.2, by omega⟩)
        (fun as c hl hoks hc => ?_) cache hf) (le_of_eq ?_)
      · have hasOK : ∀ v ∈ as, LevelOK lay h a v := by
          intro v hv
          obtain ⟨k, hk, hkv⟩ := mem_getD_of_lt hv
          rw [hl, List.length_range] at hk
          have := hoks k (by rw [List.length_range]; exact hk)
          rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact hk), List.getElem_range, hkv] at this
          exact levelOK_of_ok (by omega) hk this
        refine hrest (levels ++ [as]) next B
          (levelShape_appendL h a ha levels as hsh (by simpa using hl))
          (by simpa using okUpToG_append lay h a ha levels as hlevels hok hasOK)
          (fun ls c' hs hok' hc' => hnext ls c' (by rw [show a - 1 + (n + 1) = a + 1 - 1 + n by omega]; exact hs)
            (by rw [show a - 1 + (n + 1) = a + 1 - 1 + n by omega]; exact hok')
            (by rw [show a - 1 + (n + 1) = a + 1 - 1 + n by omega]; exact hc')) c
          (hc.mono (fun x hx => by
            rw [show a + 1 - 1 = a by omega] at hx
            refine ⟨⟨hx.1, hx.2.1, by omega⟩, fun i _ => by omega⟩))
      · simp only [levCap]; ring

/-- Every node of levels `0 .. height − 1` of a lower tree passes its zero test. -/
def TreeOKL (l : Layer) (levels : List (List Digest)) : Prop :=
  ∀ j, j < height l → ∀ i, i < 2 ^ (height l - j) → LevelOK l.val (height l) j ((levels.getD j []).getD i 0)

/-- Cap failure of one lower tree. -/
noncomputable def treeCap (l : Layer) : ℝ≥0∞ := ((List.range' 1 (height l - 1)).map (levCap l.val (height l))).sum

open ClaudeWCT.W9.T3.TopMoment (Ev Ev_bind Ev_pure Ev_le_of_support) in
/-- **Cap exhaustion of one prepared lower tree**: `E[1_{¬TreeOKL}] ≤ treeCap`. -/
theorem E_tree0 (secret : BitVec 256) (l : Layer) (hl : l ≠ 0) (t selected : Nat) (ht : t < 2 ^ 32) (cache : RCache)
    (hfresh : FreshG l.val t (fun x => 2 ≤ x ∧ x < 32) cache) :
    open Classical in
    Ev secret (SigGolfCandidate.Research.SharedForest.buildTreePrefixes l t selected) cache
      (fun r => if TreeOKL l r.1.levels then 0 else 1) ≤ treeCap l := by
  classical
  have hl1 : 1 ≤ l.val := by have := l.isLt; fin_cases l <;> simp_all
  have hl4 : l.val < 4 := l.isLt
  have hh7 : height l ≤ 7 := by fin_cases l <;> simp_all [height]
  have hh6 : 6 ≤ height l := by fin_cases l <;> simp_all [height]
  unfold SigGolfCandidate.Research.SharedForest.buildTreePrefixes
  rw [Ev_bind]
  have hleaf := bound_treeLeaves l t selected
  refine Ev_le_of_support secret _ cache (fun st hst => ?_)
  have hlen := hleaf.post_of_roRun secret cache st hst
  have hf : FreshG l.val t (fun x => 2 ≤ x ∧ x < 32 ∧ x < 2 ^ (height l - (1 - 1))) st.2 := by
    intro x hx n a b
    rw [preserves secret _ _ (gav_treeLeaves secret _ l.val t x (gQ_gTrial (by omega) t x n a b)
      ⟨hl1, hl4, ht, hx.1, hx.2.1⟩ l t selected) cache st hst]
    exact hfresh x ⟨hx.1, hx.2.1⟩ n a b
  unfold ClaudeWCT.WCT9.buildLevelsBelow
  have h := E_glevels secret l.val t (height l) hl1 hl4 ht hh7
    (fun r : SigGolfCandidate.Research.SharedForest.PreparedLower × RCache => if TreeOKL l r.1.levels then 0 else 1)
    (fun r => by split <;> simp) (height l - 1) 1 le_rfl (by omega)
    [st.1.1] (fun levels => pure (SigGolfCandidate.Research.SharedForest.PreparedLower.mk levels st.1.2.1)) 0
    ⟨rfl, fun j hj => by
      have : j = 0 := by omega
      subst j; simpa using hlen⟩
    (fun j hj v hv => by
      have : j = 0 := by omega
      subst j
      exact levelOK_zero l.val (height l) (by omega) v)
    (fun ls c hs hok _ => by
      rw [Ev_pure]
      have hT : TreeOKL l ls := by
        intro j hj i hi
        have hlj : (ls.getD j []).length = 2 ^ (height l - j) := hs.2 j (by omega)
        apply hok j (by omega)
        rw [List.getD_eq_getElem (ls.getD j []) 0 (by rw [hlj]; exact hi)]
        exact List.getElem_mem _
      simp [hT]) st.2 hf
  simpa [treeCap] using h

/-! ## `lowerCheck`: every reachable lower tree's ground nodes pass their zero tests -/

/-- The reachable lower trees: `2^12` on layer 1, `2^19` on layer 2, `2^25` on layer 3. -/
def lowerTrees : List (Layer × Nat) :=
  (List.range (2 ^ 12)).map (fun t => ((1 : Layer), t)) ++ (List.range (2 ^ 19)).map (fun t => ((2 : Layer), t)) ++
    (List.range (2 ^ 25)).map (fun t => ((3 : Layer), t))

open Classical in
/-- One tree of `lowerCheck`. -/
noncomputable def lowerCheckStep (acc : Bool) (lt : Layer × Nat) : M Bool := do
  let p ← SigGolfCandidate.Research.SharedForest.buildTreePrefixes lt.1 lt.2 0
  pure (acc && decide (TreeOKL lt.1 p.levels))

/-- U16b completeness check: build every reachable lower tree and test its ground nodes. E8 stage 2: first run the
FTS ground check (`FtsComplete.ftsCheck`, every heap-`8..15` node of every FTS forest index); its verdict seeds the
fold. -/
noncomputable def lowerCheck : M Bool :=
  ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.ftsCheck >>= fun b => lowerTrees.foldlM lowerCheckStep b

theorem mem_lowerTrees {lt : Layer × Nat} (h : lt ∈ lowerTrees) : lt.1 ≠ 0 ∧ lt.2 < 2 ^ 32 := by
  unfold lowerTrees at h
  simp only [List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;> exact ⟨by simp, by simp; omega⟩

theorem lowerTrees_nodup : lowerTrees.Nodup := by
  unfold lowerTrees
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
  · exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  · exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  · intro a ha hb
    simp only [List.mem_map, List.mem_range] at ha hb
    obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, h⟩ := hb
    have := congrArg Prod.fst h; simp at this
  · exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  · intro a ha hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    obtain ⟨_, _, h3⟩ := hb
    rcases ha with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rw [← h1] at h3 <;> (have := congrArg Prod.fst h3; simp at this)

open ClaudeWCT.W9.T3.TopMoment (Ev Ev_bind Ev_pure Ev_le_of_support Ev_const_le) in
/-- **The fold of `lowerCheck`**: `E[1_{false}] ≤ 1_{¬acc} + Σ treeCap` from a cache where the ground trials of the
remaining trees are fresh. -/
theorem E_lowerCheckFold (secret : BitVec 256) :
    ∀ (L : List (Layer × Nat)) (acc : Bool) (cache : RCache), L.Nodup →
      (∀ lt ∈ L, lt.1 ≠ 0 ∧ lt.2 < 2 ^ 32 ∧ FreshG lt.1.val lt.2 (fun x => 2 ≤ x ∧ x < 32) cache) →
      Ev secret (L.foldlM lowerCheckStep acc) cache (fun r => if r.1 then 0 else 1) ≤
        (if acc then 0 else 1) + (L.map fun lt => treeCap lt.1).sum := by
  classical
  intro L
  induction L with
  | nil =>
      intro acc cache _ _
      simp only [List.foldlM_nil, Ev_pure, List.map_nil, List.sum_nil, add_zero]
      exact le_rfl
  | cons lt L ih =>
      intro acc cache hnd hL
      obtain ⟨hl0, ht, hf⟩ := hL lt (List.mem_cons_self ..)
      rw [List.foldlM_cons]
      unfold lowerCheckStep
      simp only [bind_assoc, pure_bind]
      rw [Ev_bind]
      have hrest : ∀ r ∈ support (roRun secret
          (SigGolfCandidate.Research.SharedForest.buildTreePrefixes lt.1 lt.2 0) cache),
          Ev secret (L.foldlM lowerCheckStep (acc && decide (TreeOKL lt.1 r.1.levels))) r.2
            (fun r => if r.1 then 0 else 1) ≤
          ((if acc then 0 else 1) + (L.map fun lt => treeCap lt.1).sum) +
            (if TreeOKL lt.1 r.1.levels then 0 else 1) := by
        intro r hr
        refine (ih _ r.2 (List.nodup_cons.mp hnd).2 fun lt' hlt' => ?_).trans ?_
        · obtain ⟨hl0', ht', hf'⟩ := hL lt' (List.mem_cons_of_mem _ hlt')
          refine ⟨hl0', ht', fun x hx n a b => ?_⟩
          have hl1 : 1 ≤ lt'.1.val := by
            rcases lt' with ⟨l', t'⟩
            have := l'.isLt; revert hl0'; fin_cases l' <;> simp
          have hne : lt' ≠ lt := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hlt')
          rw [preserves secret _ _ (gav_buildTreePrefixes_other secret _ lt'.1.val lt'.2 x
            (gQ_gTrial (by omega) _ x n a b) ⟨hl1, lt'.1.isLt, ht', hx.1, hx.2⟩ lt.1 hl0 lt.2 0 ht
            (fun h => hne (Prod.ext (Fin.ext h.1.symm) h.2.symm))) cache r hr]
          exact hf' x hx n a b
        · cases acc <;> by_cases hT : TreeOKL lt.1 r.1.levels <;> simp [hT, add_comm]
      refine (expectedValue_mono_of_support hrest).trans ?_
      have hadd := expectedValue_add (roRun secret (SigGolfCandidate.Research.SharedForest.buildTreePrefixes lt.1 lt.2 0) cache)
        (fun _ => (if acc then 0 else 1) + (L.map fun lt => treeCap lt.1).sum)
        (fun r => if TreeOKL lt.1 r.1.levels then (0 : ℝ≥0∞) else 1)
      refine (le_of_eq hadd).trans ?_
      have h1 := Ev_const_le secret (SigGolfCandidate.Research.SharedForest.buildTreePrefixes lt.1 lt.2 0) cache
        ((if acc then 0 else 1) + (L.map fun lt => treeCap lt.1).sum)
      have h2 := E_tree0 secret lt.1 hl0 lt.2 0 ht cache hf
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      simp only [List.map_cons, List.sum_cons]
      ring

/-- `(3/8)^128`: a bound on every ground cap failure. -/
noncomputable def cG : ℝ≥0∞ := ENNReal.ofReal ((3 / 8 : ℝ) ^ 128)

theorem capFailG_le (b : Nat) (h1 : 1 ≤ b) (h3 : b ≤ 4) : capFailG b ≤ cG := by
  unfold capFailG cG
  rw [inv_two_pow_eq']
  have hx : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  have hx1 : 1 / 2 ^ b ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx, ← ENNReal.ofReal_pow (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm 128, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (by linarith) _)
    (ClaudeWCT.W9.T3.TopMoment.capBase_real b h1 (by omega)) 128

theorem levCap_of (lay h a k : Nat) (hk : ∀ i < 2 ^ (h - a), ClaudeWCT.WCT9.lowerZeroBits lay (2 ^ (h - a) + i) = k) :
    levCap lay h a = (2 ^ (h - a) : ℕ) * (if k = 0 then 0 else capFailG k) := by
  unfold levCap
  rw [List.map_congr_left (fun i hi => by
    show capFailH lay (2 ^ (h - a) + i) = (if k = 0 then 0 else capFailG k)
    unfold capFailH; rw [hk i (List.mem_range.mp hi)]), List.map_const', List.sum_replicate, List.length_range,
    nsmul_eq_mul]

theorem treeCap_one_le : treeCap 1 ≤ 30 * cG := by
  have c1 := capFailG_le 1 le_rfl (by norm_num)
  have c2 := capFailG_le 2 (by norm_num) (by norm_num)
  have c3 := capFailG_le 3 (by norm_num) (by norm_num)
  have c4 := capFailG_le 4 (by norm_num) le_rfl
  unfold treeCap
  rw [show height (1 : Layer) = 7 from rfl]
  simp only [show 7 - 1 = 6 from rfl, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd]
  rw [show ((1 : Layer) : ℕ) = 1 from rfl]
  rw [levCap_of 1 7 1 0 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 1 7 2 0 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 1 7 3 1 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 1 7 4 2 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 1 7 5 3 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 1 7 6 4 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl)]
  simp only [Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat, if_true, one_ne_zero, if_false,
    OfNat.ofNat_ne_zero, mul_zero, zero_add, add_zero]
  have hle : ∀ x : ℝ≥0∞, x = 16 * capFailG 1 + 8 * capFailG 2 + 4 * capFailG 3 + 2 * capFailG 4 → x ≤ 30 * cG := by
    intro x hx; rw [hx]
    calc 16 * capFailG 1 + 8 * capFailG 2 + 4 * capFailG 3 + 2 * capFailG 4 ≤ 16 * cG + 8 * cG + 4 * cG + 2 * cG := by gcongr
      _ = 30 * cG := by ring
  exact hle _ (by ring)

theorem treeCap_two_le : treeCap 2 ≤ 30 * cG := by
  have c1 := capFailG_le 1 le_rfl (by norm_num)
  have c2 := capFailG_le 2 (by norm_num) (by norm_num)
  have c3 := capFailG_le 3 (by norm_num) (by norm_num)
  have c4 := capFailG_le 4 (by norm_num) le_rfl
  unfold treeCap
  rw [show height (2 : Layer) = 6 from rfl]
  simp only [show 6 - 1 = 5 from rfl, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd]
  rw [show ((2 : Layer) : ℕ) = 2 from rfl]
  rw [levCap_of 2 6 1 0 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 2 6 2 1 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 2 6 3 2 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 2 6 4 3 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 2 6 5 4 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl)]
  simp only [Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat, if_true, one_ne_zero, if_false,
    OfNat.ofNat_ne_zero, mul_zero, zero_add, add_zero]
  have hle : ∀ x : ℝ≥0∞, x = 16 * capFailG 1 + 8 * capFailG 2 + 4 * capFailG 3 + 2 * capFailG 4 → x ≤ 30 * cG := by
    intro x hx; rw [hx]
    calc 16 * capFailG 1 + 8 * capFailG 2 + 4 * capFailG 3 + 2 * capFailG 4 ≤ 16 * cG + 8 * cG + 4 * cG + 2 * cG := by gcongr
      _ = 30 * cG := by ring
  exact hle _ (by ring)

theorem treeCap_three_le : treeCap 3 ≤ 30 * cG := by
  have c1 := capFailG_le 1 le_rfl (by norm_num)
  have c2 := capFailG_le 2 (by norm_num) (by norm_num)
  have c3 := capFailG_le 3 (by norm_num) (by norm_num)
  have c4 := capFailG_le 4 (by norm_num) le_rfl
  unfold treeCap
  rw [show height (3 : Layer) = 6 from rfl]
  simp only [show 6 - 1 = 5 from rfl, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd]
  rw [show ((3 : Layer) : ℕ) = 3 from rfl]
  rw [levCap_of 3 6 1 0 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 3 6 2 1 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 3 6 3 2 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 3 6 4 3 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl),
      levCap_of 3 6 5 4 (fun i hi => by simp only [Nat.reduceSub, Nat.reducePow] at hi ⊢; interval_cases i <;> rfl)]
  simp only [Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat, if_true, one_ne_zero, if_false,
    OfNat.ofNat_ne_zero, mul_zero, zero_add, add_zero]
  have hle : ∀ x : ℝ≥0∞, x = 16 * capFailG 1 + 8 * capFailG 2 + 4 * capFailG 3 + 2 * capFailG 4 → x ≤ 30 * cG := by
    intro x hx; rw [hx]
    calc 16 * capFailG 1 + 8 * capFailG 2 + 4 * capFailG 3 + 2 * capFailG 4 ≤ 16 * cG + 8 * cG + 4 * cG + 2 * cG := by gcongr
      _ = 30 * cG := by ring
  exact hle _ (by ring)

theorem lowerTrees_sum_le' :
    (lowerTrees.map fun lt => treeCap lt.1).sum ≤ ENNReal.ofReal (1022484480 * (3 / 8 : ℝ) ^ 128) := by
  have hs : (lowerTrees.map fun lt => treeCap lt.1).sum =
      (2 ^ 12 : ℕ) * treeCap 1 + (2 ^ 19 : ℕ) * treeCap 2 + (2 ^ 25 : ℕ) * treeCap 3 := by
    unfold lowerTrees
    simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append, List.map_const',
      List.sum_replicate, List.length_range, nsmul_eq_mul]
  rw [hs]
  have h1 := treeCap_one_le
  have h2 := treeCap_two_le
  have h3 := treeCap_three_le
  calc ((2 ^ 12 : ℕ) : ℝ≥0∞) * treeCap 1 + (2 ^ 19 : ℕ) * treeCap 2 + (2 ^ 25 : ℕ) * treeCap 3
      ≤ (2 ^ 12 : ℕ) * (30 * cG) + (2 ^ 19 : ℕ) * (30 * cG) + (2 ^ 25 : ℕ) * (30 * cG) := by gcongr
    _ = ENNReal.ofReal (1022484480 * (3 / 8 : ℝ) ^ 128) := by
        unfold cG
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num
        ring

theorem lowerTrees_sum_le : (lowerTrees.map fun lt => treeCap lt.1).sum ≤ ENNReal.ofReal (1 / 2 ^ 150) :=
  lowerTrees_sum_le'.trans (ENNReal.ofReal_le_ofReal (by norm_num))

open ClaudeWCT.W9.T3.TopMoment (Ev Ev_bind Ev_const_le) in
/-- **U16b lower cap exhaustion** (Ev form): from any cache where no ground trial is cached. E8 stage 2: and no FTS
ground trial (`FtsComplete.Ev_ftsCheck_false`, `≤ 2^-170`; the lower part is `≤ 1022484480 · (3/8)^128`). -/
theorem Ev_lowerCheck_false (secret : BitVec 256) (cache : RCache) (hc : AllGFresh cache)
    (hf : ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.AllFFresh cache) :
    Ev secret lowerCheck cache (fun r => if r.1 then 0 else 1) ≤ ENNReal.ofReal (1 / 2 ^ 150) := by
  unfold lowerCheck
  rw [Ev_bind]
  have hpt : ∀ r ∈ support (roRun secret ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.ftsCheck cache),
      Ev secret (lowerTrees.foldlM lowerCheckStep r.1) r.2 (fun r => if r.1 then 0 else 1) ≤
        ENNReal.ofReal (1022484480 * (3 / 8 : ℝ) ^ 128) + (if r.1 then 0 else 1) := by
    intro r hr
    have hg : AllGFresh r.2 := preserves_allG secret _
      (fun target lay tree heap ht hp => gav_ftsCheck secret target lay tree heap ht hp) cache hc r hr
    refine (E_lowerCheckFold secret lowerTrees r.1 r.2 lowerTrees_nodup fun lt hlt => ?_).trans ?_
    · obtain ⟨h0, ht⟩ := mem_lowerTrees hlt
      have hl1 : 1 ≤ lt.1.val := by
        rcases lt with ⟨l', t'⟩
        have := l'.isLt; revert h0; fin_cases l' <;> simp
      exact ⟨h0, ht, fun x hx n a b => hg _ _ _ ⟨hl1, lt.1.isLt, ht, hx.1, hx.2⟩ n a b⟩
    · rw [add_comm]
      exact add_le_add lowerTrees_sum_le' le_rfl
  refine (expectedValue_mono_of_support hpt).trans ?_
  have hadd := expectedValue_add (roRun secret ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.ftsCheck cache)
    (fun _ => ENNReal.ofReal (1022484480 * (3 / 8 : ℝ) ^ 128)) (fun r => if r.1 then (0 : ℝ≥0∞) else 1)
  refine (le_of_eq hadd).trans ?_
  refine (add_le_add (Ev_const_le secret _ cache _)
    (ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.Ev_ftsCheck_false secret cache hf)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **U16b lower cap exhaustion** (probability form, for `Merge097.everyMessage_failure_le`). -/
theorem lowerCheck_failure_small (secret : BitVec 256) (cache : RCache) (hc : AllGFresh cache)
    (hf : ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.AllFFresh cache) :
    Pr[fun value => value = false |
      (simulateQ SphincsSecurity.romImpl (realize secret lowerCheck)).run' cache] ≤ ENNReal.ofReal (1 / 2 ^ 150) := by
  classical
  refine le_trans (le_of_eq ?_) (Ev_lowerCheck_false secret cache hc hf)
  rw [StateT.run'_eq]
  change Pr[fun value => value = false | Prod.fst <$> roRun secret lowerCheck cache] = _
  rw [probEvent_map]
  unfold ClaudeWCT.W9.T3.TopMoment.Ev
  rw [← expectedValue_ite_one]
  congr 1
  funext r
  rcases r with ⟨b, c⟩
  cases b <;> simp

theorem buildTopTree_allGFresh (secret : BitVec 256) (cache : RCache) (hc : AllGFresh cache)
    (r : List (List Digest) × RCache) (hr : r ∈ support (roRun secret buildTopTree cache)) : AllGFresh r.2 :=
  preserves_allG secret buildTopTree (fun target lay tree heap ht hp => gav_buildTopTree secret target lay tree heap ht hp)
    cache hc r hr

theorem eval_lowerCheckFold_true (answers : SigGolfCandidate.T3.Correctness.Answers) :
    ∀ (L : List (Layer × Nat)) (acc : Bool), evalWithAnswerFn answers (L.foldlM lowerCheckStep acc) = true →
      acc = true ∧ ∀ lt ∈ L, TreeOKL lt.1
        (evalWithAnswerFn answers (SigGolfCandidate.Research.SharedForest.buildTreePrefixes lt.1 lt.2 0)).levels := by
  classical
  intro L
  induction L with
  | nil => intro acc h; simpa using h
  | cons lt L ih =>
      intro acc h
      rw [List.foldlM_cons, evalWithAnswerFn_bind] at h
      unfold lowerCheckStep at h
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h
      obtain ⟨h1, h2⟩ := ih _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      refine ⟨h1.1, fun lt' hlt' => ?_⟩
      rcases List.mem_cons.mp hlt' with rfl | hlt'
      · exact h1.2
      · exact h2 lt' hlt'

theorem getD_take_lt {α : Type} (l : List α) (n j : Nat) (d : α) (hj : j < n) : (l.take n).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

theorem route_tree_mem (index : Nat) (hidx : index < 2 ^ 31) (lay : Layer) (hlay : lay ≠ 0) :
    (lay, (route index lay).2) ∈ lowerTrees := by
  unfold lowerTrees route
  fin_cases lay
  · exact absurd rfl hlay
  all_goals
    simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
    simp [height]
    omega

/-- `lowerCheck` accepts only if every reachable lower tree passes its ground zero tests. -/
theorem eval_lowerCheck_true (answers : SigGolfCandidate.T3.Correctness.Answers)
    (h : evalWithAnswerFn answers lowerCheck = true) : SigGolfCandidate.Research.SharedForest.LowerTreesOK answers := by
  unfold lowerCheck at h
  rw [evalWithAnswerFn_bind] at h
  have hfold := eval_lowerCheckFold_true answers lowerTrees _ h
  refine ⟨?_, ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.eval_ftsCheck_true answers hfold.1⟩
  have hall := hfold.2
  intro index hidx lay hlay j hj i hi
  have hT := hall _ (route_tree_mem index hidx lay hlay)
  rw [SigGolfCandidate.Research.SharedForest.eval_buildTreePrefixes_result answers hlay _ 0 (by positivity)] at hT
  have := hT j hj i hi
  unfold LevelOK at this
  rw [getD_take_lt _ _ _ _ hj] at this
  exact this

open SigGolfCandidate.T3.SourceReplay (HashOnly hashOnly_pure hashOnly_bind hashOnly_foldlM hashOnly_mapM) in
theorem hashOnly_buildTreePrefixes (l : Layer) (t selected : Nat) :
    HashOnly (SigGolfCandidate.Research.SharedForest.buildTreePrefixes l t selected) := by
  unfold SigGolfCandidate.Research.SharedForest.buildTreePrefixes
  refine hashOnly_bind (hashOnly_foldlM _ _ (fun state leaf => ?_) _) fun state =>
    hashOnly_bind (ClaudeWCT.W9.T3.SourceReplay.hashOnly_buildLevelsBelow _ _ _ _ _) fun _ => hashOnly_pure _
  dsimp only
  split
  · refine hashOnly_bind ?_ fun r => ?_
    · unfold SigGolfCandidate.Research.SharedForest.buildLeafPrefixes
      refine hashOnly_bind ?_ fun cc => ?_
      · unfold ClaudeWCT.WCT9.lowerCoefs ClaudeWCT.WCT9.lowerFamCoefs
        split
        · exact hashOnly_bind (hashOnly_bind (hashOnly_foldlM _ _ (fun acc j =>
            hashOnly_bind (ClaudeWCT.W9.T3.SourceReplay.hashOnly_lowerSeedPair _ _ _) fun _ => hashOnly_pure _) _)
            fun _ => hashOnly_pure _) fun _ => hashOnly_pure _
        · exact hashOnly_pure _
      · rcases cc with ⟨coefs, carry⟩
        refine hashOnly_bind (hashOnly_mapM _ _ fun i => ?_) fun _ =>
          hashOnly_bind (ClaudeWCT.W9.T3.SourceReplay.hashOnly_lowerLeafHash _ _ _ _) fun _ => hashOnly_pure _
        have hc : ∀ count start (v : Digest),
            HashOnly (SigGolfCandidate.Research.SharedForest.chainPrefixes l t leaf i start count v) := by
          intro count
          induction count with
          | zero => intro start v; unfold SigGolfCandidate.Research.SharedForest.chainPrefixes; exact hashOnly_pure _
          | succ count ih =>
              intro start v
              unfold SigGolfCandidate.Research.SharedForest.chainPrefixes
              exact hashOnly_bind (ClaudeWCT.W9.T3.SourceReplay.hashOnly_halfHash _ _) fun _ =>
                hashOnly_bind (ih _ _) fun _ => hashOnly_pure _
        exact hc _ _ _
    · rcases r with ⟨⟨root, prefixes⟩, carry⟩
      exact hashOnly_pure _
  · refine hashOnly_bind (ClaudeWCT.W9.T3.SourceReplay.hashOnly_buildLeafPF _ _ _ _ _) fun r => ?_
    rcases r with ⟨⟨root, prefixes⟩, carry⟩
    simp only [pure_bind]
    exact hashOnly_pure _

open SigGolfCandidate.T3.SourceReplay (HashOnly hashOnly_pure hashOnly_bind hashOnly_foldlM) in
theorem hashOnly_lowerCheck : HashOnly lowerCheck := by
  unfold lowerCheck
  exact hashOnly_bind ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.hashOnly_ftsCheck fun _ =>
    hashOnly_foldlM _ _ (fun acc lt => by
      unfold lowerCheckStep
      exact hashOnly_bind (hashOnly_buildTreePrefixes _ _ _) fun _ => hashOnly_pure _) _


end GroundFresh

end ClaudeWCT.W9.T3.Freshness.Paired

-- ==== merged from ClaudeWCT_W9_T3_FullCache_NativeBudgetB1_ExpandMomentV6 ====
section

/-! # img-v6 expand excess moment with the 5,239-byte codec (r3-lean-topbytes)

`expand` normalizes the top path (`SharedForest.normTop`), so the brute force is bounded by the true sibling field
only when every top node passed its zero test (`TopTreeOK`); otherwise by `searchFuel`
(`SharedForest.expand_cost_le_sign_field`, `excessField`). Hence

`E[2^((8/7)(N_e ∸ N_s)/2^20)] ≤ E[excessWeight (max field₂ field₃)] + Pr[¬TopLevelsOK] · excessWeight searchFuel
  ≤ 1.9 + 2^-135 · 4 ≤ 2`. -/

namespace SigGolfCandidate.Research.SharedExpansionV6
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload digestSearch admissible
open SigGolfCandidate.T3.Sampling SigGolfCandidate.T3.Cost
open SigGolfCandidate.T3.Correctness (Answers builtTree treeValue)
open SigGolfCandidate.T3.SourceReplay (fixedAnswers)
open SigGolfCandidate.T3.SearchCost (cost counted_fst)
open SigGolfCandidate.T3.ExpansionClosure (jointCounts)
open SigGolfCandidate.T3.SourceReplay (HashOnly hashOnly_pure hashOnly_bind hashOnly_map hashOnly_buildTopTree)
open SigGolfCandidate.T3.CountedReplay (hashOnly_countBlocks support_replay)
open SigGolfCandidate.Research.SharedForest (Signature Witness sign expand expandReplayExtra topField
  expand_cost_le_sign_field excessField TopTreeOK)
open ClaudeWCT.W9.T3.TopMoment
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000


/-- The joint run, also returning the keygen's whole top tree. -/
def jointL (message : Message) : M ((Nat × Nat) × List (List Digest)) :=
  buildTopTree >>= fun levels => (fun c => (c, levels)) <$> (keygenRest levels >>= afterKeys message)

theorem jointCounts_eqL (message : Message) :
    jointCounts keygen (fun keys => sign keys.2 message) (fun keys sig => expand message keys.1 sig) =
      Prod.fst <$> jointL message := by
  rw [jointCounts_bind, keygen_split]
  unfold jointL afterKeys
  simp only [bind_assoc, map_bind, Functor.map_map, id_map']

/-- U16b: `afterKeys` for an arbitrary expander. -/
def afterKeysX {ω : Type} (message : Message) (ex : Digest → Signature → M ω)
    (keys : Digest × SigGolfCandidate.T3.Cache) : M (Nat × Nat) :=
  jointCounts (pure keys) (fun keys => sign keys.2 message) (fun keys sig => ex keys.1 sig)

/-- U16b: `jointL` for an arbitrary expander. -/
def jointLX {ω : Type} (message : Message) (ex : Digest → Signature → M ω) :
    M ((Nat × Nat) × List (List Digest)) :=
  buildTopTree >>= fun levels => (fun c => (c, levels)) <$> (keygenRest levels >>= afterKeysX message ex)

theorem jointCounts_eqLX {ω : Type} (message : Message) (ex : Digest → Signature → M ω) :
    jointCounts keygen (fun keys => sign keys.2 message) (fun keys sig => ex keys.1 sig) =
      Prod.fst <$> jointLX message ex := by
  rw [jointCounts_bind, keygen_split]
  unfold jointLX afterKeysX
  simp only [bind_assoc, map_bind, Functor.map_map, id_map']

/-- U16b: the joint run with the (output-discarded) ground check `lowerCheck` presampled after the top tree. -/
noncomputable def jointLB {ω : Type} (message : Message) (ex : Digest → Signature → M ω) :
    M (((Nat × Nat) × List (List Digest)) × Bool) :=
  buildTopTree >>= fun levels => ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck >>= fun b =>
    (fun a => (a, b)) <$> ((fun c => (c, levels)) <$> (keygenRest levels >>= afterKeysX message ex))

theorem expectedValue_congr_evalSPMF' {α : Type} {X Y : ProbComp α} (h : 𝒮[X] = 𝒮[Y])
    (g : α → ENNReal) : expectedValue X g = expectedValue Y g := by
  unfold OracleComp.EvalDist.expectedValue
  have hp : ∀ a, Pr[= a | X] = Pr[= a | Y] := fun a => by unfold probOutput; rw [h]
  simp only [hp]

/-- Presampling a hash-only preparation whose output is discarded does not change an output expectation. -/
theorem Ev_presample_fst {α β : Type} (secret : BitVec 256) (P : M α) (Q : M β) (c : RCache)
    (F : α → ℝ≥0∞) :
    Ev secret P c (fun r => F r.1) = Ev secret (Q >>= fun b => (fun a => (a, b)) <$> P) c (fun r => F r.1.1) := by
  unfold Ev
  rw [roRun_bind, expectedValue_bind]
  have hL : expectedValue (roRun secret P c) (fun r => F r.1) =
      expectedValue ((simulateQ SphincsSecurity.romImpl (realize secret P)).run' c) F := by
    rw [StateT.run'_eq, expectedValue_map]; rfl
  rw [hL, expectedValue_congr_evalSPMF'
    (SphincsSecurity.Seeded.evalDist_presample_computation (realize secret P) (realize secret Q) c),
    expectedValue_bind]
  congr 1
  funext q
  rw [roRun_map, expectedValue_map, StateT.run'_eq, expectedValue_map]
  rfl

theorem Ev_jointL_eq_B {ω : Type} (secret : BitVec 256) (message : Message) (ex : Digest → Signature → M ω)
    (F : (Nat × Nat) → ℝ≥0∞) :
    Ev secret (jointLX message ex) ∅ (fun r => F r.1.1) = Ev secret (jointLB message ex) ∅ (fun r => F r.1.1.1) := by
  unfold jointLX jointLB
  rw [Ev_bind, Ev_bind]
  congr 1
  funext r
  exact Ev_presample_fst secret _ _ r.2 (fun a : (Nat × Nat) × List (List Digest) => F a.1)

/-- The excess weight as a function of the top tree. -/
noncomputable def excessG (levels : List (List Digest)) : ℝ≥0∞ :=
  open Classical in
  if TopLevelsOK levels then
    excessWeight (max (topFieldV ((levels.getD 11 []).getD 0 0)) (topFieldV ((levels.getD 11 []).getD 1 0)))
  else excessWeight ClaudeWCT.WCT9.searchFuel

/-- U16b: the excess weight as a function of the top tree and the ground check. -/
noncomputable def excessGB (levels : List (List Digest)) (b : Bool) : ℝ≥0∞ :=
  excessG levels + (if b then 0 else 1) * excessWeight SigGolfCandidate.Research.SharedForest.expandWorstCost

theorem excessWeight_searchFuel_le : excessWeight ClaudeWCT.WCT9.searchFuel ≤ ENNReal.ofReal 4 := by
  unfold excessWeight expandReplayExtra ClaudeWCT.WCT9.searchFuel
  calc (2 : ℝ≥0∞) ^ ((8 / 7 : ℝ) * ((13408 + 5107 + 106485 + 1048575 : ℕ) : ℝ) / 1048576)
      ≤ (2 : ℝ≥0∞) ^ ((2 : ℕ) : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; norm_num)
    _ = ENNReal.ofReal 4 := by rw [ENNReal.rpow_natCast]; norm_num

theorem excessWeight_worst_le :
    excessWeight SigGolfCandidate.Research.SharedForest.expandWorstCost ≤ ENNReal.ofReal (2 ^ 19) := by
  unfold excessWeight expandReplayExtra SigGolfCandidate.Research.SharedForest.expandWorstCost
  calc (2 : ℝ≥0∞) ^ ((8 / 7 : ℝ) * ((13408 + 5107 + 106485 + 2 ^ 24 : ℕ) : ℝ) / 1048576)
      ≤ (2 : ℝ≥0∞) ^ ((19 : ℕ) : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; norm_num)
    _ = ENNReal.ofReal (2 ^ 19) := by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by norm_num)]; norm_num

theorem hashOnly_jointLB {ω : Type} (message : Message) (ex : Digest → Signature → M ω)
    (hsign : ∀ cache, HashOnly (sign cache message)) (hexp : ∀ pk sig, HashOnly (ex pk sig))
    (hrest : ∀ levels, HashOnly (keygenRest levels)) : HashOnly (jointLB message ex) := by
  unfold jointLB
  refine hashOnly_bind hashOnly_buildTopTree (fun levels =>
    hashOnly_bind ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.hashOnly_lowerCheck (fun b =>
      hashOnly_map _ (hashOnly_map _ (hashOnly_bind (hrest levels) ?_))))
  intro keys
  unfold afterKeysX jointCounts
  refine hashOnly_bind (hashOnly_pure _) (fun keys => ?_)
  refine hashOnly_bind (hashOnly_countBlocks _ (hsign keys.2)) (fun signed => ?_)
  cases signed.1 with
  | none => exact hashOnly_pure _
  | some sig => exact hashOnly_bind (hashOnly_countBlocks _ (hexp keys.1 sig)) (fun _ => hashOnly_pure _)

/-- `E[excessG]` over the top tree (img-v6, unchanged). -/
theorem Ev_excessG_le (secret : BitVec 256) (hpre : TopPrefixOK secret) (hnum : ExpandExcessNumeric19) :
    Ev secret buildTopTree ∅ (fun r => excessG r.1) ≤
      ENNReal.ofReal (191 / 100) + ENNReal.ofReal (1 / 2 ^ 135) * ENNReal.ofReal 4 := by
  classical
  have hsplitG : ∀ r : List (List Digest) × RCache, excessG r.1 ≤
      excessWeight (max (topFieldV ((r.1.getD 11 []).getD 0 0)) (topFieldV ((r.1.getD 11 []).getD 1 0))) +
        (if TopLevelsOK r.1 then 0 else 1) * excessWeight ClaudeWCT.WCT9.searchFuel := by
    intro r
    unfold excessG
    split
    · simp
    · simp
  refine le_trans (Ev_mono _ _ _ hsplitG) ?_
  have hadd : Ev secret buildTopTree ∅ (fun r =>
      excessWeight (max (topFieldV ((r.1.getD 11 []).getD 0 0)) (topFieldV ((r.1.getD 11 []).getD 1 0))) +
        (if TopLevelsOK r.1 then 0 else 1) * excessWeight ClaudeWCT.WCT9.searchFuel) =
      Ev secret buildTopTree ∅ (fun r =>
        excessWeight (max (topFieldV ((r.1.getD 11 []).getD 0 0)) (topFieldV ((r.1.getD 11 []).getD 1 0)))) +
      Ev secret buildTopTree ∅ (fun r => if TopLevelsOK r.1 then 0 else 1) *
        excessWeight ClaudeWCT.WCT9.searchFuel := by
    unfold Ev
    rw [expectedValue_add, expectedValue_mul_const]
  rw [hadd]
  have h1 : Ev secret buildTopTree ∅ (fun r =>
      excessWeight (max (topFieldV ((r.1.getD 11 []).getD 0 0)) (topFieldV ((r.1.getD 11 []).getD 1 0)))) ≤
      ENNReal.ofReal (191 / 100) := by
    obtain ⟨γ, pre, sel, k, hsplit, hbound⟩ := hpre
    rw [hsplit]
    exact (Ev_buildTop_rootChildren secret pre sel k hbound excessWeight).trans hnum
  have h2 := Ev_buildTopTree_bad secret
  exact add_le_add h1 (mul_le_mul' h2 excessWeight_searchFuel_le)

/-- **U16b expand excess moment, any expander within `excessField`**: `E[2^((8/7)(N_e ∸ N_s)/2^20)] ≤ 2` on the honest joint run.
U16b: the ground cap-exhaustion event `¬LowerTreesOK` (probability `≤ 2^-150`, `GroundFresh.Ev_lowerCheck_false`)
costs at most `excessWeight expandWorstCost ≤ 2^19`. -/
theorem expand_excess_moment_of {ω : Type} (secret : BitVec 256) (message : Message)
    (ex : Digest → Signature → M ω)
    (hsign : ∀ cache, HashOnly (sign cache message)) (hexp : ∀ pk sig, HashOnly (ex pk sig))
    (hrest : ∀ levels, HashOnly (keygenRest levels))
    (hpre : TopPrefixOK secret) (hnum : ExpandExcessNumeric19)
    (hcost : ∀ (answers : Answers) (sig : Signature),
      evalWithAnswerFn answers (sign (evalWithAnswerFn answers SigGolfCandidate.T3.keygen).2 message) = some sig →
      cost answers (ex (evalWithAnswerFn answers SigGolfCandidate.T3.keygen).1 sig) ≤
        cost answers (sign (evalWithAnswerFn answers SigGolfCandidate.T3.keygen).2 message) + expandReplayExtra +
          excessField answers) :
    expectedValue (roRun secret (jointCounts keygen (fun keys => sign keys.2 message)
      (fun keys sig => ex keys.1 sig)) ∅)
      (fun r => (2 : ℝ≥0∞) ^ ((8 / 7 : ℝ) * ((r.1.2 - r.1.1 : ℕ) : ℝ) / 1048576)) ≤ 2 := by
  classical
  rw [jointCounts_eqLX, roRun_map, expectedValue_map]
  change Ev secret (jointLX message ex) ∅
    (fun r => (fun c : Nat × Nat => (2 : ℝ≥0∞) ^ ((8 / 7 : ℝ) * ((c.2 - c.1 : ℕ) : ℝ) / 1048576)) r.1.1) ≤ 2
  rw [Ev_jointL_eq_B secret message ex
    (fun c : Nat × Nat => (2 : ℝ≥0∞) ^ ((8 / 7 : ℝ) * ((c.2 - c.1 : ℕ) : ℝ) / 1048576))]
  have hho := hashOnly_jointLB message ex hsign hexp hrest
  -- pointwise: the excess is bounded by `excessGB` of the top tree and the ground check
  have hpt : ∀ r ∈ support (roRun secret (jointLB message ex) ∅),
      (2 : ℝ≥0∞) ^ ((8 / 7 : ℝ) * (((r.1.1.1.2 - r.1.1.1.1 : ℕ)) : ℝ) / 1048576) ≤ excessGB r.1.1.2 r.1.2 := by
    intro r hr
    obtain ⟨hash, _, heval⟩ := support_replay secret _ hho ∅ r hr
    set answers := fixedAnswers secret hash
    have hj : evalWithAnswerFn answers (jointLB message ex) =
        ((evalWithAnswerFn answers (jointCounts keygen (fun keys => sign keys.2 message)
          (fun keys sig => ex keys.1 sig)), builtTree answers 0 0),
          evalWithAnswerFn answers ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck) := by
      rw [jointCounts_eqLX]
      unfold jointLB jointLX
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, SigGolfCandidate.T3.Correctness.eval_buildTopTree]
    have hle := eval_joint_cost_le_add answers keygen (fun keys => sign keys.2 message)
      (fun keys sig => ex keys.1 sig) (expandReplayExtra + excessField answers)
      (fun sig hs => by
        have := hcost answers sig hs
        omega)
    rw [heval, hj]
    simp only
    have hsub : (evalWithAnswerFn answers (jointCounts keygen (fun keys => sign keys.2 message)
        (fun keys sig => ex keys.1 sig))).2 - (evalWithAnswerFn answers (jointCounts keygen
        (fun keys => sign keys.2 message) (fun keys sig => ex keys.1 sig))).1 ≤
        expandReplayExtra + excessField answers := by omega
    have hW : excessWeight (excessField answers) ≤ excessGB (builtTree answers 0 0)
        (evalWithAnswerFn answers ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck) := by
      unfold excessGB
      by_cases hlow : SigGolfCandidate.Research.SharedForest.LowerTreesOK answers
      · have hEq : excessG (builtTree answers 0 0) = excessWeight (excessField answers) := by
          unfold excessG excessField
          rw [if_pos hlow]
          by_cases hT : TopTreeOK answers
          · have hL : TopLevelsOK (builtTree answers 0 0) := hT
            rw [if_pos hL, if_pos hT]
            rfl
          · have hL : ¬TopLevelsOK (builtTree answers 0 0) := hT
            rw [if_neg hL, if_neg hT]
        rw [← hEq]
        exact le_self_add
      · have hb : evalWithAnswerFn answers ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck = false := by
          cases h : evalWithAnswerFn answers ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck with
          | false => rfl
          | true => exact absurd (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.eval_lowerCheck_true answers h) hlow
        have hF : excessField answers = SigGolfCandidate.Research.SharedForest.expandWorstCost := by
          unfold excessField
          rw [if_neg hlow]
        rw [hb, hF]
        simp only [Bool.false_eq_true, if_false, one_mul]
        exact le_add_self
    refine le_trans ?_ hW
    unfold excessWeight
    apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    have hc := (Nat.cast_le (α := ℝ)).mpr hsub
    have h87 : (0 : ℝ) ≤ 8 / 7 := by norm_num
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc h87) (by norm_num)
  refine (expectedValue_mono_of_support hpt).trans ?_
  change Ev secret (jointLB message ex) ∅ (fun r => excessGB r.1.1.2 r.1.2) ≤ 2
  unfold jointLB
  rw [Ev_bind]
  have hinner : ∀ r ∈ support (roRun secret buildTopTree ∅),
      Ev secret (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck >>= fun b =>
        (fun a => (a, b)) <$> ((fun c => (c, r.1)) <$> (keygenRest r.1 >>= afterKeysX message ex))) r.2
        (fun x => excessGB x.1.1.2 x.1.2) ≤
        excessG r.1 + ENNReal.ofReal (1 / 2 ^ 150) *
          excessWeight SigGolfCandidate.Research.SharedForest.expandWorstCost := by
    intro r hr
    rw [Ev_bind]
    have hc : ∀ (b : Bool) (σ : RCache), Ev secret ((fun a => (a, b)) <$> ((fun c => (c, r.1)) <$>
        (keygenRest r.1 >>= afterKeysX message ex))) σ (fun x => excessGB x.1.1.2 x.1.2) ≤ excessGB r.1 b := by
      intro b σ
      unfold Ev
      rw [roRun_map, expectedValue_map, roRun_map, expectedValue_map]
      exact Ev_const_le secret _ σ _
    refine le_trans (Ev_mono _ _ _ (fun x => hc x.1 x.2)) ?_
    have hfresh := ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.buildTopTree_allGFresh secret ∅
      ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.allGFresh_empty r hr
    have hfreshF := ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.buildTopTree_allFFresh secret ∅
      ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.allFFresh_empty r hr
    have hsplit : Ev secret ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck r.2
        (fun x => excessGB r.1 x.1) =
        Ev secret ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck r.2 (fun _ => excessG r.1) +
        Ev secret ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck r.2 (fun x => if x.1 then 0 else 1) *
          excessWeight SigGolfCandidate.Research.SharedForest.expandWorstCost := by
      unfold Ev excessGB
      rw [← expectedValue_mul_const, ← expectedValue_add]
    rw [hsplit]
    exact add_le_add (Ev_const_le secret _ _ _)
      (mul_le_mul' (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.Ev_lowerCheck_false secret r.2 hfresh hfreshF)
        le_rfl)
  refine le_trans (expectedValue_mono_of_support hinner) ?_
  have hadd : Ev secret buildTopTree ∅ (fun r => excessG r.1 + ENNReal.ofReal (1 / 2 ^ 150) *
        excessWeight SigGolfCandidate.Research.SharedForest.expandWorstCost) =
      Ev secret buildTopTree ∅ (fun r => excessG r.1) + Ev secret buildTopTree ∅ (fun _ =>
        ENNReal.ofReal (1 / 2 ^ 150) * excessWeight SigGolfCandidate.Research.SharedForest.expandWorstCost) := by
    unfold Ev
    rw [expectedValue_add]
  change Ev secret buildTopTree ∅ (fun r => excessG r.1 + ENNReal.ofReal (1 / 2 ^ 150) *
        excessWeight SigGolfCandidate.Research.SharedForest.expandWorstCost) ≤ 2
  rw [hadd]
  calc _ ≤ (ENNReal.ofReal (191 / 100) + ENNReal.ofReal (1 / 2 ^ 135) * ENNReal.ofReal 4) +
        ENNReal.ofReal (1 / 2 ^ 150) * ENNReal.ofReal (2 ^ 19) :=
        add_le_add (Ev_excessG_le secret hpre hnum)
          ((Ev_const_le secret _ _ _).trans (mul_le_mul' le_rfl excessWeight_worst_le))
    _ = ENNReal.ofReal (191 / 100 + 1 / 2 ^ 135 * 4 + 1 / 2 ^ 150 * 2 ^ 19) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by norm_num) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 2 := by norm_num

/-- **img-v6 / U16b expand excess moment** (statement unchanged). -/
theorem expand_excess_moment (secret : BitVec 256) (message : Message)
    (hsign : ∀ cache, HashOnly (sign cache message)) (hexp : ∀ pk sig, HashOnly (expand message pk sig))
    (hrest : ∀ levels, HashOnly (keygenRest levels))
    (hpre : TopPrefixOK secret) (hnum : ExpandExcessNumeric19) :
    expectedValue (roRun secret (jointCounts keygen (fun keys => sign keys.2 message)
      (fun keys sig => expand message keys.1 sig)) ∅)
      (fun r => (2 : ℝ≥0∞) ^ ((8 / 7 : ℝ) * ((r.1.2 - r.1.1 : ℕ) : ℝ) / 1048576)) ≤ 2 :=
  expand_excess_moment_of secret message (expand message) hsign hexp hrest hpre hnum
    (fun answers sig hs => expand_cost_le_sign_field answers message sig hs)

end SigGolfCandidate.Research.SharedExpansionV6
end

namespace SigGolfCandidate.Research.SharedSigningBudget
open OracleComp OracleSpec ENNReal
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling SigGolfCandidate.T3.Freshness
open SigGolfCandidate.Research.SharedForest
open ClaudeWCT.WCT9 ClaudeWCT.W9.T3.CanonicalSearch ClaudeWCT.W9.T3.PairRows
open ClaudeWCT.Numerics.CanonicalCompression
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Shared forest queries leave every WOTS encoding row fresh. -/
theorem buildForest_preserves_rows (secret : BitVec 256) (index stage : Nat)
    (selected : ForestSelection) (words : ForestWords) (cache : RCache)
    (hfresh : RowsFreshFrom stage cache)
    (result : (ForestOpening × PairRoot) × RCache)
    (hr : result ∈ support (roRun secret (buildForest index selected words) cache)) :
    RowsFreshFrom stage result.2 := by
  intro lay hl tree leaf left right counter hc
  rw [preserves secret _ _ (ClaudeWCT.W9.T3.Freshness.Paired.avoids_buildForest secret _
    (rowQ_pairTrial ..).searchQ index selected words) cache result hr]
  exact hfresh lay hl tree leaf left right counter hc

/-- Fixed forest/root preparation and the certified canonical searches compose (U16b: the prepared roots cost
`z^80704` and the 42 ground node factors `groundE`). -/
theorem V_signFromOutput_certified (secret : BitVec 256) (cache : SigGolfCandidate.T3.Cache)
    (rho : Digest) (counter : BitVec 32) (output : HashOutput) (rcache : RCache)
    (hfresh : RowsFreshFrom 0 rcache) (hg : ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.AllGFresh rcache)
    (hf : ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.AllFFresh rcache) :
    V secret SigGolfCandidate.T3.Budgets.signingZ
      (signFromOutput cache rho counter output) rcache ≤
      SigGolfCandidate.T3.Budgets.signingZ^112003 * (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE *
        (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE *
          (ClaudeWCT.W9.T3.CanonicalSearch.LocalRoute.initialValue (requiredCredit (SigGolfCandidate.T3.hyperIndex (digestIndex output)))
            (SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave (SigGolfCandidate.T3.hyperIndex (digestIndex output)) 1)
            (SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave (SigGolfCandidate.T3.hyperIndex (digestIndex output)) 2)
            (SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave (SigGolfCandidate.T3.hyperIndex (digestIndex output)) 3)))) := by
  have h := V_signFromOutput_fixed secret SigGolfCandidate.T3.Budgets.signingZ
    (SigGolfCandidate.T3.Budgets.signingZ^168 * (ClaudeWCT.W9.T3.CanonicalSearch.LocalRoute.initialValue (requiredCredit (SigGolfCandidate.T3.hyperIndex (digestIndex output)))
            (SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave (SigGolfCandidate.T3.hyperIndex (digestIndex output)) 1)
            (SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave (SigGolfCandidate.T3.hyperIndex (digestIndex output)) 2)
            (SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave (SigGolfCandidate.T3.hyperIndex (digestIndex output)) 3)))
    (SigGolfCandidate.T3.Budgets.signingZ^80704 * ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE)
    cache rho counter output rcache
    (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.V_buildForest_U16 secret (digestIndex output)
      (digestIndex_lt output) _ _ rcache hf) ?_ ?_
  · refine h.trans (le_of_eq ?_)
    rw [show 112003 = 31131 + 80704 + 168 by decide, pow_add, pow_add]
    ac_rfl
  · intro forest hforest
    exact ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.V_prepareRoots_U16 secret (SigGolfCandidate.T3.hyperIndex (digestIndex output))
      (SigGolfCandidate.T3.hyperIndex_lt _) forest.2
      (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.prepFresh_of_all _ (SigGolfCandidate.T3.hyperIndex_lt _) _
        (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.buildForest_allGFresh secret _ _ _ rcache hg forest hforest))
  · intro forest hforest prepared hprepared
    exact V_searchPreparedLayers_certified secret cache (SigGolfCandidate.T3.hyperIndex (digestIndex output)) prepared.1 forest.1.2 prepared.2
      (prepareRoots_preserves_rows secret (SigGolfCandidate.T3.hyperIndex (digestIndex output)) 0 forest.2
        (buildForest_preserves_rows secret (digestIndex output) 0 _ _ rcache hfresh forest hforest)
        prepared hprepared)
end SigGolfCandidate.Research.SharedSigningBudget


namespace SigGolfCandidate.Research.SharedForest
open OracleComp OracleSpec SigGolfCandidate.T3 ClaudeWCT.WCT9 ENNReal
open SigGolfCandidate.T3.Correctness
open ClaudeWCT.W9.T3.CanonicalSearch ClaudeWCT.W9.T3.QuerySpace
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable local instance : SampleableType (SearchKey → HashOutput) := ClaudeWCT.W9.T3.Presampling.tableSampler

theorem sharedDigestSearch_eq_run (rho : Digest) (message : Message) (counter fuel : Nat) :
    sharedDigestSearch rho message counter fuel=DigestGeneric.run digestAccepted rho message counter fuel := by
  induction fuel generalizing counter with
  | zero => rfl
  | succ fuel ih => simp only [sharedDigestSearch,DigestGeneric.run,ih]

theorem sharedDigestSearch_table_failure (outputsFallback : Answers) (rho : Digest) (message : Message) :
    Pr[fun outputs => evalWithAnswerFn (ClaudeWCT.W9.T3.Presampling.tableAnswers outputs outputsFallback)
      (sharedDigestSearch rho message 0 digestAttemptLimit)=none |
      ($ᵗ (SearchKey → HashOutput) : ProbComp _)]≤1/(2:ENNReal)^400 := by
  simp_rw [sharedDigestSearch_eq_run]
  rw [DigestGeneric.run_table_failure _ _ (by rfl)]
  exact DigestGeneric.failure_power_400 _ ClaudeWCT.Bank.Paired.digestAccepted_acceptance_lower

end SigGolfCandidate.Research.SharedForest


namespace SigGolfCandidate.Research.SharedForest
open OracleComp OracleSpec SigGolfCandidate.T3 ClaudeWCT.WCT9 ENNReal
open SigGolfCandidate.T3.Correctness
open ClaudeWCT.W9.T3.CanonicalSearch ClaudeWCT.W9.T3.QuerySpace
open SigGolfCandidate.T3.Budgets (zeroAnswers)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable local instance : SampleableType (SearchKey → HashOutput) := ClaudeWCT.W9.T3.Presampling.tableSampler

def TableGoodForNonces (nonces : Message → Digest) (outputs : SearchKey → HashOutput) : Prop :=
  (∀ message, evalWithAnswerFn (ClaudeWCT.W9.T3.Presampling.tableAnswers outputs zeroAnswers)
    (sharedDigestSearch (nonces message) message 0 digestAttemptLimit)≠none) ∧
  ContextGood (ClaudeWCT.W9.T3.Presampling.tableAnswers outputs zeroAnswers)

theorem not_tableGoodForNonces (nonces : Message → Digest) (outputs : SearchKey → HashOutput) :
    ¬TableGoodForNonces nonces outputs ↔
    (∃ message, evalWithAnswerFn (ClaudeWCT.W9.T3.Presampling.tableAnswers outputs zeroAnswers)
      (sharedDigestSearch (nonces message) message 0 digestAttemptLimit)=none) ∨
    (∃ context, ContextFailed context (ClaudeWCT.W9.T3.Presampling.tableAnswers outputs zeroAnswers)) := by
  classical
  simp only [TableGoodForNonces,ContextGood,not_and_or,not_forall,ne_eq,not_not]

theorem tableGoodForNonces_failure (nonces : Message → Digest) :
    Pr[fun outputs => ¬TableGoodForNonces nonces outputs |
      ($ᵗ (SearchKey → HashOutput) : ProbComp _)]≤1/(2:ENNReal)^138 := by
  simp_rw [not_tableGoodForNonces]
  exact all_search_failure_small ($ᵗ (SearchKey → HashOutput) : ProbComp _)
    (fun message outputs => evalWithAnswerFn (ClaudeWCT.W9.T3.Presampling.tableAnswers outputs zeroAnswers)
      (sharedDigestSearch (nonces message) message 0 digestAttemptLimit)=none)
    (fun context outputs => ContextFailed context (ClaudeWCT.W9.T3.Presampling.tableAnswers outputs zeroAnswers))
    (by simp [Message,Fintype.card_bitVec])
    (fun message => sharedDigestSearch_table_failure zeroAnswers (nonces message) message)
    context_table_failure

end SigGolfCandidate.Research.SharedForest


namespace SigGolfCandidate.Research.SharedForest
open OracleComp OracleSpec SigGolfCandidate.T3 ClaudeWCT.WCT9
open SigGolfCandidate.T3.Correctness
open ClaudeWCT.W9.T3.CanonicalSearch ClaudeWCT.W9.T3.QuerySpace
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem sharedDigestSearch_none_agreement (outputs : SearchKey → HashOutput) (answers fallback : Answers)
    (hagree : ClaudeWCT.W9.T3.Budgets.SearchAgreement outputs answers) (rho : Digest) (message : Message) :
    evalWithAnswerFn answers (sharedDigestSearch rho message 0 digestAttemptLimit)=none ↔
      evalWithAnswerFn (ClaudeWCT.W9.T3.Presampling.tableAnswers outputs fallback)
        (sharedDigestSearch rho message 0 digestAttemptLimit)=none := by
  simp_rw [sharedDigestSearch_eq_run]
  exact (DigestGeneric.run_none_agreement _ _ (by rfl) outputs answers hagree rho message).trans
    (DigestGeneric.run_none_table _ _ (by rfl) outputs fallback rho message).symm

end SigGolfCandidate.Research.SharedForest


namespace SigGolfCandidate.Research.SharedForest
open OracleComp OracleSpec SigGolfCandidate.T3 ClaudeWCT.WCT9
open SigGolfCandidate.T3.Correctness
open ClaudeWCT.W9.T3.CanonicalSearch ClaudeWCT.W9.T3.QuerySpace
open SigGolfCandidate.T3.Budgets (zeroAnswers)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem tableGoodForNonces_signing (outputs : SearchKey → HashOutput) (answers : Answers)
    (nonces : Message → Digest) (hgood : TableGoodForNonces nonces outputs)
    (hagree : ClaudeWCT.W9.T3.Budgets.SearchAgreement outputs answers)
    (hnonce : ∀ message, evalWithAnswerFn answers (privateNonce message)=nonces message) :
    SigningComplete answers (evalWithAnswerFn answers SigGolfCandidate.T3.keygen).2 := by
  have hcontext : ContextGood answers :=
    (contextGood_agreement outputs answers zeroAnswers hagree).mpr hgood.2
  have hc := (SigGolfCandidate.T3.Correctness.keygen_correct answers).2.2
  have hm : (evalWithAnswerFn answers SigGolfCandidate.T3.keygen).2.tag=
      evalWithAnswerFn answers (privateMac (evalWithAnswerFn answers SigGolfCandidate.T3.keygen).2.region) := hc
  intro message
  apply sign_complete answers hcontext _ message hm.symm
  intro hd
  rw [hnonce message] at hd
  exact hgood.1 message ((sharedDigestSearch_none_agreement outputs answers zeroAnswers hagree _ _).mp hd)

end SigGolfCandidate.Research.SharedForest


namespace SigGolfCandidate.Research.SharedForest
open OracleComp OracleSpec SigGolfCandidate.T3 ClaudeWCT.WCT9
open SigGolfCandidate.T3.SourceReplay
open ClaudeWCT.W9.T3.SourceReplay
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

@[aesop safe apply] theorem hashOnly_sharedOuterHash (coord index heap : Nat) (left right : Digest) :
    HashOnly (sharedOuterHash coord index heap left right) := by
  unfold sharedOuterHash
  split
  · exact hashOnly_shortHash _
  · unfold highHash
    exact hashOnly_bind (hashOnly_publicHash _) fun _ => hashOnly_pure _
theorem hashOnly_ftsNonceSearch (coord index heap : Nat) (left right : Digest) :
    ∀ fuel n, HashOnly (ftsNonceSearch coord index heap left right fuel n) := by
  intro fuel
  induction fuel with
  | zero => intro n; unfold ftsNonceSearch ftsNodeHashN
            exact hashOnly_bind (hashOnly_ftsHash _ _) fun _ => hashOnly_pure _
  | succ fuel ih =>
      intro n; unfold ftsNonceSearch
      refine hashOnly_bind (by unfold ftsNodeHashN; exact hashOnly_ftsHash _ _) fun _ => ?_
      split
      · exact hashOnly_pure _
      · exact ih _
theorem hashOnly_ftsNodeAt (coord index heap : Nat) (left right : Digest) :
    HashOnly (ftsNodeAt coord index heap left right) := by
  unfold ftsNodeAt
  split
  · exact hashOnly_map _ (hashOnly_wctNodeHashH _ _ _ _ _)
  · exact hashOnly_ftsNonceSearch _ _ _ _ _ _ _
@[aesop safe apply] theorem hashOnly_sharedNode (first : Bool) (coord index heap : Nat)
    (pads : Nat → PairRoot) (left right : Digest) :
    HashOnly (sharedNode first coord index heap pads left right) := by
  unfold sharedNode
  split
  · exact hashOnly_sharedOuterHash _ _ _ _ _
  · split
    · split
      · unfold highHash
        exact hashOnly_bind (hashOnly_publicHash _) fun _ => hashOnly_pure _
      · exact hashOnly_shortHash _
    · exact hashOnly_map _ (hashOnly_ftsNodeAt _ _ _ _ _)
theorem hashOnly_sharedNodeAt (first : Bool) (coord index heap : Nat)
    (pads : Nat → PairRoot) (left right : Digest) :
    HashOnly (sharedNodeAt first coord index heap pads left right) := by
  unfold sharedNodeAt
  split
  · exact hashOnly_map _ (hashOnly_sharedNode _ _ _ _ _ _ _)
  · exact hashOnly_ftsNodeAt _ _ _ _ _
/-- C52: the recovered chain ends (chains 1..5, then the H chain 0 with pads `(pad, e1)`) only hash. -/
theorem hashOnly_recoverEndsH (index coord selected : Nat) (word : Rank) (values : Fin 6 → Digest)
    (pad : Digest) : HashOnly (recoverEndsH index coord selected word values pad) := by
  unfold recoverEndsH
  refine hashOnly_bind (hashOnly_mapM _ _ (fun _ => ClaudeWCT.W9.T3.SourceReplay.hashOnly_chain _ _ _ _ _ _ _))
    fun _ => ?_
  exact hashOnly_bind (ClaudeWCT.W9.T3.SourceReplay.hashOnly_chainC _ _ _ _ _ _ _ _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_recoverSharedInner (first : Bool) (index coord : Nat) (selected : Child)
    (word : Rank) (values : Fin 6 → Digest) (path : Nat → Digest) (prev : PairRoot) :
    HashOnly (recoverSharedInner first index coord selected word values path prev) := by
  unfold recoverSharedInner
  refine hashOnly_bind (hashOnly_recoverEndsH _ _ _ _ _ _) fun _ => ?_
  refine hashOnly_bind (hashOnly_leafHashH _ _ _ _ _ _) fun _ => ?_
  exact hashOnly_foldlM _ _ (fun _ _ => hashOnly_bind (hashOnly_sharedNodeAt _ _ _ _ _ _ _) fun _ => hashOnly_pure _) _
theorem hashOnly_recoverSharedOuter (index coord : Nat) (selected : Child) (word : Rank)
    (values : Fin 6 → Digest) (path : Nat → Digest) (prev : PairRoot) :
    HashOnly (recoverSharedOuter index coord selected word values path prev) := by
  unfold recoverSharedOuter
  refine hashOnly_bind (hashOnly_recoverSharedInner _ _ _ _ _ _ _ _) fun _ => ?_
  exact hashOnly_bind (hashOnly_sharedOuterHash _ _ _ _ _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_recoverPair (index pair : Nat) (s : Selection) (aWord bWord : Rank)
    (opened : PairOpening) (prev : PairRoot) : HashOnly (recoverPair index pair s aWord bWord opened prev) := by
  unfold recoverPair
  refine hashOnly_bind (hashOnly_recoverSharedInner _ _ _ _ _ _ _ _) fun _ => ?_
  exact hashOnly_bind (hashOnly_recoverSharedOuter _ _ _ _ _ _ _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_recoverSingleton (index : Nat) (selected : Child) (word : Rank)
    (opened : SingletonOpening) (prev : PairRoot) : HashOnly (recoverSingleton index selected word opened prev) := by
  unfold recoverSingleton
  refine hashOnly_bind (hashOnly_recoverSharedInner _ _ _ _ _ _ _ _) fun _ => ?_
  exact hashOnly_bind (hashOnly_sharedOuterHash _ _ _ _ _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_recoverForest (index : Nat) (selected : ForestSelection) (words : ForestWords)
    (opened : ForestOpening) : HashOnly (recoverForest index selected words opened) := by
  unfold recoverForest
  exact hashOnly_bind (hashOnly_foldlM _ _ (fun _ _ => hashOnly_bind (hashOnly_recoverPair _ _ _ _ _ _ _)
    fun _ => hashOnly_pure _) _) fun _ => hashOnly_bind (hashOnly_recoverSingleton _ _ _ _ _) fun _ => hashOnly_pure _
theorem hashOnly_recoverSharedInnerN (first : Bool) (index coord : Nat) (selected : Child)
    (word : Rank) (values : Fin 6 → Digest) (path : Nat → Digest) (n n16 : Nat) (prev : PairRoot) :
    HashOnly (recoverSharedInnerN first index coord selected word values path n n16 prev) := by
  unfold recoverSharedInnerN
  refine hashOnly_bind (hashOnly_recoverEndsH _ _ _ _ _ _) fun _ => ?_
  refine hashOnly_bind (hashOnly_leafHashH _ _ _ _ _ _) fun _ => ?_
  refine hashOnly_foldlM _ _ (fun _ _ => ?_) _
  unfold sharedNodeN
  dsimp only
  split_ifs <;> first | exact hashOnly_shortHash _ | (unfold ftsNodeHashN; exact hashOnly_ftsHash _ _) |
    exact hashOnly_sharedNode _ _ _ _ _ _ _
theorem hashOnly_recoverForestN (index : Nat) (selected : ForestSelection) (words : ForestWords)
    (opened : ForestOpening) (nonces nonces16 : List Nat) :
    HashOnly (recoverForestN index selected words opened nonces nonces16) := by
  unfold recoverForestN
  refine hashOnly_bind (hashOnly_foldlM _ _ (fun _ _ => ?_) _) fun _ => ?_
  · unfold recoverPairN
    refine hashOnly_bind (hashOnly_recoverSharedInnerN _ _ _ _ _ _ _ _ _ _) fun _ => ?_
    unfold recoverSharedOuterN
    refine hashOnly_bind (hashOnly_recoverSharedInnerN _ _ _ _ _ _ _ _ _ _) fun _ => ?_
    exact hashOnly_bind (hashOnly_sharedOuterHash _ _ _ _ _) fun _ => hashOnly_pure _
  · unfold recoverSingletonN
    refine hashOnly_bind (hashOnly_recoverSharedInnerN _ _ _ _ _ _ _ _ _ _) fun _ => ?_
    exact hashOnly_bind (hashOnly_sharedOuterHash _ _ _ _ _) fun _ => hashOnly_pure _
@[aesop safe apply] theorem hashOnly_layerCounterSearchAt (lay : Layer) (floor tree leaf : Nat)
    (msg : LayerMsg) (counter fuel : Nat) :
    HashOnly (CanonicalPolicy.layerCounterSearchAt lay floor tree leaf msg counter fuel) := by
  induction fuel generalizing counter with
  | zero => unfold CanonicalPolicy.layerCounterSearchAt; exact hashOnly_pure _
  | succ fuel ih =>
    unfold CanonicalPolicy.layerCounterSearchAt
    refine hashOnly_bind (SigGolfCandidate.T3.SourceReplay.hashOnly_publicHash _) fun result => ?_
    split
    · exact ih _
    · exact hashOnly_pure _
@[aesop safe apply] theorem hashOnly_recoverHintedLayers (sig : Signature) (index : Nat) (other : Digest)
    (n : Nat) (msg : LayerMsg) : HashOnly (recoverHintedLayers sig index other n msg) := by
  induction n generalizing msg with
  | zero => unfold recoverHintedLayers; exact hashOnly_pure _
  | succ n ih =>
    unfold recoverHintedLayers
    refine hashOnly_bind (hashOnly_layerCounterSearchAt _ _ _ _ _ _ _) fun result => ?_
    rcases result with _ | ⟨counter,digits,low⟩
    · exact hashOnly_pure _
    · dsimp only
      split
      · refine hashOnly_bind (hashOnly_topFoldN _ _ _) fun p => ?_
        rcases p with ⟨_, _⟩
        exact hashOnly_bind (hashOnly_topNode _ _ _) fun _ => hashOnly_pure _
      · refine hashOnly_bind (hashOnly_recoverLayerPairW _ _ _ _) fun r => ?_
        rcases r with ⟨pair, ns⟩
        refine hashOnly_bind (ih _) fun previous => ?_
        cases previous <;> exact hashOnly_pure _
@[aesop safe apply] theorem hashOnly_sharedDigestSearch (rho : Digest) (message : Message) (counter fuel : Nat) :
    HashOnly (sharedDigestSearch rho message counter fuel) := by
  induction fuel generalizing counter with
  | zero => unfold sharedDigestSearch; exact hashOnly_pure _
  | succ fuel ih =>
    unfold sharedDigestSearch
    refine hashOnly_bind (hashOnly_digest _ _ _) fun output => ?_
    split
    · exact hashOnly_pure _
    · exact ih _
@[aesop safe apply] theorem hashOnly_signPayload (cache : SigGolfCandidate.T3.Cache) (message : Message) :
    HashOnly (signPayload cache message) := by
  rw [ClaudeWCT.Bank.Paired.signPayload_factor]
  refine hashOnly_bind (hashOnly_privateNonce _) fun rho => ?_
  refine hashOnly_bind (hashOnly_sharedDigestSearch _ _ _ _) fun found => ?_
  rcases found with _ | ⟨counter,output⟩
  · exact hashOnly_pure _
  · exact ClaudeWCT.Bank.Paired.payHashOnly cache rho output
@[aesop safe apply] theorem hashOnly_sign (cache : SigGolfCandidate.T3.Cache) (message : Message) :
    HashOnly (sign cache message) := by
  unfold sign
  refine hashOnly_bind (hashOnly_privateMac _) fun _ => ?_
  split
  · exact hashOnly_pure _
  · exact hashOnly_signPayload _ _
@[aesop safe apply] theorem hashOnly_expand (message : Message) (pk : Digest) (sig : Signature) :
    HashOnly (expand message pk sig) := by
  unfold expand expandFill
  split
  · exact hashOnly_pure _
  · refine hashOnly_bind (hashOnly_sharedDigestSearch _ _ _ _) fun found => ?_
    rcases found with _ | ⟨counter,output⟩
    · exact hashOnly_pure _
    · refine hashOnly_bind (hashOnly_recoverForest _ _ _ _) fun forest => ?_
      refine hashOnly_bind (hashOnly_recoverHintedLayers _ _ _ _ _) fun layers => ?_
      cases layers
      · exact hashOnly_pure _
      · dsimp only
        split
        · exact hashOnly_pure _
        · split
          · exact hashOnly_pure _
          · refine hashOnly_bind (hashOnly_searchTop _ _ _ _ _ _) fun found => ?_
            cases found <;> exact hashOnly_pure _
@[aesop safe apply] theorem hashOnly_verifyLayers (w : Witness) (index n : Nat) (msg : LayerMsg) :
    HashOnly (verifyLayers w index n msg) := by
  induction n generalizing msg with
  | zero => unfold verifyLayers; exact hashOnly_pure _
  | succ n ih =>
    unfold verifyLayers
    dsimp only
    split
    · exact hashOnly_pure _
    · refine hashOnly_bind (hashOnly_verificationHash _ _ _) fun answer => ?_
      split
      · exact hashOnly_verifyTopN _ _ _ _
      · split
        · refine hashOnly_bind (hashOnly_recoverLayerPairGuardV _ _ _ _ _ _) fun found => ?_
          cases found
          · exact hashOnly_pure _
          · exact ih _
        · exact hashOnly_pure _
@[aesop safe apply] theorem hashOnly_verify (message : Message) (pk : Digest) (w : Witness) :
    HashOnly (verify message pk w) := by
  unfold verify
  split
  · exact hashOnly_pure _
  · refine hashOnly_bind (hashOnly_digest _ _ _) fun output => ?_
    split
    · exact hashOnly_pure _
    · refine hashOnly_bind (hashOnly_recoverForestN _ _ _ _ _ _) fun forest => ?_
      refine hashOnly_bind (hashOnly_verifyLayers _ _ _ _) fun root => ?_
      cases root <;> exact hashOnly_pure _
end SigGolfCandidate.Research.SharedForest

namespace ClaudeWCT.W9.T3.Completeness.Paired
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload
open SigGolfCandidate.T3.Correctness
open SigGolfCandidate.T3.SourceReplay
open SigGolfCandidate.Research.SharedForest
open ClaudeWCT.W9.T3.QuerySpace
open SphincsSecurity.Completeness
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable local instance : SampleableType (SearchKey → HashOutput) := Presampling.tableSampler
noncomputable local instance : SampleableType NonceSampling.NonceOutputs := NonceSampling.nonceSampler

noncomputable def honestProgram (message : Message) : M Bool := do
  let keys ← keygen
  let sig ← sign keys.2 message
  match sig with
  | none => pure false
  | some sig =>
    let witness ← expand message keys.1 sig
    match witness with
    | none => pure false
    | some witness => verify message keys.1 witness

noncomputable def everyMessageProgram : M Bool :=
  (Finset.univ : Finset Message).toList.foldlM (fun accepted message => do
    let result ← honestProgram message
    pure (accepted && result)) true

theorem honestProgram_true (answers : Answers) (message : Message)
    (hcomplete : SigningComplete answers (evalWithAnswerFn answers keygen).2) (htree : TopTreeOK answers)
    (hlower : LowerTreesOK answers) :
    evalWithAnswerFn answers (honestProgram message)=true := by
  obtain ⟨sig,hs⟩ := hcomplete message
  have hc := keygen_correct answers
  obtain ⟨w,he,hv⟩ := sign_expands answers _ hc.2.1 htree hlower message sig hs
  rw [←hc.1] at he hv
  simp only [honestProgram,evalWithAnswerFn_bind,hs,he,hv]

theorem hashOnly_honestProgram (message : Message) : HashOnly (honestProgram message) := by
  unfold honestProgram
  refine hashOnly_bind hashOnly_keygen fun keys => ?_
  refine hashOnly_bind (SigGolfCandidate.Research.SharedForest.hashOnly_sign keys.2 message) fun sig => ?_
  cases sig
  · exact hashOnly_pure _
  · refine hashOnly_bind (SigGolfCandidate.Research.SharedForest.hashOnly_expand _ _ _) fun witness => ?_
    cases witness
    · exact hashOnly_pure _
    · exact SigGolfCandidate.Research.SharedForest.hashOnly_verify _ _ _

theorem hashOnly_everyMessageProgram : HashOnly everyMessageProgram :=
  hashOnly_foldlM _ _ (fun _ message => hashOnly_bind (hashOnly_honestProgram message) fun _ => hashOnly_pure _) _

theorem everyMessageProgram_true_of_complete (answers : Answers)
    (hcomplete : SigningComplete answers (evalWithAnswerFn answers keygen).2) (htree : TopTreeOK answers)
    (hlower : LowerTreesOK answers) :
    evalWithAnswerFn answers everyMessageProgram=true := by
  have hall := fun message => honestProgram_true answers message hcomplete htree hlower
  have hf : ∀ messages : List Message, ∀ accepted : Bool,
      evalWithAnswerFn answers (messages.foldlM (fun accepted message => do
        let result ← honestProgram message
        pure (accepted && result)) accepted)=accepted := by
    intro messages
    induction messages with
    | nil => intro accepted; rfl
    | cons message messages ih =>
      intro accepted
      simp only [List.foldlM_cons,evalWithAnswerFn_bind,evalWithAnswerFn_pure,hall,Bool.and_true]
      exact ih accepted
  exact hf _ true

/- img-v6: the failure bound and `source_completeness` moved to `Final/CompletenessV6.lean` (cap exhaustion). -/
end ClaudeWCT.W9.T3.Completeness.Paired


namespace SigGolfCandidate.Research.SharedSigningBudget
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling
open SigGolfCandidate.Research.SharedForest
open SigGolfCandidate.T3.Budgets (signingZ signingZ_pow)
open ClaudeWCT.W9.T3.CanonicalSearch ClaudeWCT.W9.T3.PairRows
open ClaudeWCT.Numerics.CanonicalCompression
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

end SigGolfCandidate.Research.SharedSigningBudget
open OracleComp OracleSpec
set_option backward.isDefEq.respectTransparency false
namespace ClaudeWCT.W9.T3.CanonicalSearch
open ClaudeWCT.W9.T3.PairRows
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem RowsFreshFrom.cacheQuery_digest {stage : Nat} {cache : RCache}
    (h : RowsFreshFrom stage cache) (rho : Digest) (message : Message) (counter : Nat) (answer : HashOutput) :
    RowsFreshFrom stage (cache.cacheQuery (digestTrial rho message counter) answer) := by
  intro lay hl tree leaf left right c hc
  rw [QueryCache.cacheQuery_of_ne]
  · exact h lay hl tree leaf left right c hc
  · exact pairTrial_ne_digestTrial lay tree leaf left right c rho message counter
end ClaudeWCT.W9.T3.CanonicalSearch

namespace ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling
open SigGolfCandidate.T3.QuerySpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem AllGFresh.cacheQuery_digest {cache : RCache} (h : AllGFresh cache)
    (rho : Digest) (message : Message) (counter : Nat) (answer : HashOutput) :
    AllGFresh (cache.cacheQuery (digestTrial rho message counter) answer) := by
  intro lay tree heap hp n left right
  rw [QueryCache.cacheQuery_of_ne]
  · exact h lay tree heap hp n left right
  · exact (gq_ne (queryHeader_digest rho message counter)
      (digestHeader_ne_ground _ (by have := hp.h16; omega))
      (gQ_gTrial (by have := hp.l1; omega) tree heap n left right)).symm
end ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh

namespace ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling
open SigGolfCandidate.T3.QuerySpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem AllFFresh.cacheQuery_digest {cache : RCache} (h : AllFFresh cache)
    (rho : Digest) (message : Message) (counter : Nat) (answer : HashOutput) :
    AllFFresh (cache.cacheQuery (digestTrial rho message counter) answer) := by
  intro coord index heap hp n left right
  rw [QueryCache.cacheQuery_of_ne]
  · exact h coord index heap hp n left right
  · exact (fq_ne (queryHeader_digest rho message counter)
      (digestHeader_ne_fts _ hp) (fTrial_header coord index heap n left right)).symm
end ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh

namespace SigGolfCandidate.Research.SharedSigningBudget
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling SigGolfCandidate.T3.Cost
open SigGolfCandidate.T3.Budgets (V_bind_bounded)
open ClaudeWCT.WCT9 ClaudeWCT.W9.T3.CanonicalSearch
open SphincsSecurity.Completeness
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false

theorem V_signPayload_weighted (secret : BitVec 256) (z B : ENNReal) (hz : 1 ≤ z) (hB : 1 ≤ B)
    (score : HashOutput → ENNReal) (G : RCache → Prop)
    (cache : SigGolfCandidate.T3.Cache) (message : Message) (rcache : RCache)
    (hG : ∀ rho rc, G rc → ∀ counter, counter < 2^32 → ∀ answer,
      G (rc.cacheQuery (digestTrial rho message counter) answer))
    (hnonce : ∀ nonce ∈ support (roRun secret (privateNonce message) rcache),
      G nonce.2 ∧ ∀ c, c < 2^32 → nonce.2 (digestTrial nonce.1 message c) = none)
    (hnext : ∀ rho counter output rc, G rc →
      V secret z (SharedForest.signFromOutput cache rho counter output) rc ≤ score output)
    (hstep : z * (acceptedWeight (DigestGeneric.decoder SharedForest.digestAccepted) score +
      failMass (DigestGeneric.decoder SharedForest.digestAccepted) * B) ≤ B) :
    V secret z (SharedForest.signPayload cache message) rcache ≤ z^2 * B := by
  unfold SharedForest.signPayload
  refine V_bind_bounded secret z _ _ rcache (z^2) B
    (V_of_bound (bound_privateNonce message) secret z hz rcache) ?_
  intro nonce hn
  obtain ⟨hg, hfresh⟩ := hnonce nonce hn
  rw [SharedForest.sharedDigestSearch_eq_run, DigestGeneric.run_public]
  apply V_search_bind secret z B (digestTrial nonce.1 message)
    (DigestGeneric.decoder SharedForest.digestAccepted)
    (fun c value => (BitVec.ofNat 32 c, value)) _ score G (2^32)
  · intro counter _
    exact digestTrial_length nonce.1 message counter
  · intro left right hl hr he
    exact digestTrial_injective nonce.1 message hl hr he
  · intro rc hrc counter hc answer
    exact hG nonce.1 rc hrc counter hc answer
  · intro rc _
    simpa only [V_pure] using hB
  · intro rc hrc counter hc answer value _
    refine (V_bind_bounded secret z _ _ _ (score value) 1
      (hnext nonce.1 (BitVec.ofNat 32 counter) value _ (hG nonce.1 rc hrc counter hc answer)) ?_).trans_eq (mul_one _)
    intro result _
    cases result.1 <;> simp only [V_pure, le_refl]
  · exact hstep
  · simp only [Nat.zero_add]
    exact digestAttemptLimit_le
  · exact hg
  · intro c _ hc
    exact hfresh c hc

end SigGolfCandidate.Research.SharedSigningBudget
namespace SigGolfCandidate.Research.SharedSigningBudget
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open ClaudeWCT.WCT9 (digestIndex digestIndex_lt)
open SigGolfCandidate.T3 SigGolfCandidate.T3.Sampling
open SigGolfCandidate.Research.SharedForest
open SigGolfCandidate.T3.Budgets (signingZ signingZ_pow)
open ClaudeWCT.W9.T3.CanonicalSearch ClaudeWCT.W9.T3.PairRows
open ClaudeWCT.Numerics.CanonicalCompression
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable def digestMoment : ENNReal := (ftsBound:ENNReal)/scale
/-- U16b: 112322 − 42 fixed compressions, the 42 ground node factors and the initial bound. -/
noncomputable def postMoment : ENNReal :=
  signingZ^112003*(ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE*(ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE*
    ((ClaudeWCT.Numerics.LocalRoute.Tables.meanInitial:ENNReal)/scale)))
noncomputable def payloadMoment : ENNReal := signingZ^2*(digestMoment*postMoment)
noncomputable def signingMoment : ENNReal := signingZ^2*payloadMoment

theorem digestMoment_ge_one : 1 ≤ digestMoment := by
  apply (ENNReal.toReal_le_toReal (by simp) (by unfold digestMoment scale; finiteness)).mp
  norm_num [digestMoment,ENNReal.toReal_div,ftsBound,scale]

theorem mG_ge_one (b : Nat) (h1 : 1 ≤ b) (h3 : b ≤ 5) : 1 ≤ ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.mG b := by
  unfold ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.mG
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  interval_cases b <;> norm_num [ClaudeWCT.Numerics.TopZero.groundM, scale]

theorem groundE_ge_one : 1 ≤ ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE := by
  unfold ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE
  exact one_le_mul (one_le_mul (one_le_mul (one_le_pow₀ (mG_ge_one 1 le_rfl (by norm_num)))
    (one_le_pow₀ (mG_ge_one 2 (by norm_num) (by norm_num)))) (one_le_pow₀ (mG_ge_one 3 (by norm_num) (by norm_num))))
    (one_le_pow₀ (mG_ge_one 4 (by norm_num) (by norm_num)))

theorem ftsE_ge_one : 1 ≤ ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE := by
  unfold ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE
  exact one_le_mul (one_le_pow₀ (mG_ge_one 1 le_rfl (by norm_num))) (one_le_pow₀ (mG_ge_one 2 (by norm_num) (by norm_num)))

theorem postMoment_ge_one : 1 ≤ postMoment := by
  apply one_le_mul (one_le_pow₀ (SigGolfCandidate.Budget.one_le_zOf _))
  refine one_le_mul groundE_ge_one (one_le_mul ftsE_ge_one ?_)
  apply (ENNReal.toReal_le_toReal (by simp) (by unfold scale; finiteness)).mp
  norm_num [ENNReal.toReal_div,ClaudeWCT.Numerics.LocalRoute.Tables.meanInitial,scale]

theorem payloadMoment_ge_one : 1 ≤ payloadMoment :=
  one_le_mul (one_le_pow₀ (SigGolfCandidate.Budget.one_le_zOf _))
    (one_le_mul digestMoment_ge_one postMoment_ge_one)

theorem digest_moment_step : signingZ*
    (SphincsSecurity.Completeness.failMass (DigestGeneric.decoder digestAccepted)*digestMoment+
      (1-SphincsSecurity.Completeness.failMass (DigestGeneric.decoder digestAccepted))) ≤ digestMoment := by
  have hfail : SphincsSecurity.Completeness.failMass (DigestGeneric.decoder digestAccepted)=
      1-(ftsNum:ENNReal)/ftsDen := by
    rw [SigGolfCandidate.T3.Budgets.failMass_eq_one_sub_accept,
      DigestGeneric.decoder_acceptance,ClaudeWCT.Bank.Paired.digestAccepted_acceptance_exact]
  rw [hfail]
  exact (mul_le_mul' signing_z_ratio le_rfl).trans fts_ratio_step

theorem V_sharedDigestSearch (secret : BitVec 256) (rho : Digest) (message : Message)
    (fuel counter : Nat) (hlimit : counter+fuel≤2^32) (cache : RCache)
    (hfresh : ∀ c, counter≤c → c<2^32 → cache (digestTrial rho message c)=none) :
    V secret signingZ (sharedDigestSearch rho message counter fuel) cache ≤ digestMoment := by
  rw [sharedDigestSearch_eq_run]
  exact DigestGeneric.V_run digestAccepted secret signingZ digestMoment digestMoment_ge_one rho message
    digest_moment_step fuel counter hlimit cache hfresh

theorem V_signPayload_certified (secret : BitVec 256) (cache : SigGolfCandidate.T3.Cache)
    (message : Message) (rcache : RCache) (hfresh : AllSearchesFreshBC rcache)
    (hg : ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.AllGFresh rcache)
    (hf : ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.AllFFresh rcache) :
    V secret signingZ (SharedForest.signPayload cache message) rcache ≤ payloadMoment := by
  let factor : ENNReal := signingZ^112003 *
    (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE *
      ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE)
  let G : RCache → Prop := fun rc => RowsFreshFrom 0 rc ∧
    ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.AllGFresh rc ∧
    ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.AllFFresh rc
  have hB : 1 ≤ factor * ClaudeWCT.Bank.Paired.LocalRoute.routeDigestBound := by
    have he : factor * ClaudeWCT.Bank.Paired.LocalRoute.routeDigestBound = digestMoment * postMoment := by
      unfold factor ClaudeWCT.Bank.Paired.LocalRoute.routeDigestBound digestMoment postMoment
      ring
    rw [he]
    exact one_le_mul digestMoment_ge_one postMoment_ge_one
  have h := V_signPayload_weighted secret signingZ
    (factor * ClaudeWCT.Bank.Paired.LocalRoute.routeDigestBound) (SigGolfCandidate.Budget.one_le_zOf _) hB
    (fun a => factor * ClaudeWCT.Bank.Paired.LocalRoute.routeInitial (ClaudeWCT.Bank.Paired.proposal a).1)
    G cache message rcache ?_ ?_ ?_ ?_
  · convert h using 1 <;> unfold payloadMoment digestMoment postMoment factor
    all_goals unfold ClaudeWCT.Bank.Paired.LocalRoute.routeDigestBound; ring
  · intro rho rc hrc counter hc answer
    exact ⟨hrc.1.cacheQuery_digest rho message counter answer,
      hrc.2.1.cacheQuery_digest rho message counter answer,
      hrc.2.2.cacheQuery_digest rho message counter answer⟩
  · intro nonce hn
    have hnonce := privateNonce_preserves_fresh secret message rcache hfresh nonce hn
    exact ⟨⟨(fun lay _ => hnonce.2 lay lay.isLt),
      ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.privateNonce_allGFresh secret message rcache hg nonce hn,
      ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.privateNonce_allFFresh secret message rcache hf nonce hn⟩,
      fun c hc => hnonce.1 _ _ _ hc⟩
  · intro rho counter output rc hrc
    have hpoint := V_signFromOutput_certified secret cache rho counter output rc hrc.1 hrc.2.1 hrc.2.2
    convert hpoint using 1
    unfold factor ClaudeWCT.Bank.Paired.LocalRoute.routeInitial
    rw [ClaudeWCT.Bank.Paired.proposal_index]
    rw [SigGolfCandidate.Research.SharedForest.LocalRoute.index_initial_matches]
    simp only [requiredCredit,ClaudeWCT.W9.T3.CanonicalSearch.LocalRoute.initialValue]
    ring
  · exact scaled_step _ _ factor _ _ ClaudeWCT.Bank.Paired.LocalRoute.routeDigest_step

theorem V_sign_certified (secret : BitVec 256) (cache : SigGolfCandidate.T3.Cache)
    (message : Message) (rcache : RCache) (hfresh : AllSearchesFreshBC rcache)
    (hg : ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.AllGFresh rcache)
    (hf : ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.AllFFresh rcache) :
    V secret signingZ (SharedForest.sign cache message) rcache ≤ signingMoment := by
  apply V_sign_fixed secret signingZ payloadMoment (SigGolfCandidate.Budget.one_le_zOf _)
    payloadMoment_ge_one cache message rcache
  intro checked hc _
  exact V_signPayload_certified secret cache message checked.2
    (privateMac_preserves_fresh secret cache.region rcache hfresh checked hc)
    (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.privateMac_allGFresh secret cache.region rcache hg checked hc)
    (ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.privateMac_allFFresh secret cache.region rcache hf checked hc)

theorem signingMoment_eq : signingMoment =
    signingZ^112007*(((ftsBound:ENNReal)/scale)*(ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE*
      (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE*((ClaudeWCT.Numerics.LocalRoute.Tables.meanInitial:ENNReal)/scale)))) := by
  unfold signingMoment payloadMoment digestMoment postMoment
  rw [show 112007=2+2+112003 by decide,pow_add,pow_add]
  ac_rfl

/-- The fixed sign cost proved for the current Lean scheme (`signingMoment_eq`: 2 + 2 + 31131 + 80704 + 168 (E1: the 12 zero top-path masks cost nothing); U16b:
the prepared roots' fixed part 80704 = 80821 − 90 (E11), the 90 ground node searches are the factors `groundE`; E8:
the forest's fixed part 31131 = 31267 − 72 − 64, the 136 FTS ground node searches are the factors `ftsE`). -/
def schemeFixedSignCost : Nat := 112007

/-- img-v6 open obligation (opus-crumbs PORT v6 C): the scheme's proved fixed sign cost is at most the certified img-v6
value 112326 (`TopZero.fixedSignCost`). Discharged by `decide` once the lower 7-leaf / top 4-leaf seed-family scheme
ports land (they lower `bound_buildForest` / `prepared_roots_cost`); the v6 envelope has slack ≈ +100 compressions. -/
def SchemeFixedCostV6 : Prop := schemeFixedSignCost ≤ ClaudeWCT.Numerics.LocalRoute.Moment.fixedCost

/-- Discharged by the v6 seed-family scheme (r3-lean-seedfam). -/
theorem schemeFixedCostV6_holds : SchemeFixedCostV6 := by
  unfold SchemeFixedCostV6 schemeFixedSignCost ClaudeWCT.Numerics.LocalRoute.Moment.fixedCost
  decide

/-- Z3: the signing moment with the 90 lower (E11 V29) and 72 FTS ground factors (`groundE * ftsE`). -/
theorem signingMoment_le_two (hfix : SchemeFixedCostV6) : signingMoment ≤ 2 := by
  rw [signingMoment_eq]
  have hz := ENNReal.toReal_mono (by unfold zDen; finiteness) signing_z_ratio
  rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast] at hz
  have hmt : ∀ b, ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.mG b ≠ ⊤ := fun b => by
    unfold ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.mG; exact ENNReal.ofReal_ne_top
  have hGt : ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE ≠ ⊤ := by
    unfold ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (hmt 1))
      (ENNReal.pow_ne_top (hmt 2))) (ENNReal.pow_ne_top (hmt 3))) (ENNReal.pow_ne_top (hmt 4))
  have hFt : ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE ≠ ⊤ := by
    unfold ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (hmt 1)) (ENNReal.pow_ne_top (hmt 2))
  have hzt : signingZ ^ 112007 ≠ ⊤ := ENNReal.pow_ne_top (by unfold signingZ SigGolfCandidate.Budget.zOf; finiteness)
  have hst : ∀ n : ℕ, (n : ℝ≥0∞) / (scale : ℝ≥0∞) ≠ ⊤ := fun n =>
    ENNReal.div_ne_top (ENNReal.natCast_ne_top n) (by unfold scale; simp)
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hzt (ENNReal.mul_ne_top (hst _)
    (ENNReal.mul_ne_top hGt (ENNReal.mul_ne_top hFt (hst _))))) (by simp)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  have hz1 : 1 ≤ signingZ.toReal := by
    have h1 : (1:ENNReal) ≤ signingZ := SigGolfCandidate.Budget.one_le_zOf _
    have h := ENNReal.toReal_mono (by unfold signingZ SigGolfCandidate.Budget.zOf; finiteness) h1
    simpa only [ENNReal.toReal_one] using h
  have hfixed : signingZ.toReal^112007≤(ClaudeWCT.Numerics.LocalRoute.Moment.fixedBound:ℝ)/scale :=
    ((pow_le_pow_right₀ hz1 hfix).trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hz _)).trans
      ClaudeWCT.Numerics.LocalRoute.Moment.fixed_ratio_bound
  have hmG : ∀ b, (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.mG b).toReal =
      (ClaudeWCT.Numerics.TopZero.groundM b:ℝ)/scale := fun b => by
    unfold ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.mG; exact ENNReal.toReal_ofReal (by positivity)
  have hG : ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE.toReal *
      ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE.toReal ≤ (ClaudeWCT.Numerics.TopZero.groundBound:ℝ)/scale := by
    unfold ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, hmG]
    have h := ClaudeWCT.Numerics.TopZero.groundBound_ratio_ge
    calc _ = ((ClaudeWCT.Numerics.TopZero.groundM 1:ℝ)/scale)^128 *
          (((ClaudeWCT.Numerics.TopZero.groundM 2:ℝ)/scale)^80 *
            (((ClaudeWCT.Numerics.TopZero.groundM 3:ℝ)/scale)^12 *
              ((ClaudeWCT.Numerics.TopZero.groundM 4:ℝ)/scale)^6)) := by ring
      _ ≤ _ := h
  have he := ClaudeWCT.Numerics.LocalRoute.Moment.envelope_ratio_le_two
  have h0 : (0:ℝ) ≤ (ftsBound:ℝ)/scale := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h0' : (0:ℝ) ≤ (ClaudeWCT.Numerics.LocalRoute.Tables.meanInitial:ℝ)/scale :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hGn : (0:ℝ) ≤ ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE.toReal *
      ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE.toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  calc
    _ = signingZ.toReal^112007 * ((ftsBound:ℝ)/scale * ((ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.groundE.toReal *
          ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.ftsE.toReal) *
          ((ClaudeWCT.Numerics.LocalRoute.Tables.meanInitial:ℝ)/scale))) := by ring
    _ ≤ ((ClaudeWCT.Numerics.LocalRoute.Moment.fixedBound:ℝ)/scale)*(((ftsBound:ℝ)/scale)*
        (((ClaudeWCT.Numerics.TopZero.groundBound:ℝ)/scale)*
          ((ClaudeWCT.Numerics.LocalRoute.Tables.meanInitial:ℝ)/scale))) :=
        mul_le_mul hfixed (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG h0') h0)
          (mul_nonneg h0 (mul_nonneg hGn h0')) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = (((ClaudeWCT.Numerics.LocalRoute.Moment.fixedBound:ℝ)/scale)*((ClaudeWCT.Numerics.TopZero.groundBound:ℝ)/scale))*
        (((ftsBound:ℝ)/scale)*((ClaudeWCT.Numerics.LocalRoute.Tables.meanInitial:ℝ)/scale)) := by ring
    _ ≤ 2 := he

theorem V_sign_le_two (hfix : SchemeFixedCostV6) (secret : BitVec 256) (cache : SigGolfCandidate.T3.Cache)
    (message : Message) (rcache : RCache) (hfresh : AllSearchesFreshBC rcache)
    (hg : ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.AllGFresh rcache)
    (hf : ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.AllFFresh rcache) :
    V secret signingZ (SharedForest.sign cache message) rcache ≤ 2 :=
  (V_sign_certified secret cache message rcache hfresh hg hf).trans (signingMoment_le_two hfix)

def honestSignCount (message : Message) : M (Option SharedForest.Signature × Nat) := do
  let keys ← keygen
  Cost.countBlocks (SharedForest.sign keys.2 message)

theorem honest_sign_exponential_budget (hfix : SchemeFixedCostV6) (secret : BitVec 256) (message : Message) :
    expectedValue (roRun secret (honestSignCount message) ∅)
      (fun result => (2:ENNReal)^((result.1.2:ℝ)/131072)) ≤ 2 := by
  rw [honestSignCount,SigGolfCandidate.T3.Sampling.roRun_bind,expectedValue_bind]
  apply expectedValue_le_of_support
  intro keys hkeys
  have h := V_sign_le_two hfix secret keys.1.2 message keys.2
    (keygen_fresh_from_empty_bc secret keys hkeys) (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.keygen_allGFresh secret keys hkeys)
    (ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.keygen_allFFresh secret keys hkeys)
  simpa only [V,signingZ_pow] using h
end SigGolfCandidate.Research.SharedSigningBudget

section
namespace SigGolfCandidate.Research.SharedExpansionClosure
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open SigGolfCandidate.Research.SharedForest (Signature Witness sign expand signPayload)
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload digestSearch admissible
open SigGolfCandidate.T3.Sampling (RCache roRun)
open SigGolfCandidate.T3.Cost (countBlocks)
open SigGolfCandidate.T3.ExpansionClosure (jointCounts eval_joint_cost_le)
open SigGolfCandidate.T3.SourceReplay (hashOnly_pure hashOnly_bind hashOnly_keygen)
open SigGolfCandidate.Research.SharedForest (hashOnly_sign hashOnly_expand)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def honestJointCounts (message : Message) : M (Nat × Nat) :=
  jointCounts keygen (fun keys => sign keys.2 message) (fun keys sig => expand message keys.1 sig)
theorem joint_sign_exponential_budget (hfix : SigGolfCandidate.Research.SharedSigningBudget.SchemeFixedCostV6)
    (secret : BitVec 256) (message : Message) :
    expectedValue (roRun secret (honestJointCounts message) ∅)
      (fun result => (2 : ENNReal) ^ ((result.1.1 : ℝ) / 131072)) ≤ 2 := by
  refine le_trans ?_ (SigGolfCandidate.Research.SharedSigningBudget.honest_sign_exponential_budget hfix secret message)
  simp only [honestJointCounts, jointCounts, SigGolfCandidate.Research.SharedSigningBudget.honestSignCount,
    SigGolfCandidate.T3.Sampling.roRun_bind, expectedValue_bind]
  apply expectedValue_mono
  intro keys
  apply expectedValue_mono
  rintro ⟨⟨sig, signCost⟩, rcache⟩
  cases sig with
  | none => simp only [SigGolfCandidate.T3.Sampling.roRun_pure, expectedValue_pure, le_refl]
  | some sig =>
    simp only [SigGolfCandidate.T3.Sampling.roRun_bind, expectedValue_bind]
    apply expectedValue_le_of_support
    intro expanded _
    simp only [SigGolfCandidate.T3.Sampling.roRun_pure, expectedValue_pure, le_refl]
theorem hashOnly_honestJointCounts (message : Message) :
    SigGolfCandidate.T3.SourceReplay.HashOnly (honestJointCounts message) := by
  unfold honestJointCounts jointCounts
  apply hashOnly_bind hashOnly_keygen
  intro keys
  apply hashOnly_bind (SigGolfCandidate.T3.CountedReplay.hashOnly_countBlocks _ (hashOnly_sign keys.2 message))
  intro signed
  cases signed.1 with
  | none => exact hashOnly_pure _
  | some sig =>
    apply hashOnly_bind
      (SigGolfCandidate.T3.CountedReplay.hashOnly_countBlocks _ (hashOnly_expand message keys.1 sig))
    intro expanded
    exact hashOnly_pure _
/-- img-v6 obligations of the expand moment: the top-tree leaf prefix avoids the root children's trials (scheme,
`topPrefixOK`) and the numeric certificate N2b (r3k, `expandExcessNumeric_holds`). -/
structure ExpandV6Facts : Prop where
  top_prefix : ∀ secret, SigGolfCandidate.Research.SharedExpansionV6.TopPrefixOK secret
  numeric : SigGolfCandidate.Research.SharedExpansionV6.ExpandExcessNumeric19

theorem expandV6_facts (hnum : SigGolfCandidate.Research.SharedExpansionV6.ExpandExcessNumeric19) : ExpandV6Facts :=
  ⟨ClaudeWCT.W9.T3.TopMoment.topPrefixOK, hnum⟩

/-- **img-v6 expand moment (Hölder)**: `E[2^(N_e/2^20)] ≤ ‖2^(N_s/2^20)‖₈ · ‖2^((N_e ∸ N_s)/2^20)‖_{8/7} ≤ 2`;
the pointwise `expand ≤ 8·sign` is false for v6 (PORT v6 §E). -/
theorem honest_expand_exponential_budget (F : ExpandV6Facts) (secret : BitVec 256) (message : Message) :
    expectedValue (roRun secret (honestJointCounts message) ∅)
      (fun result => (2 : ENNReal) ^ ((result.1.2 : ℝ) / 1048576)) ≤ 2 := by
  have hrest : ∀ levels, SigGolfCandidate.T3.SourceReplay.HashOnly
      (SigGolfCandidate.Research.SharedExpansionV6.keygenRest levels) := fun levels => by
    unfold SigGolfCandidate.Research.SharedExpansionV6.keygenRest
      SigGolfCandidate.Research.SharedExpansionV6.payloadTail maskedLevel pairedMask
    hashes
  have hS := joint_sign_exponential_budget SigGolfCandidate.Research.SharedSigningBudget.schemeFixedCostV6_holds
    secret message
  have hD := SigGolfCandidate.Research.SharedExpansionV6.expand_excess_moment secret message
    (fun cache => hashOnly_sign cache message) (fun pk sig => hashOnly_expand message pk sig) hrest
    (F.top_prefix secret) F.numeric
  exact ClaudeWCT.Arith.ExpectHolder.expand_moment_of_holder (roRun secret (honestJointCounts message) ∅)
    (fun r => r.1.1) (fun r => r.1.2) hS hD
theorem uniform_message_expand_exponential_budget (F : ExpandV6Facts) (secret : BitVec 256) :
    expectedValue (do
      let message ← ($ᵗ Message : ProbComp Message)
      (simulateQ SphincsSecurity.romImpl (realize secret (honestJointCounts message))).run' ∅)
      (fun result => (2 : ENNReal) ^ ((result.2 : ℝ) / 1048576)) ≤ 2 := by
  rw [expectedValue_bind]
  apply expectedValue_le_of_support
  intro message _
  rw [StateT.run'_eq, expectedValue_map]
  exact honest_expand_exponential_budget F secret message

/-! ### U16b machine-faithful expand moment (codec round trip `sigDecC ∘ sigBC`, `expandN`) -/

/-- U16b: the machine-faithful honest joint run: expand through the compact codec round trip. -/
def honestJointCountsB (message : Message) : M (Nat × Nat) :=
  jointCounts keygen (fun keys => sign keys.2 message)
    (fun keys sig => ClaudeWCT.W9.T3M.Paired.expandN message keys.1
      (ClaudeWCT.W9.T3M.SharedCodec.sigDecC (ClaudeWCT.W9.T3M.SharedCodec.sigBC sig)))

theorem joint_sign_exponential_budgetB (hfix : SigGolfCandidate.Research.SharedSigningBudget.SchemeFixedCostV6)
    (secret : BitVec 256) (message : Message) :
    expectedValue (roRun secret (honestJointCountsB message) ∅)
      (fun result => (2 : ENNReal) ^ ((result.1.1 : ℝ) / 131072)) ≤ 2 := by
  refine le_trans ?_ (SigGolfCandidate.Research.SharedSigningBudget.honest_sign_exponential_budget hfix secret message)
  simp only [honestJointCountsB, jointCounts, SigGolfCandidate.Research.SharedSigningBudget.honestSignCount,
    SigGolfCandidate.T3.Sampling.roRun_bind, expectedValue_bind]
  apply expectedValue_mono
  intro keys
  apply expectedValue_mono
  rintro ⟨⟨sig, signCost⟩, rcache⟩
  cases sig with
  | none => simp only [SigGolfCandidate.T3.Sampling.roRun_pure, expectedValue_pure, le_refl]
  | some sig =>
    simp only [SigGolfCandidate.T3.Sampling.roRun_bind, expectedValue_bind]
    apply expectedValue_le_of_support
    intro expanded _
    simp only [SigGolfCandidate.T3.Sampling.roRun_pure, expectedValue_pure, le_refl]

theorem hashOnly_expandN_paired (message : Message) (pk : Digest) (sig : Signature) :
    SigGolfCandidate.T3.SourceReplay.HashOnly (ClaudeWCT.W9.T3M.Paired.expandN message pk sig) :=
  SigGolfCandidate.T3M.allQ_mono (ClaudeWCT.W9.T3M.Paired.publicOnly_expandN message pk sig) (fun q hq => by
    rcases q with (q | q) | q <;>
      simp [SigGolfCandidate.T3M.isPublic, SigGolfCandidate.T3.SourceReplay.isHash] at hq ⊢)

theorem cost_map_U16 {α β : Type} (answers : SigGolfCandidate.T3.Correctness.Answers) (f : α → β) (p : M α) :
    SigGolfCandidate.T3.SearchCost.cost answers (f <$> p) = SigGolfCandidate.T3.SearchCost.cost answers p := by
  rw [map_eq_bind_pure_comp, SigGolfCandidate.T3.SearchCost.cost_bind]
  simp only [Function.comp, SigGolfCandidate.T3.SearchCost.cost_pure, add_zero]

/-- U16b: on oracles whose lower trees pass every zero test, the honest signature has clear ground bits
(copy of lane witness's `Merge097.sign_lowerPathOK`). -/
theorem sign_lowerPathOK_U16 (answers : SigGolfCandidate.T3.Correctness.Answers)
    (hlower : SigGolfCandidate.Research.SharedForest.LowerTreesOK answers)
    (message : Message) (sig : SigGolfCandidate.Research.SharedForest.Signature)
    (he : evalWithAnswerFn answers
      (SigGolfCandidate.Research.SharedForest.sign (evalWithAnswerFn answers keygen).2 message) = some sig) :
    SigGolfCandidate.Research.SharedForest.LowerPathOK sig := by
  have hcache := (SigGolfCandidate.T3.Correctness.keygen_correct answers).2.1
  unfold SigGolfCandidate.Research.SharedForest.sign at he
  simp only [evalWithAnswerFn_bind] at he
  split_ifs at he with htag
  · simp only [evalWithAnswerFn_pure, reduceCtorEq] at he
  · unfold SigGolfCandidate.Research.SharedForest.signPayload at he
    simp only [evalWithAnswerFn_bind] at he
    cases hd : evalWithAnswerFn answers (SigGolfCandidate.Research.SharedForest.sharedDigestSearch
        (evalWithAnswerFn answers (privateNonce message)) message 0 ClaudeWCT.WCT9.digestAttemptLimit) with
    | none => simp only [hd, evalWithAnswerFn_pure, reduceCtorEq] at he
    | some found =>
        obtain ⟨counter, output⟩ := found
        simp only [hd, evalWithAnswerFn_bind] at he
        cases hs : evalWithAnswerFn answers (SigGolfCandidate.Research.SharedForest.signFromOutput
            (evalWithAnswerFn answers keygen).2 (evalWithAnswerFn answers (privateNonce message)) counter output) with
        | none => simp only [hs, evalWithAnswerFn_pure, reduceCtorEq] at he
        | some original =>
            simp only [hs, evalWithAnswerFn_pure, Option.some.injEq] at he
            subst sig
            exact SigGolfCandidate.Research.SharedForest.signFromOutput_lowerPathOK answers _ hcache hlower _ _ _
              original hs

/-- E8 stage 2: on `LowerTreesOK` (which contains `FtsTreesOK`) the honest signature's opened level-4 FTS siblings
pass their zero tests (`FtsComplete.sign_ftsPathOK`). -/
theorem sign_ftsPathOK_U16 (answers : SigGolfCandidate.T3.Correctness.Answers)
    (hlower : SigGolfCandidate.Research.SharedForest.LowerTreesOK answers)
    (message : Message) (sig : SigGolfCandidate.Research.SharedForest.Signature)
    (he : evalWithAnswerFn answers
      (SigGolfCandidate.Research.SharedForest.sign (evalWithAnswerFn answers keygen).2 message) = some sig) :
    SigGolfCandidate.Research.SharedForest.FtsPathOK sig :=
  ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.sign_ftsPathOK answers hlower.2 message sig he

/-- U16b: on `LowerTreesOK` the honest signature survives the codec round trip as `normTop`. -/
theorem sigDecC_sigBC_sign (answers : SigGolfCandidate.T3.Correctness.Answers) (message : Message) (sig : Signature)
    (hlower : SigGolfCandidate.Research.SharedForest.LowerTreesOK answers)
    (hs : evalWithAnswerFn answers (sign (evalWithAnswerFn answers keygen).2 message) = some sig) :
    ClaudeWCT.W9.T3M.SharedCodec.sigDecC (ClaudeWCT.W9.T3M.SharedCodec.sigBC sig) =
      SigGolfCandidate.Research.SharedForest.normTop sig := by
  have hp := sign_lowerPathOK_U16 answers hlower message sig hs
  exact ClaudeWCT.W9.T3M.SharedCodec.sigDecC_sigBC_normTop sig
    (ClaudeWCT.W9.T3M.SharedCodec.groundClear_of_lowerPathOK sig hp
      (ClaudeWCT.W9.T3M.SharedCodec.ftsSlotsClear_of_ftsPathOK sig (sign_ftsPathOK_U16 answers hlower message sig hs)))
    (ClaudeWCT.W9.T3M.SharedCodec.rhoHintOK_sign answers _ message sig hs)

theorem cost_expandN_normTop (answers : SigGolfCandidate.T3.Correctness.Answers) (message : Message) (pk : Digest)
    (sig : Signature) :
    SigGolfCandidate.T3.SearchCost.cost answers
      (ClaudeWCT.W9.T3M.Paired.expandN message pk (SigGolfCandidate.Research.SharedForest.normTop sig)) =
      SigGolfCandidate.T3.SearchCost.cost answers (expand message pk sig) := by
  unfold SigGolfCandidate.Research.SharedForest.expand
  rw [← ClaudeWCT.W9.T3M.Paired.expandN_snd, cost_map_U16]

theorem excessField_of_not_lower (answers : SigGolfCandidate.T3.Correctness.Answers)
    (hlower : ¬SigGolfCandidate.Research.SharedForest.LowerTreesOK answers) :
    SigGolfCandidate.Research.SharedForest.excessField answers =
      SigGolfCandidate.Research.SharedForest.expandWorstCost := by
  unfold SigGolfCandidate.Research.SharedForest.excessField
  rw [if_neg hlower]

theorem cost_expandN_le_worst_add (answers : SigGolfCandidate.T3.Correctness.Answers) (message : Message)
    (pk : Digest) (sig : Signature) (a b : Nat) :
    SigGolfCandidate.T3.SearchCost.cost answers (ClaudeWCT.W9.T3M.Paired.expandN message pk sig) ≤
      a + b + SigGolfCandidate.Research.SharedForest.expandWorstCost :=
  le_trans (SigGolfCandidate.Research.SharedForest.expandN_count_le answers message pk sig) (Nat.le_add_left _ _)

/-- U16b pointwise excess of the machine-faithful expander (`expandN ∘ sigDecC ∘ sigBC`): on `LowerTreesOK` the round
trip is `normTop` and `expandN` costs what `expand` costs; otherwise the worst case `expandWorstCost`. -/
theorem expandB_cost_le_sign_field (answers : SigGolfCandidate.T3.Correctness.Answers) (message : Message)
    (sig : Signature)
    (hs : evalWithAnswerFn answers (sign (evalWithAnswerFn answers keygen).2 message) = some sig) :
    SigGolfCandidate.T3.SearchCost.cost answers (ClaudeWCT.W9.T3M.Paired.expandN message
      (evalWithAnswerFn answers keygen).1
      (ClaudeWCT.W9.T3M.SharedCodec.sigDecC (ClaudeWCT.W9.T3M.SharedCodec.sigBC sig))) ≤
      SigGolfCandidate.T3.SearchCost.cost answers (sign (evalWithAnswerFn answers keygen).2 message) +
        SigGolfCandidate.Research.SharedForest.expandReplayExtra +
        SigGolfCandidate.Research.SharedForest.excessField answers := by
  by_cases hlower : SigGolfCandidate.Research.SharedForest.LowerTreesOK answers
  · rw [sigDecC_sigBC_sign answers message sig hlower hs, cost_expandN_normTop]
    exact SigGolfCandidate.Research.SharedForest.expand_cost_le_sign_field answers message sig hs
  · rw [excessField_of_not_lower answers hlower]
    exact cost_expandN_le_worst_add answers message _ _ _ _

/-- **U16b machine-faithful expand moment** (hypothesis-free): `E[2^(N_e/2^20)] ≤ 2` for the honest joint run whose
expander is `expandN ∘ sigDecC ∘ sigBC` (Hölder with the sign moment and `expand_excess_moment_of`). -/
theorem honest_expandB_exponential_budget (secret : BitVec 256) (message : Message) :
    expectedValue (roRun secret (honestJointCountsB message) ∅)
      (fun result => (2 : ENNReal) ^ ((result.1.2 : ℝ) / 1048576)) ≤ 2 := by
  have hrest : ∀ levels, SigGolfCandidate.T3.SourceReplay.HashOnly
      (SigGolfCandidate.Research.SharedExpansionV6.keygenRest levels) := fun levels => by
    unfold SigGolfCandidate.Research.SharedExpansionV6.keygenRest
      SigGolfCandidate.Research.SharedExpansionV6.payloadTail maskedLevel pairedMask
    hashes
  have F := expandV6_facts SigGolfCandidate.Research.SharedExpansionV6.expandExcessNumeric19_holds
  have hS := joint_sign_exponential_budgetB SigGolfCandidate.Research.SharedSigningBudget.schemeFixedCostV6_holds
    secret message
  have hD := SigGolfCandidate.Research.SharedExpansionV6.expand_excess_moment_of secret message
    (fun pk sig => ClaudeWCT.W9.T3M.Paired.expandN message pk
      (ClaudeWCT.W9.T3M.SharedCodec.sigDecC (ClaudeWCT.W9.T3M.SharedCodec.sigBC sig)))
    (fun cache => hashOnly_sign cache message) (fun pk sig => hashOnly_expandN_paired message pk _) hrest
    (F.top_prefix secret) F.numeric (fun answers sig hs => expandB_cost_le_sign_field answers message sig hs)
  exact ClaudeWCT.Arith.ExpectHolder.expand_moment_of_holder (roRun secret (honestJointCountsB message) ∅)
    (fun r => r.1.1) (fun r => r.1.2) hS hD
end SigGolfCandidate.Research.SharedExpansionClosure
end

namespace ClaudeWCT.W9.T3M.Final.Paired
open OracleComp OracleSpec SigGolfCandidate.Legacy ENNReal OracleComp.EvalDist
open SigGolfCandidate.T3 (M Spec Cache Digest keygen)
open SigGolfCandidate.T3M (mrealize countBoth countCalls cacheB cacheDec isHash)
open SigGolfCandidate.Research.SharedForest (Signature Witness sign expand)
open ClaudeWCT.W9.T3M.Paired (submission expandN expandB verifyP witEnc witEncN witEncG witEncF witEncF16)
open ClaudeWCT.W9.T3M.SharedCodec (sigBC sigDecC)

abbrev submission := ClaudeWCT.W9.T3M.Paired.submission
abbrev sigBC := ClaudeWCT.W9.T3M.SharedCodec.sigBC
abbrev sigDecC := ClaudeWCT.W9.T3M.SharedCodec.sigDecC
abbrev expandN := ClaudeWCT.W9.T3M.Paired.expandN
abbrev expandB := ClaudeWCT.W9.T3M.Paired.expandB
abbrev verifyP := ClaudeWCT.W9.T3M.Paired.verifyP
abbrev witEnc := ClaudeWCT.W9.T3M.Paired.witEnc
/-- img-v6: the honest expand output carries the top node nonces (`Paired.witEncN`). -/
abbrev witEncN := ClaudeWCT.W9.T3M.Paired.witEncN
/-- U16b: and the 9 ground lower fold nonces (`Paired.witEncG`). -/
abbrev witEncG := ClaudeWCT.W9.T3M.Paired.witEncG

def verifyCycleBound : Nat := 6874
def claimedC : Nat := 6959
 def DigestCapOk (hash : Hash) (m : Message) (w : Bytes 22012) : Prop :=
  SigGolfCandidate.Research.SharedForest.jointAccountingCost
    (hash (SigGolfCandidate.T3M.toQ (SigGolfCandidate.T3.pad64
      (SigGolfCandidate.T3.digestInput (wrho w) m (wdc w)))))≤776
 variable (I : Images)
 def KeygenRunCounts : Prop := ∀ sk : SecretKey,
  (fun r => (r.value,r.hashCalls,r.hashCompressions)) <$> (submission I).run .keygen sk=
    (fun p => (some ((p.1.1 : PublicKey),cacheB p.1.2),p.2.1,p.2.2)) <$> countBoth (mrealize sk keygen)
def KeygenRunWith : Prop := ∀ (hash : Hash) (sk : SecretKey),
  ((submission I).runWith hash .keygen sk).value =
      some (((evalWithAnswerFn hash (mrealize sk keygen)).1 : PublicKey),
        cacheB (evalWithAnswerFn hash (mrealize sk keygen)).2) ∧
    ((submission I).runWith hash .keygen sk).finished = true ∧
    ((submission I).runWith hash .keygen sk).cycles < CYCLE_LIMIT ∧
    ((submission I).runWith hash .keygen sk).hashCalls = (evalWithAnswerFn hash (countBoth (mrealize sk keygen))).2.1 ∧
    ((submission I).runWith hash .keygen sk).hashCompressions =
      (evalWithAnswerFn hash (countBoth (mrealize sk keygen))).2.2
 def SignRefines : Prop := ∀ (sk : SecretKey) (cache : Bytes 131072) (m : Message),
  (fun r => (r.value,r.hashCalls,r.hashCompressions)) <$> (submission I).run .sign (sk,cache,m)=
    (fun p => (p.1.map sigBC,p.2.1,p.2.2)) <$> countBoth (mrealize sk (sign (cacheDec cache) m))
 def SignTerminates : Prop := ∀ (hash : Hash) (sk : SecretKey) (cache : Bytes 131072) (m : Message),
  ((submission I).runWith hash .sign (sk,cache,m)).finished=true ∧
    ((submission I).runWith hash .sign (sk,cache,m)).cycles<CYCLE_LIMIT
 def ExpandRefines : Prop := ∀ (m : Message) (pk : PublicKey) (s : Bytes 5186),
  (fun r => (r.value,r.hashCalls,r.hashCompressions)) <$> (submission I).run .expand (m,pk,s)=
    (fun p => (p.1.map (fun x => witEncF16 x.1 x.2),p.2.1,p.2.2)) <$>
      countBoth (mrealize 0 (expandN m pk (sigDecC s)))
 def ExpandTerminates : Prop := ∀ (hash : Hash) (m : Message) (pk : PublicKey) (s : Bytes 5186),
  ((submission I).runWith hash .expand (m,pk,s)).finished=true ∧
    ((submission I).runWith hash .expand (m,pk,s)).cycles<CYCLE_LIMIT
 def VerifyRefines : Prop := ∀ (m : Message) (pk : PublicKey) (w : Bytes 22012),
  (fun r => (r.value,r.hashCalls)) <$> (submission I).run .verify (m,pk,w)=
    (fun p => (if p.1 then some () else none,p.2)) <$> countCalls (mrealize 0 (verifyP m pk w))
 def VerifyTerminates : Prop := ∀ (hash : Hash) (m : Message) (pk : PublicKey) (w : Bytes 22012),
  ((submission I).runWith hash .verify (m,pk,w)).finished=true ∧
    ((submission I).runWith hash .verify (m,pk,w)).cycles<CYCLE_LIMIT
 def VerifyAcceptCycles : Prop := ∀ (floors : SigGolfCandidate.T3.Layer→Nat),
  SigGolfCandidate.T3M.Verify.CreditFloors floors →
  ∀ (hash : Hash) (m : Message) (pk : PublicKey) (w : Bytes 22012),
  SigGolfCandidate.T3M.Verify.HashOkBy floors (ClaudeWCT.W9.T3M.wtopHigh w) hash → DigestCapOk hash m w →
  ((submission I).runWith hash .verify (m,pk,w)).value.isSome=true →
    ((submission I).runWith hash .verify (m,pk,w)).cycles≤verifyCycleBound
 structure Pending : Prop where
  admissible : (submission I).Admissible
  keygen_run_counts : KeygenRunCounts I
  keygen_runWith : KeygenRunWith I
  sign_refines : SignRefines I
  sign_terminates : SignTerminates I
  expand_refines : ExpandRefines I
  expand_terminates : ExpandTerminates I
  verify_refines : VerifyRefines I
  verify_terminates : VerifyTerminates I
  verify_accept_cycles : VerifyAcceptCycles I

end ClaudeWCT.W9.T3M.Final.Paired

namespace ClaudeWCT.W9.T3M.Final.Paired
open OracleComp OracleSpec SigGolfCandidate.Legacy ENNReal OracleComp.EvalDist
open SigGolfCandidate.T3 (M Spec Cache Digest keygen)
open SigGolfCandidate.T3M (mrealize countBoth countCalls cacheB cacheDec isHash)
open SigGolfCandidate.Research.SharedForest (Signature Witness sign expand verify)
 def SourceCompleteness : Prop := ∀ secret : BitVec 256,
  1-1/(2:ENNReal)^128≤Pr[=true | (simulateQ SphincsSecurity.romImpl
    (SigGolfCandidate.T3.realize secret ClaudeWCT.W9.T3.Completeness.Paired.everyMessageProgram)).run' ∅]
 def SignMoment : Prop := ∀ (secret : BitVec 256) (message : SigGolfCandidate.T3.Message),
  expectedValue (SigGolfCandidate.T3.Sampling.roRun secret
    (SigGolfCandidate.Research.SharedSigningBudget.honestSignCount message) ∅)
    (fun result => (2:ENNReal)^((result.1.2:ℝ)/131072))≤2
 def ExpandMoment : Prop := ∀ (secret : BitVec 256) (message : SigGolfCandidate.T3.Message),
  expectedValue (SigGolfCandidate.T3.Sampling.roRun secret
    (SigGolfCandidate.Research.SharedExpansionClosure.honestJointCounts message) ∅)
    (fun result => (2:ENNReal)^((result.1.2:ℝ)/1048576))≤2
/-- img-v6 keygen budget (nonce trials make keygen's compressions random): the spec moment
`E[2^(countBlocks keygen / 2^20)] ≤ 2` in the random-oracle model (COMPUTED 1.99933317; proved separately). -/
def KeygenMoment : Prop := ∀ (secret : BitVec 256),
  expectedValue (SigGolfCandidate.T3.Sampling.roRun secret (SigGolfCandidate.T3.Cost.countBlocks keygen) ∅)
    (fun result => (2 : ENNReal) ^ ((result.1.2 : ℝ) / 1048576)) ≤ 2
 structure SourceFacts : Prop where
  source_completeness : SourceCompleteness
  honest_sign_exponential_budget : SignMoment
  honest_expand_exponential_budget : ExpandMoment
  honest_keygen_exponential_budget : KeygenMoment
  hashOnly_keygen : AllQueriesSatisfy keygen isHash
  hashOnly_sign : ∀ cache message, AllQueriesSatisfy (sign cache message) isHash
  hashOnly_expand : ∀ message pk sig, AllQueriesSatisfy (expand message pk sig) isHash
  hashOnly_verify : ∀ message pk witness, AllQueriesSatisfy (verify message pk witness) isHash
  securityP : SecurityP
end ClaudeWCT.W9.T3M.Final.Paired

namespace ClaudeWCT.W9.T3M.Final.Paired
open OracleComp OracleSpec
open SigGolfCandidate.T3 (Cache Digest)
open SigGolfCandidate.T3M (isHash isPublic)
open SigGolfCandidate.Research.SharedForest (Signature Witness)

structure SourceQueriesData (p0 : Prop) (p1 : Prop) (p2 : Prop) (p3 : Prop) (p4 : Prop) (p5 : Prop) (p6 : Prop) (p7 : Prop) (p8 : Prop) (p9 : Prop) : Prop where
  good_sign : p0
  good_expand : p1
  good_verify : p2
  good_expandN : p3
  good_verifyP : p4
  public_expandN : p5
  public_expandB : p6
  public_verifyP : p7
  hashOnly_expandB : p8
  hashOnly_verifyP : p9

abbrev SourceQueries : Prop := SourceQueriesData
  (∀(cache : Cache)(message : SigGolfCandidate.T3.Message),
AllQueriesSatisfy (SigGolfCandidate.Research.SharedForest.sign cache message) SigGolfCandidate.T3.Cost.GoodQuery)
  (∀(message : SigGolfCandidate.T3.Message)(pk : Digest)(sig : Signature),
AllQueriesSatisfy (SigGolfCandidate.Research.SharedForest.expand message pk sig) SigGolfCandidate.T3.Cost.GoodQuery)
  (∀(message : SigGolfCandidate.T3.Message)(pk : Digest)(w : Witness),
AllQueriesSatisfy (SigGolfCandidate.Research.SharedForest.verify message pk w) SigGolfCandidate.T3.Cost.GoodQuery)
  (∀(message : SigGolfCandidate.T3.Message)(pk : Digest)(sig : Signature),
AllQueriesSatisfy (expandN message pk sig) SigGolfCandidate.T3.Cost.GoodQuery)
  (∀(message : SigGolfCandidate.T3.Message)(pk : Digest)(w : WBytes),
AllQueriesSatisfy (verifyP message pk w) SigGolfCandidate.T3.Cost.GoodQuery)
  (∀(message : SigGolfCandidate.T3.Message)(pk : Digest)(sig : Signature),
AllQueriesSatisfy (expandN message pk sig) isPublic)
  (∀(message : SigGolfCandidate.T3.Message)(pk : Digest)(sig : Signature),
AllQueriesSatisfy (expandB message pk sig) isPublic)
  (∀(message : SigGolfCandidate.T3.Message)(pk : Digest)(w : WBytes),
AllQueriesSatisfy (verifyP message pk w) isPublic)
  (∀(message : SigGolfCandidate.T3.Message)(pk : Digest)(sig : Signature),
AllQueriesSatisfy (expandB message pk sig) isHash)
  (∀(message : SigGolfCandidate.T3.Message)(pk : Digest)(w : WBytes),
AllQueriesSatisfy (verifyP message pk w) isHash)
end ClaudeWCT.W9.T3M.Final.Paired
end
-- ==== merged from ClaudeWCT_W9_T3M_Extract_Layer ====
section

namespace ClaudeWCT.W9.T3M.Extract
open OracleComp OracleSpec SigGolfCandidate.T3 SigGolfCandidate.T3M
open SigGolfCandidate.T3M.SecurityInputs SigGolfCandidate.T3M.SecurityExtraction
open Correctness (Answers treeValue)
open ClaudeWCT.WCT9 (wotsTree wotsSeed wotsEnd wotsValue wotsRoot)
open SphincsSecurity (bytesLE bytesLE_length bytesLE_injective)
open SigGolfCandidate.T3M.Extract (canonicalHeader_high_irrelevant)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def layerChains (w : WBytes) (index : Nat) (lay : Layer) (digits : List Nat) : M (List Digest) :=
  (List.finRange (chainCount lay)).mapM fun i =>
    chainPW lay (route index lay).2 (route index lay).1 i.val (digits.getD i.val 0)
      (maxDigit lay i.val - digits.getD i.val 0) (wchainPads w lay i.val).1 (wchainPads w lay i.val).2
      (wchainHeaderPad w lay i.val) (wvalueFor w lay digits i.val)
theorem layerLeafP_eq (w : WBytes) (index : Nat) (lay : Layer) (digits : List Nat) :
    layerLeafP w index lay digits =
      (layerChains w index lay digits >>= WCT9.leafHashW lay (route index lay).2 (route index lay).1 (wtopLeafPad w)
        (wleafHigh w lay)) := rfl
theorem chainCount_pos (lay : Layer) : 0 < chainCount lay := by fin_cases lay <;> decide
theorem merkleNodeInput_top (tree heap : Nat) (left right : Digest) :
    WCT9.merkleNodeInput 0 tree heap left right = nodeInputP 3 0 tree heap left 0 right := by
  unfold WCT9.merkleNodeInput nodeInputP block4
  rw [WCT9.merkleTweak_top, show bytesLE 16 (0 : Digest) = zero16 by decide]
/-- The honest input of a tree node (C2 lower trees, C4 top tree: the packed fold input `merkleInputW`; top-nonce
layer: the honest pads are the keygen nonce digests, 0 on lower trees). -/
theorem merkle_honestInputW' (answers : Answers) (lay : Layer) (tree leaf step : Nat) :
    honestInput answers (.node lay tree step (leaf / 2 ^ (step + 1))) =
      pad64 (merkleInputW lay.val tree (height lay) leaf
        (fun j => treeValue (wotsTree answers lay tree) j (leaf / 2 ^ j ^^^ 1)) (fun _ => 0)
        (honestPads answers lay tree leaf) step
        (treeValue (wotsTree answers lay tree) step (leaf / 2 ^ step))) := by
  unfold merkleInputW honestInput honestPads
  dsimp only
  rw [Correctness.sibling_pair (fun n => treeValue (wotsTree answers lay tree) step n) (leaf / 2 ^ step),
    Correctness.div_pow_succ, WCT9.merkleNodeInputN_eq_lowerNodeInputP]
theorem hdrBlock_merkleInputW (lay tree h leaf : Nat) (path : Nat → Digest) (hpads : Nat → BitVec 64)
    (pads : Nat → Digest) (step : Nat) (value : Digest) :
    hdrBlock (pad64 (merkleInputW lay tree h leaf path hpads pads step value)) =
      bytesLE 16 (hpads step ++ WCT9.merkleWord lay tree (2 ^ (h - step - 1) + leaf / 2 ^ (step + 1))) := by
  unfold merkleInputW
  dsimp only
  split <;> rw [pad64_lowerNodeInputP, WCT9.lowerNodeInputP, List.append_assoc] <;> exact hdrBlock_prefix _ _ _
theorem merkleInputW_length (lay tree h leaf : Nat) (path : Nat → Digest) (hpads : Nat → BitVec 64)
    (pads : Nat → Digest) (step : Nat) (value : Digest) :
    (pad64 (merkleInputW lay tree h leaf path hpads pads step value)).length = 64 := by
  unfold merkleInputW
  dsimp only
  split <;> rw [pad64_lowerNodeInputP, lowerNodeInputP_length]
/-- C4: a top fold input carries the top label (`TopLow`: its low header word is `topNodeWord heap`). -/
theorem topLow_merkleInputW (tree h leaf : Nat) (path : Nat → Digest) (hpads : Nat → BitVec 64)
    (pads : Nat → Digest) (step : Nat) (value : Digest) :
    TopLow (hdrBlock (pad64 (merkleInputW 0 tree h leaf path hpads pads step value))) := by
  rw [hdrBlock_merkleInputW, topLow_bytesLE_iff, tweakLow_eq_low, BitVec.extractLsb'_append_eq_right,
    WCT9.merkleWord_top, topNodeWord_toNat64]
  rcases topNodeWord_small_or_special (2 ^ (h - step - 1) + leaf / 2 ^ (step + 1)) with hs | hs | hs | hs | hs
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr (Or.inl hs))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hs))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr hs))))
/-- C4: two top fold inputs of the same step have the same decoding key (the key of a top label keeps only the low
word, which is the label `topNodeWord heap`). -/
theorem merkleInputW_sameHeader_top {tree h leaf step : Nat}
    (path path' : Nat → Digest) (hpads hpads' : Nat → BitVec 64) (pads pads' : Nat → Digest) (value value' : Digest) :
    SameHeader (pad64 (merkleInputW 0 tree h leaf path hpads pads step value))
      (pad64 (merkleInputW 0 tree h leaf path' hpads' pads' step value')) := by
  refine ⟨by rw [merkleInputW_length, merkleInputW_length], ?_⟩
  rw [hdrKey_of_top (merkleInputW_length ..) (topLow_merkleInputW ..),
    hdrKey_of_top (merkleInputW_length ..) (topLow_merkleInputW ..), hdrBlock_merkleInputW, hdrBlock_merkleInputW,
    SigGolfCandidate.T3M.Extract.bytesLE_header_words, SigGolfCandidate.T3M.Extract.bytesLE_header_words,
    List.take_left' (bytesLE_length 8 _), List.take_left' (bytesLE_length 8 _)]
/-- Two fold inputs of the same step have the same decoding key: on the lower trees the high tweak word is ignored
because the packed node word is marked (heap `< 128`), on the top tree (C4) because the label is `TopLow`. C41: a
layer-1 pair label is `TopLow` too (keyed by the low word). -/
theorem merkleInputW_sameHeader {lay tree h leaf step : Nat} (hh : 2 ^ (h - step - 1) + leaf / 2 ^ (step + 1) < 128)
    (path path' : Nat → Digest) (hpads hpads' : Nat → BitVec 64) (pads pads' : Nat → Digest) (value value' : Digest) :
    SameHeader (pad64 (merkleInputW lay tree h leaf path hpads pads step value))
      (pad64 (merkleInputW lay tree h leaf path' hpads' pads' step value')) := by
  by_cases h0 : lay = 0
  · subst h0; exact merkleInputW_sameHeader_top _ _ _ _ _ _ _ _
  refine ⟨by rw [merkleInputW_length, merkleInputW_length], ?_⟩
  by_cases hP : WCT9.LowerPair (lay - 1) tree (2 ^ (h - step - 1) + leaf / 2 ^ (step + 1))
  · have hT : ∀ (hp : BitVec 64), TopLow (bytesLE 16 (hp ++ WCT9.merkleWord lay tree
        (2 ^ (h - step - 1) + leaf / 2 ^ (step + 1)))) := by
      intro hp
      rw [topLow_bytesLE_iff, tweakLow_eq_low, BitVec.extractLsb'_append_eq_right, WCT9.merkleWord_lower h0,
        WCT9.lowerNodeWord_toNat_pair hP]
      right; right; right; right
      rcases WCT9.lowerPairWord_band hP with hb | hb <;> omega
    rw [hdrKey_of_top (merkleInputW_length ..) (by rw [hdrBlock_merkleInputW]; exact hT _),
      hdrKey_of_top (merkleInputW_length ..) (by rw [hdrBlock_merkleInputW]; exact hT _), hdrBlock_merkleInputW,
      hdrBlock_merkleInputW, SigGolfCandidate.T3M.Extract.bytesLE_header_words,
      SigGolfCandidate.T3M.Extract.bytesLE_header_words, List.take_left' (bytesLE_length 8 _),
      List.take_left' (bytesLE_length 8 _)]
  have hm : 128 ≤ (WCT9.merkleWord lay tree (2 ^ (h - step - 1) + leaf / 2 ^ (step + 1))).toNat % 256 := by
    rw [WCT9.merkleWord_lower h0, (WCT9.lowerNodeWord_band hh _ _ hP).1]; exact Nat.le_add_right _ _
  have hn : ∀ (hp : BitVec 64), ¬ TopLow (bytesLE 16 (hp ++ WCT9.merkleWord lay tree
      (2 ^ (h - step - 1) + leaf / 2 ^ (step + 1)))) := by
    intro hp ht
    -- C47: the top step labels include `K = 0xe7404003` (inside the lower band); the marker byte excludes it.
    have := WCT9.lowerNodeWord_band hh (lay - 1) tree hP
    generalize 2 ^ (h - step - 1) + leaf / 2 ^ (step + 1) = heap at hh ht this
    rw [topLow_bytesLE_iff, tweakLow_eq_low, BitVec.extractLsb'_append_eq_right, WCT9.merkleWord_lower h0] at ht
    unfold SigGolfCandidate.T3.TopNine SigGolfCandidate.T3.TopStep at ht
    omega
  rw [hdrKey_of_len64 (merkleInputW_length ..) (by rw [hdrBlock_merkleInputW]; exact hn _),
    hdrKey_of_len64 (merkleInputW_length ..) (by rw [hdrBlock_merkleInputW]; exact hn _),
    hdrBlock_merkleInputW, hdrBlock_merkleInputW]
  apply canonicalHeader_high_irrelevant
  · exact hm
  · intro he
    rw [WCT9.merkleWord_lower h0] at he
    have hp : 1 ≤ 2 ^ (h - step - 1) := Nat.one_le_two_pow
    have hm' := WCT9.lowerTweak_marker hh lay tree hP
    simp only [WCT9.lowerTweak, append64_marker] at hm'
    have hz := congrArg (fun w : BitVec 64 => w.toNat % 256) he
    norm_num only [BitVec.toNat_ofNat] at hz
    have he0 : 128 + (2 ^ (h - step - 1) + leaf / 2 ^ (step + 1)) = 128 + 0 := hm'.symm.trans hz
    have hzero := Nat.add_left_cancel he0
    have hpos : 0 < 2 ^ (h - step - 1) + leaf / 2 ^ (step + 1) :=
      lt_of_lt_of_le (by decide : 0 < 1) (le_trans hp (Nat.le_add_right _ _))
    exact (ne_of_gt hpos) hzero
  · -- C47 / V6: a lower node word is at least `2 ^ 28`, never the c8 label `21692`.
    intro he
    rw [WCT9.merkleWord_lower h0] at he
    have hb := (WCT9.lowerNodeWord_band hh (lay - 1) tree hP).2.2.1
    rw [he] at hb
    exact absurd hb (by decide)
theorem hdrBlock_merkleInput (tag lay tree h leaf : Nat) (path pads : Nat → Digest) (step : Nat) (value : Digest) :
    hdrBlock (pad64 (merkleInput tag lay tree h leaf path pads step value)) =
      bytesLE 16 (nodeTweak tag lay tree (2 ^ (h - step - 1) + leaf / 2 ^ (step + 1))) := by
  unfold merkleInput
  dsimp only
  split <;> rw [pad64_nodeInputP, nodeInputP, hdrBlock_block4]
theorem merkleInput_length (tag lay tree h leaf : Nat) (path pads : Nat → Digest) (step : Nat) (value : Digest) :
    (pad64 (merkleInput tag lay tree h leaf path pads step value)).length = 64 := by
  unfold merkleInput
  dsimp only
  split <;> simp only [nodeInputP, pad64_block4, block4_length]
theorem hdrBlock_chainInputP (lay : Layer) (tree leaf i step : Nat) (pad0 pad1 : Digest)
    (headerPad : BitVec 64) (value : Digest) :
    hdrBlock (pad64 (chainInputP lay tree leaf i step pad0 pad1 headerPad value)) =
      bytesLE 16 (chainHeaderP lay tree leaf i step headerPad) := by
  rw [pad64_chainInputP, chainInputP_eq_block4, hdrBlock_block4]
private theorem canonicalHeader_replace_high (x : Digest) (pad : BitVec 64)
    (hb : 128 ≤ x.toNat % 256) (hd : x.extractLsb' 0 64 ≠ 26240#64) (hd' : x.extractLsb' 0 64 ≠ 21692#64) :
    canonicalHeader (bytesLE 16 (pad ++ x.extractLsb' 0 64)) =
      canonicalHeader (bytesLE 16 x) := by
  have hl : 128 ≤ (x.extractLsb' 0 64).toNat % 256 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  have hx : x.extractLsb' 64 64 ++ x.extractLsb' 0 64 = x :=
    BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64) (x := x)
  exact (canonicalHeader_high_irrelevant _ _ _ hl hd hd').trans
    (congrArg (fun y => canonicalHeader (bytesLE 16 y)) hx)
theorem canonicalHeader_chainHeaderP (lay : Layer) (tree leaf i step : Nat)
    (headerPad : BitVec 64) :
    canonicalHeader (bytesLE 16 (chainHeaderP lay tree leaf i step headerPad)) =
      canonicalHeader (bytesLE 16 (chainHeader lay tree leaf i step)) := by
  apply canonicalHeader_replace_high _ headerPad (SigGolfCandidate.T3.chainHeader_firstByte lay tree leaf i step)
  · intro he
    apply SigGolfCandidate.T3.Security.BPB.chainHeader_low_ne_digest lay tree leaf i step
    rw [tweakLow_eq_low, he]
    rfl
  · -- C47 / V6: a chain word is at least `1015808`, never the c8 label `21692`.
    intro he
    have hg := ClaudeWCT.W9.T3.TopMoment.chainHeader_low_ge lay tree leaf i step
    rw [tweakLow_eq_low, he] at hg
    exact absurd hg (by decide)
theorem layerChains_queried (answers : Answers) (w : WBytes) (index : Nat) (lay : Layer) (digits : List Nat)
    (leaf tree : Nat) (hleaf : (route index lay).1 = leaf) (htree : (route index lay).2 = tree)
    (i : Nat) (hi : i < chainCount lay) :
    ∀ q ∈ queried answers (chainPW lay tree leaf i (digits.getD i 0)
        (maxDigit lay i - digits.getD i 0) (wchainPads w lay i).1 (wchainPads w lay i).2
          (wchainHeaderPad w lay i) (wvalueFor w lay digits i)),
      q ∈ queried answers (layerChains w index lay digits) := by
  subst hleaf htree
  unfold layerChains
  exact queried_mapM_mem answers (fun i : Fin (chainCount lay) =>
    chainPW lay (route index lay).2 (route index lay).1 i.val (digits.getD i.val 0)
      (maxDigit lay i.val - digits.getD i.val 0) (wchainPads w lay i.val).1 (wchainPads w lay i.val).2
      (wchainHeaderPad w lay i.val) (wvalueFor w lay digits i.val))
        (List.finRange (chainCount lay)) ⟨i, hi⟩ (List.mem_finRange _)
theorem map_finRange_val {β : Type} (n : Nat) (g : Nat → β) :
    (List.finRange n).map (fun i => g i.val) = (List.range n).map g := by
  rw [show (fun i : Fin n => g i.val) = g ∘ Fin.val from rfl, ← List.map_map, map_val_finRange]
theorem route_tree_bound (index : Nat) (lay : Layer) (hidx : index < 2 ^ 31) : (route index lay).2 < 2 ^ 32 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hidx (by norm_num))
theorem route_routed_bound (index : Nat) (lay : Layer) (hidx : index < 2 ^ 31) :
    (route index lay).2 * 2 ^ height lay + (route index lay).1 < 2 ^ 32 := by
  unfold route
  dsimp only
  generalize hb : ((![19, 12, 6, 0] : Layer → Nat) lay) = b
  have hd : index / 2 ^ (b + height lay) * 2 ^ height lay + index / 2 ^ b % 2 ^ height lay = index / 2 ^ b := by
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod' _ _
  rw [hd]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hidx (by norm_num))
theorem height_le (lay : Layer) : height lay ≤ 12 := by fin_cases lay <;> decide
theorem chainCount_le (lay : Layer) : chainCount lay ≤ 58 := by fin_cases lay <;> decide
theorem width_le (lay : Layer) (i : Nat) : width lay i ≤ 3 := by unfold width; omega
/-- The chains and the leaf hash of a layer reach the honest WOTS root: either a hit, or the leaf pads are zero and
every chain starts from its honest value (with zero pads when it takes a step). -/
theorem layerLeaf_extract (answers : Answers) (w : WBytes) (index : Nat) (lay : Layer) (digits : List Nat)
    (hidx : index < 2 ^ 31) (hvalid : Cost.ValidDigits lay digits)
    (hv0 : evalWithAnswerFn answers (layerLeafP w index lay digits) =
      wotsRoot answers lay (route index lay).2 (route index lay).1) :
    HitIn answers (queried answers (layerLeafP w index lay digits)) ∨
      ((∀ i, i < chainCount lay →
        wvalueFor w lay digits i = wotsValue answers lay (route index lay).2 (route index lay).1 digits i ∧
          (digits.getD i 0 < maxDigit lay i →
            wchainPads w lay i = (0, 0) ∧ wchainHeaderPad w lay i = 0)) ∧
        wleafHigh w lay = 0) := by
  classical
  by_cases hH : HitIn answers (queried answers (layerLeafP w index lay digits))
  · exact Or.inl hH
  right
  have hleafB := route_leaf_bound index lay
  have htreeB := route_tree_bound index lay hidx
  have hrouted := route_routed_bound index lay hidx
  have hqC : ∀ q ∈ queried answers (layerChains w index lay digits),
      q ∈ queried answers (layerLeafP w index lay digits) := by
    intro q hq
    rw [layerLeafP_eq, queried_bind]
    exact List.mem_append_left _ hq
  generalize hleaf : (route index lay).1 = leaf at hleafB hrouted hv0 hH hqC ⊢
  generalize htree : (route index lay).2 = tree at htreeB hrouted hv0 hH hqC ⊢
  have htree31 : tree < 2 ^ 31 := by
    rw [← htree]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hidx
  have hleaf12 : leaf < 4096 :=
    lt_of_lt_of_le hleafB (Nat.pow_le_pow_right (by decide) (height_le lay))
  rw [layerLeafP_eq, evalWithAnswerFn_bind, hleaf, htree] at hv0
  have hends : evalWithAnswerFn answers (layerChains w index lay digits) =
      (List.range (chainCount lay)).map (fun i => evalWithAnswerFn answers
        (chainPW lay tree leaf i (digits.getD i 0) (maxDigit lay i - digits.getD i 0)
          (wchainPads w lay i).1 (wchainPads w lay i).2
          (wchainHeaderPad w lay i) (wvalueFor w lay digits i))) := by
    rw [layerChains, Correctness.eval_mapM, hleaf, htree]
    exact map_finRange_val _ (fun i => evalWithAnswerFn answers
        (chainPW lay tree leaf i (digits.getD i 0) (maxDigit lay i - digits.getD i 0)
          (wchainPads w lay i).1 (wchainPads w lay i).2
          (wchainHeaderPad w lay i) (wvalueFor w lay digits i)))
  rcases leafHashW_extract answers lay tree leaf (wtopLeafPad w) (wleafHigh w lay)
      (evalWithAnswerFn answers (layerChains w index lay digits))
      ((List.range (chainCount lay)).map (wotsEnd answers lay tree leaf))
      (by rw [hends]; simp) (by simp) hv0 with ⟨hE, hhi⟩ | ⟨hhit, hsame, hq⟩
  swap
  · exfalso
    apply hH
    refine ⟨.leaf lay tree leaf, _, ⟨hleafB, hrouted⟩, ?_, hhit, hsame⟩
    rw [layerLeafP_eq, queried_bind, hleaf, htree]
    exact List.mem_append_right _ hq
  refine ⟨?_, hhi⟩
  rw [hends] at hE
  have hE' := (List.map_inj_left).mp hE
  intro i hi
  have hd := hvalid i hi
  have hci := hE' i (List.mem_range.mpr hi)
  have hw : maxDigit lay i ≤ 7 := by unfold maxDigit; split_ifs <;> omega
  have hc := chainCount_le lay
  have hreach : pathValueW answers (fun s => WCT9.chainHigh lay i (digits.getD i 0 + s))
      (chainPathInputW lay tree leaf i (digits.getD i 0) (wchainPads w lay i).1 (wchainPads w lay i).2
        (wchainHeaderPad w lay i)) (wvalueFor w lay digits i) (maxDigit lay i - digits.getD i 0) =
      honestChainValueW answers lay tree leaf i (wotsSeed answers lay tree leaf i)
        (digits.getD i 0 + (maxDigit lay i - digits.getD i 0)) := by
    unfold pathValueW
    rw [← chainPW_eq_hashPathW, hci, Nat.add_sub_cancel' hd]; rfl
  rcases chainPathW_extract answers lay tree leaf i _ _ _ _ _ _ _
      htree31 hleaf12 (by omega) (Or.inr (by omega)) hreach with
      ⟨hval, hpads⟩ | ⟨step, hstep, hq, hhit⟩
  · refine ⟨hval, fun hlt => ?_⟩
    obtain ⟨h0, h1, hh⟩ := hpads (by omega)
    exact ⟨Prod.ext h0 h1, hh⟩
  · exfalso
    apply hH
    have hs6 : digits.getD i 0 + step ≤ 6 := by omega
    refine ⟨.chain lay tree leaf i (digits.getD i 0 + step),
      pad64 (pathInputW answers (fun s => WCT9.chainHigh lay i (digits.getD i 0 + s))
        (chainPathInputW lay tree leaf i (digits.getD i 0) (wchainPads w lay i).1 (wchainPads w lay i).2
          (wchainHeaderPad w lay i)) (wvalueFor w lay digits i) step),
      ⟨htree31, hleaf12, by omega, by omega⟩, ?_, ?_, ?_⟩
    · apply hqC
      apply layerChains_queried answers w index lay digits leaf tree hleaf htree i hi
      rw [chainPW_eq_hashPathW]; exact hq
    · rw [hashHitAt_iff]
      simp only [honestInput, Pos.high]
      exact hhit
    · refine SameHeader.of_canonical ?_ ?_ ?_
      · rw [honestInput_length, pathInputW, chainPathInputW, pad64_chainInputPW, chainInputPW_length]; simp [Pos.len]
      · rw [honestInput_length]; simp [Pos.len]
      simp only [honestInput]
      rw [pathInputW, chainPathInputW, pad64_chainInputPW, WCT9.chainInputW_padded]
      change canonicalHeader (((chainInputPW _ _ _ _ _ _ _ _ _).drop 16).take 16) =
        canonicalHeader (((WCT9.chainInputW _ _ _ _ _ _).drop 16).take 16)
      rw [chainInputPW_header, WCT9.chainInputW_header]
      exact canonicalHeader_chainHeaderP _ _ _ _ _ _
theorem foldlM_finRange_eq_hashPathW (high : Nat → Bool) (input : Nat → Digest → HashInput)
    (count : Nat) (initial : Digest) :
    (List.finRange count).foldlM (fun value j => WCT9.halfHash (high j.val) (input j.val value)) initial =
      hashPathW high input count initial := by
  unfold hashPathW
  rw [← map_val_finRange count, List.foldlM_map]
/-- C4: `layerP` (every fold one-word, half by heap parity) as the leaf hash followed by a half-aware hash path of
`height lay` folds. -/
theorem layerP_eq_hashPathW (w : WBytes) (index : Nat) (lay : Layer) (digits : List Nat) :
    layerP w index lay digits = (layerLeafP w index lay digits >>= fun value =>
      hashPathW (merkleHighW lay.val (height lay) (route index lay).1)
        (merkleInputW lay.val (route index lay).2 (height lay) (route index lay).1
          (wpath w lay (route index lay).1) (wmerkleHigh w lay (route index lay).1) (wmerklePad w lay (route index lay).1))
        (height lay) value) := by
  unfold layerP layerLeafP
  rcases route index lay with ⟨leaf, tree⟩
  dsimp only
  rw [bind_assoc]
  congr 1
  funext ends
  congr 1
  funext value
  rw [← foldlM_finRange_eq_hashPathW (merkleHighW lay.val (height lay) leaf)
    (merkleInputW lay.val tree (height lay) leaf (wpath w lay leaf) (wmerkleHigh w lay leaf) (wmerklePad w lay leaf))
    (height lay) value]
  rfl
/-- C4: the top layer's leaf hash and 12 folds as a half-aware hash path (`layerP` is stated for every layer). -/
theorem layerP_extract (answers : Answers) (w : WBytes) (index : Nat) (lay : Layer) (digits : List Nat)
    (hlay : lay = 0) (hidx : index < 2 ^ 31) (hvalid : Cost.ValidDigits lay digits)
    (reaches : evalWithAnswerFn answers (layerP w index lay digits) = honestRoot answers lay (route index lay).2) :
    HitIn answers (queried answers (layerP w index lay digits)) ∨ LayerShaped answers w index lay digits := by
  classical
  by_cases hH : HitIn answers (queried answers (layerP w index lay digits))
  · exact Or.inl hH
  right
  have hl0 : lay.val = 0 := by rw [hlay]; rfl
  have hqL : ∀ q ∈ queried answers (layerLeafP w index lay digits), q ∈ queried answers (layerP w index lay digits) := by
    intro q hq
    rw [layerP_eq_hashPathW, queried_bind]
    exact List.mem_append_left _ hq
  have hqM : ∀ q ∈ queried answers (hashPathW (merkleHighW lay.val (height lay) (route index lay).1)
      (merkleInputW lay.val (route index lay).2 (height lay) (route index lay).1 (wpath w lay (route index lay).1)
        (wmerkleHigh w lay (route index lay).1) (wmerklePad w lay (route index lay).1)) (height lay)
      (evalWithAnswerFn answers (layerLeafP w index lay digits))),
      q ∈ queried answers (layerP w index lay digits) := by
    intro q hq
    rw [layerP_eq_hashPathW, queried_bind]
    exact List.mem_append_right _ hq
  have hleafB := route_leaf_bound index lay
  have htreeB := route_tree_bound index lay hidx
  have hM := merklePathW_extract answers lay.val (route index lay).2 (height lay) (route index lay).1
    (height lay) (wpath w lay (route index lay).1)
    (fun j => treeValue (wotsTree answers lay (route index lay).2) j ((route index lay).1 / 2 ^ j ^^^ 1))
    (fun step => treeValue (wotsTree answers lay (route index lay).2) step ((route index lay).1 / 2 ^ step))
    (wmerkleHigh w lay (route index lay).1) (wmerklePad w lay (route index lay).1)
    (honestPads answers lay (route index lay).2 (route index lay).1)
    (evalWithAnswerFn answers (layerLeafP w index lay digits))
    (fun step hstep => merkleInputW_wotsTree_reference answers lay (route index lay).2 (route index lay).1 hleafB
      step hstep)
    (by
      have h := reaches
      rw [layerP_eq_hashPathW, evalWithAnswerFn_bind] at h
      unfold pathValueW
      rw [Nat.div_eq_of_lt hleafB]
      exact h)
  rcases hM with ⟨hv0, hpath⟩ | ⟨step, hstep, hq, hhit⟩
  swap
  · exfalso
    apply hH
    refine ⟨.node lay (route index lay).2 step ((route index lay).1 / 2 ^ (step + 1)), pad64 (pathInputW answers
      (merkleHighW lay.val (height lay) (route index lay).1)
      (merkleInputW lay.val (route index lay).2 (height lay) (route index lay).1 (wpath w lay (route index lay).1)
        (wmerkleHigh w lay (route index lay).1) (wmerklePad w lay (route index lay).1))
      (evalWithAnswerFn answers (layerLeafP w index lay digits)) step), ⟨htreeB, hstep, Or.inl hlay,
        fun _ => by subst hlay; exact route_top_tree index hidx, ?_⟩, hqM _ hq, ?_, ?_⟩
    · simpa only [Nat.sub_sub, Nat.zero_add] using Correctness.div_pow_bound (start := 0) (level := step + 1)
        (node := (route index lay).1) (height := height lay) (by omega) (by simpa using hleafB)
    · rw [hashHitAt_iff, merkle_honestInputW' answers lay]; exact hhit
    · rw [merkle_honestInputW' answers lay, pathInputW, hl0]
      exact merkleInputW_sameHeader_top _ _ _ _ _ _ _ _
  rw [pow_zero, Nat.div_one, WCT9.wotsTree_leaf answers lay _ _ hleafB] at hv0
  rcases layerLeaf_extract answers w index lay digits hidx hvalid hv0 with hhit | ⟨hchains, hhi⟩
  · exact absurd (hhit.mono hqL) hH
  exact ⟨fun j hj => ⟨(hpath j hj).1, fun _ => (hpath j hj).2.2, fun _ => (hpath j hj).2.1⟩, hchains, hhi⟩

/-- The lower path of `layerPairP` as a half-aware hash path (C2). -/
theorem layerPairP_eq_hashPathW (w : WBytes) (index : Nat) (lay : Layer) (digits : List Nat) :
    layerPairP w index lay digits = (layerLeafP w index lay digits >>= fun value =>
      hashPathW (merkleHighW lay.val (height lay) (route index lay).1)
        (merkleInputW lay.val (route index lay).2 (height lay) (route index lay).1
          (wpath w lay (route index lay).1) (wmerkleHigh w lay (route index lay).1) (wmerklePad w lay (route index lay).1))
        (height lay - 1) value >>= fun top =>
      pure (if (route index lay).1 / 2 ^ (height lay - 1) % 2 = 0
        then (top, wpath w lay (route index lay).1 (height lay - 1))
        else (wpath w lay (route index lay).1 (height lay - 1), top))) := by
  unfold layerPairP layerLeafP
  rcases route index lay with ⟨leaf, tree⟩
  dsimp only
  rw [bind_assoc]
  congr 1
  funext ends
  congr 1
  funext value
  rw [← foldlM_finRange_eq_hashPathW (merkleHighW lay.val (height lay) leaf)
    (merkleInputW lay.val tree (height lay) leaf (wpath w lay leaf) (wmerkleHigh w lay leaf) (wmerklePad w lay leaf))
    (height lay - 1) value]
  rfl
theorem height_pos (lay : Layer) : 1 ≤ height lay := by fin_cases lay <;> decide
theorem height_le7 {lay : Layer} (h0 : lay.val ≠ 0) : height lay ≤ 7 := by
  fin_cases lay <;> simp_all [height]
theorem lower_heap_lt128 {lay : Layer} (h0 : lay.val ≠ 0) {leaf step : Nat} (hleaf : leaf < 2 ^ height lay) :
    2 ^ (height lay - step - 1) + leaf / 2 ^ (step + 1) < 128 := by
  have h7 := height_le7 h0
  have hp : 2 ^ (height lay - step - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : leaf < 2 ^ 7 := lt_of_lt_of_le hleaf (Nat.pow_le_pow_right (by decide) h7)
  have hd : leaf / 2 ^ (step + 1) ≤ leaf / 2 := Nat.div_le_div_left (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (step + 1) := Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
  have h64 : (2 : Nat) ^ 6 = 64 := by norm_num
  have h128 : (2 : Nat) ^ 7 = 128 := by norm_num
  omega
theorem layerPairP_extract (answers : Answers) (w : WBytes) (index : Nat) (lay : Layer) (digits : List Nat)
    (hidx : index < 2 ^ 31) (hvalid : Cost.ValidDigits lay digits) (hlay : lay.val ≠ 0)
    (reaches : evalWithAnswerFn answers (layerPairP w index lay digits) = honestPair answers lay (route index lay).2) :
    HitIn answers (queried answers (layerPairP w index lay digits)) ∨ LayerShaped answers w index lay digits := by
  classical
  by_cases hH : HitIn answers (queried answers (layerPairP w index lay digits))
  · exact Or.inl hH
  right
  have hh := height_pos lay
  have hqL : ∀ q ∈ queried answers (layerLeafP w index lay digits),
      q ∈ queried answers (layerPairP w index lay digits) := by
    intro q hq
    rw [layerPairP_eq_hashPathW, queried_bind]
    exact List.mem_append_left _ hq
  have hqM : ∀ q ∈ queried answers (hashPathW (merkleHighW lay.val (height lay) (route index lay).1)
      (merkleInputW lay.val (route index lay).2 (height lay) (route index lay).1 (wpath w lay (route index lay).1)
        (wmerkleHigh w lay (route index lay).1) (wmerklePad w lay (route index lay).1)) (height lay - 1)
      (evalWithAnswerFn answers (layerLeafP w index lay digits))),
      q ∈ queried answers (layerPairP w index lay digits) := by
    intro q hq
    rw [layerPairP_eq_hashPathW, queried_bind, queried_bind]
    exact List.mem_append_right _ (List.mem_append_left _ hq)
  have hleafB := route_leaf_bound index lay
  have htreeB := route_tree_bound index lay hidx
  have hq2 : (route index lay).1 / 2 ^ (height lay - 1) = 0 ∨ (route index lay).1 / 2 ^ (height lay - 1) = 1 := by
    have hq : (route index lay).1 / 2 ^ (height lay - 1) < 2 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      have he : 2 ^ (height lay - 1) * 2 = 2 ^ height lay := by rw [← pow_succ, Nat.sub_add_cancel hh]
      rw [Nat.mul_comm, he]
      exact hleafB
    generalize (route index lay).1 / 2 ^ (height lay - 1) = q at hq ⊢
    omega
  rw [layerPairP_eq_hashPathW, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at reaches
  generalize htop : evalWithAnswerFn answers (hashPathW (merkleHighW lay.val (height lay) (route index lay).1)
      (merkleInputW lay.val (route index lay).2 (height lay) (route index lay).1 (wpath w lay (route index lay).1)
        (wmerkleHigh w lay (route index lay).1) (wmerklePad w lay (route index lay).1)) (height lay - 1)
      (evalWithAnswerFn answers (layerLeafP w index lay digits))) = top at reaches
  have hpair : top = treeValue (wotsTree answers lay (route index lay).2) (height lay - 1)
        ((route index lay).1 / 2 ^ (height lay - 1)) ∧
      wpath w lay (route index lay).1 (height lay - 1) =
        treeValue (wotsTree answers lay (route index lay).2) (height lay - 1)
          ((route index lay).1 / 2 ^ (height lay - 1) ^^^ 1) := by
    unfold honestPair at reaches
    rcases hq2 with h | h <;> simp only [h] at reaches ⊢ <;>
      simp only [Nat.one_mod, if_true, if_false, Prod.mk.injEq, one_ne_zero] at reaches <;>
      exact ⟨by first | exact reaches.1 | exact reaches.2, by first | exact reaches.2 | exact reaches.1⟩
  have hM := merklePathW_extract answers lay.val (route index lay).2 (height lay) (route index lay).1
    (height lay - 1) (wpath w lay (route index lay).1)
    (fun j => treeValue (wotsTree answers lay (route index lay).2) j ((route index lay).1 / 2 ^ j ^^^ 1))
    (fun step => treeValue (wotsTree answers lay (route index lay).2) step ((route index lay).1 / 2 ^ step))
    (wmerkleHigh w lay (route index lay).1) (wmerklePad w lay (route index lay).1)
    (honestPads answers lay (route index lay).2 (route index lay).1)
    (evalWithAnswerFn answers (layerLeafP w index lay digits))
    (fun step hstep => merkleInputW_wotsTree_reference answers lay (route index lay).2 (route index lay).1 hleafB
      step (by omega))
    (by unfold pathValueW; rw [htop]; exact hpair.1)
  rcases hM with ⟨hv0, hpath⟩ | ⟨step, hstep, hq, hhit⟩
  swap
  · exfalso
    apply hH
    refine ⟨.node lay (route index lay).2 step ((route index lay).1 / 2 ^ (step + 1)), pad64 (pathInputW answers
      (merkleHighW lay.val (height lay) (route index lay).1)
      (merkleInputW lay.val (route index lay).2 (height lay) (route index lay).1 (wpath w lay (route index lay).1)
        (wmerkleHigh w lay (route index lay).1) (wmerklePad w lay (route index lay).1))
      (evalWithAnswerFn answers (layerLeafP w index lay digits)) step), ⟨htreeB, by omega, Or.inr (by omega),
        fun hl => by subst hl; exact route_top_tree index hidx, ?_⟩, hqM _ hq, ?_, ?_⟩
    · simpa only [Nat.sub_sub, Nat.zero_add] using Correctness.div_pow_bound (start := 0) (level := step + 1)
        (node := (route index lay).1) (height := height lay) (by omega) (by simpa using hleafB)
    · rw [hashHitAt_iff, merkle_honestInputW' answers lay]; exact hhit
    · rw [merkle_honestInputW' answers lay, pathInputW]
      exact merkleInputW_sameHeader (lower_heap_lt128 hlay hleafB) _ _ _ _ _ _ _ _
  rw [pow_zero, Nat.div_one, WCT9.wotsTree_leaf answers lay _ _ hleafB] at hv0
  rcases layerLeaf_extract answers w index lay digits hidx hvalid hv0 with hhit | ⟨hchains, hhi⟩
  · exact absurd (hhit.mono hqL) hH
  refine ⟨fun j hj => ?_, hchains, hhi⟩
  by_cases hjt : j < height lay - 1
  · exact ⟨(hpath j hjt).1, fun _ => (hpath j hjt).2.2, fun _ => (hpath j hjt).2.1⟩
  · have hj1 : j = height lay - 1 := by omega
    subst hj1
    exact ⟨hpair.2, fun h => by omega, fun h => by omega⟩

end ClaudeWCT.W9.T3M.Extract
namespace ClaudeWCT.W9.T3M.Extract
open OracleComp OracleSpec SigGolfCandidate.T3 SigGolfCandidate.T3M
open SigGolfCandidate.T3M.SecurityInputs SigGolfCandidate.T3M.SecurityExtraction
open Correctness (Answers treeValue)
open ClaudeWCT.WCT9 (wotsTree wotsSeed wotsEnd wotsValue wotsRoot)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
/-- Zero chain pads: the verifier chain is the honest chain of the current scheme. -/
theorem chainPW_zero_route (index : Nat) (lay : Layer) (i : Fin (chainCount lay))
    (digit : Nat) (value : Digest) (hindex : index < 2 ^ 31) :
    chainPW lay (route index lay).2 (route index lay).1 i.val digit (maxDigit lay i.val - digit) 0 0 0 value =
      WCT9.chainW lay (route index lay).2 (route index lay).1 i.val digit (maxDigit lay i.val - digit) value := by
  have hi := i.isLt
  have ht : (route index lay).2 < 2 ^ 31 := by fin_cases lay <;> simp [route, height] <;> omega
  have hl : (route index lay).1 < 4096 := by fin_cases lay <;> simp [route, height] <;> omega
  have hi64 : i.val < 64 := by have := chainCount_le lay; omega
  have hm : maxDigit lay i.val ≤ 7 := by unfold maxDigit; split_ifs <;> decide
  unfold chainPW WCT9.chainW
  apply WCT9.foldlM_congr_of_mem
  intro s hs v
  rw [List.mem_range'_1] at hs
  rw [chainInputW_eq_zero _ _ _ _ _ _ ht hl hi64 (by omega)]
/-- Zero leaf pads: the verifier leaf hash is the honest one. -/
theorem leafHashW_shaped {lay : Layer} {tree leaf : Nat} {pad : Digest} {hi : BitVec 64} (hh : hi = 0)
    (ends : List Digest) :
    WCT9.leafHashW lay tree leaf pad hi ends = WCT9.lowerLeafHash lay tree leaf ends := by
  -- T51 ("endpad"): `leafInputW` never reads `pad`
  subst hh
  rfl

theorem layerP_shaped_core (answers : Answers) (N : HashOutput) (w : WBytes) (lay : Layer) (digits : List Nat)
    (hlay : lay.val = 0) (hs : LayerShaped answers w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) lay digits)
    -- Top-nonce layer (r3-lean-nonsec): the legacy `recoverLayer` hashes zero node pads; the img-v6 witness interface
    -- (HonestN) supplies this, or replaces this lemma by its nonce-reading top verifier.
    (hpad : ∀ j, j < height lay → wmerklePad w lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) lay).1 j = 0) :
    layerP w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) lay digits =
      recoverLayer (WCT9.toT3Signature (effectiveSignature (witDecP N w).signature (padDecP N w) digits)) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) lay digits := by
  have hl0 : lay = 0 := Fin.ext hlay
  subst hl0
  have hpath : ∀ j : Fin (height 0), ((WCT9.toT3Signature (effectiveSignature (witDecP N w).signature (padDecP N w) digits)).layers 0).path j =
      wpath w 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1 j.val := fun _ => rfl
  have hvals : ∀ i : Fin (chainCount 0),
      ((WCT9.toT3Signature (effectiveSignature (witDecP N w).signature (padDecP N w) digits)).layers 0).values i = wvalueFor w 0 digits i.val :=
    fun i => valueP_dec N w 0 digits i
  have hindex : SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N) < 2 ^ 31 := SigGolfCandidate.T3.hyperIndex_lt _
  -- Witness stack: zero pads give the top chain of the current scheme (`chainW 0 0 = topChain = layChain 0`).
  have hzero : ∀ (i : Fin (chainCount 0)) (digit : Nat) (value : Digest),
      chainPW 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).2 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1 i.val digit
        (maxDigit 0 i.val - digit) 0 0 0 value =
      layChain 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).2 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1 i.val digit
        (maxDigit 0 i.val - digit) value := by
    intro i digit value
    rw [chainPW_zero_route _ 0 i digit value hindex, route_top_tree _ hindex, WCT9.chainW_top_eq, layChain_top]
  have hleaf := leafHashW_shaped (lay := 0) (tree := (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).2)
    (leaf := (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1) (pad := wtopLeafPad w) hs.2.2
  unfold layerP recoverLayer
  simp only [hpath, hvals, hleaf, WCT9.lowerLeafHash_top]
  have hmz : ∀ j : Fin (height 0), wmerklePad w 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1 j.val = 0 :=
    fun j => hpad j.val j.isLt
  have hmh : ∀ j : Fin (height 0), wmerkleHigh w 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1 j.val = 0 :=
    fun j => (hs.1 j.val j.isLt).2.2 (Or.inr hlay)
  generalize hr : route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0 = r at hs hzero hmz hmh ⊢
  obtain ⟨leaf, tree⟩ := r
  dsimp only at hs hzero hmz hmh ⊢
  have hchains : ((List.finRange (chainCount 0)).mapM fun i =>
      chainPW 0 tree leaf i.val (digits.getD i.val 0) (maxDigit 0 i.val - digits.getD i.val 0)
        (wchainPads w 0 i.val).1 (wchainPads w 0 i.val).2
        (wchainHeaderPad w 0 i.val) (wvalueFor w 0 digits i.val)) =
      ((List.finRange (chainCount 0)).mapM fun i =>
      layChain 0 tree leaf i.val (digits.getD i.val 0) (maxDigit 0 i.val - digits.getD i.val 0)
        (wvalueFor w 0 digits i.val)) := by
    congr 1
    funext i
    by_cases hd : digits.getD i.val 0 < maxDigit 0 i.val
    · rw [((hs.2.1 i.val i.isLt).2 hd).1, ((hs.2.1 i.val i.isLt).2 hd).2]
      exact hzero i _ _
    · have h0 : maxDigit 0 i.val - digits.getD i.val 0 = 0 := by omega
      rw [h0]
      rfl
  rw [hchains]
  congr 1
  funext ends
  congr 1
  funext value
  congr 1
  funext v j
  rw [hmz j, hmh j, ← WCT9.lowerNodeHash_eqP', Fin.val_zero, WCT9.lowerNodeHash_top]

end ClaudeWCT.W9.T3M.Extract
end
-- ==== merged from ClaudeWCT_W9_T3M_Extract_Layers ====
section

namespace ClaudeWCT.W9.T3M.Extract
open OracleComp OracleSpec SigGolfCandidate.T3 SigGolfCandidate.T3M
open SigGolfCandidate.T3M.SecurityInputs SigGolfCandidate.T3M.SecurityExtraction
open Correctness (Answers treeValue)
open ClaudeWCT.WCT9 (wotsTree wotsSeed wotsEnd wotsValue wotsRoot)
open SphincsSecurity (bytesLE)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
theorem Diverge.mono {answers : Answers} {w : WBytes} {index : Nat} {lay : Layer} {qs qs' : List Spec.Domain}
    (h : Diverge answers w index lay qs) (hsub : ∀ q ∈ qs, q ∈ qs') : Diverge answers w index lay qs' := by
  obtain ⟨msg, digits, hfit, hne, hf, hs, hq⟩ := h
  exact ⟨msg, digits, hfit, hne, hf, hs, hsub _ hq⟩
theorem msgFits_honestMsg (answers : Answers) (index : Nat) (lay : Layer) :
    msgFits lay (honestMsg answers index lay) := by
  unfold honestMsg
  split <;> trivial
theorem ofNat_val (n : Nat) (hn : n < 4) : (Fin.ofNat 4 n : Layer).val = n := Nat.mod_eq_of_lt hn
theorem honestMsg_lower (answers : Answers) (index n : Nat) (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    honestMsg answers index (Fin.ofNat 4 (n - 1)) =
      .pair (honestPair answers (Fin.ofNat 4 n) (route index (Fin.ofNat 4 n)).2).1
        (honestPair answers (Fin.ofNat 4 n) (route index (Fin.ofNat 4 n)).2).2 := by
  have hv : (Fin.ofNat 4 (n - 1) : Layer).val = n - 1 := ofNat_val _ (by omega)
  have hl : (⟨(Fin.ofNat 4 (n - 1) : Layer).val + 1, by omega⟩ : Layer) = Fin.ofNat 4 n := by
    apply Fin.ext
    show (Fin.ofNat 4 (n - 1) : Layer).val + 1 = (Fin.ofNat 4 n : Layer).val
    rw [hv, ofNat_val n (by omega)]
    omega
  unfold honestMsg
  rw [dif_pos (by rw [hv]; omega)]
  simp only [hl]
theorem honestMsg_three (answers : Answers) (index : Nat) :
    honestMsg answers index (Fin.ofNat 4 3) = .pair (honestTop answers (SigGolfCandidate.T3.hyperIndex index)).1
      (honestTop answers (SigGolfCandidate.T3.hyperIndex index)).2 := by
  unfold honestMsg
  rw [dif_neg (by decide)]
private theorem queried_map_l {α β : Type} (answers : Answers) (f : α → β) (p : M α) :
    queried answers (f <$> p) = queried answers p := by
  rw [map_eq_bind_pure_comp, queried_bind]
  simp
theorem layersBC_succ_eq (w : WBytes) (index n : Nat) (msg : WCT9.LayerMsg) :
    layersBC w index (n + 1) msg =
      if (wbcCtr w index (Fin.ofNat 4 n)).toNat ≥ WCT9.verifyWindow then pure none else
      (ClaudeWCT.WCT9.encodingHash (Fin.ofNat 4 n) (layerEncodingInputP (Fin.ofNat 4 n) (route index (Fin.ofNat 4 n)).2
          (route index (Fin.ofNat 4 n)).1 msg (wbcCtr w index (Fin.ofNat 4 n)) (wbcPad w index (Fin.ofNat 4 n)) (wbcRight w)
          (wbcHigh w index (Fin.ofNat 4 n))) >>= fun answer =>
        if n = 0 then topLayerP w index answer
        else match decode (Fin.ofNat 4 n) answer with
          | some digits => layerGuardedPairP w index (Fin.ofNat 4 n) answer digits >>= fun pair =>
              match pair with
              | some pair => layersBC w index n (.pair pair.1 pair.2)
              | _ => pure none
          | _ => pure none) := by
  conv_lhs => unfold layersBC
  rfl
theorem layersBC_succ_split (answers : Answers) (w : WBytes) (index n : Nat) (msg : WCT9.LayerMsg) (out : Digest)
    (h : evalWithAnswerFn answers (layersBC w index (n + 1) msg) = some out) :
    ∃ digits, Frame answers w index (Fin.ofNat 4 n) msg digits ∧
      encodingQuery w index (Fin.ofNat 4 n) msg ∈ queried answers (layersBC w index (n + 1) msg) ∧
      (n = 0 → evalWithAnswerFn answers (layerP w index (Fin.ofNat 4 n) digits) = out ∧
        ∀ q ∈ queried answers (layerP w index (Fin.ofNat 4 n) digits),
          q ∈ queried answers (layersBC w index (n + 1) msg)) ∧
      (n ≠ 0 →
        evalWithAnswerFn answers (layersBC w index n
          (.pair (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).1
            (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).2)) = some out ∧
        (∀ q ∈ queried answers (layerPairP w index (Fin.ofNat 4 n) digits),
          q ∈ queried answers (layersBC w index (n + 1) msg)) ∧
        (∀ q ∈ queried answers (layersBC w index n
            (.pair (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).1
              (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).2)),
          q ∈ queried answers (layersBC w index (n + 1) msg))) := by
  rw [layersBC_succ_eq] at h ⊢
  by_cases hc : (wbcCtr w index (Fin.ofNat 4 n)).toNat ≥ WCT9.verifyWindow
  · rw [if_pos hc] at h; simp at h
  rw [if_neg hc] at h ⊢
  rw [evalWithAnswerFn_bind] at h
  rw [queried_bind]
  generalize hans : evalWithAnswerFn answers (ClaudeWCT.WCT9.encodingHash (Fin.ofNat 4 n) (layerEncodingInputP (Fin.ofNat 4 n)
    (route index (Fin.ofNat 4 n)).2 (route index (Fin.ofNat 4 n)).1 msg (wbcCtr w index (Fin.ofNat 4 n))
    (wbcPad w index (Fin.ofNat 4 n)) (wbcRight w) (wbcHigh w index (Fin.ofNat 4 n)))) = answer at h ⊢
  have hdig : ∃ digits, decode (Fin.ofNat 4 n) answer = some digits := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [if_true] at h
      exact decode_of_eval_topLayerP answers w index h
    · simp only [hn0, if_false] at h
      cases hd : decode (Fin.ofNat 4 n) answer with
      | none => rw [hd] at h; simp at h
      | some digits => exact ⟨digits, rfl⟩
  obtain ⟨digits, hd⟩ := hdig
  refine ⟨digits, ⟨by omega, by rw [hans]; exact hd⟩, ?_, ?_, ?_⟩
  · apply List.mem_append_left
    change encodingQuery w index (Fin.ofNat 4 n) msg ∈ [encodingQuery w index (Fin.ofNat 4 n) msg]
    exact List.mem_singleton_self _
  · intro hn0
    subst hn0
    simp only [if_true] at h ⊢
    rw [topLayerP_of_decode w index hd] at h ⊢
    rw [evalWithAnswerFn_map] at h
    refine ⟨Option.some.inj h, fun q hq => List.mem_append_right _ ?_⟩
    rw [queried_map_l]; exact hq
  · intro hn0
    simp only [hn0, if_false, hd] at h ⊢
    have hgood : WCT9.lowerRankGood answer := by
      rw [evalWithAnswerFn_bind] at h
      cases hp : evalWithAnswerFn answers (layerGuardedPairP w index (Fin.ofNat 4 n) answer digits) with
      | none => rw [hp] at h; simp at h
      | some pair => exact layerGuardedPairP_good_of_some answers w index (Fin.ofNat 4 n) answer digits pair hp
    rw [layerGuardedPairP_of_good w index (Fin.ofNat 4 n) answer digits hgood, bind_map_left] at h ⊢
    change evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits >>= fun pair =>
      layersBC w index n (.pair pair.1 pair.2)) = some out at h
    rw [evalWithAnswerFn_bind] at h
    refine ⟨h, fun q hq => ?_, fun q hq => ?_⟩
    · apply List.mem_append_right
      rw [queried_bind]; exact List.mem_append_left _ hq
    · apply List.mem_append_right
      rw [queried_bind]; exact List.mem_append_right _ hq
theorem layersBC_walk_n (answers : Answers) (w : WBytes) (index : Nat) (hidx : index < 2 ^ 31) :
    ∀ n, 1 ≤ n → n ≤ 4 → ∀ msg : WCT9.LayerMsg, msgFits (Fin.ofNat 4 (n - 1)) msg →
    evalWithAnswerFn answers (layersBC w index n msg) = some (honestRoot answers 0 0) →
    HitIn answers (queried answers (layersBC w index n msg)) ∨
    (∃ lay : Layer, lay.val < n ∧ Diverge answers w index lay (queried answers (layersBC w index n msg)) ∧
      ∀ l : Layer, l.val < lay.val → Good answers w index l) ∨
    ((∀ l : Layer, l.val < n → Good answers w index l) ∧ msg = honestMsg answers index (Fin.ofNat 4 (n - 1)))
  | 0, h1, _, _, _, _ => absurd h1 (by decide)
  | n + 1, _, hn, msg, hfit, h => by
      classical
      obtain ⟨digits, hframe, henc, htop, hlow⟩ := layersBC_succ_split answers w index n msg _ h
      have hval : (Fin.ofNat 4 n : Layer).val = n := ofNat_val n (by omega)
      have hvalid := Cost.validDigits_decode hframe.2
      simp only [Nat.add_sub_cancel] at hfit ⊢
      have finish : HitIn answers (queried answers (layersBC w index (n + 1) msg)) ∨
          LayerShaped answers w index (Fin.ofNat 4 n) digits →
          (∀ l : Layer, l.val < n → Good answers w index l) →
          HitIn answers (queried answers (layersBC w index (n + 1) msg)) ∨
          (∃ lay : Layer, lay.val < n + 1 ∧
            Diverge answers w index lay (queried answers (layersBC w index (n + 1) msg)) ∧
            ∀ l : Layer, l.val < lay.val → Good answers w index l) ∨
          ((∀ l : Layer, l.val < n + 1 → Good answers w index l) ∧
            msg = honestMsg answers index (Fin.ofNat 4 n)) := by
        intro hx hgood
        rcases hx with hhit | hshape
        · exact Or.inl hhit
        by_cases heq : msg = honestMsg answers index (Fin.ofNat 4 n)
        · right; right
          refine ⟨fun l hl => ?_, heq⟩
          by_cases hle : l.val < n
          · exact hgood l hle
          · have hl : l = Fin.ofNat 4 n := Fin.ext (by rw [hval]; omega)
            subst hl
            exact ⟨digits, heq ▸ hframe, hshape⟩
        · right; left
          exact ⟨Fin.ofNat 4 n, by omega, ⟨msg, digits, hfit, heq, hframe, hshape, henc⟩,
            fun l hl => hgood l (by omega)⟩
      by_cases hn0 : n = 0
      · subst hn0
        obtain ⟨hout, hq⟩ := htop rfl
        have hroot : evalWithAnswerFn answers (layerP w index (Fin.ofNat 4 0) digits) =
            honestRoot answers (Fin.ofNat 4 0) (route index (Fin.ofNat 4 0)).2 := by
          rw [hout, show (Fin.ofNat 4 0 : Layer) = 0 from rfl, route_top_tree index hidx]
        refine finish ?_ (fun l hl => absurd hl (by omega))
        rcases layerP_extract answers w index (Fin.ofNat 4 0) digits rfl hidx hvalid hroot with hhit | hshape
        · exact Or.inl (hhit.mono hq)
        · exact Or.inr hshape
      · obtain ⟨hrest, hqP, hqR⟩ := hlow hn0
        have hfit' : msgFits (Fin.ofNat 4 (n - 1))
            (.pair (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).1
              (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).2) := by
          trivial
        rcases layersBC_walk_n answers w index hidx n (by omega) (by omega) _ hfit' hrest with
          hhit | ⟨lay, hlay, hdiv, hgood⟩ | ⟨hgood, hmsg⟩
        · exact Or.inl (hhit.mono hqR)
        · exact Or.inr (Or.inl ⟨lay, by omega, hdiv.mono hqR, hgood⟩)
        · rw [honestMsg_lower answers index n (by omega) (by omega)] at hmsg
          have hpair : evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits) =
              honestPair answers (Fin.ofNat 4 n) (route index (Fin.ofNat 4 n)).2 := by
            simp only [WCT9.LayerMsg.pair.injEq] at hmsg
            exact Prod.ext hmsg.1 hmsg.2
          refine finish ?_ hgood
          rcases layerPairP_extract answers w index (Fin.ofNat 4 n) digits hidx hvalid (by rw [hval]; exact hn0)
              hpair with hhit | hshape
          · exact Or.inl (hhit.mono hqP)
          · exact Or.inr hshape
theorem layersBC_walk (answers : Answers) (w : WBytes) (index : Nat) (root : Digest × Digest) (hidx : index < 2 ^ 31)
    (h : evalWithAnswerFn answers (layersBC w index 4 (.pair root.1 root.2)) = some (honestRoot answers 0 0)) :
    HitIn answers (queried answers (layersBC w index 4 (.pair root.1 root.2))) ∨
      (∃ lay : Layer, Diverge answers w index lay (queried answers (layersBC w index 4 (.pair root.1 root.2))) ∧
        ∀ l : Layer, l.val < lay.val → Good answers w index l) ∨
      ((∀ l : Layer, Good answers w index l) ∧ root = honestTop answers (SigGolfCandidate.T3.hyperIndex index)) := by
  rcases layersBC_walk_n answers w index hidx 4 (by decide) le_rfl (.pair root.1 root.2) trivial h with
    hhit | ⟨lay, _, hdiv, hgood⟩ | ⟨hgood, hmsg⟩
  · exact Or.inl hhit
  · exact Or.inr (Or.inl ⟨lay, hdiv, hgood⟩)
  · refine Or.inr (Or.inr ⟨fun l => hgood l l.isLt, ?_⟩)
    rw [show (4 - 1 : Nat) = 3 from rfl, honestMsg_three] at hmsg
    simp only [WCT9.LayerMsg.pair.injEq] at hmsg
    exact Prod.ext hmsg.1 hmsg.2
end ClaudeWCT.W9.T3M.Extract

namespace ClaudeWCT.W9.T3M.Extract
open OracleComp OracleSpec SigGolfCandidate.T3 SigGolfCandidate.T3M
open SigGolfCandidate.T3M.SecurityInputs SigGolfCandidate.T3M.SecurityExtraction
open Correctness (Answers)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
def CanonicalFrame (answers : Answers) (w : WBytes) (index : Nat) (lay : Layer) (msg : WCT9.LayerMsg) (digits : List Nat) :
    Prop :=
  (wbcCtr w index lay).toNat < WCT9.verifyWindow ∧
    ClaudeWCT.WCT9.CanonicalPolicy.decode lay (evalWithAnswerFn answers (ClaudeWCT.WCT9.verificationHash lay (wtopHigh w) (layerEncodingInputP lay (route index lay).2 (route index lay).1
      msg (wbcCtr w index lay) (wbcPad w index lay) (wbcRight w) (wbcHigh w index lay)))) = some digits

theorem queried_map_canonical {α β : Type} (answers : Answers) (f : α → β) (p : M α) :
    queried answers (f <$> p)=queried answers p := by
  rw [map_eq_bind_pure_comp, queried_bind]
  simp

theorem layersCanonicalBC_succ_eq (w : WBytes) (index n : Nat) (msg : WCT9.LayerMsg) :
    layersCanonicalBC w index (n + 1) msg =
      if (wbcCtr w index (Fin.ofNat 4 n)).toNat ≥ WCT9.verifyWindow then pure none else
      (ClaudeWCT.WCT9.verificationHash (Fin.ofNat 4 n) (wtopHigh w) (layerEncodingInputP (Fin.ofNat 4 n) (route index (Fin.ofNat 4 n)).2
          (route index (Fin.ofNat 4 n)).1 msg (wbcCtr w index (Fin.ofNat 4 n)) (wbcPad w index (Fin.ofNat 4 n)) (wbcRight w)
          (wbcHigh w index (Fin.ofNat 4 n))) >>= fun answer =>
        if n = 0 then topLayerP w index answer
        else match ClaudeWCT.WCT9.CanonicalPolicy.decode (Fin.ofNat 4 n) answer with
          | some digits => layerGuardedPairP w index (Fin.ofNat 4 n) answer digits >>= fun pair =>
              match pair with
              | some pair => layersCanonicalBC w index n (.pair pair.1 pair.2)
              | _ => pure none
          | _ => pure none) := by
  conv_lhs => unfold layersCanonicalBC
  all_goals
    cases hr : route index (Fin.ofNat 4 n)
    simp only [hr] <;> rfl
theorem layersCanonicalBC_succ_split (answers : Answers) (w : WBytes) (index n : Nat) (msg : WCT9.LayerMsg) (out : Digest)
    (h : evalWithAnswerFn answers (layersCanonicalBC w index (n + 1) msg) = some out) :
    ∃ digits, CanonicalFrame answers w index (Fin.ofNat 4 n) msg digits ∧
      encodingQuery w index (Fin.ofNat 4 n) msg ∈ queried answers (layersCanonicalBC w index (n + 1) msg) ∧
      (n = 0 → evalWithAnswerFn answers (layerP w index (Fin.ofNat 4 n) digits) = out ∧
        ∀ q ∈ queried answers (layerP w index (Fin.ofNat 4 n) digits),
          q ∈ queried answers (layersCanonicalBC w index (n + 1) msg)) ∧
      (n ≠ 0 →
        evalWithAnswerFn answers (layersCanonicalBC w index n
          (.pair (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).1
            (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).2)) = some out ∧
        (∀ q ∈ queried answers (layerPairP w index (Fin.ofNat 4 n) digits),
          q ∈ queried answers (layersCanonicalBC w index (n + 1) msg)) ∧
        (∀ q ∈ queried answers (layersCanonicalBC w index n
            (.pair (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).1
              (evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits)).2)),
          q ∈ queried answers (layersCanonicalBC w index (n + 1) msg))) := by
  rw [layersCanonicalBC_succ_eq] at h ⊢
  by_cases hc : (wbcCtr w index (Fin.ofNat 4 n)).toNat ≥ WCT9.verifyWindow
  · rw [if_pos hc] at h; simp at h
  rw [if_neg hc] at h ⊢
  rw [evalWithAnswerFn_bind] at h
  rw [queried_bind]
  generalize hans : evalWithAnswerFn answers (ClaudeWCT.WCT9.verificationHash (Fin.ofNat 4 n) (wtopHigh w) (layerEncodingInputP (Fin.ofNat 4 n)
    (route index (Fin.ofNat 4 n)).2 (route index (Fin.ofNat 4 n)).1 msg (wbcCtr w index (Fin.ofNat 4 n))
    (wbcPad w index (Fin.ofNat 4 n)) (wbcRight w) (wbcHigh w index (Fin.ofNat 4 n)))) = answer at h ⊢
  have hdig : ∃ digits, ClaudeWCT.WCT9.CanonicalPolicy.decode (Fin.ofNat 4 n) answer = some digits := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [if_true] at h
      exact decode_of_eval_topLayerP answers w index h
    · simp only [hn0, if_false] at h
      cases hd : ClaudeWCT.WCT9.CanonicalPolicy.decode (Fin.ofNat 4 n) answer with
      | none => rw [hd] at h; simp at h
      | some digits => exact ⟨digits, rfl⟩
  obtain ⟨digits, hd⟩ := hdig
  refine ⟨digits, ⟨by omega, by rw [hans]; exact hd⟩, ?_, ?_, ?_⟩
  · apply List.mem_append_left
    change encodingQuery w index (Fin.ofNat 4 n) msg ∈ [encodingQuery w index (Fin.ofNat 4 n) msg]
    exact List.mem_singleton_self _
  · intro hn0
    subst hn0
    simp only [if_true] at h ⊢
    rw [topLayerP_of_decode w index hd] at h ⊢
    rw [evalWithAnswerFn_map] at h
    refine ⟨Option.some.inj h, fun q hq => List.mem_append_right _ ?_⟩
    rw [queried_map_canonical]; exact hq
  · intro hn0
    simp only [hn0, if_false, hd] at h ⊢
    have hgood : WCT9.lowerRankGood answer := by
      rw [evalWithAnswerFn_bind] at h
      cases hp : evalWithAnswerFn answers (layerGuardedPairP w index (Fin.ofNat 4 n) answer digits) with
      | none => rw [hp] at h; simp at h
      | some pair => exact layerGuardedPairP_good_of_some answers w index (Fin.ofNat 4 n) answer digits pair hp
    rw [layerGuardedPairP_of_good w index (Fin.ofNat 4 n) answer digits hgood, bind_map_left] at h ⊢
    change evalWithAnswerFn answers (layerPairP w index (Fin.ofNat 4 n) digits >>= fun pair =>
      layersCanonicalBC w index n (.pair pair.1 pair.2)) = some out at h
    rw [evalWithAnswerFn_bind] at h
    refine ⟨h, fun q hq => ?_, fun q hq => ?_⟩
    · apply List.mem_append_right
      rw [queried_bind]; exact List.mem_append_left _ hq
    · apply List.mem_append_right
      rw [queried_bind]; exact List.mem_append_right _ hq

end ClaudeWCT.W9.T3M.Extract
end
-- ==== merged from W9Machine_WctChildContract ====
section

set_option autoImplicit false
namespace W9Machine.Child
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest M)
/-- C47: heap 5's even label register is `sp` (`0xffbde0`); `s5` is no longer written by the verifier. -/
def heapReg : Nat → Reg
  | 2 => .x13 | 3 => .x19 | 4 => .x20 | 5 => .x2 | 6 => .x26 | 7 => .x11
  | _ => .x0
/-- C47: the label each `heapReg` holds: `ftsHeapLabel`, except heap 3, whose register `s3` holds the packed
coordinate-8 base `K = 0xe7404003` (= `ftsHeapLabelO 3`; low byte 3 = the FTS step-3 code). -/
def heapLab (h : Nat) : Nat := if h = 3 then SigGolfCandidate.T3.ftsHeapLabelO 3 else SigGolfCandidate.T3.ftsHeapLabel h
theorem heapLab_of_ne {h : Nat} (h3 : h ≠ 3) : heapLab h = SigGolfCandidate.T3.ftsHeapLabel h := if_neg h3
/-- C46: the odd coordinates' two-word label registers for heaps 4..7 (t4, s2, s11, s1). -/
def heapRegO : Nat → Reg
  | 4 => .x29 | 5 => .x18 | 6 => .x27 | 7 => .x9
  | _ => .x0
structure Pre (L : Layout) (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128)
    (ends : List Digest) (u : MachineState) : Prop where
  indexBound : index < 2 ^ 31
  length : ends.length = 6
  pc : u.pc = pcOf (L.childWord j + 1)
  baseReg : 241 ≤ Chain.base L k ∧ u.getReg .x8 = BitVec.ofNat 64 (Chain.base L k - 241)
  hashMode : u.getReg .x5 = 0
  hashInput : u.getReg .x10 = BitVec.ofNat 64 (Chain.base L k + 640)
  hashLen : u.getReg .x11 = 128
  nodeWord : u.getReg .x15 = BitVec.ofNat 64 (V3.nodeLow k.val index)
  returnPC : u.getReg .x1 = pcOf (L.returnWord k)
  /-- C42: the heap registers hold the FTS labels (`s4`/`s5`/`s10` are the path-table bases and the OR constant). -/
  heaps : ∀ h, 2 ≤ h → h ≤ 6 → u.getReg (heapReg h) = BitVec.ofNat 64 (heapLab h)
  /-- C46: the odd coordinates' label registers (t4, s2, s11, s1) hold `ftsHeapLabelO` of heaps 4..7. -/
  heapsO : ∀ h, 4 ≤ h → h ≤ 7 → u.getReg (heapRegO h) = BitVec.ofNat 64 (SigGolfCandidate.T3.ftsHeapLabelO h)
  leafAt : ∀ i, i < 8 → DigAt u (Chain.base L k + 640 + 16 * i)
    (V3.leafFields k.val index j.val (V3.leafHigh w k.val) (V3.leafPad w k.val) ends i)
  padAt : ∀ l, l < 6 → DigAt u (Chain.base L k + V3.padOff j.val l) (V3.nodePad w k.val j.val l)
  sibAt : ∀ l, l < 6 → DigAt u (Chain.base L k + V3.sibOff j.val l) (V3.sibling w k.val j.val l)
  twAt : ∀ l, l < 6 → DigAt u (Chain.base L k + V3.blkOff j.val l + 16) (V3.nodeTw w k.val j.val l)
/-- Nested FTS hand-off: the computed top node of tree `k` lands at this address (high half of the heap-2/3 fold
output), the next region's leaf pad (bit 6 = 0) or Z slot (bit 6 = 1). Witness trim: for `k = 8` the virtual
region's slots are `WIT + 0` (`- 80`) and the R9 slot `WIT + 64` (`- 16`). -/
def handAddr (L : Layout) (k : Fin 9) (j : Fin 128) : Nat :=
  if k.val = 8 then (if j.val / 64 % 2 = 0 then Chain.base L k - 80 else Chain.base L k - 16)
  else if j.val / 64 % 2 = 0 then Chain.base L k - 176 else Chain.base L k - 32
def writes (L : Layout) (k : Fin 9) (j : Fin 128) (A : Nat) : Prop :=
  (Chain.base L k ≤ A ∧ A < Chain.base L k + 864) ∨ (handAddr L k j - 16 ≤ A ∧ A < handAddr L k j + 16)
def clobbers : List Reg := [.x3, .x10, .x11, .x12, .x14]
structure Post (L : Layout) (k : Fin 9) (j : Fin 128) (u : MachineState)
    (computed : Digest) (t : MachineState) : Prop where
  pc : t.pc = pcOf (L.returnWord k + 74)
  hashLen : t.getReg .x11 = 64
  top : DigAt t (handAddr L k j) computed
  a2 : t.getReg .x12 = BitVec.ofNat 64 (handAddr L k j - 16)
  keep : ∀ r, r ∉ clobbers → t.getReg r = u.getReg r
  frame : Frame u t (writes L k j)
def Good (L : Layout) (b : Budget) (j : Fin 128) (P : Hash → Prop := HashOk) : Prop :=
  ∀ (w : WBytes) (index : Nat) (k : Fin 9) (ends : List Digest) (u : MachineState)
    (N C A : Nat) (Q : Prop) (K : Digest → OracleComp HashSpec Obs),
    Pre L w index k j ends u →
    (∀ computed t, Post L k j u computed t → GoodQFor (P := P) L.image t N C Q A (K computed)) →
    GoodQFor (P := P) L.image u (N + b.fuel) (C + b.allCycles) Q (A + b.acceptCycles)
      (ccM (V3.childProgram w index k j ends) K)
end W9Machine.Child

namespace W9Machine.SharedChild
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest M)
structure Pre (L : Layout) (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128)
    (ends : List Digest) (u : MachineState) : Prop where
  indexBound : index < 2 ^ 31
  length : ends.length = 6
  pc : u.pc = pcOf (L.childWord j + 1)
  baseReg : 241 ≤ Chain.base L k ∧ u.getReg .x8 = BitVec.ofNat 64 (Chain.base L k - 241)
  hashMode : u.getReg .x5 = 0
  hashInput : u.getReg .x10 = BitVec.ofNat 64 (Chain.base L k + 640)
  hashLen : u.getReg .x11 = 128
  nodeWord : u.getReg .x15 = BitVec.ofNat 64 (V3.nodeLow k.val index)
  returnPC : u.getReg .x1 = pcOf (L.returnWord k)
  heaps : ∀ h, 2 ≤ h → h ≤ 6 → u.getReg (Child.heapReg h) = BitVec.ofNat 64 (Child.heapLab h)
  heapsO : ∀ h, 4 ≤ h → h ≤ 7 → u.getReg (Child.heapRegO h) = BitVec.ofNat 64 (SigGolfCandidate.T3.ftsHeapLabelO h)
  leafAt : ∀ i, i < 8 → DigAt u (Chain.base L k + 640 + 16 * i)
    (V3.leafFields k.val index j.val (V3.leafHigh w k.val) (V3.leafPad w k.val) ends i)
  padAt : ∀ l, l < 6 → DigAt u (Chain.base L k + SharedV3.blkOff (SharedV3.physical k.val j.val) l + 32) (SharedV3.nodePad w k.val (SharedV3.physical k.val j.val) l)
  sibAt : ∀ l, l < 6 → DigAt u (Chain.base L k + SharedV3.sibOff (SharedV3.physical k.val j.val) l) (SharedV3.sibling w k.val (SharedV3.physical k.val j.val) l)
  twAt : ∀ l, l < 6 → DigAt u (Chain.base L k + SharedV3.blkOff (SharedV3.physical k.val j.val) l + 16) (SharedV3.nodeTw w k.val (SharedV3.physical k.val j.val) l)

/-- Where the computed top value lands: the next region's leaf pad (`- 176`, direction 0) or its R pad (`- 688` =
next region `+ 160`, direction 1); the final singleton (merged "Cm", stage 2) puts its left root on `WIT + 0`
(direction 0) and its right root on `WIT + 48` (direction 1); witness trim: `WIT = 4256 = coordinateBase 8 - 80`. -/
def handAddr (L : Layout) (k : Fin 9) (raw : Fin 128) : Nat :=
  if SharedV3.direction k.val (SharedV3.physical k.val raw.val) = 0 then
    (if k.val = 8 then Chain.base L k - 80 else Chain.base L k - 176)
  else if k.val = 8 then Chain.base L k - 32 else Chain.base L k - 688

/-- Start of the 32-byte hash output carrying the computed top value: 16 bytes below the value for a high-half
value (every A/B child, and the singleton's left root, heap 2, stage 2 Cm: the junk low half lands on
`WIT - 16 .. WIT - 1`), at the value itself for the singleton's right root (heap 3, low half at `WIT + 48`). -/
def outputAddr (L : Layout) (k : Fin 9) (raw : Fin 128) : Nat :=
  if k.val = 8 then
    (if SharedV3.direction k.val (SharedV3.physical k.val raw.val) = 0 then handAddr L k raw - 16 else handAddr L k raw)
  else handAddr L k raw - 16

/-- Pairing stage 1: coordinate 0 (an A routine, levels `0..4`, no level-5 block) writes only
`[coordinateBase 0, + 784) = [11120, 11904)`, below the L1 layer at `WIT + 7664 = 11920`; the other regions keep
the 16-byte level-5 spill (`+ 864`). -/
def writes (L : Layout) (k : Fin 9) (raw : Fin 128) (A : Nat) : Prop :=
  (Chain.base L k ≤ A ∧ A < Chain.base L k + (if k.val = 0 then 784 else 864)) ∨
    (outputAddr L k raw ≤ A ∧ A < outputAddr L k raw + 32)

structure Post (L : Layout) (k : Fin 9) (raw : Fin 128) (u : MachineState)
    (computed : Digest) (t : MachineState) : Prop where
  /-- A/B return with `jalr zero,300(ra)`; the singleton (Cm, stage 2) with `jalr zero,316(ra)`, i.e. to word 854 for
  `returnWord 8 = 775`, the L3 entry. C48g: the even (A) paths return with `jalr zero,2016(ra)` (`+ 504` words; their
  dispatch link is one word earlier), the odd (B) ones with `2012` (`+ 503`), coordinate 8 with `2032` (`+ 508`).
  C51: the odd dispatch blocks start one word later, so the even paths return with `2020` (`+ 505`).
  V6: coordinate 8's dispatch block is two words longer (link `4399`), so its paths return with `2024` (`+ 506`). -/
  pc : t.pc = pcOf (L.returnWord k + (if k.val = 8 then 506 else if k.val % 2 = 0 then 505 else 503))
  hashLen : t.getReg .x11 = 64
  top : DigAt t (handAddr L k raw) computed
  a2 : t.getReg .x12 = BitVec.ofNat 64 (outputAddr L k raw)
  keep : ∀ r, r ∉ Child.clobbers → t.getReg r = u.getReg r
  frame : Frame u t (writes L k raw)

/-- C1: every A routine fits its 32-word table slot, so no child takes the old spill jump. Kept (as 0) for the
interface of `cost`. -/
def spill (_k : Fin 9) (_raw : Fin 128) : Nat := 0

/-- C1 output offset (region-relative) of the hash computing the child-level-`m` value: `curO - 16` for a
high-half value (`SharedV3.hiOut`), `curO` otherwise. -/
def outOff (child m : Nat) : Nat :=
  SharedV3.blkOff child m + 48 * (child / 2 ^ m % 2) - (if SharedV3.hiOut child m then 16 else 0)

/-- C1 `skips′`: the elided `addi a2` words of a child routine (levels `0..3` whose output address equals the
previous one). The value depends only on `child % 32`; it is 0, 1 or 2 and sums to 42 over the 32 classes. -/
def skips (child : Nat) : Nat :=
  ((List.range 4).map fun l => if outOff child (l + 1) = outOff child l then 1 else 0).sum

/-- Exact cycles of a child routine: A `79 - skips′` (29 - skips′ instructions, seven hashed blocks), B and C
`91 - skips′` (34 - skips′ instructions, eight blocks). -/
def cost (k : Fin 9) (raw : Fin 128) : Nat :=
  (if SharedV3.first k.val then 79 else 91) - skips (SharedV3.physical k.val raw.val) + spill k raw

def Good (L : Layout) (k : Fin 9) (raw : Fin 128) (P : Hash → Prop := HashOk) : Prop :=
  ∀ (w : WBytes) (index : Nat) (ends : List Digest) (u : MachineState)
    (N C A : Nat) (Q : Prop) (K : Digest → OracleComp HashSpec Obs),
    Pre L w index k raw ends u →
    (∀ computed t, Post L k raw u computed t → GoodQFor (P := P) L.image t N C Q A (K computed)) →
    GoodQFor (P := P) L.image u (N + 39) (C + 96) Q (A + cost k raw)
      (ccM (SharedV3.childProgram w index k raw ends) K)

/-- C52+Z: the verifier's paths of coordinates 0..7 with a direction-0 hand-off zero the next region's leaf header
high word (`handAddr - 8`, the next frame's `+905`): the odd paths store right after the hand-off ecall, the even
paths return with `jalr zero,2016(ra)` onto the odd block's head word `sd zero,57(s0)`. Expand's paths keep `Post`
(its register stub zeroes that word once per coordinate). -/
def zeroAddr (L : Layout) (k : Fin 9) (raw : Fin 128) : Nat := handAddr L k raw - 8
def zeroes (k : Fin 9) (raw : Fin 128) : Prop :=
  k.val < 8 ∧ SharedV3.direction k.val (SharedV3.physical k.val raw.val) = 0
instance (k : Fin 9) (raw : Fin 128) : Decidable (zeroes k raw) := by unfold zeroes; infer_instance
structure PostV (L : Layout) (k : Fin 9) (raw : Fin 128) (u : MachineState)
    (computed : Digest) (t : MachineState) : Prop extends Post L k raw u computed t where
  zero : zeroes k raw → t.getMem (BitVec.ofNat 64 (zeroAddr L k raw)) = 0
/-- C52+Z: verify's child cost: one more cycle for a zeroing (direction-0, coordinate < 8) path. -/
def costV (k : Fin 9) (raw : Fin 128) : Nat := cost k raw + (if zeroes k raw then 1 else 0)
def GoodV (L : Layout) (k : Fin 9) (raw : Fin 128) (P : Hash → Prop := HashOk) : Prop :=
  ∀ (w : WBytes) (index : Nat) (ends : List Digest) (u : MachineState)
    (N C A : Nat) (Q : Prop) (K : Digest → OracleComp HashSpec Obs),
    Pre L w index k raw ends u →
    (∀ computed t, PostV L k raw u computed t → GoodQFor (P := P) L.image t N C Q A (K computed)) →
    GoodQFor (P := P) L.image u (N + 39) (C + 96) Q (A + costV k raw)
      (ccM (SharedV3.childProgram w index k raw ends) K)
end W9Machine.SharedChild
end
-- ==== merged from W9Machine_WctChainContract ====
section

set_option autoImplicit false
namespace W9Machine.Chain
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest M)
abbrev table := headerTable
abbrev program := V3.chainProgram
structure Pre (L : Layout) (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128)
    (rank : Fin 666) (u : MachineState) : Prop where
  indexBound : index < 2 ^ 31
  pc : u.pc = pcOf (L.chainWord rank)
  baseReg : 241 ≤ base L k ∧ u.getReg .x8 = BitVec.ofNat 64 (base L k - 241)
  leafWord : u.getReg .x31 = BitVec.ofNat 64 (V3.leafLow index k.val j.val)
  nodeWord : u.getReg .x15 = BitVec.ofNat 64 (V3.nodeLow k.val index)
  hashMode : u.getReg .x5 = 0
  stepOne : (u.getReg .x9).truncate 8 = 1#8
  stepTwo : (u.getReg .x13).truncate 8 = 2#8
  hashLen : u.getReg .x11 = 64
  /-- C42: `s7` is the child word plus a bias (4 or 5); C51: the routine exit `jalr zero,1794(s7)` lands on the
  next word (`s7 + 1794`, bit 0 cleared). -/
  childPC : (u.getReg .x23 + 1794#64) &&& ~~~1#64 = pcOf (L.childWord j + 1)
  returnPC : u.getReg .x1 = pcOf (L.returnWord k)
  heaps : ∀ h, 2 ≤ h → h ≤ 6 → u.getReg (Child.heapReg h) = BitVec.ofNat 64 (Child.heapLab h)
  heapsO : ∀ h, 4 ≤ h → h ≤ 7 → u.getReg (Child.heapRegO h) = BitVec.ofNat 64 (SigGolfCandidate.T3.ftsHeapLabelO h)
  witness : ∀ off, off < 848 → off % 8 = 0 →
    u.getMem (BitVec.ofNat 64 (base L k + off)) =
      w.extractLsb' (8 * (V3.regionOffset k.val + off)) 64
def writes (L : Layout) (k : Fin 9) (A : Nat) : Prop := base L k + 336 ≤ A ∧ A < base L k + 784
def clobbers : List Reg := [.x3, .x10, .x11, .x12, .x14, .x25]
structure Post (L : Layout) (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128)
    (u : MachineState) (ends : List Digest) (t : MachineState) : Prop where
  length : ends.length = 6
  child : Child.Pre L w index k j ends t
  keep : ∀ r, r ∉ clobbers → t.getReg r = u.getReg r
  frame : Frame u t (writes L k)
def Good (L : Layout) (rank : Fin 666) (P : Hash → Prop := HashOk) : Prop :=
  ∀ (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128) (u : MachineState)
    (N C A : Nat) (Q : Prop) (K : List Digest → OracleComp HashSpec Obs),
    Pre L w index k j rank u →
    (∀ ends t, Post L w index k j u ends t → GoodQFor (P := P) L.image t N C Q A (K ends)) →
    GoodQFor (P := P) L.image u (N + 89) (C + 89) Q (A + 89)
      (ccM (program w index k j rank) K)
def AllGood (L : Layout) (P : Hash → Prop := HashOk) : Prop := ∀ rank : Fin 666, Good L rank (P := P)
end W9Machine.Chain
end
-- ==== merged from W9Machine_WctN600Contract ====
section

section

namespace W9Machine.N600
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def originalRanks : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,106,107,108,111,112,113,114,115,116,117,118,119,120,121,122,125,126,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,174,175,177,178,179,180,181,182,183,184,185,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,281,282,283,286,287,288,289,290,291,292,293,294,295,296,297,300,301,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,331,332,339,340,341,345,349,353,355,356,359,365,366,367,368,371,372,373,374,375,376,377,378,379,383,387,388,389,390,399,400,405,406,408,409,410,411,412,413,415,416,417,418,419,420,422,425,426,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,466,467,469,470,471,472,473,474,475,476,477,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,500,504,506,507,510,516,517,522,523,524,525,526,527,528,529,530,533,534,536,537,542,543,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,601,602,603,605,606,608,610,611,612,613,614,615,616,617,618,619,620,621,622,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665]
def rankCosts : List Nat := [75,75,78,78,78,78,79,79,78,78,78,79,78,78,78,78,78,78,82,82,82,80,81,81,80,81,81,82,81,81,81,81,81,81,81,80,81,81,82,82,81,82,81,82,81,81,82,82,82,82,82,81,82,81,82,78,81,82,81,81,82,81,81,81,82,81,82,81,82,78,78,81,81,81,82,80,81,81,82,78,82,82,82,83,84,84,83,84,84,86,84,84,84,84,84,84,84,83,84,83,85,85,83,84,83,83,83,84,84,84,83,84,83,84,81,84,85,84,84,85,84,85,85,84,85,81,81,84,84,84,85,83,84,84,85,81,81,83,84,83,84,81,81,82,82,81,84,84,85,84,84,85,85,85,85,85,84,85,84,84,82,84,86,84,84,85,84,85,85,84,85,81,82,85,85,85,86,85,85,86,82,82,84,85,84,85,82,81,84,82,78,81,82,81,81,84,84,84,84,85,84,85,84,84,81,82,84,84,84,85,83,84,84,85,81,82,84,85,84,85,82,81,84,82,78,78,81,81,81,84,83,84,84,84,81,82,83,84,83,84,81,81,84,82,78,75,75,75,77,78,78,77,78,78,79,78,78,78,78,78,78,78,77,78,80,82,82,80,81,80,80,80,81,81,81,80,81,80,81,78,81,82,81,81,82,81,82,82,81,82,78,78,81,81,81,82,80,81,81,82,78,78,80,81,80,81,78,80,82,82,80,84,83,84,83,84,81,83,83,83,80,81,84,81,81,83,84,81,80,83,81,78,81,82,81,81,84,84,84,81,82,81,82,82,81,82,78,78,81,81,81,83,84,84,84,81,82,84,81,81,82,78,78,80,81,83,83,81,80,84,81,78,75,76,76,75,79,78,79,78,78,79,79,79,79,79,78,79,78,79,79,81,83,81,81,82,81,82,82,81,82,78,79,82,82,82,83,82,82,83,79,79,81,82,81,82,79,78,81,79,79,81,83,81,81,84,84,81,82,84,81,82,82,81,84,82,78,79,82,82,82,85,85,82,83,82,82,83,79,79,81,82,84,84,82,81,85,82,79,78,81,81,79,72,75,76,75,75,79,78,78,78,79,78,79,78,79,75,79,81,81,81,82,80,81,81,82,78,79,81,82,81,82,79,78,81,79,75,79,81,81,81,83,84,84,81,82,84,84,81,81,84,82,78,79,81,82,84,84,82,81,82,79,78,81,81,79,75,72,75,75,75,79,77,78,78,79,75,79,80,81,80,81,78,78,81,79,75,79,80,81,84,84,81,80,84,81,78,78,81,81,79,75]
def oldRank (rank : Fin 563) : Nat := originalRanks.getD rank.val 0
def rankCost (rank : Fin 563) : Nat := rankCosts.getD rank.val 0
theorem oldRank_lt : ∀ rank : Fin 563, oldRank rank < 666 := by decide +kernel
def embed (rank : Fin 563) : Fin 666 := ⟨oldRank rank, oldRank_lt rank⟩
end W9Machine.N600
end

section


set_option autoImplicit false
namespace W9Machine.N600
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest M)
abbrev Pre (L : Layout) (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128)
    (rank : Fin 563) (u : MachineState) : Prop :=
  Chain.Pre L w index k j (embed rank) u
abbrev Post := Chain.Post
abbrev writes := Chain.writes
abbrev clobbers := Chain.clobbers
def program (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128)
    (rank : Fin 563) : M (List Digest) :=
  V3.chainProgram w index k j (embed rank)
def Good (L : Layout) (rank : Fin 563) (P : Hash → Prop := HashOk) : Prop :=
  ∀ (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128) (u : MachineState)
    (N C A : Nat) (Q : Prop) (K : List Digest → OracleComp HashSpec Obs),
    Pre L w index k j rank u →
    (∀ ends t, Post L w index k j u ends t → GoodQFor (P := P) L.image t N C Q A (K ends)) →
    GoodQFor (P := P) L.image u (N + 89) (C + 89) Q (A + rankCost rank)
      (ccM (program w index k j rank) K)
def AllGood (L : Layout) (P : Hash → Prop := HashOk) : Prop := ∀ rank : Fin 563, Good L rank (P := P)
def NineCost (ranks : Fin 9 → Fin 563) : Nat :=
  ((List.finRange 9).map fun k => rankCost (ranks k)).sum
def JointCost (ranks : Fin 9 → Fin 563) (children : Fin 9 → Fin 128) : Nat :=
  NineCost ranks + ((List.finRange 9).map fun k => ClaudeWCT.WCT9.childExtra (children k)).sum
def ProducerCostOK (ranks : Fin 9 → Fin 563) (children : Fin 9 → Fin 128) : Prop :=
  JointCost ranks children ≤ 789
end W9Machine.N600
end
end
-- ==== merged from T3M_Verify_ChainRuns ====
section

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
def lChunks : List (List (BitVec 32)) := [Images.verifyCode_0, Images.verifyCode_1, Images.verifyCode_2, Images.verifyCode_3, Images.verifyCode_4, Images.verifyCode_5, Images.verifyCode_6, Images.verifyCode_7, Images.verifyCode_8, Images.verifyCode_9, Images.verifyCode_10, Images.verifyCode_11, Images.verifyCode_12, Images.verifyCode_13, Images.verifyCode_14, Images.verifyCode_15, Images.verifyCode_16, Images.verifyCode_17, Images.verifyCode_18, Images.verifyCode_19, Images.verifyCode_20, Images.verifyCode_21, Images.verifyCode_22, Images.verifyCode_23, Images.verifyCode_24, Images.verifyCode_25, Images.verifyCode_26, Images.verifyCode_27, Images.verifyCode_28, Images.verifyCode_29, Images.verifyCode_30, Images.verifyCode_31, Images.verifyCode_32, Images.verifyCode_33, Images.verifyCode_34, Images.verifyCode_35, Images.verifyCode_36, Images.verifyCode_37, Images.verifyCode_38, Images.verifyCode_39, Images.verifyCode_40, Images.verifyCode_41, Images.verifyCode_42, Images.verifyCode_43, Images.verifyCode_44, Images.verifyCode_45, Images.verifyCode_46, Images.verifyCode_47, Images.verifyCode_48, Images.verifyCode_49, Images.verifyCode_50, Images.verifyCode_51, Images.verifyCode_52, Images.verifyCode_53, Images.verifyCode_54, Images.verifyCode_55, Images.verifyCode_56, Images.verifyCode_57, Images.verifyCode_58, Images.verifyCode_59, Images.verifyCode_60, Images.verifyCode_61, Images.verifyCode_62, Images.verifyCode_63, Images.verifyCode_64, Images.verifyCode_65, Images.verifyCode_66, Images.verifyCode_67, Images.verifyCode_68, Images.verifyCode_69, Images.verifyCode_70, Images.verifyCode_71, Images.verifyCode_72, Images.verifyCode_73, Images.verifyCode_74, Images.verifyCode_75, Images.verifyCode_76, Images.verifyCode_77, Images.verifyCode_78, Images.verifyCode_79, Images.verifyCode_80, Images.verifyCode_81, Images.verifyCode_82, Images.verifyCode_83, Images.verifyCode_84, Images.verifyCode_85, Images.verifyCode_86, Images.verifyCode_87, Images.verifyCode_88, Images.verifyCode_89, Images.verifyCode_90, Images.verifyCode_91, Images.verifyCode_92, Images.verifyCode_93, Images.verifyCode_94, Images.verifyCode_95, Images.verifyCode_96, Images.verifyCode_97, Images.verifyCode_98, Images.verifyCode_99, Images.verifyCode_100, Images.verifyCode_101, Images.verifyCode_102, Images.verifyCode_103, Images.verifyCode_104, Images.verifyCode_105, Images.verifyCode_106, Images.verifyCode_107, Images.verifyCode_108, Images.verifyCode_109, Images.verifyCode_110, Images.verifyCode_111, Images.verifyCode_112, Images.verifyCode_113, Images.verifyCode_114, Images.verifyCode_115, Images.verifyCode_116, Images.verifyCode_117, Images.verifyCode_118, Images.verifyCode_119, Images.verifyCode_120, Images.verifyCode_121, Images.verifyCode_122, Images.verifyCode_123, Images.verifyCode_124, Images.verifyCode_125, Images.verifyCode_126, Images.verifyCode_127, Images.verifyCode_128, Images.verifyCode_129, Images.verifyCode_130, Images.verifyCode_131, Images.verifyCode_132, Images.verifyCode_133, Images.verifyCode_134, Images.verifyCode_135, Images.verifyCode_136, Images.verifyCode_137, Images.verifyCode_138, Images.verifyCode_139, Images.verifyCode_140, Images.verifyCode_141, Images.verifyCode_142, Images.verifyCode_143, Images.verifyCode_144, Images.verifyCode_145, Images.verifyCode_146, Images.verifyCode_147, Images.verifyCode_148, Images.verifyCode_149, Images.verifyCode_150, Images.verifyCode_151, Images.verifyCode_152, Images.verifyCode_153, Images.verifyCode_154, Images.verifyCode_155, Images.verifyCode_156, Images.verifyCode_157, Images.verifyCode_158, Images.verifyCode_159, Images.verifyCode_160, Images.verifyCode_161, Images.verifyCode_162, Images.verifyCode_163, Images.verifyCode_164, Images.verifyCode_165, Images.verifyCode_166, Images.verifyCode_167, Images.verifyCode_168, Images.verifyCode_169, Images.verifyCode_170, Images.verifyCode_171, Images.verifyCode_172, Images.verifyCode_173, Images.verifyCode_174, Images.verifyCode_175, Images.verifyCode_176, Images.verifyCode_177, Images.verifyCode_178, Images.verifyCode_179, Images.verifyCode_180, Images.verifyCode_181, Images.verifyCode_182, Images.verifyCode_183, Images.verifyCode_184, Images.verifyCode_185, Images.verifyCode_186, Images.verifyCode_187, Images.verifyCode_188, Images.verifyCode_189, Images.verifyCode_190, Images.verifyCode_191, Images.verifyCode_192, Images.verifyCode_193, Images.verifyCode_194, Images.verifyCode_195, Images.verifyCode_196, Images.verifyCode_197, Images.verifyCode_198, Images.verifyCode_199, Images.verifyCode_200, Images.verifyCode_201, Images.verifyCode_202, Images.verifyCode_203, Images.verifyCode_204, Images.verifyCode_205, Images.verifyCode_206, Images.verifyCode_207, Images.verifyCode_208, Images.verifyCode_209, Images.verifyCode_210, Images.verifyCode_211, Images.verifyCode_212, Images.verifyCode_213, Images.verifyCode_214, Images.verifyCode_215, Images.verifyCode_216, Images.verifyCode_217, Images.verifyCode_218, Images.verifyCode_219, Images.verifyCode_220, Images.verifyCode_221, Images.verifyCode_222, Images.verifyCode_223, Images.verifyCode_224, Images.verifyCode_225, Images.verifyCode_226, Images.verifyCode_227, Images.verifyCode_228, Images.verifyCode_229, Images.verifyCode_230, Images.verifyCode_231, Images.verifyCode_232, Images.verifyCode_233, Images.verifyCode_234, Images.verifyCode_235, Images.verifyCode_236, Images.verifyCode_237, Images.verifyCode_238, Images.verifyCode_239, Images.verifyCode_240, Images.verifyCode_241, Images.verifyCode_242, Images.verifyCode_243, Images.verifyCode_244, Images.verifyCode_245, Images.verifyCode_246, Images.verifyCode_247, Images.verifyCode_248, Images.verifyCode_249, Images.verifyCode_250, Images.verifyCode_251, Images.verifyCode_252, Images.verifyCode_253, Images.verifyCode_254, Images.verifyCode_255, Images.verifyCode_256, Images.verifyCode_257, Images.verifyCode_258, Images.verifyCode_259, Images.verifyCode_260, Images.verifyCode_261, Images.verifyCode_262, Images.verifyCode_263, Images.verifyCode_264, Images.verifyCode_265, Images.verifyCode_266, Images.verifyCode_267, Images.verifyCode_268, Images.verifyCode_269, Images.verifyCode_270, Images.verifyCode_271, Images.verifyCode_272, Images.verifyCode_273, Images.verifyCode_274, Images.verifyCode_275, Images.verifyCode_276, Images.verifyCode_277, Images.verifyCode_278, Images.verifyCode_279, Images.verifyCode_280, Images.verifyCode_281, Images.verifyCode_282, Images.verifyCode_283, Images.verifyCode_284, Images.verifyCode_285, Images.verifyCode_286, Images.verifyCode_287, Images.verifyCode_288, Images.verifyCode_289, Images.verifyCode_290, Images.verifyCode_291, Images.verifyCode_292, Images.verifyCode_293, Images.verifyCode_294, Images.verifyCode_295, Images.verifyCode_296, Images.verifyCode_297, Images.verifyCode_298, Images.verifyCode_299, Images.verifyCode_300, Images.verifyCode_301, Images.verifyCode_302, Images.verifyCode_303, Images.verifyCode_304, Images.verifyCode_305, Images.verifyCode_306, Images.verifyCode_307, Images.verifyCode_308, Images.verifyCode_309, Images.verifyCode_310, Images.verifyCode_311, Images.verifyCode_312, Images.verifyCode_313, Images.verifyCode_314, Images.verifyCode_315, Images.verifyCode_316, Images.verifyCode_317, Images.verifyCode_318, Images.verifyCode_319, Images.verifyCode_320, Images.verifyCode_321, Images.verifyCode_322, Images.verifyCode_323, Images.verifyCode_324, Images.verifyCode_325, Images.verifyCode_326, Images.verifyCode_327, Images.verifyCode_328, Images.verifyCode_329, Images.verifyCode_330, Images.verifyCode_331, Images.verifyCode_332, Images.verifyCode_333, Images.verifyCode_334, Images.verifyCode_335, Images.verifyCode_336, Images.verifyCode_337, Images.verifyCode_338, Images.verifyCode_339, Images.verifyCode_340, Images.verifyCode_341, Images.verifyCode_342, Images.verifyCode_343, Images.verifyCode_344, Images.verifyCode_345, Images.verifyCode_346, Images.verifyCode_347, Images.verifyCode_348, Images.verifyCode_349, Images.verifyCode_350, Images.verifyCode_351, Images.verifyCode_352, Images.verifyCode_353, Images.verifyCode_354, Images.verifyCode_355, Images.verifyCode_356, Images.verifyCode_357, Images.verifyCode_358, Images.verifyCode_359, Images.verifyCode_360, Images.verifyCode_361, Images.verifyCode_362, Images.verifyCode_363, Images.verifyCode_364, Images.verifyCode_365, Images.verifyCode_366, Images.verifyCode_367, Images.verifyCode_368, Images.verifyCode_369, Images.verifyCode_370, Images.verifyCode_371, Images.verifyCode_372, Images.verifyCode_373, Images.verifyCode_374, Images.verifyCode_375, Images.verifyCode_376, Images.verifyCode_377, Images.verifyCode_378, Images.verifyCode_379, Images.verifyCode_380, Images.verifyCode_381, Images.verifyCode_382, Images.verifyCode_383, Images.verifyCode_384, Images.verifyCode_385, Images.verifyCode_386, Images.verifyCode_387, Images.verifyCode_388, Images.verifyCode_389, Images.verifyCode_390, Images.verifyCode_391, Images.verifyCode_392, Images.verifyCode_393, Images.verifyCode_394, Images.verifyCode_395, Images.verifyCode_396, Images.verifyCode_397, Images.verifyCode_398, Images.verifyCode_399, Images.verifyCode_400, Images.verifyCode_401, Images.verifyCode_402, Images.verifyCode_403, Images.verifyCode_404, Images.verifyCode_405, Images.verifyCode_406, Images.verifyCode_407, Images.verifyCode_408, Images.verifyCode_409, Images.verifyCode_410, Images.verifyCode_411, Images.verifyCode_412, Images.verifyCode_413, Images.verifyCode_414, Images.verifyCode_415, Images.verifyCode_416, Images.verifyCode_417, Images.verifyCode_418, Images.verifyCode_419, Images.verifyCode_420, Images.verifyCode_421, Images.verifyCode_422, Images.verifyCode_423, Images.verifyCode_424, Images.verifyCode_425, Images.verifyCode_426, Images.verifyCode_427, Images.verifyCode_428, Images.verifyCode_429, Images.verifyCode_430, Images.verifyCode_431, Images.verifyCode_432, Images.verifyCode_433, Images.verifyCode_434, Images.verifyCode_435, Images.verifyCode_436, Images.verifyCode_437, Images.verifyCode_438, Images.verifyCode_439, Images.verifyCode_440, Images.verifyCode_441, Images.verifyCode_442, Images.verifyCode_443, Images.verifyCode_444, Images.verifyCode_445, Images.verifyCode_446, Images.verifyCode_447, Images.verifyCode_448, Images.verifyCode_449, Images.verifyCode_450, Images.verifyCode_451, Images.verifyCode_452, Images.verifyCode_453, Images.verifyCode_454, Images.verifyCode_455, Images.verifyCode_456, Images.verifyCode_457, Images.verifyCode_458, Images.verifyCode_459, Images.verifyCode_460, Images.verifyCode_461, Images.verifyCode_462, Images.verifyCode_463, Images.verifyCode_464, Images.verifyCode_465, Images.verifyCode_466, Images.verifyCode_467, Images.verifyCode_468, Images.verifyCode_469, Images.verifyCode_470, Images.verifyCode_471, Images.verifyCode_472, Images.verifyCode_473, Images.verifyCode_474, Images.verifyCode_475, Images.verifyCode_476, Images.verifyCode_477, Images.verifyCode_478, Images.verifyCode_479, Images.verifyCode_480, Images.verifyCode_481, Images.verifyCode_482, Images.verifyCode_483, Images.verifyCode_484, Images.verifyCode_485, Images.verifyCode_486, Images.verifyCode_487, Images.verifyCode_488, Images.verifyCode_489, Images.verifyCode_490, Images.verifyCode_491, Images.verifyCode_492, Images.verifyCode_493, Images.verifyCode_494, Images.verifyCode_495, Images.verifyCode_496, Images.verifyCode_497, Images.verifyCode_498, Images.verifyCode_499, Images.verifyCode_500, Images.verifyCode_501, Images.verifyCode_502, Images.verifyCode_503, Images.verifyCode_504, Images.verifyCode_505, Images.verifyCode_506, Images.verifyCode_507, Images.verifyCode_508, Images.verifyCode_509, Images.verifyCode_510, Images.verifyCode_511, Images.verifyCode_512, Images.verifyCode_513, Images.verifyCode_514, Images.verifyCode_515, Images.verifyCode_516, Images.verifyCode_517, Images.verifyCode_518, Images.verifyCode_519, Images.verifyCode_520, Images.verifyCode_521, Images.verifyCode_522, Images.verifyCode_523, Images.verifyCode_524, Images.verifyCode_525, Images.verifyCode_526, Images.verifyCode_527, Images.verifyCode_528, Images.verifyCode_529, Images.verifyCode_530, Images.verifyCode_531, Images.verifyCode_532, Images.verifyCode_533, Images.verifyCode_534, Images.verifyCode_535, Images.verifyCode_536, Images.verifyCode_537, Images.verifyCode_538, Images.verifyCode_539, Images.verifyCode_540, Images.verifyCode_541, Images.verifyCode_542, Images.verifyCode_543, Images.verifyCode_544, Images.verifyCode_545, Images.verifyCode_546, Images.verifyCode_547, Images.verifyCode_548, Images.verifyCode_549, Images.verifyCode_550, Images.verifyCode_551, Images.verifyCode_552, Images.verifyCode_553, Images.verifyCode_554, Images.verifyCode_555, Images.verifyCode_556, Images.verifyCode_557, Images.verifyCode_558, Images.verifyCode_559, Images.verifyCode_560, Images.verifyCode_561, Images.verifyCode_562, Images.verifyCode_563, Images.verifyCode_564, Images.verifyCode_565, Images.verifyCode_566, Images.verifyCode_567, Images.verifyCode_568, Images.verifyCode_569, Images.verifyCode_570, Images.verifyCode_571, Images.verifyCode_572, Images.verifyCode_573, Images.verifyCode_574, Images.verifyCode_575, Images.verifyCode_576, Images.verifyCode_577, Images.verifyCode_578, Images.verifyCode_579, Images.verifyCode_580, Images.verifyCode_581, Images.verifyCode_582, Images.verifyCode_583, Images.verifyCode_584, Images.verifyCode_585, Images.verifyCode_586, Images.verifyCode_587, Images.verifyCode_588, Images.verifyCode_589, Images.verifyCode_590, Images.verifyCode_591, Images.verifyCode_592, Images.verifyCode_593, Images.verifyCode_594, Images.verifyCode_595, Images.verifyCode_596, Images.verifyCode_597, Images.verifyCode_598, Images.verifyCode_599, Images.verifyCode_600, Images.verifyCode_601, Images.verifyCode_602, Images.verifyCode_603, Images.verifyCode_604, Images.verifyCode_605, Images.verifyCode_606, Images.verifyCode_607, Images.verifyCode_608, Images.verifyCode_609, Images.verifyCode_610, Images.verifyCode_611, Images.verifyCode_612, Images.verifyCode_613, Images.verifyCode_614, Images.verifyCode_615, Images.verifyCode_616, Images.verifyCode_617, Images.verifyCode_618, Images.verifyCode_619, Images.verifyCode_620, Images.verifyCode_621, Images.verifyCode_622, Images.verifyCode_623, Images.verifyCode_624, Images.verifyCode_625, Images.verifyCode_626, Images.verifyCode_627, Images.verifyCode_628, Images.verifyCode_629, Images.verifyCode_630, Images.verifyCode_631, Images.verifyCode_632, Images.verifyCode_633, Images.verifyCode_634, Images.verifyCode_635, Images.verifyCode_636, Images.verifyCode_637, Images.verifyCode_638, Images.verifyCode_639, Images.verifyCode_640, Images.verifyCode_641, Images.verifyCode_642, Images.verifyCode_643, Images.verifyCode_644, Images.verifyCode_645, Images.verifyCode_646, Images.verifyCode_647, Images.verifyCode_648, Images.verifyCode_649, Images.verifyCode_650, Images.verifyCode_651, Images.verifyCode_652, Images.verifyCode_653, Images.verifyCode_654, Images.verifyCode_655, Images.verifyCode_656, Images.verifyCode_657, Images.verifyCode_658, Images.verifyCode_659, Images.verifyCode_660, Images.verifyCode_661, Images.verifyCode_662, Images.verifyCode_663, Images.verifyCode_664, Images.verifyCode_665, Images.verifyCode_666, Images.verifyCode_667, Images.verifyCode_668, Images.verifyCode_669, Images.verifyCode_670, Images.verifyCode_671, Images.verifyCode_672, Images.verifyCode_673, Images.verifyCode_674, Images.verifyCode_675, Images.verifyCode_676, Images.verifyCode_677, Images.verifyCode_678, Images.verifyCode_679, Images.verifyCode_680, Images.verifyCode_681, Images.verifyCode_682, Images.verifyCode_683, Images.verifyCode_684, Images.verifyCode_685, Images.verifyCode_686, Images.verifyCode_687, Images.verifyCode_688, Images.verifyCode_689, Images.verifyCode_690, Images.verifyCode_691, Images.verifyCode_692, Images.verifyCode_693, Images.verifyCode_694, Images.verifyCode_695, Images.verifyCode_696, Images.verifyCode_697, Images.verifyCode_698, Images.verifyCode_699, Images.verifyCode_700, Images.verifyCode_701, Images.verifyCode_702, Images.verifyCode_703, Images.verifyCode_704, Images.verifyCode_705, Images.verifyCode_706, Images.verifyCode_707, Images.verifyCode_708, Images.verifyCode_709, Images.verifyCode_710, Images.verifyCode_711, Images.verifyCode_712, Images.verifyCode_713, Images.verifyCode_714, Images.verifyCode_715, Images.verifyCode_716, Images.verifyCode_717, Images.verifyCode_718, Images.verifyCode_719, Images.verifyCode_720, Images.verifyCode_721, Images.verifyCode_722, Images.verifyCode_723, Images.verifyCode_724, Images.verifyCode_725, Images.verifyCode_726, Images.verifyCode_727, Images.verifyCode_728, Images.verifyCode_729, Images.verifyCode_730, Images.verifyCode_731, Images.verifyCode_732, Images.verifyCode_733, Images.verifyCode_734, Images.verifyCode_735, Images.verifyCode_736, Images.verifyCode_737, Images.verifyCode_738, Images.verifyCode_739, Images.verifyCode_740, Images.verifyCode_741, Images.verifyCode_742, Images.verifyCode_743, Images.verifyCode_744, Images.verifyCode_745, Images.verifyCode_746, Images.verifyCode_747, Images.verifyCode_748, Images.verifyCode_749, Images.verifyCode_750, Images.verifyCode_751, Images.verifyCode_752, Images.verifyCode_753, Images.verifyCode_754, Images.verifyCode_755, Images.verifyCode_756, Images.verifyCode_757, Images.verifyCode_758, Images.verifyCode_759, Images.verifyCode_760, Images.verifyCode_761, Images.verifyCode_762, Images.verifyCode_763, Images.verifyCode_764, Images.verifyCode_765, Images.verifyCode_766, Images.verifyCode_767, Images.verifyCode_768, Images.verifyCode_769, Images.verifyCode_770, Images.verifyCode_771, Images.verifyCode_772, Images.verifyCode_773, Images.verifyCode_774, Images.verifyCode_775, Images.verifyCode_776, Images.verifyCode_777, Images.verifyCode_778, Images.verifyCode_779, Images.verifyCode_780, Images.verifyCode_781, Images.verifyCode_782, Images.verifyCode_783, Images.verifyCode_784, Images.verifyCode_785, Images.verifyCode_786, Images.verifyCode_787, Images.verifyCode_788, Images.verifyCode_789, Images.verifyCode_790, Images.verifyCode_791, Images.verifyCode_792, Images.verifyCode_793, Images.verifyCode_794, Images.verifyCode_795, Images.verifyCode_796, Images.verifyCode_797, Images.verifyCode_798, Images.verifyCode_799, Images.verifyCode_800, Images.verifyCode_801, Images.verifyCode_802, Images.verifyCode_803, Images.verifyCode_804, Images.verifyCode_805, Images.verifyCode_806, Images.verifyCode_807, Images.verifyCode_808, Images.verifyCode_809, Images.verifyCode_810, Images.verifyCode_811, Images.verifyCode_812, Images.verifyCode_813, Images.verifyCode_814, Images.verifyCode_815, Images.verifyCode_816, Images.verifyCode_817, Images.verifyCode_818, Images.verifyCode_819, Images.verifyCode_820, Images.verifyCode_821, Images.verifyCode_822, Images.verifyCode_823, Images.verifyCode_824, Images.verifyCode_825, Images.verifyCode_826, Images.verifyCode_827, Images.verifyCode_828, Images.verifyCode_829, Images.verifyCode_830, Images.verifyCode_831, Images.verifyCode_832, Images.verifyCode_833, Images.verifyCode_834, Images.verifyCode_835, Images.verifyCode_836, Images.verifyCode_837, Images.verifyCode_838, Images.verifyCode_839, Images.verifyCode_840, Images.verifyCode_841, Images.verifyCode_842, Images.verifyCode_843, Images.verifyCode_844, Images.verifyCode_845, Images.verifyCode_846, Images.verifyCode_847, Images.verifyCode_848, Images.verifyCode_849, Images.verifyCode_850, Images.verifyCode_851, Images.verifyCode_852, Images.verifyCode_853, Images.verifyCode_854, Images.verifyCode_855, Images.verifyCode_856, Images.verifyCode_857, Images.verifyCode_858, Images.verifyCode_859, Images.verifyCode_860, Images.verifyCode_861, Images.verifyCode_862, Images.verifyCode_863, Images.verifyCode_864, Images.verifyCode_865, Images.verifyCode_866, Images.verifyCode_867, Images.verifyCode_868, Images.verifyCode_869, Images.verifyCode_870, Images.verifyCode_871, Images.verifyCode_872, Images.verifyCode_873, Images.verifyCode_874, Images.verifyCode_875, Images.verifyCode_876, Images.verifyCode_877, Images.verifyCode_878, Images.verifyCode_879, Images.verifyCode_880, Images.verifyCode_881, Images.verifyCode_882, Images.verifyCode_883, Images.verifyCode_884, Images.verifyCode_885, Images.verifyCode_886, Images.verifyCode_887, Images.verifyCode_888, Images.verifyCode_889, Images.verifyCode_890, Images.verifyCode_891, Images.verifyCode_892, Images.verifyCode_893, Images.verifyCode_894, Images.verifyCode_895, Images.verifyCode_896, Images.verifyCode_897, Images.verifyCode_898, Images.verifyCode_899, Images.verifyCode_900, Images.verifyCode_901, Images.verifyCode_902, Images.verifyCode_903, Images.verifyCode_904, Images.verifyCode_905, Images.verifyCode_906, Images.verifyCode_907, Images.verifyCode_908, Images.verifyCode_909, Images.verifyCode_910, Images.verifyCode_911, Images.verifyCode_912, Images.verifyCode_913, Images.verifyCode_914, Images.verifyCode_915, Images.verifyCode_916, Images.verifyCode_917, Images.verifyCode_918, Images.verifyCode_919, Images.verifyCode_920, Images.verifyCode_921, Images.verifyCode_922, Images.verifyCode_923, Images.verifyCode_924, Images.verifyCode_925, Images.verifyCode_926, Images.verifyCode_927, Images.verifyCode_928, Images.verifyCode_929, Images.verifyCode_930, Images.verifyCode_931, Images.verifyCode_932, Images.verifyCode_933, Images.verifyCode_934, Images.verifyCode_935, Images.verifyCode_936, Images.verifyCode_937, Images.verifyCode_938, Images.verifyCode_939, Images.verifyCode_940, Images.verifyCode_941, Images.verifyCode_942, Images.verifyCode_943, Images.verifyCode_944, Images.verifyCode_945, Images.verifyCode_946, Images.verifyCode_947, Images.verifyCode_948, Images.verifyCode_949, Images.verifyCode_950, Images.verifyCode_951, Images.verifyCode_952, Images.verifyCode_953, Images.verifyCode_954, Images.verifyCode_955, Images.verifyCode_956, Images.verifyCode_957, Images.verifyCode_958, Images.verifyCode_959, Images.verifyCode_960, Images.verifyCode_961, Images.verifyCode_962, Images.verifyCode_963, Images.verifyCode_964, Images.verifyCode_965, Images.verifyCode_966, Images.verifyCode_967, Images.verifyCode_968, Images.verifyCode_969, Images.verifyCode_970, Images.verifyCode_971, Images.verifyCode_972, Images.verifyCode_973, Images.verifyCode_974, Images.verifyCode_975, Images.verifyCode_976, Images.verifyCode_977, Images.verifyCode_978, Images.verifyCode_979, Images.verifyCode_980, Images.verifyCode_981, Images.verifyCode_982, Images.verifyCode_983, Images.verifyCode_984, Images.verifyCode_985, Images.verifyCode_986, Images.verifyCode_987, Images.verifyCode_988, Images.verifyCode_989, Images.verifyCode_990, Images.verifyCode_991, Images.verifyCode_992, Images.verifyCode_993, Images.verifyCode_994, Images.verifyCode_995, Images.verifyCode_996, Images.verifyCode_997, Images.verifyCode_998, Images.verifyCode_999, Images.verifyCode_1000, Images.verifyCode_1001, Images.verifyCode_1002, Images.verifyCode_1003, Images.verifyCode_1004]
def lcode (i : Nat) : List (BitVec 32) := ((lChunks.drop (i / 256)).flatten).drop (i % 256)
private theorem lChunks_eq_vChunks : lChunks = Verify.vChunks := rfl
theorem foldl_append_flatten' : ∀ (l : List (List (BitVec 32))) (a : List (BitVec 32)),
    l.foldl (· ++ ·) a = a ++ l.flatten
  | [], a => by simp
  | c :: l, a => by simp [foldl_append_flatten' l (a ++ c)]
set_option maxRecDepth 200000 in
theorem lChunks_foldl : Images.verifyCode = lChunks.foldl (· ++ ·) [] := by
  delta Images.verifyCode lChunks
  rfl
theorem lChunks_flatten : Images.verifyCode = lChunks.flatten := by
  rw [lChunks_foldl, foldl_append_flatten', List.nil_append]
set_option maxRecDepth 200000 in
theorem lChunks_ok : (lChunks.dropLast.all fun c => c.length == 256) = true := by
  exact (congrArg
    (fun cs : List (List (BitVec 32)) => cs.dropLast.all fun c => c.length == 256)
    lChunks_eq_vChunks).trans Verify.vChunks_ok
set_option maxRecDepth 200000 in
theorem lChunks_le : (lChunks.all fun c => decide (c.length ≤ 256)) = true := by
  exact (congrArg
    (fun cs : List (List (BitVec 32)) => cs.all fun c => decide (c.length ≤ 256))
    lChunks_eq_vChunks).trans Verify.vChunks_le
set_option maxRecDepth 200000 in
theorem lChunks_length : lChunks.length = 1005 := by decide +kernel
theorem drop_chunks' : ∀ (cs : List (List (BitVec 32))) (k : Nat),
    (cs.dropLast.all fun c => c.length == 256) = true → k < cs.length →
    cs.flatten.drop (256 * k) = (cs.drop k).flatten := by
  intro cs
  induction cs with
  | nil => intro k _ hk; simp at hk
  | cons c cs ih =>
    intro k hall hk
    cases k with
    | zero => simp
    | succ k =>
      cases cs with
      | nil => simp at hk
      | cons c' cs' =>
        have hlen : c.length = 256 := by
          simp only [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
          exact hall.1
        have hall' : ((c' :: cs').dropLast.all fun c => c.length == 256) = true := by
          simp only [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true] at hall
          exact hall.2
        have := ih k hall' (by simp at hk ⊢; omega)
        simp only [List.flatten_cons, List.drop_succ_cons] at this ⊢
        rw [show 256 * (k + 1) = c.length + 256 * k by rw [hlen]; ring, ← List.drop_drop,
          List.drop_left]
        exact this
theorem flatten_len_le' : ∀ (cs : List (List (BitVec 32))),
    (cs.all fun c => decide (c.length ≤ 256)) = true → cs.flatten.length ≤ 256 * cs.length
  | [], _ => by simp
  | c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := flatten_len_le' cs h.2
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega
theorem verifyCode_length_le : Images.verifyCode.length ≤ 256 * 1005 := by
  rw [lChunks_flatten, ← lChunks_length]; exact flatten_len_le' _ lChunks_le
theorem lcode_eq (i : Nat) (hi : i / 256 < 1005) : lcode i = Images.verifyCode.drop i := by
  unfold lcode
  rw [lChunks_flatten, ← drop_chunks' lChunks (i / 256) lChunks_ok (by rw [lChunks_length]; exact hi),
    List.drop_drop]
  congr 1; omega
theorem lcodeAt (i : Nat) (hi : i < 257214) : CodeAt Images.verifyImage (pcOf i) (lcode i) := by
  have hl := verifyCode_length_le
  have hp : (pcOf i).toNat = 0x1000 + 4 * i := by
    simp only [pcOf, BitVec.toNat_ofNat]; omega
  rw [lcode_eq i (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp]; omega
  · rw [hp]; omega
  · rw [hp, List.length_drop]; omega
  · rw [hp, show (0x1000 + 4 * i - 0x1000) / 4 = i by omega]
    exact List.prefix_refl _
def lstBeq {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && lstBeq f as bs
  | _, _ => false
theorem lstBeq_eq {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ {l l' : List α}, lstBeq f l l' = true → l = l' := by
  intro l
  induction l with
  | nil => intro l' h; cases l' <;> simp_all [lstBeq]
  | cons a as ih =>
    intro l' h
    cases l' with
    | nil => simp [lstBeq] at h
    | cons b bs =>
      simp only [lstBeq, Bool.and_eq_true] at h
      rw [hf _ _ h.1, ih h.2]
def rfBeq (a b : RegFile) : Bool := lstBeq E.beq a.fields b.fields
theorem rfBeq_eq {a b : RegFile} (h : rfBeq a b = true) : a = b := by
  have := lstBeq_eq (fun _ _ => E.beq_eq) h
  cases a; cases b
  simp only [RegFile.fields, List.cons.injEq] at this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, -⟩ := this
  subst_vars; rfl
def wBeq (a b : Addr × E) : Bool := Addr.beq a.1 b.1 && E.beq a.2 b.2
theorem wBeq_eq {a b : Addr × E} (h : wBeq a b = true) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [wBeq, Bool.and_eq_true] at h
  rw [Addr.beq_eq h.1, E.beq_eq h.2]
def stBeq (a b : SymState) : Bool :=
  rfBeq a.regs b.regs && lstBeq wBeq a.mem b.mem && lstBeq Oblig.beq a.obl b.obl
theorem stBeq_eq {a b : SymState} (h : stBeq a b = true) : a = b := by
  obtain ⟨ar, am, ao⟩ := a; obtain ⟨br, bm, bo⟩ := b
  simp only [stBeq, Bool.and_eq_true] at h
  rw [rfBeq_eq h.1.1, lstBeq_eq (fun _ _ => wBeq_eq) h.1.2, lstBeq_eq (fun _ _ => Oblig.beq_eq) h.2]
def resBeq (a b : Result) : Bool :=
  stBeq a.st b.st && E.beq a.pc b.pc && decide (a.stop = b.stop) && a.steps == b.steps &&
    a.cycles == b.cycles
theorem resBeq_eq {a b : Result} (h : resBeq a b = true) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a; obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [resBeq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [stBeq_eq h1, E.beq_eq h2, h3, h4, h5]
def rOK (o : Option Result) (r : Result) : Bool :=
  match o with
  | some r' => resBeq r' r
  | none => false
theorem rOK_eq {o : Option Result} {r : Result} (h : rOK o r = true) : o = some r := by
  cases o with
  | none => simp [rOK] at h
  | some r' => simp only [rOK] at h; rw [resBeq_eq h]
def vrun (p f : Nat) : Option Result := symRun {} (lcode p) (pcOf p) f
def ttabIdx : Nat := 64072
/-- M0 (A0, P2c): the head leaves `t4` = the 42-digit data sum, i.e. `201 - c` (mod 2^64) for checksum digit `c`. -/
def ckSum (c : Nat) : Nat := (201 + 2 ^ 64 - c % 2 ^ 64) % 2 ^ 64
/-- M0 (A0, P2c): the checksum dispatch `slli a4,t4,11; jalr -720(a4)` lands on word `512 t4 - 1204` (mod 2^62, so sums
0..2 land below the code); for `c < 8` this is the relocated chain-42 cell `101708 - 512 c`. -/
def ckSlot (c : Nat) : Nat := (2 ^ 62 + 512 * ckSum c - 1201) % 2 ^ 62
def triBaseTab : List Nat :=
  [129546,167228,180924,160571,176571,132784,150236,141728,167612,181052,160955,176699,132827,136352,133417,65535,181436,161083,177083,132870,136393,141767,148051,65490,161467,177339,132944,136434,141806,146674,166,679,177595,132987,136475,141845,146711,65746,1028,517,133030,136528,141884,146768,67538,130260,215,132,137921,143262,148087,1190,2052,983,64902,1710,67794,99711,138544,388,65360,67150,1503,2532,129800,150352,170812,182844,163131,180283,136569,137961,150864,172732,150971,163515,180667,133628,141923,143300,172860,151099,163643,180795,133670,138001,146805,148123,151483,164027,181179,133712,138064,143338,69586,2214,164155,181307,133754,138104,143376,148159,101759,3076,181691,133796,138144,143414,148195,3238,139056,1239,136610,141962,146842,81874,114047,139568,645,65872,138184,143452,148231,4262,4100,2007,66384,1759,130053,151376,173756,151611,164283,181819,136651,138224,151888,173884,151739,164411,182203,133838,142001,143490,174268,151995,164795,182331,133880,138264,146879,148267,152123,164923,153018,133922,138304,143528,82130,5405,165051,153146,133968,138344,143566,148304,116095,8196,153530,134010,138384,143604,148340,6310,140080,2263,136692,142040,146916,83922,128797,140592,901,66896,138424,143642,148376,6429,9220,3031,67408,5929,132368,152400,174396,152507,165179,153658,136733,138464,152912,174524,152635,165307,155066,134052,142079,143696,174652,152763,165435,155194,134094,138504,146953,148412,153275,165819,155578,134136,138576,143734,184557,7453,165947,155706,134178,138616,143772,148448,185467,10244,156090,134220,138656,143810,148484,8358,141104,3287,136774,142118,146990,184592,185500,141616,27427,67920,138696,143848,148520,8477,11268,4055,68432,56715,166589,154428,175036,153403,167355,156218,136815,138736,158396,175164,153787,167483,156602,134262,142160,143886,175292,153915,167867,156730,134304,138776,147027,148556,154043,167995,157114,134346,138816,143924,184627,9501,168123,157242,134388,138856,143962,148592,185533,12292,157626,134430,138896,144000,148628,10406,188805,4311,136856,142199,147064,184662,185566,188836,77484,68944,138936,144038,148664,10525,16388,5079,69456,81035,166717,158524,175420,154171,168251,157754,136897,138976,162492,175804,154555,168379,159162,134480,142238,144076,175932,154683,168507,159290,134522,139016,147101,148700,154811,168891,159674,134564,139088,144114,184697,11549,169019,159802,134606,139128,144152,148736,185599,17412,160186,134648,139168,144208,148772,12573,188867,6103,136938,142277,147138,184732,185632,188898,97964,69968,139208,144246,148816,13597,18436,8151,70480,81074,174781,162620,176316,154939,169147,160314,136979,139248,164540,176444,155323,169275,160698,134690,142316,144284,176828,155451,169659,160826,134732,139288,147175,148852,155835,169787,161210,134774,139328,144322,184767,14621,170171,161338,134816,139368,144360,148888,185665,19460,161722,134858,139408,144398,148924,15645,188929,8407,137040,142355,147212,184802,185698,188960,102060,70992,139448,144436,148960,16550,24580,9175,71504,82217,152252,167740,181564,161595,177723,133073,139488,142394,168636,181948,161979,178107,133116,137081,144474,147280,182076,162107,178235,133159,137122,142433,148996,184837,162235,178619,133202,137163,142472,147317,16669,185731,178747,133245,137204,142511,147354,184872,25604,188991,133288,137245,142550,147391,184907,185764,9431,472,139528,144512,149032,17574,26628,10199,72016,51722,142589,147428,184942,185797,189022,728,72202,1676,174909,164668,176956,155963,170299,161850,137286,139600,165564,177212,156347,170427,163258,134900,142628,144550,177468,156475,170555,163386,134942,139640,147465,149068,156859,170939,163770,134992,139680,144588,184977,17693,171067,163898,135034,139720,144626,149104,185830,32772,169402,135076,139760,144664,149140,18598,189053,10455,137327,142672,147502,185012,185863,189084,103084,72528,139800,144720,149176,18717,33796,11223,73040,94505,150460,165692,177852,156987,171195,169530,137368,139840,166076,177980,157371,171323,169914,135118,142711,144758,178364,157499,171707,170042,135160,139880,147539,149212,157883,171835,171450,135202,139920,144796,185047,19741,172219,171578,135244,139960,144834,149248,185896,40964,171962,135286,140000,144872,149284,20646,189115,11479,137409,142750,147576,185082,185929,189146,113881,73552,140040,144910,149328,20765,130177,12247,74064,95246,150588,166204,178492,158011,172347,172090,137450,140112,166332,178876,158139,172475,149840,135328,142789,144948,179004,158267,172603,149884,135370,140152,147613,149364,158651,172987,149928,135412,140192,144986,185117,21789,173115,149972,135454,140232,145024,149400,185962,130216,150016,135504,140272,145062,149436,22694,189177,13271,137491,142828,147650,185152,185995,189208,118444,74576,140312,145100,149472,22813,186853,16343,75088,104233,150716,166460,179260,158779,173243,150060,137552,140352,166844,179516,158907,173371,150104,135546,142867,145138,179900,159035,173499,150148,135588,140392,147687,149508,159419,173627,150192,135630,140432,145176,185187,23837,174011,132432,135672,140472,145232,149544,186028,186885,132476,135714,140512,145270,149580,24742,189239,16599,137593,142906,147724,185222,186061,189270,122540,75600,140552,145308,149616,24861,186917,17367,76112,109582,151228,166972,180028,159547,174139,132520,137634,140624,167100,180412,159931,175547,132564,135756,142945,145346,180540,160059,175675,132608,135798,140664,147792,149652,160443,176059,132652,135840,140704,145384,185257,25885,176187,132696,135882,140744,145422,149688,186094,186949,132740,135924,140784,145460,149724,26909,189301,17623,137675,142984,147829,185292,186127,189332,123564,76624,140824,145498,149760,27933,186981,18391,77136,111583,154300,168764,182460,162363,179131,133331,140864,143023,170684,182588,162747,179387,133374,137716,145536,147866,182716,162875,179643,133456,137757,143062,149796,185327,163003,179771,133499,137798,143101,147903,28957,186160,180155,133542,137839,143140,147940,185362,187013,189363,133585,137880,143184,147977,185397,186193,18647,1156,140904,145574,182973,29981,187045,19415,77648,76298,143223,148014,185432,186226,189394,1412,77322,1932]
def posReg (d : Nat) : Reg :=
  match d with
  | 0 => .x0 | 1 => .x9 | 2 => .x13 | 3 => .x19 | 4 => .x20 | 5 => .x0 | _ => .x26
def posE (d : Nat) : E := RegFile.init.get (posReg d)
def bumpE : E := .bin .add (.reg .x25) (.reg .x28)
def s9E (first : Bool) : E := if first then .reg .x27 else bumpE
def kAt (rb : Reg) (off : Word) (k : Nat) : Addr := ⟨some (.reg rb), off + BitVec.ofNat 64 k⟩
def lAt (rb : Reg) (off : Word) (k : Nat) : E := .ld (addC (.reg rb) (off + BitVec.ofNat 64 k))
def headJ (rb : Reg) (off : Word) (first : Bool) (tgt : Nat) : Result :=
  ⟨⟨((RegFile.init.set .x10 (addC (.reg rb) off)).set .x12 (addC (addC (.reg rb) off) 48)).set .x25 (s9E first),
    [(kAt rb off 24, .reg .x4), (kAt rb off 16, s9E first)],
    [.valid (kAt rb off 24) 8, .valid (kAt rb off 16) 8]⟩, .c (pcOf tgt), .jump, 6, 6⟩
def headR (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p : Nat) : Result :=
  let n := if slot.isSome then 7 else 6
  ⟨⟨((RegFile.init.set .x10 (addC (.reg rb) off)).set .x12
      (match slot with
       | some a => .c (BitVec.ofNat 64 a)
       | none => addC (addC (.reg rb) off) 48)).set .x25 bumpE,
    [(kAt rb off 16, .bin (.st .b 4) bumpE (posE d)), (kAt rb off 24, .reg .x4)],
    [.align8 (.reg rb), .valid (kAt rb off 20) 1, .valid (kAt rb off 24) 8, .valid (kAt rb off 16) 8]⟩,
    .c (pcOf (p + n)), .ecall, n, n⟩
def rungR (d : Nat) (slot : Option Nat) (p : Nat) : Result :=
  let n := if slot.isSome then 2 else 1
  ⟨⟨(match slot with
      | some a => RegFile.init.set .x12 (.c (BitVec.ofNat 64 a))
      | none => RegFile.init),
    [(⟨some (.reg .x10), 16⟩, .bin (.st .b 1) (.ld (addC (.reg .x10) 16)) (posE d))],
    [.align8 (.reg .x10), .valid ⟨some (.reg .x10), 17⟩ 1]⟩, .c (pcOf (p + n)), .ecall, n, n⟩
/-- Pairing stage 1: value offset inside a chain block (`48` F, `0` G) and the hash destination offset of an
interior step (`48` F, `-16` G: the high half lands on the value). -/
def gVal (g : Bool) : Nat := if g then 0 else 48
def gOut (g : Bool) : Word := if g then BitVec.ofNat 64 (2 ^ 64 - 16) else 48
def copyRegs (rb : Reg) (off : Word) (g : Bool := false) : RegFile :=
  (RegFile.init.set .x3 (lAt rb off (gVal g))).set .x14 (lAt rb off (gVal g + 8))
def copyMem (rb : Reg) (off : Word) (slot : Nat) (g : Bool := false) : SymMem :=
  [(⟨none, BitVec.ofNat 64 (slot + 8)⟩, lAt rb off (gVal g + 8)), (⟨none, BitVec.ofNat 64 slot⟩, lAt rb off (gVal g))]
def copyObl (rb : Reg) (off : Word) (g : Bool := false) : List Oblig :=
  [.valid (kAt rb off (gVal g + 8)) 8, .valid (kAt rb off (gVal g)) 8]
def copyJ (rb : Reg) (off : Word) (slot : Nat) (first : Bool) (tgt : Nat) : Result :=
  ⟨⟨(copyRegs rb off).set .x25 (s9E first), copyMem rb off slot, copyObl rb off⟩, .c (pcOf tgt), .jump, 6, 6⟩
def copyF (rb : Reg) (off : Word) (slot : Nat) (p : Nat) : Result :=
  ⟨⟨(copyRegs rb off).set .x25 bumpE, copyMem rb off slot, copyObl rb off⟩, .c (pcOf (p + 5)), .fuel, 5, 5⟩
def copyN (rb : Reg) (off : Word) (slot : Nat) (tgt : Nat) : Result :=
  ⟨⟨copyRegs rb off, copyMem rb off slot, copyObl rb off⟩, .c (pcOf tgt), .jump, 5, 5⟩
def hOff (i d : Nat) : Word := BitVec.ofNat 64 (64 * i + 8 * d) - 2048
def hKey (i d : Nat) : Addr := ⟨some (.reg .x28), hOff i d⟩
/-- Z6 option F: the chain label word `t3` is the label word (low half 0), so the chain immediate is `128 + i + 256 d`. -/
def hLoad (i d : Nat) : E := addC (.reg .x28) (BitVec.ofNat 64 (i + 256 * T3.lowerStepCode d) - BitVec.ofNat 64 18446744073709551488)
def headJH (rb : Reg) (off : Word) (tgt i d : Nat) (slot : Option Nat) : Result :=
  ⟨⟨((RegFile.init.set .x10 (addC (.reg rb) off)).set .x12
      (match slot with
       | some a => .c (BitVec.ofNat 64 a)
       | none => addC (addC (.reg rb) off) 48)).set .x25 (hLoad i d),
    [(kAt rb off 16, hLoad i d)], [.valid (kAt rb off 16) 8]⟩,
    .c (pcOf tgt), .jump, 5, 5⟩
def ecallR (p : Nat) : Result := ⟨SymState.init, .c (pcOf p), .ecall, 0, 0⟩
/-- N7g (R1): the length (steps and cycles) of rung `m` of chain `i` before its ecall. Chain 0's rung 6 is a single
`sb` (the `addi a2,tp,752` is gone: `x12` already holds chain 0's output slot); every other rung 6 is two words. -/
def rLen (i m : Nat) : Nat := if m = 6 ∧ i ≠ 0 then 2 else 1
def headRH (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p i : Nat) : Result :=
  let n := if slot.isSome then 5 else 4
  ⟨⟨((RegFile.init.set .x10 (addC (.reg rb) off)).set .x12
      (match slot with
       | some a => .c (BitVec.ofNat 64 a)
       | none => addC (addC (.reg rb) off) 48)).set .x25 (hLoad i d),
    [(kAt rb off 16, hLoad i d)], [.valid (kAt rb off 16) 8]⟩,
    .c (pcOf (p + n)), .ecall, n, n⟩
def headRV (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p i : Nat) : Result :=
  ⟨⟨((RegFile.init.set .x10 (addC (.reg rb) off)).set .x12
      (match slot with
       | some a => .c (BitVec.ofNat 64 a)
       | none => addC (addC (.reg rb) off) 48)).set .x25 (hLoad i d),
    [(kAt rb off 16, hLoad i d)], [.valid (kAt rb off 16) 8]⟩,
    .c (pcOf (p + 4)), .ecall, 4, 4⟩
def copyFH (rb : Reg) (off : Word) (slot : Nat) (p : Nat) : Result :=
  ⟨⟨copyRegs rb off, copyMem rb off slot, copyObl rb off⟩, .c (pcOf (p + 4)), .fuel, 4, 4⟩
def shE (w : Reg) (b : Nat) : E :=
  if b = 9 then .reg w
  else if b < 10 then .bin .sll (.reg w) (.c (BitVec.ofNat 64 (10 - b)))
  else .bin .srl (.reg w) (.c (BitVec.ofNat 64 (b - 10)))
def xJ (w : Reg) (b : Nat) (mreg : Reg) (imm : Word) : Result :=
  let a := .bin .and (shE w b) (.reg mreg)
  ⟨⟨RegFile.init.set .x14 a, [], []⟩,
    .bin .and (.bin .add a (.c imm)) (.c (~~~1#64)),
    .jump, (if b = 9 then 2 else 3), (if b = 9 then 2 else 3)⟩
/-- P0: `srai a4,w,44; andi a4,a4,-1024; jalr`: a set fixed bit 63 makes the target leave the code. -/
def xbfJ (w : Reg) (imm : Word) : Result :=
  let a := .bin .and (.bin .sra (.reg w) (.c 44)) (.c 18446744073709550592)
  ⟨⟨RegFile.init.set .x14 a, [], []⟩,
    .bin .and (.bin .add a (.c imm)) (.c (~~~1#64)), .jump, 3, 3⟩
/-- M0 (A0, P2c): chain 41's exit is the checksum dispatch `slli a4,t4,11; jalr zero,-720(a4)`. -/
def ctabX : Result :=
  ⟨⟨RegFile.init.set .x14 (.bin .sll (.reg .x29) (.c 11)), [], []⟩,
    .bin .and (.bin .add (.bin .sll (.reg .x29) (.c 11)) (.c (-708 : Word))) (.c (~~~1#64)),
    .jump, 2, 2⟩
def retR : Result := ⟨⟨RegFile.init, [], []⟩, .bin .and (.reg .x1) (.c (~~~1#64)), .jump, 1, 1⟩
def rungRB (d : Nat) (slot : Option Nat) (p : Nat) : Result :=
  let n := if slot.isSome then 2 else 1
  ⟨⟨(match slot with
      | some a => RegFile.init.set .x12 (addC (.reg .x4) (BitVec.ofNat 64 a))
      | none => RegFile.init),
    [(⟨some (.reg .x10), 16⟩, .bin (.st .b 1) (.ld (addC (.reg .x10) 16)) (posE d))],
    [.align8 (.reg .x10), .valid ⟨some (.reg .x10), 17⟩ 1]⟩, .c (pcOf (p + n)), .ecall, n, n⟩

def copyMemB (rb : Reg) (off : Word) (slot : Nat) (g : Bool := false) : SymMem :=
  [(⟨some (.reg .x4), BitVec.ofNat 64 (slot + 8)⟩, lAt rb off (gVal g + 8)),
   (⟨some (.reg .x4), BitVec.ofNat 64 slot⟩, lAt rb off (gVal g))]

def copyOblB (rb : Reg) (off : Word) (slot : Nat) (g : Bool := false) : List Oblig :=
  [.valid ⟨some (.reg .x4), BitVec.ofNat 64 (slot + 8)⟩ 8,
   .valid ⟨some (.reg .x4), BitVec.ofNat 64 slot⟩ 8] ++ copyObl rb off g

def copyNB (rb : Reg) (off : Word) (slot : Nat) (tgt : Nat) (g : Bool := false) : Result :=
  ⟨⟨copyRegs rb off g, copyMemB rb off slot g, copyOblB rb off slot g⟩, .c (pcOf tgt), .jump, 5, 5⟩

def headJHB (rb : Reg) (off : Word) (tgt i d : Nat) (slot : Option Nat) (g : Bool := false) : Result :=
  ⟨⟨((RegFile.init.set .x10 (addC (.reg rb) off)).set .x12
      (match slot with
       | some a => addC (.reg .x4) (BitVec.ofNat 64 a)
       | none => addC (addC (.reg rb) off) (gOut g))).set .x25 (hLoad i d),
    [(kAt rb off 16, hLoad i d)], [.valid (kAt rb off 16) 8]⟩,
    .c (pcOf tgt), .jump, 5, 5⟩

def headRHB (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p i : Nat) (g : Bool := false) : Result :=
  let n := if slot.isSome then 5 else 4
  ⟨⟨((RegFile.init.set .x10 (addC (.reg rb) off)).set .x12
      (match slot with
       | some a => addC (.reg .x4) (BitVec.ofNat 64 a)
       | none => addC (addC (.reg rb) off) (gOut g))).set .x25 (hLoad i d),
    [(kAt rb off 16, hLoad i d)], [.valid (kAt rb off 16) 8]⟩,
    .c (pcOf (p + n)), .ecall, n, n⟩

def headRVB (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p i : Nat) (g : Bool := false) : Result :=
  ⟨⟨((RegFile.init.set .x10 (addC (.reg rb) off)).set .x12
      (match slot with
       | some a => addC (.reg .x4) (BitVec.ofNat 64 a)
       | none => addC (addC (.reg rb) off) (gOut g))).set .x25 (hLoad i d),
    [(kAt rb off 16, hLoad i d)], [.valid (kAt rb off 16) 8]⟩,
    .c (pcOf (p + 4)), .ecall, 4, 4⟩

def copyFHB (rb : Reg) (off : Word) (slot : Nat) (p : Nat) (g : Bool := false) : Result :=
  ⟨⟨copyRegs rb off g, copyMemB rb off slot g, copyOblB rb off slot g⟩, .c (pcOf (p + 4)), .fuel, 4, 4⟩

def skipJB (tgt : Nat) : Result :=
  ⟨SymState.init, .c (pcOf tgt), .jump, 1, 1⟩

/-- Pairing stage 1: chain `i`'s block inside a lower chain area (`W9.T3M.chainSlot` on layers 1..3) and its format. -/
def lowerSlot (i : Nat) : Nat :=
  if i = 0 then 2184 else if i % 2 = 1 then 104 * (20 - i / 2) + 16 else 104 * (21 - i / 2) + 40
def lowerG (i : Nat) : Bool := decide (i % 2 = 1)
/-- T1 (tp-merge): chain block offsets relative to `x4` (= chain area + 1464 = the frame base + 944; the L3 head's
`jalr tp` link, 16 below the old loaded base). -/
def offL (i : Nat) : Word := BitVec.ofNat 64 (lowerSlot i) - BitVec.ofNat 64 1464
def slotL (i : Nat) : Nat := if i = 0 then 784 else 800 + 16 * i
/-- C3: hash destination of a chain's last step. Lower chain 0 writes its last hash 16 bytes below its slot, so the
slot receives the HIGH half and the leaf tweak's high word above it stays witness memory. -/
def outL (i : Nat) : Nat := if i = 0 then 768 else slotL i
def hSlot (i d : Nat) : Option Nat := if d = 6 then some (outL i) else none
def triBase (t dB dC : Nat) : Nat := triBaseTab.getD (64 * t + 8 * dB + dC) 0
def partLen (d : Nat) : Nat := if d = 7 then 4 else if d = 6 then 5 else 18 - 2 * d
def pcB (t dB dC : Nat) : Nat := triBase t dB dC + 15
def pcC (t dB dC : Nat) : Nat := pcB t dB dC + partLen dB - (if t=0 ∧ dB=7 then 4 else 0)
def pcX (t dB dC : Nat) : Nat := pcC t dB dC + partLen dC - (if dB=7 ∧ dC=7 then 4 else 0)
def rankFloor (t : Nat) : Nat := if t = 1 ∨ t = 8 then 5 else 3
def lowerImm (t : Nat) : Nat :=
  if t=0 then 1452 else if t=1 then 1864 else if t=2 then 1276 else if t=3 then 1296
  else if t=4 then 1668 else if t=5 then 1824 else if t=6 then 1472 else if t=7 then 2024
  else if t=8 then 2044 else if t=9 then 1844 else if t=10 then 2004 else if t=11 then 1512
  else if t=12 then 1492 else 1316
def entW (t k : Nat) : Nat :=
  (2^62 + (if t=1 ∨ t=8 then 128 else 256)*k + lowerImm t / 4 - 1024) % 2^62
def rungsOK (d0 slot p : Nat) : Bool :=
  (List.range' d0 (7 - d0)).all fun m =>
    rOK (vrun (p + 2 * (m - d0)) 3) (rungRB m (if m = 6 then some slot else none) (p + 2 * (m - d0)))
/-- N7g (R1): chain 0's ladder; no rung sets `x12`. -/
def rungsOKz (d0 p : Nat) : Bool :=
  (List.range' d0 (7 - d0)).all fun m => rOK (vrun (p + 2 * (m - d0)) 3) (rungRB m none (p + 2 * (m - d0)))
def partOK (i d p : Nat) (skip : Bool := false) : Bool :=
  if skip then true else if d = 7 then rOK (vrun p 4) (copyFHB .x4 (offL i) (slotL i) p (lowerG i))
  else rOK (vrun p 8) (headRVB .x4 (offL i) d (if d = 6 then some (slotL i) else none) p i (lowerG i)) &&
    rungsOK (d + 1) (slotL i) (p + 5)
abbrev lowRowInl (t k : Nat) : Bool := ClaudeWCT.WCT9.CanonicalPolicy.lowRowInl t k
def lowInlB (t k : Nat) : Nat := entW t k + partLen (k % 8) - (if k % 8 = 7 ∧ k / 8 % 8 = 7 then 4 else 0)
def lowInlC (t k : Nat) : Nat := lowInlB t k + partLen (k / 8 % 8)
def lowInlX (t k : Nat) : Nat := lowInlC t k + partLen (k / 64) - (if k / 8 % 8 = 7 ∧ k / 64 = 7 then 4 else 0)
def xOKAt (t p : Nat) : Bool :=
  if t = 13 then rOK (vrun p 4) ctabX
  else if t = 5 ∨ t = 12 then rOK (vrun p 4)
    (xbfJ (if t + 1 < 7 then .x16 else .x17) (BitVec.ofNat 64 (lowerImm (t+1))))
  else rOK (vrun p 5)
    (xJ (if t + 1 < 7 then .x16 else .x17) (9 * ((t + 1) % 7)) (if t = 0 ∨ t = 7 then .x27 else .x9)
      (BitVec.ofNat 64 (lowerImm (t+1))))
def xOK (t dB dC : Nat) : Bool := xOKAt t (pcX t dB dC)
def liveTriBlock (t dB dC : Nat) : Bool :=
  (List.range 8).any fun dA => decide (rankFloor t ≤ dA + 8 * dB + 64 * dC) && !lowRowInl t (dA + 8 * dB + 64 * dC)
def entCheck (t k : Nat) : Bool :=
  if k < rankFloor t then true
  else if lowRowInl t k then
    partOK (3 * t) (k % 8) (entW t k) false &&
    partOK (3 * t + 1) (k / 8 % 8) (lowInlB t k) (decide (k % 8 = 7 ∧ k / 8 % 8 = 7)) &&
    partOK (3 * t + 2) (k / 64) (lowInlC t k) (decide (k / 8 % 8 = 7 ∧ k / 64 = 7)) &&
    xOKAt t (lowInlX t k)
  else if k % 8 = 7 then
    if t = 0 then rOK (vrun (entW t k) 1) (skipJB (pcB t (k / 8 % 8) (k / 64)))
    else rOK (vrun (entW t k) 7) (copyNB .x4 (offL (3 * t)) (slotL (3 * t))
      (pcB t (k / 8 % 8) (k / 64) + (if k / 8 % 8 = 7 then 4 else 0)) (lowerG (3 * t)))
  else rOK (vrun (entW t k) 7) (headJHB .x4 (offL (3 * t))
      (triBase t (k / 8 % 8) (k / 64) + 2 * (k % 8) + (if t = 0 then 1 else 0) + rLen (3 * t) (k % 8)) (3 * t) (k % 8) (hSlot (3 * t) (k % 8))
      (lowerG (3 * t))) &&
    rOK (vrun (triBase t (k / 8 % 8) (k / 64) + 2 * (k % 8) + (if t = 0 then 1 else 0) + rLen (3 * t) (k % 8)) 1)
      (ecallR (triBase t (k / 8 % 8) (k / 64) + 2 * (k % 8) + (if t = 0 then 1 else 0) + rLen (3 * t) (k % 8)))
/-- M0 (A0, landing fix) + Stage 2B live-block guard for inlined lower rows. -/
def blkCheck (t dB dC : Nat) : Bool :=
  if !liveTriBlock t dB dC then true else
  (if t = 0 then rungsOKz 1 (triBase t dB dC + 3) else rungsOK 1 (outL (3 * t)) (triBase t dB dC + 2)) &&
    partOK (3 * t + 1) dB (pcB t dB dC) (decide (t=0 ∧ dB=7)) &&
    partOK (3 * t + 2) dC (pcC t dB dC) (decide (dB=7 ∧ dC=7)) && xOK t dB dC
def triCheck (t lo n : Nat) : Bool :=
  ((List.range' lo n).all fun k => entCheck t k) &&
    ((List.range' (lo / 8) (n / 8)).all fun q => blkCheck t (q / 8) (q % 8))
def ckCheck : Bool :=
  (List.range 8).all fun c => partOK 42 c (ckSlot c)

end SigGolfCandidate.T3M
end
-- ==== merged from W9Machine_WctPackedRuns ====
section

set_option autoImplicit false
namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64
/-- Z6 option F / V6: `t6` (x31) holds the leaf word `ftsBiasN ..` (+ 4), 2044 below the chain translation, so the
chain word (other than chain 0 step 3, which uses `t6` directly) is `t6 + 256 chain + digit + 508`. -/
def packedHeader (chain digit : Nat) : E :=
  addC (.reg .x31) (BitVec.ofNat 64 (256 * chain + digit) - BitVec.ofNat 64 18446744073709551108)
def packedPos (digit : Nat) : E :=
  if digit = 1 then .reg .x9 else if digit = 2 then .reg .x13 else if digit = 3 then .reg .x19 else .c 0
def headRHRel (rb : Reg) (off dst : Word) (p chain digit : Nat) : Result :=
  ⟨⟨((RegFile.init.set .x10 (addC (.reg rb) off)).set .x12 (addC (.reg rb) dst)).set
      .x25 (packedHeader chain digit),
    [(kAt rb off 16, packedHeader chain digit)], [.valid (kAt rb off 16) 8]⟩,
    .c (pcOf (p + 4)), .ecall, 4, 4⟩
def rungRRel (rb : Reg) (digit : Nat) (dst : Option Word) (p : Nat) : Result :=
  let n := if dst.isSome then 2 else 1
  ⟨⟨(match dst with
      | some off => RegFile.init.set .x12 (addC (.reg rb) off)
      | none => RegFile.init),
    [(⟨some (.reg .x10), 16⟩, .bin (.st .b 0) (.ld (addC (.reg .x10) 16)) (packedPos digit))],
    [.align8 (.reg .x10), .valid ⟨some (.reg .x10), 16⟩ 1]⟩,
    .c (pcOf (p + n)), .ecall, n, n⟩
/-- C53 (index order): a one-step head that reuses `a2` (set by the previous chain's head to this chain's end
slot): `addi a0; addi s9; sd s9,16(a0); ecall`. -/
def headKRel (rb : Reg) (off : Word) (p chain digit : Nat) : Result :=
  ⟨⟨(RegFile.init.set .x10 (addC (.reg rb) off)).set .x25 (packedHeader chain digit),
    [(kAt rb off 16, packedHeader chain digit)], [.valid (kAt rb off 16) 8]⟩,
    .c (pcOf (p + 3)), .ecall, 3, 3⟩
/-- V6: one-step chain-0 head writing `t6` (`V3.leafLow = V3.chainLow .. 0 3`) directly:
`addi a0; addi a2; sd t6,16(a0); ecall`. -/
def headLRel (rb : Reg) (off dst : Word) (p : Nat) : Result :=
  ⟨⟨(RegFile.init.set .x10 (addC (.reg rb) off)).set .x12 (addC (.reg rb) dst),
    [(kAt rb off 16, .reg .x31)], [.valid (kAt rb off 16) 8]⟩,
    .c (pcOf (p + 3)), .ecall, 3, 3⟩
/-- V6: final rung of multi-step chain 0 writing `t6` (`V3.leafLow = V3.chainLow .. 0 3`) directly:
`sd t6,16(a0); ecall`. -/
def rungLRel (p : Nat) : Result :=
  ⟨⟨RegFile.init,
    [(⟨some (.reg .x10), 16⟩, .reg .x31)], [.valid ⟨some (.reg .x10), 16⟩ 8]⟩,
    .c (pcOf (p + 1)), .ecall, 1, 1⟩
def copyFHRel (rb : Reg) (off dst : Word) (p : Nat) : Result :=
  ⟨⟨copyRegs rb off,
    [(kAt rb dst 8, lAt rb off 56), (kAt rb dst 0, lAt rb off 48)],
    [.valid (kAt rb dst 8) 8, .valid (kAt rb dst 0) 8,
      .valid (kAt rb off 56) 8, .valid (kAt rb off 48) 8]⟩,
    .c (pcOf (p + 4)), .fuel, 4, 4⟩
end W9Machine
end
-- ==== merged from T3M_Verify_PackedHeader ====
section

namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
/-- C47 (A5): the honest step codes of steps `< 8` are step codes `< 8`. -/
theorem lowerStepCode_lt8 {m : Nat} (hm : m < 8) : T3.lowerStepCode m < 8 := by
  unfold T3.lowerStepCode; split_ifs <;> omega
/-- L-hyper A′: the label's routed field (reduced to the layer's width) above the layer's marker (formerly layer byte
and type byte 193). C47 (B): the marker is `hyperMark lay / 2 ^ 16` (layer 3: the run of ones `2 ^ 48 - 2 ^ 31`). -/
def packedHi (lay : Layer) (tree leaf : Nat) : Nat :=
  (tree * 2 ^ height lay + leaf) % 2 ^ T3.hyperW lay.val + T3.hyperMark lay.val / 2 ^ 16
def packedPrefix (lay : Layer) (tree leaf : Nat) : Nat := 128 + 2 ^ 16 * packedHi lay tree leaf
theorem packedHi_lt (lay : Layer) (tree leaf : Nat) : packedHi lay tree leaf < 2 ^ 48 := by
  have hr := Nat.mod_lt (tree * 2 ^ height lay + leaf) (Nat.two_pow_pos (T3.hyperW lay.val))
  unfold packedHi
  by_cases h3 : lay.val = 3
  · rw [h3, T3.hyperW_three] at hr
    rw [h3, T3.hyperW_three, T3.hyperMark_three]
    omega
  · have hw : 2 ^ T3.hyperW lay.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (T3.hyperW_le _)
    rw [T3.hyperMark_of_ne h3, Nat.pow_add, Nat.mul_div_cancel _ (by norm_num)]
    omega
/-- C47 (B): in the verifier's range the packed label is the routed field above the layer's marker. -/
theorem packedHi_eq (lay : Layer) (tree leaf : Nat) (hr : tree * 2 ^ height lay + leaf < 2 ^ T3.hyperW lay.val) :
    2 ^ 16 * packedHi lay tree leaf = (tree * 2 ^ height lay + leaf) * 2 ^ 16 + T3.hyperMark lay.val := by
  have hm := T3.hyperMark_mod lay.val
  unfold packedHi
  rw [Nat.mod_eq_of_lt hr]
  omega
theorem packedWord_lt (lay : Layer) (tree leaf i m : Nat) (hi : i < 128) (hm : m < 256) :
    i + 256 * m + packedPrefix lay tree leaf < 2 ^ 64 := by
  have hh := packedHi_lt lay tree leaf
  unfold packedPrefix
  omega
theorem extract64_of_eq (x : BitVec 128) (n : Nat) (h : x = BitVec.ofNat 128 n) :
    x.extractLsb' 0 64 = BitVec.ofNat 64 n := by
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.pow_zero, Nat.div_one]
  exact Nat.mod_mod_of_dvd _ (by norm_num)
theorem chainHeader_low_bounded (lay : Layer) (tree leaf i m : Nat) (hi : i < 64) (hm : m < 8)
    (ht : tree < 2 ^ (T3.hyperW lay.val - height lay)) (hl : leaf < 2 ^ height lay) :
    (chainHeader lay tree leaf i m).extractLsb' 0 64 =
      BitVec.ofNat 64 (i + 256 * T3.lowerStepCode m + packedPrefix lay tree leaf) := by
  have hr : tree * 2 ^ height lay + leaf < 2 ^ T3.hyperW lay.val := by
    fin_cases lay <;> norm_num [height, T3.hyperW] at ht hl ⊢ <;> omega
  have hw : 2 ^ T3.hyperW lay.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (T3.hyperW_le _)
  have hlf : leaf < 4096 := by fin_cases lay <;> simp [height] at hl ⊢ <;> omega
  have htr : tree < 2 ^ 31 := by
    have : tree ≤ tree * 2 ^ height lay := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hc := lowerStepCode_lt8 hm
  have hp := packedHi_eq lay tree leaf hr
  apply BitVec.eq_of_toNat_eq
  rw [chainHeader_low]
  unfold chainHeaderFlaggedLow
  rw [chainHeaderSpill_zero tree leaf i m htr hlf hi hm, if_pos rfl, Nat.zero_mul, Nat.add_zero,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (chainHeaderLow lay tree leaf i m).isLt,
    hyperWord_chainHeaderLow lay tree leaf i m hl hr, BitVec.toNat_add, hyperWord_toNat_honest lay.isLt hr,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm]
  unfold packedPrefix
  omega
theorem wordsOf_chainInputP (lay : Layer) (tree leaf i step : Nat) (p0 p1 : Digest)
    (headerPad : Word) (v : Digest) :
    wordsOf (chainInputP lay tree leaf i step p0 p1 headerPad v) =
      [p0.extractLsb' 0 64, p0.extractLsb' 64 64,
        (chainHeader lay tree leaf i step).extractLsb' 0 64, headerPad,
        p1.extractLsb' 0 64, p1.extractLsb' 64 64, v.extractLsb' 0 64, v.extractLsb' 64 64] := by
  unfold chainInputP
  rw [wordsOf_append _ _ (by simp [SphincsSecurity.bytesLE_length]),
    wordsOf_append _ _ (by simp [SphincsSecurity.bytesLE_length]),
    wordsOf_append _ _ (by simp [SphincsSecurity.bytesLE_length]),
    wordsOf_bytesLE16, wordsOf_bytesLE16, wordsOf_bytesLE16, wordsOf_bytesLE16]
  have hlo : (chainHeaderP lay tree leaf i step headerPad).extractLsb' 0 64 =
      (chainHeader lay tree leaf i step).extractLsb' 0 64 := BitVec.extractLsb'_append_eq_right
  have hhi : (chainHeaderP lay tree leaf i step headerPad).extractLsb' 64 64 = headerPad :=
    BitVec.extractLsb'_append_eq_left
  rw [hlo, hhi]
  rfl
theorem chainInputP_length (lay : Layer) (tree leaf i step : Nat) (p0 p1 : Digest)
    (headerPad : Word) (v : Digest) :
    (chainInputP lay tree leaf i step p0 p1 headerPad v).length = 64 * (0 + 1) := by
  simp only [chainInputP, List.length_append, SphincsSecurity.bytesLE_length]
end SigGolfCandidate.T3M
end
-- ==== merged from T3M_Verify_Words ====
section

namespace SigGolfCandidate.T3M.Verify
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3 (header pad64 zero16 Digest HashOutput HashInput Layer)
open SphincsSecurity (bytesLE bytesLE_length)
abbrev dlo (d : BitVec 128) : Word := d.extractLsb' 0 64
abbrev dhi (d : BitVec 128) : Word := d.extractLsb' 64 64
def wword (w : ClaudeWCT.W9.T3M.WBytes) (j : Nat) : Word := w.extractLsb' (64 * j) 64
theorem wword_toNat (w : ClaudeWCT.W9.T3M.WBytes) (j : Nat) : (wword w j).toNat = w.toNat / 2 ^ (64 * j) % 2 ^ 64 := by
  simp only [wword, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
theorem wword_zero (w : ClaudeWCT.W9.T3M.WBytes) (j : Nat) (h : 2905 ≤ j) : wword w j = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [wword_toNat]
  have hw : w.toNat < 2 ^ (64 * j) :=
    lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide +kernel) (by omega))
  rw [Nat.div_eq_of_lt hw]; rfl
theorem wdig_lo (w : ClaudeWCT.W9.T3M.WBytes) (j : Nat) : dlo (ClaudeWCT.W9.T3M.wdig w (8 * j)) = wword w j := by
  apply BitVec.eq_of_toNat_eq
  simp only [ClaudeWCT.W9.T3M.wdig, wword, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  rw [show 8 * (8 * j) = 64 * j by ring, Nat.mod_mod_of_dvd _ (by norm_num)]
theorem wdig_hi (w : ClaudeWCT.W9.T3M.WBytes) (j : Nat) : dhi (ClaudeWCT.W9.T3M.wdig w (8 * j)) = wword w (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ClaudeWCT.W9.T3M.wdig, wword, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * (8 * j) + 64 = 64 * (j + 1) by ring, Nat.mod_mod]
theorem wdig_words (w : ClaudeWCT.W9.T3M.WBytes) (j : Nat) :
    wordsOf (bytesLE 16 (ClaudeWCT.W9.T3M.wdig w (8 * j))) = [wword w j, wword w (j + 1)] := by
  rw [wordsOf_bytesLE16, ← wdig_lo, ← wdig_hi]
def blk4 (a b c d : BitVec 128) : List UInt8 := bytesLE 16 a ++ bytesLE 16 b ++ bytesLE 16 c ++ bytesLE 16 d
theorem blk4_length (a b c d : BitVec 128) : (blk4 a b c d).length = 64 := by
  simp only [blk4, List.length_append, bytesLE_length]
theorem pad64_blk4 (a b c d : BitVec 128) : pad64 (blk4 a b c d) = blk4 a b c d :=
  pad64_of_aligned _ (by rw [blk4_length])
theorem wordsOf_blk4 (a b c d : BitVec 128) :
    wordsOf (blk4 a b c d) = [dlo a, dhi a, dlo b, dhi b, dlo c, dhi c, dlo d, dhi d] := by
  unfold blk4
  rw [wordsOf_append _ _ (by simp only [List.length_append, bytesLE_length]),
    wordsOf_append _ _ (by simp only [List.length_append, bytesLE_length]),
    wordsOf_append _ _ (by simp only [bytesLE_length]),
    wordsOf_bytesLE16, wordsOf_bytesLE16, wordsOf_bytesLE16, wordsOf_bytesLE16]
  rfl
theorem aligned_blk4 (a b c d : BitVec 128) : Aligned (blk4 a b c d) := by
  rw [Aligned, blk4_length]; omega
theorem blocks_blk4 (a b c d : BitVec 128) : (toQ (pad64 (blk4 a b c d))).blocks = 1 := by
  rw [pad64_blk4, blocks_toQ (aligned_blk4 a b c d), blk4_length]
theorem bytesLE16_zero : bytesLE 16 (0 : BitVec 128) = zero16 := by decide +kernel
theorem dlo_append (hi lo : BitVec 64) : dlo (hi ++ lo) = lo := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_zero,
    ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
  have := lo.isLt
  omega
theorem dhi_append (hi lo : BitVec 64) : dhi (hi ++ lo) = hi := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := lo.isLt; have := hi.isLt
  rw [Nat.mul_comm, Nat.mul_add_div (by decide +kernel), Nat.div_eq_of_lt lo.isLt, Nat.add_zero, Nat.mod_eq_of_lt hi.isLt]
def encD (d : BitVec 128) : BitVec 128 := dhi d ++ (1 - dlo d)
/-- Decoding (E3/kFin): the same map; it is an involution. -/
def decD (d : BitVec 128) : BitVec 128 := dhi d ++ (1 - dlo d)
theorem dlo_encD (d : BitVec 128) : dlo (encD d) = 1 - dlo d := dlo_append _ _
theorem dhi_encD (d : BitVec 128) : dhi (encD d) = dhi d := dhi_append _ _
theorem dlo_decD (d : BitVec 128) : dlo (decD d) = 1 - dlo d := dlo_append _ _
theorem dhi_decD (d : BitVec 128) : dhi (decD d) = dhi d := dhi_append _ _
theorem dhi_append_dlo (d : BitVec 128) : dhi d ++ dlo d = d := by
  apply BitVec.eq_of_toNat_eq
  have h := d.isLt
  simp only [dhi, dlo, BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
  omega
theorem decD_encD (d : BitVec 128) : decD (encD d) = d := by
  unfold decD
  rw [dlo_encD, dhi_encD, show (1 : Word) - (1 - dlo d) = dlo d by bv_omega, dhi_append_dlo]
theorem encD_decD (d : BitVec 128) : encD (decD d) = d := by
  unfold encD
  rw [dlo_decD, dhi_decD, show (1 : Word) - (1 - dlo d) = dlo d by bv_omega, dhi_append_dlo]
-- END D
theorem wordsOf_append64 (hi lo : BitVec 64) : wordsOf (bytesLE 16 (hi ++ lo)) = [lo, hi] := by
  rw [wordsOf_bytesLE16]; exact congrArg₂ (fun x y => [x, y]) (dlo_append hi lo) (dhi_append hi lo)
theorem wordsOf_rowTweak (lay : Layer) (tree leaf : Nat) :
    wordsOf (bytesLE 16 (T3.rowTweak lay tree leaf)) =
      [T3.hyperWord lay.val (tree * 2 ^ T3.height lay + leaf), 1] :=
  wordsOf_append64 _ _
theorem wordsOf_leafTweak (lay : Layer) (tree leaf : Nat) :
    wordsOf (bytesLE 16 (T3.leafTweak lay tree leaf)) =
      [T3.hyperWord lay.val (tree * 2 ^ T3.height lay + leaf), 0] :=
  wordsOf_append64 _ _
theorem ftsLeafP_eq (index coord leaf : Nat) (pad0 secret pad1 : Digest) :
    T3M.ftsLeafP index coord leaf pad0 secret pad1 =
      T3.shortHash (blk4 pad0 (header 9 coord index 0 leaf) secret pad1) := rfl
theorem nodeHashP_eq (tag lay tree heap : Nat) (left pad right : Digest) :
    T3M.nodeHashP tag lay tree heap left pad right =
      T3.projHash (T3.nodeHalfHigh tag lay heap) (blk4 left (T3.nodeTweak tag lay tree heap) pad right) := rfl
theorem nodeHash_eq (tag lay tree heap : Nat) (left right : Digest) :
    T3.nodeHash tag lay tree heap left right =
      T3.projHash (T3.nodeHalfHigh tag lay heap) (blk4 left (T3.nodeTweak tag lay tree heap) 0 right) := by
  unfold T3.nodeHash blk4
  rw [bytesLE16_zero]
theorem ftsLeaf_eq (index coord leaf : Nat) (secret : Digest) :
    T3.ftsLeaf index coord leaf secret = T3.shortHash (blk4 0 (header 9 coord index 0 leaf) secret 0) := by
  unfold T3.ftsLeaf blk4
  rw [bytesLE16_zero]
theorem chainInputP_eq (lay : Layer) (tree leaf i step : Nat) (pad0 pad1 : Digest)
    (headerPad : Word) (value : Digest) :
    T3M.chainInputP lay tree leaf i step pad0 pad1 headerPad value =
      blk4 pad0 (T3M.chainHeaderP lay tree leaf i step headerPad) pad1 value := rfl
theorem digestInput_length (rho : Digest) (m : T3.Message) (c : BitVec 32) :
    (T3.digestInput rho m c).length = 64 := by
  simp only [T3.digestInput, List.length_append, bytesLE_length]
theorem digestHeader_lo (c : BitVec 32) : (T3.digestHeader c).extractLsb' 0 64 = 26240 :=
  dlo_append (0#32 ++ c) 26240#64
theorem digestHeader_hi (c : BitVec 32) : (T3.digestHeader c).extractLsb' 64 64 = BitVec.ofNat 64 c.toNat := by
  have h := dhi_append (0#32 ++ c) 26240#64
  refine h.trans ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_shiftLeft, Nat.zero_or]
  have := c.isLt; omega
theorem wordsOf_digestInput (rho : Digest) (m : T3.Message) (c : BitVec 32) :
    wordsOf (T3.digestInput rho m c) =
      [dlo rho, dhi rho, 26240, BitVec.ofNat 64 c.toNat,
        m.extractLsb' 0 64, m.extractLsb' 64 64, m.extractLsb' 128 64, m.extractLsb' 192 64] := by
  unfold T3.digestInput
  rw [wordsOf_append _ _ (by simp only [List.length_append, bytesLE_length]),
    wordsOf_append _ _ (by simp only [bytesLE_length]), wordsOf_bytesLE16, wordsOf_bytesLE16,
    digestHeader_lo, digestHeader_hi, wordsOf_bytesLE32]
  rfl
theorem pad64_digestInput (rho : Digest) (m : T3.Message) (c : BitVec 32) :
    pad64 (T3.digestInput rho m c) = T3.digestInput rho m c :=
  pad64_of_aligned _ (by rw [digestInput_length])
theorem blocks_digestInput (rho : Digest) (m : T3.Message) (c : BitVec 32) :
    (toQ (pad64 (T3.digestInput rho m c))).blocks = 1 := by
  rw [pad64_digestInput, blocks_toQ (by rw [Aligned, digestInput_length]; omega), digestInput_length]
theorem pad64_encodingInput (lay : Layer) (tree leaf : Nat) (msg : Digest) (c : BitVec 32) :
    pad64 (T3.encodingInput lay tree leaf msg c) =
      T3.encodingInput lay tree leaf msg c ++ List.replicate 28 0 := by
  unfold pad64
  simp only [T3.encodingInput, List.length_append, bytesLE_length]
theorem readLE_bytesLE4_pad (c : BitVec 32) : T3.readLE (bytesLE 4 c ++ List.replicate 4 0) = c.toNat := by
  rw [readLE_append, readLE_bytesLE, readLE_replicate_zero]
  simp
theorem wordsOf_encodingInput (lay : Layer) (tree leaf : Nat) (msg : Digest) (c : BitVec 32) :
    wordsOf (pad64 (T3.encodingInput lay tree leaf msg c)) =
      [dlo msg, dhi msg, T3.hyperWord lay.val (tree * 2 ^ T3.height lay + leaf), 1,
        BitVec.ofNat 64 c.toNat, 0, 0, 0] := by
  rw [pad64_encodingInput]
  unfold T3.encodingInput
  have e : bytesLE 16 msg ++ bytesLE 16 (T3.rowTweak lay tree leaf) ++ bytesLE 4 c ++ List.replicate 28 0 =
      bytesLE 16 msg ++ bytesLE 16 (T3.rowTweak lay tree leaf) ++
        ((bytesLE 4 c ++ List.replicate 4 0) ++ List.replicate 24 0) := by
    simp only [List.append_assoc]
    rfl
  rw [e, wordsOf_append _ _ (by simp only [List.length_append, bytesLE_length]),
    wordsOf_append _ _ (by simp only [bytesLE_length]), wordsOf_rowTweak, wordsOf_bytesLE16,
    wordsOf_append8 _ _ (by simp only [List.length_append, bytesLE_length, List.length_replicate]),
    readLE_bytesLE4_pad, show (24 : Nat) = 8 * 3 by rfl, wordsOf_replicate_zero]
  rfl
theorem blocks_encodingInput (lay : Layer) (tree leaf : Nat) (msg : Digest) (c : BitVec 32) :
    (toQ (pad64 (T3.encodingInput lay tree leaf msg c))).blocks = 1 := by
  have hl : (pad64 (T3.encodingInput lay tree leaf msg c)).length = 64 := by
    rw [pad64_encodingInput]
    simp only [T3.encodingInput, List.length_append, bytesLE_length, List.length_replicate]
  rw [blocks_toQ (by rw [Aligned, hl]; omega), hl]
def forestInput (index : Nat) (roots : List Digest) : HashInput :=
  bytesLE 16 (roots.getD 0 0) ++ bytesLE 16 (header 11 0 index 0 0) ++ (roots.drop 1).flatMap (bytesLE 16)
theorem forestPk_eq (index : Nat) (roots : List Digest) :
    T3.forestPk index roots = T3.shortHash (forestInput index roots) := rfl
theorem sum_map_16 : ∀ l : List Digest, (l.map fun _ => (16 : Nat)).sum = 16 * l.length
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_map_16 l, List.length_cons]; ring
theorem forestInput_length (index : Nat) (roots : List Digest) (h : roots.length = 7) :
    (forestInput index roots).length = 128 := by
  unfold forestInput
  simp only [List.length_append, bytesLE_length, List.length_flatMap]
  rw [sum_map_16, List.length_drop, h]
theorem wordsOf_forestInput (index : Nat) (roots : List Digest) :
    wordsOf (forestInput index roots) =
      [dlo (roots.getD 0 0), dhi (roots.getD 0 0), BitVec.ofNat 64 (hdr0 11 0 index 0),
        BitVec.ofNat 64 (hdr1 index 0)] ++ (roots.drop 1).flatMap (fun d => [dlo d, dhi d]) := by
  unfold forestInput
  rw [wordsOf_append _ _ (by simp only [List.length_append, bytesLE_length]),
    wordsOf_append _ _ (by simp only [bytesLE_length]), wordsOf_bytesLE16, wordsOf_header,
    wordsOf_flatMap16]
  rfl
theorem pad64_forestInput (index : Nat) (roots : List Digest) (h : roots.length = 7) :
    pad64 (forestInput index roots) = forestInput index roots :=
  pad64_of_aligned _ (by rw [forestInput_length index roots h])
theorem blocks_forestInput (index : Nat) (roots : List Digest) (h : roots.length = 7) :
    (toQ (pad64 (forestInput index roots))).blocks = 2 := by
  rw [pad64_forestInput index roots h,
    blocks_toQ (by rw [Aligned, forestInput_length index roots h]; omega), forestInput_length index roots h]
theorem wordsOf_pad64 (l : HashInput) (h : l.length % 8 = 0) :
    wordsOf (pad64 l) = wordsOf l ++ List.replicate ((64 - l.length % 64) % 64 / 8) 0 := by
  unfold pad64
  rw [wordsOf_append _ _ h]
  congr 1
  have : (64 - l.length % 64) % 64 = 8 * ((64 - l.length % 64) % 64 / 8) := by omega
  rw [this, wordsOf_replicate_zero]
  congr 1
  omega
theorem readWords_ofNat (t : MachineState) (a : Nat) : ∀ m, a + 8 * m < 2 ^ 64 →
    t.readWords (BitVec.ofNat 64 a) m =
      (List.range m).map fun j => t.getMem (BitVec.ofNat 64 (a + 8 * j)) := by
  intro m
  induction m generalizing a with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    rw [MachineState.readWords_succ, ofNat_add8, ih (a + 8) (by omega), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp]
    congr 2; omega
theorem readWords_eight (t : MachineState) (A : Nat) (hA : A + 64 < 2 ^ 64) :
    t.readWords (BitVec.ofNat 64 A) 8 =
      [t.getMem (BitVec.ofNat 64 A), t.getMem (BitVec.ofNat 64 (A + 8)),
        t.getMem (BitVec.ofNat 64 (A + 16)), t.getMem (BitVec.ofNat 64 (A + 24)),
        t.getMem (BitVec.ofNat 64 (A + 32)), t.getMem (BitVec.ofNat 64 (A + 40)),
        t.getMem (BitVec.ofNat 64 (A + 48)), t.getMem (BitVec.ofNat 64 (A + 56))] := by
  rw [readWords_ofNat t A 8 (by omega)]
  rfl
theorem hashInput_words8 (t : MachineState) (l : List UInt8) (A : Nat) (hl : l.length = 64)
    (h10 : t.getReg .x10 = BitVec.ofNat 64 A) (hA : A % 8 = 0) (hA' : A + 64 < 2 ^ 64)
    (h11 : t.getReg .x11 = BitVec.ofNat 64 64)
    (hw : [t.getMem (BitVec.ofNat 64 A), t.getMem (BitVec.ofNat 64 (A + 8)),
        t.getMem (BitVec.ofNat 64 (A + 16)), t.getMem (BitVec.ofNat 64 (A + 24)),
        t.getMem (BitVec.ofNat 64 (A + 32)), t.getMem (BitVec.ofNat 64 (A + 40)),
        t.getMem (BitVec.ofNat 64 (A + 48)), t.getMem (BitVec.ofNat 64 (A + 56))] = wordsOf l) :
    hashInput t = toQ l :=
  hashInput_toQ t l 0 A hl h10 hA (by omega) h11 (by norm_num) (by rw [readWords_eight t A hA']; exact hw)
end SigGolfCandidate.T3M.Verify
end
-- ==== merged from T3M_Verify_Mem ====
section

set_option linter.unusedSimpArgs false
namespace SigGolfCandidate.T3M.Verify
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3 (Digest)
/-- Witness stack (charge 85): the witness starts at absolute 4256 (W 22012, ending at 26012 next to the
message). -/
def WIT : Nat := 0x10A0
def WSZ : Nat := 22012
/-- Byte bound of the 2752 loaded witness words; the last word is the 4-byte digest counter
zero-padded by the loader, since the witness itself is `WSZ = 22012` bytes. -/
def WX : Nat := 22016
def WLO : Nat := WIT + 48
theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro h; rw [h]
theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => h ((ofNat_eq_iff ha hb).mp h')
theorem ofNat_toNat_lt (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem getMem_setMem (s : MachineState) (a v A : Word) :
    (s.setMem a v).getMem A = if A = a then v else s.getMem A := by
  simp [MachineState.setMem, MachineState.getMem]
theorem writeHash_getMem (s : MachineState) (ans : BitVec 256) (A : Word) :
    (writeHash s ans).getMem A =
      if A = s.getReg .x12 + 8 + 8 + 8 then ans.extractLsb' 192 64
      else if A = s.getReg .x12 + 8 + 8 then ans.extractLsb' 128 64
      else if A = s.getReg .x12 + 8 then ans.extractLsb' 64 64
      else if A = s.getReg .x12 then ans.extractLsb' 0 64
      else s.getMem A := by
  simp only [writeHash, MachineState.writeWords]
  show ((((s.setMem _ _).setMem _ _).setMem _ _).setMem _ _).getMem A = _
  simp only [getMem_setMem]
theorem writeHash_getMem_ofNat (s : MachineState) (ans : BitVec 256) (d A : Nat)
    (hd : s.getReg .x12 = BitVec.ofNat 64 d) (hA : A < 2 ^ 64) (hd' : d + 24 < 2 ^ 64) :
    (writeHash s ans).getMem (BitVec.ofNat 64 A) =
      if A = d + 24 then ans.extractLsb' 192 64
      else if A = d + 16 then ans.extractLsb' 128 64
      else if A = d + 8 then ans.extractLsb' 64 64
      else if A = d then ans.extractLsb' 0 64
      else s.getMem (BitVec.ofNat 64 A) := by
  rw [writeHash_getMem, hd]
  simp only [show (8 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat,
    ofNat_eq_iff hA (by omega : d + 8 + 8 + 8 < 2 ^ 64), ofNat_eq_iff hA (by omega : d + 8 + 8 < 2 ^ 64),
    ofNat_eq_iff hA (by omega : d + 8 < 2 ^ 64), ofNat_eq_iff hA (by omega : d < 2 ^ 64)]
theorem writeWords_regs : ∀ (ws : List Word) (s : MachineState) (base : Word),
    (s.writeWords base ws).regs = s.regs ∧ (s.writeWords base ws).pc = s.pc
  | [], _, _ => ⟨rfl, rfl⟩
  | w :: ws, s, base => by
    simp only [MachineState.writeWords]
    obtain ⟨h1, h2⟩ := writeWords_regs ws (s.setMem base w) (base + 8)
    exact ⟨h1.trans rfl, h2.trans rfl⟩
theorem writeHash_getReg (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r := getReg_writeHash s ans r
theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4 := pc_writeHash s ans
theorem writeHash_frame (t : MachineState) (ans : BitVec 256) (d A : Nat)
    (hd : t.getReg .x12 = BitVec.ofNat 64 d) (hA : A < 2 ^ 64) (hd' : d + 24 < 2 ^ 64)
    (h : A + 8 ≤ d ∨ d + 32 ≤ A) :
    (writeHash t ans).getMem (BitVec.ofNat 64 A) = t.getMem (BitVec.ofNat 64 A) := by
  rw [writeHash_getMem_ofNat t ans d A hd hA hd', if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]
theorem writeHash_at0 (t : MachineState) (ans : BitVec 256) (d : Nat)
    (hd : t.getReg .x12 = BitVec.ofNat 64 d) (hd' : d + 24 < 2 ^ 64) :
    (writeHash t ans).getMem (BitVec.ofNat 64 d) = ans.extractLsb' 0 64 := by
  rw [writeHash_getMem_ofNat t ans d d hd (by omega) hd', if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]
theorem writeHash_at8 (t : MachineState) (ans : BitVec 256) (d : Nat)
    (hd : t.getReg .x12 = BitVec.ofNat 64 d) (hd' : d + 24 < 2 ^ 64) :
    (writeHash t ans).getMem (BitVec.ofNat 64 (d + 8)) = ans.extractLsb' 64 64 := by
  rw [writeHash_getMem_ofNat t ans d _ hd (by omega) hd', if_neg (by omega), if_neg (by omega),
    if_pos rfl]
theorem writeHash_at16 (t : MachineState) (ans : BitVec 256) (d : Nat)
    (hd : t.getReg .x12 = BitVec.ofNat 64 d) (hd' : d + 24 < 2 ^ 64) :
    (writeHash t ans).getMem (BitVec.ofNat 64 (d + 16)) = ans.extractLsb' 128 64 := by
  rw [writeHash_getMem_ofNat t ans d _ hd (by omega) hd', if_neg (by omega), if_pos rfl]
theorem writeHash_at24 (t : MachineState) (ans : BitVec 256) (d : Nat)
    (hd : t.getReg .x12 = BitVec.ofNat 64 d) (hd' : d + 24 < 2 ^ 64) :
    (writeHash t ans).getMem (BitVec.ofNat 64 (d + 24)) = ans.extractLsb' 192 64 := by
  rw [writeHash_getMem_ofNat t ans d _ hd (by omega) hd', if_pos rfl]
theorem writeHash_lo (t : MachineState) (ans : BitVec 256) (d : Nat)
    (hd : t.getReg .x12 = BitVec.ofNat 64 d) (hd' : d + 32 < 2 ^ 64) :
    (writeHash t ans).getMem (BitVec.ofNat 64 d) = dlo (ans.extractLsb' 0 128) ∧
      (writeHash t ans).getMem (BitVec.ofNat 64 (d + 8)) = dhi (ans.extractLsb' 0 128) :=
  DigAt.writeHash_lo t ans d hd hd'
theorem land_split (n M w s : Nat) (hws : w ≤ s) :
    n &&& (2 ^ s * M + (2 ^ w - 1)) = 2 ^ s * ((n / 2 ^ s) &&& M) + n % 2 ^ w := by
  have hw : 2 ^ w - 1 < 2 ^ s := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide +kernel) hws
    have : 0 < 2 ^ w := Nat.two_pow_pos _
    omega
  have hm : n % 2 ^ w < 2 ^ s := lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide +kernel) hws)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, Nat.testBit_two_pow_mul_add _ hw, Nat.testBit_two_pow_mul_add _ hm]
  split
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
    cases n.testBit j <;> simp
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
theorem replaceWord32_0_toNat (w : BitVec 64) (v : BitVec 32) :
    (replaceWord32 w 0 v).toNat = w.toNat / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 + v.toNat := by
  unfold replaceWord32
  have hm : (~~~(0xFFFFFFFF#64 <<< (0 * 32)) : BitVec 64) =
      BitVec.ofNat 64 (2 ^ 32 * (2 ^ 32 - 1) + (2 ^ 0 - 1)) := by decide +kernel
  rw [hm, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft]
  simp only [BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.zero_mul,
    Nat.shiftLeft_zero]
  have hv := v.isLt
  have hw := w.isLt
  rw [Nat.mod_eq_of_lt (show v.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ 32 * (2 ^ 32 - 1) + (2 ^ 0 - 1) < 2 ^ 64 by norm_num),
    land_split _ _ 0 32 (by decide +kernel), Nat.and_two_pow_sub_one_eq_mod, Nat.pow_zero, Nat.mod_one, Nat.add_zero,
    ← Nat.two_pow_add_eq_or_of_lt hv]
  ring
theorem merge_w0_toNat (w v : BitVec 64) :
    (StoreKind.merge .w w 0 v).toNat = w.toNat / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 + v.toNat % 2 ^ 32 := by
  simp only [StoreKind.merge, show (0 : Nat) / 4 = 0 from rfl]
  rw [replaceWord32_0_toNat]
  simp [BitVec.toNat_setWidth]
theorem merge_w0_high (w v : BitVec 64) :
    (StoreKind.merge .w w 0 v).toNat / 2 ^ 32 = w.toNat / 2 ^ 32 % 2 ^ 32 := by
  rw [merge_w0_toNat]; omega
def baseK : List (Reg × Word) := [(.x5, 0), (.x8, 0xFFF)]
def pSlots : List Nat := [512,520,536]
def CTRW : Nat := 0x120
def PkOK (pk : Digest) (s : MachineState) : Prop :=
  s.getMem 0xA0 = dlo pk ∧ s.getMem 0xA8 = dhi pk
def PZero (s : MachineState) : Prop := ∀ a ∈ pSlots, s.getMem (BitVec.ofNat 64 a) = 0
def PHalf (s : MachineState) : Prop := (s.getMem (BitVec.ofNat 64 CTRW)).toNat / 2 ^ 32 = 0
def WitHdr (w : ClaudeWCT.W9.T3M.WBytes) (s : MachineState) : Prop :=
  ∀ j, 4 ≤ j → j < 6 → s.getMem (BitVec.ofNat 64 (WIT + 8 * j)) = wword w j
def dataWords : List Nat :=
  [2 ^ 40, 17311559823019733055, 8198552921648689607, 0x30401, 0x7fc01, 2256, 11736, 0xa01, 0x901, 7072, 15264, 0]
def TOPLOAD : Nat := 0xffbf68
def TOPBASE : Nat := 0xffc000
def TOPB9 : Nat := 0xffbf10
def topWords : List Nat :=
  [17311559823019733055, 8198552921648689607, 0x30401, 0x7fc01, 2 ^ 31]
def DATA : Nat := 16777120
def TAB : Nat := 16709632
def HDATA : Nat := 0xffbf90
def headerBank (lay koff : Nat) : Nat := TOPBASE + 4096 * lay + 64 * koff
/-- Verify data words `hdrAddr lay`. L-hyper A′: the L3 word (`TOPLOAD + 32`) is the L3 marker `2^31` that the head ORs
into the routed register; the other three are no longer read. -/
def hyperBase (lay : Nat) : Nat := if lay = 3 then 2 ^ 31 else 0x201 + lay * 2 ^ 48 + 193 * 2 ^ 56
def hdrAddr (lay : Nat) : Nat := TOPBASE - 120 + 8 * ((lay + 1) % 4)
structure DataOK (s : MachineState) : Prop where
  mask : s.getMem (BitVec.ofNat 64 (TOPBASE - 8)) = 520192#64
  header : ∀ lay, lay < 4 →
    s.getMem (BitVec.ofNat 64 (hdrAddr lay)) = BitVec.ofNat 64 (hyperBase lay)
  buffer3 : s.getMem (BitVec.ofNat 64 (TOPB9 + 56)) = 22288#64
  /-- Campaign T51: the r6 field mask 0xFF00 (verify data word 16), read by the g0 bodies' `ld t4,-288(s1)`. -/
  mask6 : s.getMem (BitVec.ofNat 64 (TOPB9 - 288)) = 522240#64
theorem DataOK.prefix {s : MachineState} (h : DataOK s) (lay : Nat) (hl : lay < 4) :
    s.getMem (BitVec.ofNat 64 (hdrAddr lay)) = BitVec.ofNat 64 (hyperBase lay) :=
  h.header lay hl
theorem hdrAddr_bounds (lay : Nat) : TOPBASE - 120 ≤ hdrAddr lay ∧ hdrAddr lay + 8 ≤ TOPBASE - 88 := by
  unfold hdrAddr TOPBASE; constructor <;> omega
theorem DataOK.congr_top {s t : MachineState} (h : DataOK s)
    (hm : ∀ A, TOPB9 - 288 ≤ A → A < TOPBASE →
      t.getMem (BitVec.ofNat 64 A) = s.getMem (BitVec.ofNat 64 A)) : DataOK t := by
  have e1 : TOPB9 = 0xffbf10 := rfl
  have e2 : TOPBASE = 0xffc000 := rfl
  constructor
  · rw [hm _ (by omega) (by omega)]
    exact h.mask
  · intro lay hl
    have hb := hdrAddr_bounds lay
    rw [hm _ (by omega) (by omega)]
    exact h.header lay hl
  · rw [hm _ (by omega) (by omega)]
    exact h.buffer3
  · rw [hm _ (by omega) (by omega)]
    exact h.mask6
theorem DataOK.congr {s t : MachineState} (h : DataOK s)
    (hm : ∀ A, TAB ≤ A → A + 8 ≤ 2 ^ 24 →
      t.getMem (BitVec.ofNat 64 A) = s.getMem (BitVec.ofNat 64 A)) : DataOK t := by
  constructor
  · rw [hm _ (by unfold TOPBASE TAB; omega) (by unfold TOPBASE; omega)]
    exact h.mask
  · intro lay hl
    have hb := hdrAddr_bounds lay
    rw [hm _ (by unfold TOPBASE TAB at *; omega) (by unfold TOPBASE at *; omega)]
    exact h.header lay hl
  · rw [hm _ (by unfold TOPB9 TAB; omega) (by unfold TOPB9; omega)]
    exact h.buffer3
  · rw [hm _ (by unfold TOPB9 TAB; omega) (by unfold TOPB9; omega)]
    exact h.mask6
def Glob (gk : List (Reg × Word)) (w : ClaudeWCT.W9.T3M.WBytes) (pk : Digest) (s : MachineState) : Prop :=
  (∀ p ∈ gk, s.getReg p.1 = p.2) ∧ WitHdr w s ∧ PkOK pk s ∧ PZero s ∧ PHalf s ∧ DataOK s
def WitAll (w : ClaudeWCT.W9.T3M.WBytes) (s : MachineState) : Prop :=
  ∀ j, 8 * j < WX → s.getMem (BitVec.ofNat 64 (WIT + 8 * j)) = wword w j
def Orig (w : ClaudeWCT.W9.T3M.WBytes) (P : Nat → Prop) (s : MachineState) : Prop :=
  ∀ j, 8 * j < WX → P (8 * j) → s.getMem (BitVec.ofNat 64 (WIT + 8 * j)) = wword w j
theorem WitAll.orig {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} (h : WitAll w s) (P : Nat → Prop) : Orig w P s :=
  fun j hj _ => h j hj
theorem WitAll.hdr {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} (h : WitAll w s) : WitHdr w s :=
  fun j _ hj => h j (by unfold WX; omega)
theorem Orig.mono {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} {P P' : Nat → Prop} (h : Orig w P s)
    (hP : ∀ o, P' o → P o) : Orig w P' s :=
  fun j h1 h2 => h j h1 (hP _ h2)
theorem Orig.frame {w : ClaudeWCT.W9.T3M.WBytes} {s t : MachineState} {P : Nat → Prop} (h : Orig w P s)
    (hf : ∀ j, 8 * j < WX → P (8 * j) →
      t.getMem (BitVec.ofNat 64 (WIT + 8 * j)) = s.getMem (BitVec.ofNat 64 (WIT + 8 * j))) :
    Orig w P t :=
  fun j h1 h2 => (hf j h1 h2).trans (h j h1 h2)
theorem Orig.word {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} {P : Nat → Prop} (hO : Orig w P s) (off : Nat)
    (h8 : off % 8 = 0) (hoff : off < WX) (hp : P off) :
    s.getMem (BitVec.ofNat 64 (WIT + off)) = wword w (off / 8) := by
  have := hO (off / 8) (by omega) (by rwa [show 8 * (off / 8) = off by omega])
  rwa [show 8 * (off / 8) = off by omega] at this
/-- The high word of a 16-byte witness digest (C2/C3 high-word pads). -/
theorem Orig.hi {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} {P : Nat → Prop} (hO : Orig w P s) (off : Nat)
    (h8 : off % 8 = 0) (hoff : off + 8 < WX) (hp : P (off + 8)) :
    s.getMem (BitVec.ofNat 64 (WIT + off + 8)) = dhi (ClaudeWCT.W9.T3M.wdig w off) := by
  obtain ⟨j, rfl⟩ : ∃ j, off = 8 * j := ⟨off / 8, by omega⟩
  rw [show WIT + 8 * j + 8 = WIT + (8 * j + 8) by ring, hO.word (8 * j + 8) (by omega) hoff hp, wdig_hi]
  congr 1; omega
theorem Orig.dig {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} {P : Nat → Prop} (hO : Orig w P s) (off : Nat)
    (h8 : off % 8 = 0) (hoff : off + 8 < WX) (hp0 : P off) (hp1 : P (off + 8)) :
    s.getMem (BitVec.ofNat 64 (WIT + off)) = dlo (ClaudeWCT.W9.T3M.wdig w off) ∧
      s.getMem (BitVec.ofNat 64 (WIT + off + 8)) = dhi (ClaudeWCT.W9.T3M.wdig w off) := by
  obtain ⟨j, rfl⟩ : ∃ j, off = 8 * j := ⟨off / 8, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [hO.word (8 * j) h8 (by omega) hp0, wdig_lo]; congr 1; omega
  · rw [show WIT + 8 * j + 8 = WIT + (8 * j + 8) by ring, hO.word (8 * j + 8) (by omega) hoff hp1, wdig_hi]
    congr 1; omega
def safeAddr (n : Nat) : Bool :=
  decide (n + 8 ≤ WIT) && !(pSlots.contains n) && n != 0xA0 && n != 0xA8 && n != CTRW
def isLowW (a : Nat) : E → Bool
  | .bin (.st .w 0) (.ld (.c k)) _ => k.toNat == a
  | _ => false
def relOK (rel : List Reg) (a : Addr) : Bool :=
  match a.base with
  | some (.reg r) => rel.any (fun x => Reg.beqN x r) && decide (a.off.toNat < 4096)
  | _ => false
def memOKA (allow : List Nat) (rel : List Reg) (ws : SymMem) : Bool :=
  ws.all fun p => relOK rel p.1 || (p.1.base.isNone &&
    (safeAddr p.1.off.toNat || (p.1.off.toNat == CTRW && isLowW CTRW p.2) ||
      (allow.contains p.1.off.toNat && decide ((WLO ≤ p.1.off.toNat ∨
        (WIT ≤ p.1.off.toNat ∧ p.1.off.toNat + 8 ≤ WIT + 32)) ∧ p.1.off.toNat < 2 ^ 23))))
def memOK (ws : SymMem) : Bool := memOKA [] [] ws
def regsOK (gk : List (Reg × Word)) (rf : RegFile) : Bool := gk.all fun p => E.beq (rf.get p.1) (.c p.2)
def RelOK (rel : List Reg) (s : MachineState) : Prop :=
  ∀ r ∈ rel, WLO ≤ (s.getReg r).toNat ∧ (s.getReg r).toNat < 2 ^ 23
theorem RelOK.nil (s : MachineState) : RelOK [] s := fun _ h => by simp at h
def Prot (A : Nat) : Prop := A ∈ pSlots ∨ A = 0xA0 ∨ A = 0xA8 ∨ (WIT + 32 ≤ A ∧ A < WLO)
theorem safeAddr_spec {n : Nat} (h : safeAddr n = true) :
    n + 8 ≤ WIT ∧ n ∉ pSlots ∧ n ≠ 0xA0 ∧ n ≠ 0xA8 ∧ n ≠ CTRW := by
  unfold safeAddr at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, fun hm => ?_, h3, h4, h5⟩
  rw [List.contains_iff_mem.mpr hm] at h2; cases h2
theorem relOK_spec {rel : List Reg} : ∀ {a : Addr}, relOK rel a = true →
    ∃ r ∈ rel, a.base = some (.reg r) ∧ a.off.toNat < 4096
  | ⟨some (.reg r), off⟩, h => by
    simp only [relOK, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨x, hx, hxr⟩, hoff⟩ := h
    obtain rfl := Reg.beqN_eq hxr
    exact ⟨x, hx, rfl, hoff⟩
  | ⟨none, _⟩, h => by simp [relOK] at h
  | ⟨some (.c _), _⟩, h => by simp [relOK] at h
  | ⟨some (.ld _), _⟩, h => by simp [relOK] at h
  | ⟨some (.un _ _), _⟩, h => by simp [relOK] at h
  | ⟨some (.bin _ _ _), _⟩, h => by simp [relOK] at h
  | ⟨some (.ite _ _ _ _ _), _⟩, h => by simp [relOK] at h
theorem memOKA_cases {allow : List Nat} {rel : List Reg} {ws : SymMem} (h : memOKA allow rel ws = true)
    {p : Addr × E} (hp : p ∈ ws) :
    (∃ r ∈ rel, p.1.base = some (.reg r) ∧ p.1.off.toNat < 4096) ∨
    (p.1.base = none ∧
      (safeAddr p.1.off.toNat = true ∨ (p.1.off.toNat = CTRW ∧ isLowW CTRW p.2 = true) ∨
        (p.1.off.toNat ∈ allow ∧ (WLO ≤ p.1.off.toNat ∨ (WIT ≤ p.1.off.toNat ∧ p.1.off.toNat + 8 ≤ WIT + 32)) ∧
          p.1.off.toNat < 2 ^ 23))) := by
  have := List.all_eq_true.mp h p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at this
  rcases this with hr | ⟨hb, hc⟩
  · exact Or.inl (relOK_spec hr)
  · right
    refine ⟨hb, ?_⟩
    rcases hc with (h1 | h2) | ⟨h3, h4⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨List.contains_iff_mem.mp h3, h4⟩)
theorem relWrite_ge {rel : List Reg} {s : MachineState} (hrel : RelOK rel s) {a : Addr} {r : Reg}
    (hr : r ∈ rel) (hb : a.base = some (.reg r)) (hoff : a.off.toNat < 4096) :
    (a.eval s).toNat = (s.getReg r).toNat + a.off.toNat ∧ WLO ≤ (a.eval s).toNat := by
  obtain ⟨h1, h2⟩ := hrel r hr
  obtain ⟨b, off⟩ := a
  simp only at hb hoff ⊢
  subst hb
  simp only [Addr.eval, E.eval, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩
theorem memOKA_prot {allow : List Nat} {rel : List Reg} {ws : SymMem} (h : memOKA allow rel ws = true)
    (s : MachineState) (hrel : RelOK rel s) (A : Nat) (hA : A < 2 ^ 64) (hp : Prot A) :
    ∀ p ∈ ws, BitVec.ofNat 64 A ≠ p.1.eval s := by
  intro p hp'
  have hps : ∀ a ∈ pSlots, a < WIT := by decide +kernel
  rcases memOKA_cases h hp' with ⟨r, hr, hb, hoff⟩ | ⟨hb, hc⟩
  · obtain ⟨_, hge⟩ := relWrite_ge hrel hr hb hoff
    intro heq
    have : (p.1.eval s).toNat = A := by rw [← heq, ofNat_toNat_lt _ hA]
    rcases hp with h1 | h1 | h1 | ⟨_, h1⟩
    · have := hps A h1; unfold WLO at hge; omega
    · unfold WLO WIT at hge; omega
    · unfold WLO WIT at hge; omega
    · omega
  · obtain ⟨⟨b, off⟩, v⟩ := p
    simp only at hb; subst hb
    simp only [Addr.eval]
    intro heq
    have hoff : off.toNat = A := by rw [← heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA]
    simp only [hoff] at hc
    rcases hc with h1 | ⟨h2, -⟩ | ⟨-, h4⟩
    · obtain ⟨s1, s2, s3, s4, -⟩ := safeAddr_spec h1
      rcases hp with h | h | h | ⟨h, -⟩
      · exact s2 h
      · exact s3 h
      · exact s4 h
      · omega
    · rcases hp with h | h | h | ⟨h, -⟩
      · rw [h2] at h; unfold CTRW at h; simp [pSlots] at h
      · unfold CTRW at h2; omega
      · unfold CTRW at h2; omega
      · unfold CTRW WIT at *; omega
    · rcases hp with h | h | h | ⟨h'', h'⟩
      · have := hps A h; unfold WLO WIT at *; omega
      · unfold WLO WIT at h4; omega
      · unfold WLO WIT at h4; omega
      · unfold WLO WIT at *; omega
theorem memOKA_ctr {allow : List Nat} {rel : List Reg} {ws : SymMem} (h : memOKA allow rel ws = true)
    (s : MachineState) (hrel : RelOK rel s) :
    (memEval s ws (BitVec.ofNat 64 CTRW)).toNat / 2 ^ 32 = (s.getMem (BitVec.ofNat 64 CTRW)).toNat / 2 ^ 32 := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    have hp := memOKA_cases h (List.mem_cons_self ..)
    have hws : memOKA allow rel ws = true := by
      simp only [memOKA, List.all_cons, Bool.and_eq_true] at h; simpa [memOKA] using h.2
    have ih' := ih hws
    rw [memEval_cons]
    by_cases he : BitVec.ofNat 64 CTRW = p.1.eval s
    · rw [if_pos he]
      rcases hp with ⟨r, hr, hb, hoff⟩ | ⟨hb, hc⟩
      · obtain ⟨_, hge⟩ := relWrite_ge hrel hr hb hoff
        rw [← he, ofNat_toNat_lt _ (by unfold CTRW; omega)] at hge
        unfold CTRW WLO WIT at hge; omega
      · obtain ⟨⟨b, off⟩, v⟩ := p
        simp only at hb; subst hb
        have hoff : off.toNat = CTRW := by
          simp only [Addr.eval] at he; rw [← he, BitVec.toNat_ofNat]; rfl
        simp only [hoff] at hc
        rcases hc with h1 | ⟨-, h2⟩ | ⟨-, h3⟩
        · exact absurd rfl (safeAddr_spec h1).2.2.2.2
        · unfold isLowW at h2
          split at h2
          · rename_i k x
            simp only [beq_iff_eq] at h2
            have hk : k = BitVec.ofNat 64 CTRW := by
              apply BitVec.eq_of_toNat_eq; rw [h2, BitVec.toNat_ofNat]; rfl
            subst hk
            show (StoreKind.merge .w (s.getMem (BitVec.ofNat 64 CTRW)) 0 (x.eval s)).toNat / 2 ^ 32 = _
            rw [merge_w0_high]
            have := (s.getMem (BitVec.ofNat 64 CTRW)).isLt
            omega
          · cases h2
        · unfold WLO WIT CTRW at h3; omega
    · rw [if_neg he]; exact ih'
theorem memOKA_data {allow : List Nat} {rel : List Reg} {ws : SymMem} (h : memOKA allow rel ws = true)
    (s : MachineState) (hrel : RelOK rel s) (A : Nat) (hA : 2 ^ 23 + 4096 ≤ A) (hA' : A < 2 ^ 64) :
    ∀ p ∈ ws, BitVec.ofNat 64 A ≠ p.1.eval s := by
  intro p hp'
  rcases memOKA_cases h hp' with ⟨r, hr, hb, hoff⟩ | ⟨hb, hc⟩
  · obtain ⟨hev, -⟩ := relWrite_ge hrel hr hb hoff
    have h2 := (hrel r hr).2
    intro heq
    have : (p.1.eval s).toNat = A := by rw [← heq, ofNat_toNat_lt _ hA']
    omega
  · obtain ⟨⟨b, off⟩, v⟩ := p
    simp only at hb; subst hb
    simp only [Addr.eval]
    intro heq
    have hoff : off.toNat = A := by rw [← heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA']
    simp only [hoff] at hc
    rcases hc with h1 | ⟨h2, -⟩ | ⟨-, h4⟩
    · have := (safeAddr_spec h1).1; unfold WIT at this; omega
    · unfold CTRW at h2; omega
    · omega
theorem DATA_ge (k : Nat) (hk : k < 12) : 2 ^ 23 + 4096 ≤ DATA + 8 * k ∧ DATA + 8 * k + 8 ≤ 2 ^ 24 := by
  unfold DATA; omega
theorem Glob_toState_allow {gk0 gk : List (Reg × Word)} {w : ClaudeWCT.W9.T3M.WBytes} {pk : Digest} {s : MachineState}
    {allow : List Nat} {rel : List Reg}
    (hG : Glob gk0 w pk s) (σ : SymState) (pc : Word) (hm : memOKA allow rel σ.mem = true)
    (hrel : RelOK rel s) (hr : regsOK gk σ.regs = true) : Glob gk w pk (σ.toState s pc) := by
  obtain ⟨-, h0, h2, h3, h4, h5⟩ := hG
  have fr : ∀ A, A < 2 ^ 64 → Prot A →
      (σ.toState s pc).getMem (BitVec.ofNat 64 A) = s.getMem (BitVec.ofNat 64 A) := by
    intro A hA hp
    rw [SymState.toState_getMem]
    exact memEval_frame s _ _ (memOKA_prot hm s hrel A hA hp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have := List.all_eq_true.mp hr p hp
    rw [SymState.toState_getReg, E.beq_eq this]; rfl
  · intro j hj4 hj
    rw [fr _ (by unfold WIT; omega) (Or.inr (Or.inr (Or.inr ⟨by unfold WIT; omega, by unfold WLO WIT; omega⟩)))]
    exact h0 j hj4 hj
  · exact ⟨(fr 0xA0 (by omega) (by simp [Prot])).trans h2.1, (fr 0xA8 (by omega) (by simp [Prot])).trans h2.2⟩
  · intro a ha
    have : a < 2 ^ 64 := by simp [pSlots] at ha; omega
    rw [fr a this (Or.inl ha)]; exact h3 a ha
  · show (memEval s σ.mem (BitVec.ofNat 64 CTRW)).toNat / 2 ^ 32 = 0
    rw [memOKA_ctr hm s hrel]; exact h4
  · apply h5.congr
    intro A hA hAend
    rw [SymState.toState_getMem, memEval_frame s _ _
      (memOKA_data hm s hrel _ (by unfold TAB at hA; omega) (by omega))]
theorem Glob_toState {gk0 gk : List (Reg × Word)} {w : ClaudeWCT.W9.T3M.WBytes} {pk : Digest} {s : MachineState}
    (hG : Glob gk0 w pk s) (σ : SymState) (pc : Word) (hm : memOK σ.mem = true)
    (hr : regsOK gk σ.regs = true) : Glob gk w pk (σ.toState s pc) :=
  Glob_toState_allow hG σ pc hm (RelOK.nil s) hr
theorem Orig_toState {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} {P P' : Nat → Prop} (hO : Orig w P s)
    (σ : SymState) (pc : Word)
    (hfr : ∀ o, o < WX → P' o → P o ∧ ∀ p ∈ σ.mem, BitVec.ofNat 64 (WIT + o) ≠ p.1.eval s) :
    Orig w P' (σ.toState s pc) := by
  intro j h1 h2
  obtain ⟨hp, hne⟩ := hfr (8 * j) h1 h2
  rw [SymState.toState_getMem, memEval_frame s _ _ hne]
  exact hO j h1 hp
theorem Orig_toState_const {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} {P : Nat → Prop} {allow : List Nat}
    (hO : Orig w P s) (σ : SymState) (pc : Word) (hm : memOKA allow [] σ.mem = true) :
    Orig w (fun o => P o ∧ WIT + o ∉ allow) (σ.toState s pc) := by
  refine Orig_toState hO σ pc (fun o ho ⟨hp, hna⟩ => ⟨hp, fun p hp' heq => ?_⟩)
  rcases memOKA_cases hm hp' with ⟨r, hr, -⟩ | ⟨hb, hc⟩
  · simp at hr
  · obtain ⟨⟨b, off⟩, v⟩ := p
    simp only at hb; subst hb
    simp only [Addr.eval] at heq
    have hoff : off.toNat = WIT + o := by
      rw [← heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold WIT WX at *; omega)]
    simp only [hoff] at hc
    rcases hc with h1 | ⟨h2, -⟩ | ⟨h3, -⟩
    · have := (safeAddr_spec h1).1; omega
    · unfold CTRW WIT at h2; omega
    · exact hna h3
theorem WitAll_toState {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} (hW : WitAll w s) (σ : SymState)
    (pc : Word) (hm : memOK σ.mem = true) : WitAll w (σ.toState s pc) := by
  have := Orig_toState_const (hW.orig (fun _ => True)) σ pc hm
  intro j hj
  exact this j hj ⟨trivial, by simp⟩
theorem Orig_writeHash {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} {P : Nat → Prop} (hO : Orig w P s)
    (ans : BitVec 256) (d : Nat) (hd : s.getReg .x12 = BitVec.ofNat 64 d) (hd' : d + 32 < 2 ^ 64) :
    Orig w (fun o => P o ∧ (WIT + o + 8 ≤ d ∨ d + 32 ≤ WIT + o)) (writeHash s ans) := by
  intro j h1 ⟨h2, h3⟩
  rw [writeHash_frame s ans d _ hd (by unfold WIT WX at *; omega) (by omega) h3]
  exact hO j h1 h2
theorem WitAll_writeHash {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} (hW : WitAll w s)
    (ans : BitVec 256) (d : Nat) (hd : s.getReg .x12 = BitVec.ofNat 64 d)
    (hlow : d + 32 ≤ WIT) : WitAll w (writeHash s ans) := by
  intro j hj
  rw [writeHash_frame s ans d _ hd (by unfold WIT WX at *; omega) (by unfold WIT at hlow; omega)
    (Or.inr (by unfold WIT at *; omega))]
  exact hW j hj
def safeDest (d : Nat) : Bool :=
  decide (d % 8 = 0) && decide (d + 32 ≤ 2 ^ 23) &&
    (pSlots ++ [0xA0, 0xA8, CTRW] ++ (List.range 2).map (fun j => WIT + 32 + 8 * j)).all
      (fun q => decide (q + 8 ≤ d ∨ d + 32 ≤ q))
theorem safeDest_hi (d : Nat) (h : WLO ≤ d) (h8 : d % 8 = 0) (hm : d + 32 ≤ 2 ^ 23) :
    safeDest d = true := by
  simp only [safeDest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, MEMORY_BYTES]
  refine ⟨⟨by simpa using h8, by simpa using hm⟩, fun q hq => Or.inl ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_range, pSlots, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  unfold WLO WIT CTRW at *
  rcases hq with ((h1 | h1 | h1 | h1) | h1 | h1 | h1) | ⟨j, hj, rfl⟩ <;> omega
theorem Glob_writeHash {gk : List (Reg × Word)} {w : ClaudeWCT.W9.T3M.WBytes} {pk : Digest} {s : MachineState}
    (hG : Glob gk w pk s) (ans : BitVec 256) (d : Nat) (hd : s.getReg .x12 = BitVec.ofNat 64 d)
    (hsafe : safeDest d = true) : Glob gk w pk (writeHash s ans) := by
  obtain ⟨h1, h0, h2, h3, h4, h5⟩ := hG
  simp only [safeDest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsafe
  obtain ⟨⟨-, hd1⟩, hd2⟩ := hsafe
  have hd1' : d + 32 ≤ 2 ^ 24 := by omega
  have fr : ∀ A, A < 2 ^ 64 → (A + 8 ≤ d ∨ d + 32 ≤ A) →
      (writeHash s ans).getMem (BitVec.ofNat 64 A) = s.getMem (BitVec.ofNat 64 A) := by
    intro A hA hp
    rw [writeHash_getMem_ofNat s ans d A hd hA (by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hps : ∀ a ∈ pSlots, a < WIT := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [writeHash_getReg]; exact h1 p hp
  · intro j hj4 hj
    have hm : WIT + 8 * j ∈ pSlots ++ [0xA0, 0xA8, CTRW] ++ (List.range 2).map (fun j => WIT + 32 + 8 * j) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨j - 4, List.mem_range.mpr (by omega), by omega⟩)
    rw [fr (WIT + 8 * j) (by unfold WIT; omega) (hd2 _ hm)]
    exact h0 j hj4 hj
  · have m0 : (0xA0 : Nat) ∈ pSlots ++ [0xA0, 0xA8, CTRW] ++ (List.range 2).map (fun j => WIT + 32 + 8 * j) := by
      simp
    have m8 : (0xA8 : Nat) ∈ pSlots ++ [0xA0, 0xA8, CTRW] ++ (List.range 2).map (fun j => WIT + 32 + 8 * j) := by
      simp
    exact ⟨(fr 0xA0 (by omega) (hd2 _ m0)).trans h2.1, (fr 0xA8 (by omega) (hd2 _ m8)).trans h2.2⟩
  · intro a ha
    have hm : a ∈ pSlots ++ [0xA0, 0xA8, CTRW] ++ (List.range 2).map (fun j => WIT + 32 + 8 * j) :=
      List.mem_append_left _ (List.mem_append_left _ ha)
    have := hps a ha
    rw [fr a (by unfold WIT at this; omega) (hd2 _ hm)]; exact h3 a ha
  · have mc : CTRW ∈ pSlots ++ [0xA0, 0xA8, CTRW] ++ (List.range 2).map (fun j => WIT + 32 + 8 * j) := by simp
    show ((writeHash s ans).getMem (BitVec.ofNat 64 CTRW)).toNat / 2 ^ 32 = 0
    rw [fr CTRW (by unfold CTRW; omega) (hd2 _ mc)]; exact h4
  · apply h5.congr
    intro A hA hAend
    exact fr A (by omega) (Or.inr (by unfold TAB at hA; omega))
theorem Known_writeHash {known : List (Reg × Word)} {s : MachineState}
    (h : ∀ p ∈ known, s.getReg p.1 = p.2) (a : BitVec 256) : ∀ p ∈ known, (writeHash s a).getReg p.1 = p.2 := by
  intro p hp; rw [writeHash_getReg]; exact h p hp
end SigGolfCandidate.T3M.Verify
end
-- ==== merged from T3M_Verify_ChainSem ====
section

section
set_option maxHeartbeats 1000000
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
 theorem land_mask_pow (n p k : Nat) :
    n &&& (2^p * (2^k - 1)) = 2^p * (n / 2^p % 2^k) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hp : p ≤ j
  · simp only [hp, decide_true, Bool.true_and, show j-p+p=j by omega]
    exact Bool.and_comm _ _
  · simp [hp]
 theorem field_shl_pow (W s p k : Nat) (hs : s ≤ p) (hpk : p+k ≤ 64) :
    W * 2^s % 2^64 / 2^p % 2^k = W / 2^(p-s) % 2^k := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
  by_cases hj : j < k
  · simp only [hj, decide_true, Bool.true_and, show j+p<64 by omega, show s≤j+p by omega]
    rw [show j+p-s=j+(p-s) by omega]
  · simp [hj]
 theorem shE_mask_new (s : MachineState) (w : Reg) (W : Word) (hw : s.getReg w = W)
    (b k : Nat) (hb : b < 64) (hk : k ≤ 9) :
    ((shE w b).eval s &&& BitVec.ofNat 64 ((if b=9 then 512 else 1024)*(2^k-1))).toNat =
      (if b=9 then 512 else 1024)*(W.toNat / 2^b % 2^k) := by
  have hpow : 2^k ≤ 2^9 := Nat.pow_le_pow_right (by norm_num) hk
  by_cases h9 : b=9
  · subst b
    simp only [shE, if_true, E.eval, hw]
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact land_mask_pow _ 9 k
  · simp only [if_neg h9]
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1024:Nat)=2^10 from rfl,
      land_mask_pow]
    congr 1
    unfold shE
    rw [if_neg h9]
    split_ifs with h10
    · simp only [E.eval, BinOp.eval, hw, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 10-b<2^64 by omega), Nat.mod_eq_of_lt (show 10-b<64 by omega),
        Nat.shiftLeft_eq, field_shl_pow _ _ _ _ (by omega) (by omega), show 10-(10-b)=b by omega]
    · simp only [E.eval, BinOp.eval, hw, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show b-10<2^64 by omega), Nat.mod_eq_of_lt (show b-10<64 by omega),
        Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        show 2^(b-10)*2^10=2^b by rw [←Nat.pow_add]; congr 1; omega]
 theorem lowerImm_even (t : Nat) : lowerImm t % 2 = 0 := by
  unfold lowerImm
  split_ifs <;> decide +kernel
 theorem entW_address (t k : Nat) (ht : t<14) (hk : k<512) :
    pcOf (entW t k) = BitVec.ofNat 64
      ((if t=1 ∨ t=8 then 512 else 1024)*k+lowerImm t) := by
  apply BitVec.eq_of_toNat_eq
  interval_cases t <;> simp only [entW, lowerImm, pcOf, BitVec.toNat_ofNat] <;> norm_num <;> omega
 theorem entW_valid (t k : Nat) (ht : t<14) (hk : k<512) (hl : rankFloor t ≤ k) :
    entW t k < 133760 := by
  interval_cases t <;> norm_num [entW, lowerImm, rankFloor] at * <;> omega
 theorem entW_fault_address (t k : Nat) (ht : t<14) (hk : k<rankFloor t) :
    (pcOf (entW t k)).toNat < 0x1000 := by
  have hk' : k<512 := by unfold rankFloor at hk; split_ifs at hk <;> omega
  rw [entW_address t k ht hk',BitVec.toNat_ofNat]
  apply lt_of_le_of_lt (Nat.mod_le _ _)
  interval_cases t <;> norm_num [lowerImm, rankFloor] at * <;> omega
end SigGolfCandidate.T3M
end

set_option linter.unusedSimpArgs false
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
abbrev vimage : Image := Images.verifyImage
theorem piece_steps {p f : Nat} {r : Result} (h : vrun p f = some r) (hp : p < 257214) (s : MachineState)
    (hpc : s.pc = pcOf p) (ho : ∀ o ∈ r.st.obl, o.holds s) :
    Steps vimage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (lcodeAt p (by omega)) s hpc ((Oblig.all_iff _ _).mpr ho)
theorem piece_ecall {p f : Nat} {r : Result} (h : vrun p f = some r) (hp : p < 257214) (s : MachineState)
    (ho : ∀ o ∈ r.st.obl, o.holds s) (hst : r.stop = .ecall) :
    fetch vimage (r.toState s) = some (.base .ECALL) :=
  symRun_ecall h (lcodeAt p (by omega)) s ((Oblig.all_iff _ _).mpr ho) hst
theorem ofNat_add_off (x a b k : Nat) (h : b ≤ x + a) (h2 : x + a + k < 2 ^ 64) :
    BitVec.ofNat 64 x + (BitVec.ofNat 64 a - BitVec.ofNat 64 b + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (x + a - b + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega
theorem ofNat_add_off0 (x a b : Nat) (h : b ≤ x + a) (h2 : x + a < 2 ^ 64) :
    BitVec.ofNat 64 x + (BitVec.ofNat 64 a - BitVec.ofNat 64 b) = BitVec.ofNat 64 (x + a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega
theorem ofNat_add_off48 (x a b : Nat) (h : b ≤ x + a) (h2 : x + a + 48 < 2 ^ 64) :
    BitVec.ofNat 64 x + (BitVec.ofNat 64 a - BitVec.ofNat 64 b) + 48 = BitVec.ofNat 64 (x + a - b + 48) := by
  rw [ofNat_add_off0 x a b h (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (48 : Word).toNat = 48 from rfl]
  omega
theorem valid_ofNat (A w : Nat) (hA : A + w ≤ 2 ^ 24) (ha : A % w = 0) :
    accessValid (BitVec.ofNat 64 A) w = true := by
  rw [accessValid_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by simp only [MEMORY_BYTES]; omega, ha⟩
def OrigW (w : ClaudeWCT.W9.T3M.WBytes) (s : MachineState) (A : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 A) = w.extractLsb' (8 * (A - Verify.WIT)) 64
theorem wdig_lo (w : ClaudeWCT.W9.T3M.WBytes) (off : Nat) :
    (ClaudeWCT.W9.T3M.wdig w off).extractLsb' 0 64 = w.extractLsb' (8 * off) 64 := by
  unfold ClaudeWCT.W9.T3M.wdig
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (by norm_num)]
theorem wdig_hi (w : ClaudeWCT.W9.T3M.WBytes) (off : Nat) :
    (ClaudeWCT.W9.T3M.wdig w off).extractLsb' 64 64 = w.extractLsb' (8 * (off + 8)) 64 := by
  unfold ClaudeWCT.W9.T3M.wdig
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show 8 * (off + 8) = 8 * off + 64 by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize w.toNat / 2 ^ (8 * off) = X
  rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod]
theorem DigAt_origW {w : ClaudeWCT.W9.T3M.WBytes} {s : MachineState} {A : Nat} (h0 : OrigW w s A) (h1 : OrigW w s (A + 8))
    (hA : Verify.WIT ≤ A) : DigAt s A (ClaudeWCT.W9.T3M.wdig w (A - Verify.WIT)) := by
  refine ⟨?_, ?_⟩
  · rw [h0, wdig_lo]
  · rw [h1, wdig_hi, show A + 8 - Verify.WIT = A - Verify.WIT + 8 by omega]
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
def chainRegs : List Reg := [.x10, .x12, .x25, .x3, .x14]
def Keeps (r : Result) (ws : List Reg) : Prop := ∀ x, x ∉ ws → r.st.regs.get x = RegFile.init.get x
theorem Keeps.reg {r : Result} {ws : List Reg} (h : Keeps r ws) (s : MachineState) {x : Reg} (hx : x ∉ ws) :
    (r.toState s).getReg x = s.getReg x := by
  rw [Result.toState_getReg, h x hx, RegFile.init_get_eval]
theorem ne_of_not_mem {x r : Reg} {ws : List Reg} (hx : x ∉ ws) (hr : r ∈ ws) : x ≠ r := by
  rintro rfl; exact hx hr
theorem headJ_keeps (rb : Reg) (off : Word) (first : Bool) (tgt : Nat) :
    Keeps (headJ rb off first tgt) [.x10, .x12, .x25] := by
  intro x hx
  simp only [headJ]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem headR_keeps (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p : Nat) :
    Keeps (headR rb off d slot p) [.x10, .x12, .x25] := by
  intro x hx
  simp only [headR]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem rungR_keeps (d : Nat) (slot : Option Nat) (p : Nat) : Keeps (rungR d slot p) [.x12] := by
  intro x hx
  simp only [rungR]
  split
  · rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
  · rfl
theorem copyJ_keeps (rb : Reg) (off : Word) (slot : Nat) (first : Bool) (tgt : Nat) :
    Keeps (copyJ rb off slot first tgt) [.x3, .x14, .x25] := by
  intro x hx
  simp only [copyJ, copyRegs]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem copyF_keeps (rb : Reg) (off : Word) (slot p : Nat) : Keeps (copyF rb off slot p) [.x3, .x14, .x25] := by
  intro x hx
  simp only [copyF, copyRegs]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem copyN_keeps (rb : Reg) (off : Word) (slot tgt : Nat) : Keeps (copyN rb off slot tgt) [.x3, .x14] := by
  intro x hx
  simp only [copyN, copyRegs]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem headJH_keeps (rb : Reg) (off : Word) (tgt i d : Nat) (slot : Option Nat) :
    Keeps (headJH rb off tgt i d slot) [.x10, .x12, .x25] := by
  intro x hx
  simp only [headJH]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem headRH_keeps (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p i : Nat) :
    Keeps (headRH rb off d slot p i) [.x10, .x12, .x25] := by
  intro x hx
  simp only [headRH]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem headRV_keeps (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p i : Nat) :
    Keeps (headRV rb off d slot p i) [.x10, .x12, .x25] := by
  intro x hx
  simp only [headRV]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem copyFH_keeps (rb : Reg) (off : Word) (slot p : Nat) : Keeps (copyFH rb off slot p) [.x3, .x14] := by
  intro x hx
  simp only [copyFH, copyRegs]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem xJ_keeps (w : Reg) (b : Nat) (mreg : Reg) (imm : Word) : Keeps (xJ w b mreg imm) [.x14] := by
  intro x hx
  simp only [xJ]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem ctabX_keeps : Keeps ctabX [.x14] := by
  intro x hx
  simp only [ctabX]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem retR_keeps : Keeps retR [] := fun _ _ => rfl
theorem rungRB_keeps (d : Nat) (slot : Option Nat) (p : Nat) : Keeps (rungRB d slot p) [.x12] := by
  intro x hx
  simp only [rungRB]
  split
  · rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
  · rfl

theorem copyNB_keeps (rb : Reg) (off : Word) (slot tgt : Nat) (g : Bool := false) :
    Keeps (copyNB rb off slot tgt g) [.x3, .x14] := by
  intro x hx
  simp only [copyNB, copyRegs]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]

theorem headJHB_keeps (rb : Reg) (off : Word) (tgt i d : Nat) (slot : Option Nat) (g : Bool := false) :
    Keeps (headJHB rb off tgt i d slot g) [.x10, .x12, .x25] := by
  intro x hx
  simp only [headJHB]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]

theorem headRHB_keeps (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p i : Nat) (g : Bool := false) :
    Keeps (headRHB rb off d slot p i g) [.x10, .x12, .x25] := by
  intro x hx
  simp only [headRHB]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]

theorem headRVB_keeps (rb : Reg) (off : Word) (d : Nat) (slot : Option Nat) (p i : Nat) (g : Bool := false) :
    Keeps (headRVB rb off d slot p i g) [.x10, .x12, .x25] := by
  intro x hx
  simp only [headRVB]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]

theorem copyFHB_keeps (rb : Reg) (off : Word) (slot p : Nat) (g : Bool := false) :
    Keeps (copyFHB rb off slot p g) [.x3, .x14] := by
  intro x hx
  simp only [copyFHB, copyRegs]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)), RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
@[simp] theorem gVal_false : gVal false = 48 := rfl
@[simp] theorem gOut_false : gOut false = 48 := rfl
/-- Pairing stage 1: the padded chain step input in the format `g` (F: `chainInputP`; G: value first). -/
def chainInputL (lay : Layer) (tree leaf i step : Nat) (p0 p1 : Digest) (headerPad : Word) (v : Digest)
    (g : Bool) : HashInput :=
  if g then SphincsSecurity.bytesLE 16 v ++
      SphincsSecurity.bytesLE 16 (chainHeaderP lay tree leaf i step headerPad) ++
      SphincsSecurity.bytesLE 16 p0 ++ SphincsSecurity.bytesLE 16 p1
  else chainInputP lay tree leaf i step p0 p1 headerPad v
theorem chainInputL_length (lay : Layer) (tree leaf i step : Nat) (p0 p1 : Digest) (headerPad : Word) (v : Digest)
    (g : Bool) : (chainInputL lay tree leaf i step p0 p1 headerPad v g).length = 64 * (0 + 1) := by
  unfold chainInputL; split
  · simp only [List.length_append, SphincsSecurity.bytesLE_length]
  · exact chainInputP_length _ _ _ _ _ _ _ _ _
theorem wordsOf_chainInputL (lay : Layer) (tree leaf i step : Nat) (p0 p1 : Digest) (headerPad : Word) (v : Digest)
    (g : Bool) : wordsOf (chainInputL lay tree leaf i step p0 p1 headerPad v g) =
      if g then [v.extractLsb' 0 64, v.extractLsb' 64 64,
        (chainHeader lay tree leaf i step).extractLsb' 0 64, headerPad,
        p0.extractLsb' 0 64, p0.extractLsb' 64 64, p1.extractLsb' 0 64, p1.extractLsb' 64 64]
      else [p0.extractLsb' 0 64, p0.extractLsb' 64 64,
        (chainHeader lay tree leaf i step).extractLsb' 0 64, headerPad,
        p1.extractLsb' 0 64, p1.extractLsb' 64 64, v.extractLsb' 0 64, v.extractLsb' 64 64] := by
  unfold chainInputL; split
  · rw [wordsOf_append _ _ (by simp [SphincsSecurity.bytesLE_length]),
      wordsOf_append _ _ (by simp [SphincsSecurity.bytesLE_length]),
      wordsOf_append _ _ (by simp [SphincsSecurity.bytesLE_length]),
      wordsOf_bytesLE16, wordsOf_bytesLE16, wordsOf_bytesLE16, wordsOf_bytesLE16]
    have hlo : (chainHeaderP lay tree leaf i step headerPad).extractLsb' 0 64 =
        (chainHeader lay tree leaf i step).extractLsb' 0 64 := BitVec.extractLsb'_append_eq_right
    have hhi : (chainHeaderP lay tree leaf i step headerPad).extractLsb' 64 64 = headerPad :=
      BitVec.extractLsb'_append_eq_left
    rw [hlo, hhi]; rfl
  · exact wordsOf_chainInputP _ _ _ _ _ _ _ _ _
/-- On a lower layer the format of chain `i` is `isG`. -/
theorem chainInputL_eq (lay : Layer) (hl : lay ≠ 0) (tree leaf i step : Nat) (p0 p1 : Digest) (headerPad : Word)
    (v : Digest) : chainInputL lay tree leaf i step p0 p1 headerPad v (lowerG i) =
      ClaudeWCT.W9.T3M.chainInputPW lay tree leaf i step p0 p1 headerPad v := by
  have : ClaudeWCT.WCT9.isG lay i = lowerG i := by simp [ClaudeWCT.WCT9.isG, lowerG, hl]
  unfold chainInputL ClaudeWCT.W9.T3M.chainInputPW; rw [this]
structure LCtx where
  w : ClaudeWCT.W9.T3M.WBytes
  lay : Layer
  i0 : Nat
  koff : Nat
  tree : Nat
  leaf : Nat
  S6 : Nat
  d0 : Word
  d1 : Word
  ck : Nat
  ret : Nat
  bufferBound : S6 - 520 + 2248 ≤ Verify.WIT + ClaudeWCT.W9.T3M.leafBufferBase lay
  /-- T1 (tp-merge): the buffer base register is the frame base + 944. -/
  tpEq : Verify.WIT + ClaudeWCT.W9.T3M.leafBufferBase lay - 784 = S6 + 944
namespace LCtx
/-- Pairing stage 1: chain `i`'s block (`S6` is the chain area + 520; T1: `x4 = S6 + 944`). -/
def blk (c : LCtx) (i : Nat) : Nat := c.S6 - 520 + lowerSlot i
/-- Address of chain `i`'s supplied value (F: block + 48, G: block start). -/
def vAt (c : LCtx) (i : Nat) : Nat := c.blk i + gVal (lowerG i)
/-- Hash destination of an interior step (F: block + 48; G: block - 16, so the high half lands on the value). -/
def oAt (c : LCtx) (i : Nat) : Nat := if lowerG i then c.blk i - 16 else c.blk i + 48
def dig (c : LCtx) (i : Nat) : Nat :=
  if i < 21 then c.d0.toNat / 8 ^ i % 8 else if i < 42 then c.d1.toNat / 8 ^ (i - 21) % 8 else c.ck
def w0 (c : LCtx) (i : Nat) : Nat := i + c.koff + packedPrefix c.lay c.tree c.leaf
def w1 (c : LCtx) : Nat := hdr1 c.tree c.leaf
def pad0At (c : LCtx) (i : Nat) : Nat := c.blk i + (if lowerG i then 32 else 0)
def pad1At (c : LCtx) (i : Nat) : Nat := c.blk i + (if lowerG i then 48 else 32)
def pad0 (c : LCtx) (i : Nat) : Digest := ClaudeWCT.W9.T3M.wdig c.w (c.pad0At i - Verify.WIT)
def pad1 (c : LCtx) (i : Nat) : Digest := ClaudeWCT.W9.T3M.wdig c.w (c.pad1At i - Verify.WIT)
def padHeader (c : LCtx) (i : Nat) : Word := c.w.extractLsb' (8 * (c.blk i - Verify.WIT + 24)) 64
def val (c : LCtx) (i : Nat) : Digest := ClaudeWCT.W9.T3M.wdig c.w (c.vAt i - Verify.WIT)
def bufferOffset (c : LCtx) : Nat := Verify.WIT + ClaudeWCT.W9.T3M.leafBufferBase c.lay - 784
def bufferSlot (c : LCtx) (i : Nat) : Nat := c.bufferOffset + slotL i
def bufferSafe (c : LCtx) (i : Nat) : Prop :=
  c.dig i = 7 ∧ (i = 0 ∨ i = 1 ∨ (0 < i ∧ i % 3 ≠ 0 ∧ c.dig (i-1) = 7))
instance (c : LCtx) (i : Nat) : Decidable (c.bufferSafe i) := by unfold bufferSafe; infer_instance
def bufferEnd (c : LCtx) (i : Nat) : Nat :=
  c.bufferSlot i + (if 1 < i ∧ c.dig (i-1) ≠ 7 then 16 else 0)
/-- Pairing stage 1: the bytes chain `j` writes: its header word and the 32-byte hash destination. -/
def chainWr (c : LCtx) (j A : Nat) : Prop :=
  (c.blk j + 16 ≤ A ∧ A < c.blk j + 24) ∨ (c.oAt j ≤ A ∧ A < c.oAt j + 32)
/-- C3 (frame shape adapted from b3cc11b): chain 0's final step writes `[slot 0 - 16, slot 0 + 16)` (its slot gets
the HIGH half, third disjunct) and never the leaf tweak `[slot 0 + 16, slot 0 + 32)`, whose high word stays witness
memory (`wleafHigh`); the other chains write from `slot 1` on (first disjunct); pairing stage 1: chain blocks are
written as `chainWr` (second disjunct). -/
def bufferWr (c : LCtx) (i A : Nat) : Prop :=
  (c.bufferSlot c.i0 ≤ A ∧ A < c.bufferEnd i ∧ (c.i0 = 0 → c.bufferSlot 1 ≤ A)) ∨
    (∃ j, c.i0 ≤ j ∧ j < i ∧ c.chainWr j A) ∨
    (c.i0 = 0 ∧ 0 < i ∧ c.bufferSlot 0 - 16 ≤ A ∧ A < c.bufferSlot 0 + 16)
/-- C3: write address of the final step of chain `i` (`slotL`, or 16 below it for chain 0). -/
def outSlot (c : LCtx) (i : Nat) : Nat := c.bufferOffset + outL i
/-- C3 + pairing stage 1: the half of chain `i`'s step-`m` answer the image keeps (chain 0's last step, and every
interior step of a G chain). -/
def stepHigh (i m : Nat) : Bool := decide (m = 6 ∧ i = 0) || (lowerG i && decide (m < 6))
/-- T1: only the encoded slots (chains `i0 .. 41`; chain 42's checksum slot is never read as data) are witness. -/
def bufferOrig (c : LCtx) (s0 : MachineState) : Prop :=
  ∀ i, c.i0 ≤ i → i ≤ 41 → ∀ k < 2, OrigW c.w s0 (c.bufferSlot i + 8*k)
def bufferVal (c : LCtx) (i : Nat) : Digest :=
  if c.bufferSafe i then ClaudeWCT.W9.T3M.wdig c.w (c.bufferSlot i - Verify.WIT) else c.val i


def ok (c : LCtx) : Prop :=
  c.tree < 2 ^ 32 ∧ c.leaf < 2 ^ 32 ∧ c.koff ≤ 16 ∧ c.S6 % 8 = 0 ∧ Verify.WIT + 7664 + 520 ≤ c.S6 ∧
    c.S6 + 1744 ≤ 0x7000 ∧ c.ck < 2 ^ 64 ∧ c.ret = ckSlot c.ck + partLen c.ck ∧ c.i0 ≤ 42 ∧
    c.tree < 2 ^ (T3.hyperW c.lay.val - height c.lay) ∧ c.leaf < 2 ^ height c.lay ∧
    True ∧ True
/-- P0: the top-field dispatches at the exits of chains 17 (`d0`) and 38 (`d1`) need the fixed bit clear. -/
def msbOK (c : LCtx) (i : Nat) : Prop := (i = 17 → c.d0.toNat < 2 ^ 63) ∧ (i = 38 → c.d1.toNat < 2 ^ 63)
instance (c : LCtx) (i : Nat) : Decidable (c.msbOK i) := by unfold msbOK; infer_instance
theorem msbOK_of_ne (c : LCtx) {i : Nat} (h17 : i ≠ 17) (h38 : i ≠ 38) : c.msbOK i :=
  ⟨fun h => absurd h h17, fun h => absurd h h38⟩
/-- Z6 option F: the chain label word `t3` is `packedPrefix - 128` (the label word, low half 0). -/
def x28v (c : LCtx) : Nat := 2 ^ 16 * packedHi c.lay c.tree c.leaf + c.koff
theorem x28v_eq (c : LCtx) (h0 : c.koff = 0) : c.x28v = 2 ^ 16 * packedHi c.lay c.tree c.leaf := by
  unfold x28v; omega
def known (c : LCtx) : List (Reg × Word) :=
  [(.x5, 0), (.x11, 64), (.x13, 989954), (.x19, 3872399363), (.x20, 863236), (.x26, 3459609196449497094),
   (.x28, BitVec.ofNat 64 c.x28v), (.x9, 0x7fc01), (.x27, 0x3fe00), (.x5, 0),
   (.x16, c.d0), (.x17, c.d1), (.x29, 201#64 - BitVec.ofNat 64 c.ck),
   (.x4, BitVec.ofNat 64 c.bufferOffset)]
def kOf (c : LCtx) (t : Nat) : Nat := c.dig (3 * t) + 8 * c.dig (3 * t + 1) + 64 * c.dig (3 * t + 2)
def tb (c : LCtx) (i : Nat) : Nat := triBase (i / 3) (c.dig (3 * (i / 3) + 1)) (c.dig (3 * (i / 3) + 2))
def tB (c : LCtx) (i : Nat) : Nat :=
  if lowRowInl (i / 3) (c.kOf (i / 3)) then lowInlB (i / 3) (c.kOf (i / 3))
  else pcB (i / 3) (c.dig (3 * (i / 3) + 1)) (c.dig (3 * (i / 3) + 2))
def tC (c : LCtx) (i : Nat) : Nat :=
  if lowRowInl (i / 3) (c.kOf (i / 3)) then lowInlC (i / 3) (c.kOf (i / 3))
  else pcC (i / 3) (c.dig (3 * (i / 3) + 1)) (c.dig (3 * (i / 3) + 2))
def tX (c : LCtx) (i : Nat) : Nat :=
  if lowRowInl (i / 3) (c.kOf (i / 3)) then lowInlX (i / 3) (c.kOf (i / 3))
  else pcX (i / 3) (c.dig (3 * (i / 3) + 1)) (c.dig (3 * (i / 3) + 2))
def startPc (c : LCtx) (i : Nat) : Nat :=
  if i = 42 then ckSlot c.ck
  else if i % 3 = 0 then entW (i / 3) (c.kOf (i / 3))
  else if i % 3 = 1 then c.tB i + (if 1 < i ∧ c.dig (i-1) = 7 ∧ c.dig i = 7 then 4 else 0) else c.tC i
def rungPc (c : LCtx) (i m : Nat) : Nat :=
  if i % 3 = 0 ∧ i ≠ 42 ∧ !lowRowInl (i / 3) (c.kOf (i / 3)) then c.tb i + 2 * m + (if i = 0 then 1 else 0)
  else c.startPc i + 3 + 2 * (m - c.dig i) - (if c.dig i = 6 then 1 else 0)
def endPc (c : LCtx) (i : Nat) : Nat :=
  if i = 42 then ckSlot c.ck + partLen c.ck
  else if i % 3 = 0 then c.tB i + (if 0 < i ∧ c.dig i = 7 ∧ c.dig (i+1) = 7 then 4 else 0)
  else if i % 3 = 1 then c.tC i else c.tX i
def Wr (c : LCtx) (i : Nat) (A : Nat) : Prop := c.bufferWr i A

def WrIn (c : LCtx) (i : Nat) (A : Nat) : Prop := c.Wr i A ∨ c.chainWr i A
def Orig0 (c : LCtx) (s0 : MachineState) : Prop :=
  (∀ i, c.i0 ≤ i → i ≤ 42 → ∀ k < 8, OrigW c.w s0 (c.blk i + 8 * k)) ∧ c.bufferOrig s0
def Base (c : LCtx) (s0 : MachineState) (W : Nat → Prop) (acc : List Digest) (s : MachineState) : Prop :=
  (∀ x, x ∉ chainRegs → s.getReg x = s0.getReg x) ∧ Frame s0 s W ∧
    (∀ j < acc.length, DigAt s (c.bufferSlot (c.i0 + j)) (acc.getD j 0))
def ChainIn (c : LCtx) (s0 : MachineState) (i : Nat) (acc : List Digest) (s : MachineState) : Prop :=
  c.Base s0 (c.Wr i) acc s ∧ acc.length = i - c.i0 ∧ Verify.DataOK s0 ∧
    s.pc = pcOf (c.startPc i)
def HdrOk (c : LCtx) (i : Nat) (s : MachineState) : Prop :=
  (s.getMem (BitVec.ofNat 64 (c.blk i + 16))).toNat % 256 = 128 + i + c.koff ∧
    (s.getMem (BitVec.ofNat 64 (c.blk i + 16))).toNat / 2 ^ 16 = packedHi c.lay c.tree c.leaf ∧
    s.getMem (BitVec.ofNat 64 (c.blk i + 24)) = c.padHeader i
def StepInv (c : LCtx) (s0 : MachineState) (i : Nat) (acc : List Digest) (m : Nat) (v : Digest)
    (s : MachineState) : Prop :=
  c.Base s0 (c.WrIn i) acc s ∧ acc.length = i - c.i0 ∧ Verify.DataOK s0 ∧
    c.HdrOk i s ∧ DigAt s (c.vAt i) v ∧ s.getReg .x10 = BitVec.ofNat 64 (c.blk i) ∧
    s.getReg .x12 = BitVec.ofNat 64 (c.oAt i) ∧ s.pc = pcOf (c.rungPc i m)
def PreHash (c : LCtx) (s0 : MachineState) (i : Nat) (acc : List Digest) (m : Nat) (v : Digest)
    (t : MachineState) : Prop :=
  c.Base s0 (c.WrIn i) acc t ∧ acc.length = i - c.i0 ∧ Verify.DataOK s0 ∧
    t.getMem (BitVec.ofNat 64 (c.blk i + 16)) = BitVec.ofNat 64 (c.w0 i + 256 * T3.lowerStepCode m) ∧
    t.getMem (BitVec.ofNat 64 (c.blk i + 24)) = c.padHeader i ∧ DigAt t (c.vAt i) v ∧
    t.getReg .x10 = BitVec.ofNat 64 (c.blk i) ∧
    t.getReg .x12 = BitVec.ofNat 64 (if m = 6 then c.outSlot i else c.oAt i) ∧
    t.pc = pcOf (c.rungPc i m + rLen i m) ∧ fetch vimage t = some (.base .ECALL)
def EndInv (c : LCtx) (s0 : MachineState) (i : Nat) (acc : List Digest) (s : MachineState) : Prop :=
  c.Base s0 (c.Wr (i + 1)) acc s ∧ acc.length = i + 1 - c.i0 ∧
    Verify.DataOK s0 ∧ s.pc = pcOf (c.endPc i)
end LCtx
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
theorem memEval_one (s : MachineState) (k : Addr) (v : E) (a A : Nat) (h : k.eval s = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hA : A < 2 ^ 64) :
    memEval s [(k, v)] (BitVec.ofNat 64 A) = if A = a then v.eval s else s.getMem (BitVec.ofNat 64 A) := by
  rw [memEval_cons, h, memEval_nil]
  by_cases e : A = a
  · subst e; simp
  · rw [if_neg (fun h' => e ((ofNat_inj hA ha).mp h')), if_neg e]
theorem memEval_two (s : MachineState) (k1 k2 : Addr) (v1 v2 : E) (a1 a2 A : Nat)
    (h1 : k1.eval s = BitVec.ofNat 64 a1) (h2 : k2.eval s = BitVec.ofNat 64 a2) (ha1 : a1 < 2 ^ 64)
    (ha2 : a2 < 2 ^ 64) (hA : A < 2 ^ 64) :
    memEval s [(k1, v1), (k2, v2)] (BitVec.ofNat 64 A) =
      if A = a1 then v1.eval s else if A = a2 then v2.eval s else s.getMem (BitVec.ofNat 64 A) := by
  rw [memEval_cons, h1, memEval_one s k2 v2 a2 A h2 ha2 hA]
  by_cases e : A = a1
  · subst e; simp
  · rw [if_neg (fun h' => e ((ofNat_inj hA ha1).mp h')), if_neg e]
theorem replaceByte_toNat (w : BitVec 64) (pos : Nat) (hp : pos < 8) (b : BitVec 8) :
    (replaceByte w pos b).toNat =
      w.toNat % 2 ^ (8 * pos) + 2 ^ (8 * pos) * b.toNat + 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) := by
  have hb := b.isLt
  have hw := w.isLt
  have hlt : w.toNat % 2 ^ (8 * pos) + 2 ^ (8 * pos) * b.toNat + 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) < 2 ^ 64 := by
    have h1 : w.toNat % 2 ^ (8 * pos) < 2 ^ (8 * pos) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) + w.toNat % 2 ^ (8 * pos + 8) = w.toNat := Nat.div_add_mod _ _
    have h3 : 2 ^ (8 * pos + 8) = 2 ^ (8 * pos) * 256 := by rw [Nat.pow_add]
    have h4 : w.toNat % 2 ^ (8 * pos) ≤ w.toNat % 2 ^ (8 * pos + 8) := by
      rw [h3, Nat.mod_mul]; omega
    have h5 : 2 ^ (8 * pos) * b.toNat + w.toNat % 2 ^ (8 * pos) < 2 ^ (8 * pos + 8) := by
      have := Nat.mul_le_mul_left (2 ^ (8 * pos)) (show b.toNat ≤ 255 by omega)
      rw [h3]; omega
    have h6 : 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) ≤ w.toNat := by omega
    have h7 : 2 ^ (8 * pos + 8) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    have h8 : w.toNat / 2 ^ (8 * pos + 8) < 2 ^ 64 / 2 ^ (8 * pos + 8) := by
      apply Nat.div_lt_div_of_lt_of_dvd h7 hw
    have h9 : 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8) + 1) ≤ 2 ^ 64 := by
      have := Nat.mul_le_mul_left (2 ^ (8 * pos + 8)) (show w.toNat / 2 ^ (8 * pos + 8) + 1 ≤ 2 ^ 64 / 2 ^ (8 * pos + 8) by omega)
      rwa [Nat.mul_div_cancel' h7] at this
    rw [Nat.mul_add, Nat.mul_one] at h9
    omega
  have key : replaceByte w pos b = BitVec.ofNat 64
      (w.toNat % 2 ^ (8 * pos) + 2 ^ (8 * pos) * b.toNat + 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8))) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    unfold replaceByte
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    have e : w.toNat % 2 ^ (8 * pos) + 2 ^ (8 * pos) * b.toNat + 2 ^ (8 * pos + 8) * (w.toNat / 2 ^ (8 * pos + 8)) =
        2 ^ (8 * pos) * (2 ^ 8 * (w.toNat / 2 ^ (8 * pos + 8)) + b.toNat) + w.toNat % 2 ^ (8 * pos) := by
      rw [Nat.pow_add]; ring
    rw [e, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [← BitVec.testBit_toNat]
    by_cases h1 : j < 8 * pos
    · simp [h1, show j < pos * 8 by omega]
    · by_cases h2 : j - 8 * pos < 8
      · have : Nat.testBit 255 (j - pos * 8) = true := by
          have : j - pos * 8 < 8 := by omega
          interval_cases (j - pos * 8) <;> decide +kernel
        simp [h1, show ¬ j < pos * 8 by omega, show j - pos * 8 < 64 by omega, this,
          show j - 8 * pos = j - pos * 8 by omega]
        intro h; omega
      · have : Nat.testBit 255 (j - pos * 8) = false := by
          apply Nat.testBit_lt_two_pow
          exact lt_of_lt_of_le (show 255 < 2 ^ 8 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hb' : b.toNat.testBit (j - pos * 8) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h1, h2, show ¬ j < pos * 8 by omega, this, hb', show j - 8 * pos - 8 + (8 * pos + 8) = j by omega]
  rw [key, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
theorem mergeByteZero (a p q : Nat) (ha : a % 256 = 0) (hp : p < 256) (hq : q < 256) :
    StoreKind.merge .b (BitVec.ofNat 64 (a+p)) 0 (BitVec.ofNat 64 q) = BitVec.ofNat 64 (a+q) := by
  apply BitVec.eq_of_toNat_eq
  simp only [StoreKind.merge]
  rw [replaceByte_toNat _ _ (by decide)]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  norm_num only
  omega
set_option maxRecDepth 100000 in
theorem mergeByteBias (a p q : Nat) (ha : a % 256 = 0) (hp : p < 256) (hq : q < 256) :
    StoreKind.merge .b (BitVec.ofNat 64 (SigGolfCandidate.T3.ftsBias (a+p+1))) 0 (BitVec.ofNat 64 q) =
      BitVec.ofNat 64 (SigGolfCandidate.T3.ftsBias (a+q+1)) := by
  have h (n : Nat) : BitVec.ofNat 64 (SigGolfCandidate.T3.ftsBias (n+1)) =
      BitVec.ofNat 64 (n+(2^64-1045961009583900160)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [SigGolfCandidate.T3.ftsBias, BitVec.toNat_ofNat, Nat.mod_mod]
    exact congrArg (fun a : Nat => a % 2^64) (by omega :
      n + 1 + 2^64 - 1045961009583900161 = n + (2^64 - 1045961009583900160))
  rw [h,h]
  have ha' : (a+(2^64-1045961009583900160)) % 256 = 0 := by
    rw [Nat.add_mod, ha]
    norm_num
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    mergeByteZero (a+(2^64-1045961009583900160)) p q ha' hp hq
theorem stepByte (w : Word) (L J m : Nat) (hL : L < 256) (hm : m < 256) (hJ : J < 2 ^ 48)
    (h1 : w.toNat % 256 = L) (h2 : w.toNat / 2 ^ 16 = J) :
    StoreKind.merge .b w 1 (BitVec.ofNat 64 m) = BitVec.ofNat 64 (L + 256 * m + 2 ^ 16 * J) := by
  apply BitVec.eq_of_toNat_eq
  simp only [StoreKind.merge]
  rw [replaceByte_toNat _ _ (by omega)]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show L + 256 * m + 2 ^ 16 * J < 2 ^ 64 by omega)]
  generalize w.toNat = x at *
  norm_num at h1 h2 ⊢
  omega
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
namespace LCtx
theorem lowerSlot_props (i : Nat) (hi : i ≤ 42) :
    lowerSlot i % 8 = 0 ∧ 16 ≤ lowerSlot i ∧ lowerSlot i ≤ 2184 ∧ (0 < i → lowerSlot i ≤ 2120) := by
  unfold lowerSlot; split_ifs <;> omega
theorem blk_props (c : LCtx) (hc : c.ok) (i : Nat) (hi : i ≤ 42) :
    c.blk i % 8 = 0 ∧ Verify.WIT + 7664 + 16 ≤ c.blk i ∧ c.blk i + 80 ≤ 0x7000 := by
  obtain ⟨-, -, -, h64, hlo, hhi, -⟩ := hc
  have := lowerSlot_props i hi
  unfold blk Verify.WIT at *; refine ⟨?_, ?_, ?_⟩ <;> omega
theorem vAt_eq (c : LCtx) (i : Nat) : c.vAt i = c.blk i + (if lowerG i then 0 else 48) := by
  unfold vAt gVal; cases lowerG i <;> simp
theorem vAt_bound (c : LCtx) (i : Nat) : (c.vAt i + 16 ≤ c.blk i + 16 ∧ c.blk i ≤ c.vAt i) ∨
    (c.blk i + 48 = c.vAt i) := by
  rw [vAt_eq]; cases lowerG i <;> simp
theorem oAt_props (c : LCtx) (hc : c.ok) (i : Nat) (hi : i ≤ 42) :
    c.oAt i % 8 = 0 ∧ Verify.WIT + 7664 ≤ c.oAt i ∧ c.oAt i + 32 ≤ 0x7000 ∧ c.oAt i + 16 ≤ c.vAt i + 16 ∧
      c.vAt i + 16 ≤ c.oAt i + 32 ∧ (lowerG i = true → c.oAt i + 16 = c.vAt i) ∧
      (lowerG i = false → c.oAt i = c.vAt i) := by
  have hb := c.blk_props hc i hi
  rw [vAt_eq]; unfold oAt
  cases h : lowerG i <;> simp <;> omega
/-- Every byte a chain writes lies in its layer's chain area (chain 0's destination spills 16 bytes past it). -/
theorem chainWr_range (c : LCtx) (hc : c.ok) {j A : Nat} (hj : j ≤ 42) (h : c.chainWr j A) :
    c.S6 - 520 ≤ A ∧ A < c.S6 - 520 + 2248 + (if j = 0 then 16 else 0) := by
  have hlo := hc.2.2.2.2.1
  have := lowerSlot_props j hj
  unfold chainWr oAt blk at h
  simp only [lowerG, lowerSlot, decide_eq_true_eq] at h this ⊢
  split_ifs at h this ⊢ <;> omega
theorem chainWr_range' (c : LCtx) {j A : Nat} (hj : j ≤ 42) (h : c.chainWr j A) :
    c.S6 - 520 ≤ A ∧ A < c.S6 - 520 + 2264 := by
  have := lowerSlot_props j hj
  unfold chainWr oAt blk at h
  simp only [lowerG, lowerSlot, decide_eq_true_eq] at h this ⊢
  split_ifs at h this ⊢ <;> omega
/-- Coarse shape of the chain frame (the chain blocks lumped into the chain area). -/
theorem Wr_range (c : LCtx) {i A : Nat} (hi : i ≤ 43) (h : c.Wr i A) :
    (c.bufferSlot c.i0 ≤ A ∧ A < c.bufferEnd i ∧ (c.i0 = 0 → c.bufferSlot 1 ≤ A)) ∨
      (c.S6 - 520 ≤ A ∧ A < c.S6 - 520 + 2264) ∨
      (c.i0 = 0 ∧ 0 < i ∧ c.bufferSlot 0 - 16 ≤ A ∧ A < c.bufferSlot 0 + 16) := by
  rcases h with h | ⟨j, -, hji, hj⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (c.chainWr_range' (by omega) hj))
  · exact Or.inr (Or.inr h)
/-- Pairing stage 1: a chain processed earlier never wrote a byte of a later chain's 64-byte block. -/
theorem chainWr_disj (c : LCtx) {j k A : Nat} (hjk : j < k) (hk : k ≤ 42) (h : c.chainWr j A) :
    A < c.blk k ∨ c.blk k + 64 ≤ A := by
  unfold chainWr oAt blk at h
  unfold blk
  simp only [lowerG, lowerSlot, decide_eq_true_eq] at h ⊢
  split_ifs at h ⊢ <;> omega
/-- A chain's own writes miss its pads and its header pad word. -/
theorem chainWr_self (c : LCtx) (hc : c.ok) {i A : Nat} (hi : i ≤ 42) (h : c.chainWr i A) :
    ¬ (c.blk i + (if lowerG i then 32 else 0) ≤ A ∧ A < c.blk i + (if lowerG i then 32 else 0) + 16) ∧
    ¬ (c.blk i + (if lowerG i then 48 else 32) ≤ A ∧ A < c.blk i + (if lowerG i then 48 else 32) + 16) ∧
    ¬ (c.blk i + 24 ≤ A ∧ A < c.blk i + 32) := by
  have hb := c.blk_props hc i hi
  unfold chainWr oAt at h
  cases hg : lowerG i <;> simp [hg] at h ⊢ <;> omega
theorem slotL_mono (i j : Nat) (h : i ≤ j) : slotL i ≤ slotL j := by unfold slotL; split_ifs <;> omega
theorem slotL_props (i : Nat) (hi : i ≤ 42) : slotL i % 16 = 0 ∧ 784 ≤ slotL i ∧ slotL i + 32 ≤ 0x5E0 := by
  unfold slotL; split <;> omega
theorem bufferSlot_props (c : LCtx) (i : Nat) (hi : i ≤ 42) :
    c.bufferSlot i % 8 = 0 ∧ 15384 ≤ c.bufferSlot i ∧ c.bufferSlot i + 32 ≤ 26240 := by
  have hb : 11128 ≤ ClaudeWCT.W9.T3M.leafBufferBase c.lay ∧
      ClaudeWCT.W9.T3M.leafBufferBase c.lay ≤ 21248 ∧
      ClaudeWCT.W9.T3M.leafBufferBase c.lay % 8 = 0 := by
    generalize c.lay = lay
    fin_cases lay <;> decide +kernel
  have hs := slotL_props i hi
  unfold bufferSlot bufferOffset Verify.WIT
  omega

theorem bufferEnd_bounds (c : LCtx) (i : Nat) :
    c.bufferSlot i ≤ c.bufferEnd i ∧ c.bufferEnd i ≤ c.bufferSlot i + 16 := by
  unfold bufferEnd; split <;> omega

theorem bufferEnd_mono (c : LCtx) (i : Nat) : c.bufferEnd i ≤ c.bufferEnd (i+1) := by
  have h := c.bufferEnd_bounds i
  have h' := c.bufferEnd_bounds (i+1)
  unfold bufferSlot slotL at *
  split_ifs at * <;> omega

theorem bufferWr_mono (c : LCtx) (i A : Nat) : c.bufferWr i A → c.bufferWr (i+1) A := by
  intro h
  have hm := c.bufferEnd_mono i
  unfold bufferWr at *
  rcases h with h | ⟨j, hj0, hji, hj⟩ | h
  · left; exact ⟨h.1, by omega, h.2.2⟩
  · right; left; exact ⟨j, hj0, by omega, hj⟩
  · right; right; omega

theorem bufferWr_copy (c : LCtx) (i A : Nat) (hi0 : c.i0 ≤ i) (hiz : 0 < i)
    (hlo : c.bufferSlot i ≤ A) (hhi : A < c.bufferSlot i + 16) : c.bufferWr (i+1) A := by
  have h := c.bufferEnd_bounds (i+1)
  have hmon := slotL_mono c.i0 i hi0
  unfold bufferWr bufferSlot at *
  left
  unfold slotL at *
  split_ifs at * <;> omega

theorem bufferWr_hash (c : LCtx) (i A : Nat) (hi0 : c.i0 ≤ i) (hiz : 0 < i) (hn : c.dig i ≠ 7)
    (hlo : c.bufferSlot i ≤ A) (hhi : A < c.bufferSlot i + 32) : c.bufferWr (i+1) A := by
  have he : c.bufferEnd (i+1) = c.bufferSlot (i+1) + (if 0 < i then 16 else 0) := by
    simp only [bufferEnd, Nat.add_sub_cancel]
    split_ifs <;> omega
  have hmon := slotL_mono c.i0 i hi0
  unfold bufferWr
  left
  rw [he]
  unfold bufferSlot slotL at *
  split_ifs at * <;> omega

theorem outSlot_ne (c : LCtx) (i : Nat) (hi : i ≠ 0) : c.outSlot i = c.bufferSlot i := by
  unfold outSlot bufferSlot outL; rw [if_neg hi]
theorem outSlot_zero (c : LCtx) : c.outSlot 0 + 16 = c.bufferSlot 0 := by
  unfold outSlot bufferSlot outL slotL; simp
theorem bufferWr_hash0 (c : LCtx) (A : Nat) (hi0 : c.i0 = 0)
    (hlo : c.outSlot 0 ≤ A) (hhi : A < c.outSlot 0 + 32) : c.bufferWr 1 A := by
  have e := c.outSlot_zero
  unfold bufferWr
  right; right; omega
theorem stepHigh_lt (i m : Nat) (hm : m < 6) : stepHigh i m = lowerG i := by
  unfold stepHigh; cases lowerG i <;> simp <;> omega
theorem stepHigh_six (i : Nat) : stepHigh i 6 = decide (i = 0) := by
  unfold stepHigh; simp
theorem bufferSafe_end (c : LCtx) (i : Nat) (hs : c.bufferSafe i) :
    c.bufferEnd i = c.bufferSlot i := by
  rcases hs.2 with h | h | h
  · simp [bufferEnd,h]
  · simp [bufferEnd,h]
  · simp [bufferEnd,h.2.2]

theorem bufferSafe_protected (c : LCtx) (hc : c.ok) (i A : Nat) (hi : i ≤ 42) (hs : c.bufferSafe i)
    (hb : c.blk 0 + 64 ≤ c.bufferSlot 0) (ha : c.bufferSlot i ≤ A) : ¬c.bufferWr i A := by
  rw [bufferWr,c.bufferSafe_end i hs]
  rintro (h | ⟨j, -, hji, hj⟩ | h)
  · unfold bufferSlot slotL at *; split_ifs at * <;> omega
  · have hr := c.chainWr_range hc (by omega) hj
    have h0 : c.blk 0 = c.S6 - 520 + 2184 := rfl
    have hz : i ≠ 0 := by omega
    unfold bufferSlot slotL at *
    split_ifs at * <;> omega
  · unfold bufferSlot slotL at *; split_ifs at * <;> omega

theorem bufferVal_at {c : LCtx} (hc : c.ok) {s0 t : MachineState} (h0 : c.bufferOrig s0)
    {i : Nat} (hi : c.i0 ≤ i ∧ i ≤ 42) (hs : c.bufferSafe i)
    (hb : c.blk 0 + 64 ≤ c.bufferSlot 0) (hF : Frame s0 t (c.bufferWr i)) :
    DigAt t (c.bufferSlot i) (c.bufferVal i) := by
  have hp := c.bufferSlot_props i hi.2
  have hi41 : i ≤ 41 := by rcases hs.2 with h | h | h <;> omega
  have o0 := h0 i hi.1 hi41 0 (by omega)
  have o1 := h0 i hi.1 hi41 1 (by omega)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at o0 o1
  have f0 := hF (c.bufferSlot i) (by omega) (c.bufferSafe_protected hc i _ hi.2 hs hb (by omega))
  have f1 := hF (c.bufferSlot i+8) (by omega) (c.bufferSafe_protected hc i _ hi.2 hs hb (by omega))
  have hW : Verify.WIT ≤ c.bufferSlot i := by unfold Verify.WIT; omega
  have t0 : OrigW c.w t (c.bufferSlot i) := by unfold OrigW at *; rw [f0]; exact o0
  have t1 : OrigW c.w t (c.bufferSlot i+8) := by unfold OrigW at *; rw [f1]; exact o1
  rw [bufferVal,if_pos hs]
  exact DigAt_origW t0 t1 hW
theorem bufferSlot_mono (c : LCtx) (i j : Nat) (h : i ≤ j) :
    c.bufferSlot i ≤ c.bufferSlot j := by
  have := slotL_mono i j h
  unfold bufferSlot
  omega

theorem bufferSlot_gap (c : LCtx) (i j : Nat) (h : i < j) :
    c.bufferSlot i + 16 ≤ c.bufferSlot j := by
  unfold bufferSlot slotL
  split_ifs <;> omega

theorem bufferArea_slot (c : LCtx) : c.S6 - 520 + 2248 ≤ c.bufferSlot 0 := by
  have hs : c.bufferSlot 0 = Verify.WIT + ClaudeWCT.W9.T3M.leafBufferBase c.lay := by
    unfold bufferSlot bufferOffset Verify.WIT
    rw [show slotL 0 = 784 from rfl]
    have : 11128 ≤ ClaudeWCT.W9.T3M.leafBufferBase c.lay := by
      generalize c.lay = lay; fin_cases lay <;> decide +kernel
    omega
  rw [hs]
  exact c.bufferBound
theorem bufferBound_slot (c : LCtx) : c.blk 0 + 64 ≤ c.bufferSlot 0 := by
  have := c.bufferArea_slot
  unfold blk; rw [show lowerSlot 0 = 2184 from rfl]; omega

theorem block_before_buffer (c : LCtx) (i j : Nat) (hi : i ≤ 42) : c.blk i + 64 ≤ c.bufferSlot j := by
  have h := c.bufferArea_slot
  have hm := c.bufferSlot_mono 0 j (by omega)
  have := lowerSlot_props i hi
  unfold blk at *
  omega

theorem block_gap_buffer (c : LCtx) (i j : Nat) (hi : 0 < i) (hi42 : i ≤ 42) :
    c.blk i + 80 ≤ c.bufferSlot j := by
  have h := c.bufferArea_slot
  have hm := c.bufferSlot_mono 0 j (by omega)
  have := (lowerSlot_props i hi42).2.2.2 hi
  unfold blk at *
  omega

theorem bufferE_eval' (c : LCtx) {s : MachineState}
    (h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset) (k : Nat) :
    (addC (.reg .x4) (BitVec.ofNat 64 k)).eval s = BitVec.ofNat 64 (c.bufferOffset + k) := by
  rw [addC_eval]
  simp only [E.eval, h4, ofNat_add_ofNat]
theorem bufferE_eval (c : LCtx) {s : MachineState}
    (h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset) (i : Nat) :
    (addC (.reg .x4) (BitVec.ofNat 64 (slotL i))).eval s = BitVec.ofNat 64 (c.bufferSlot i) := by
  rw [addC_eval]
  simp only [E.eval, h4, ofNat_add_ofNat, bufferSlot]

theorem bufferAddr_eval (c : LCtx) {s : MachineState}
    (h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset) (i k : Nat) :
    (⟨some (.reg .x4), BitVec.ofNat 64 (slotL i+k)⟩ : Addr).eval s =
      BitVec.ofNat 64 (c.bufferSlot i+k) := by
  simp only [Addr.eval, E.eval, h4, ofNat_add_ofNat, bufferSlot, Nat.add_assoc]

theorem WrIn_next (c : LCtx) (i A : Nat) (hi0 : c.i0 ≤ i) (hi42 : i ≤ 42)
    (h : c.WrIn i A) : c.Wr (i+1) A := by
  rcases h with h | h
  · exact c.bufferWr_mono i A h
  · exact Or.inr (Or.inl ⟨i, hi0, by omega, h⟩)

theorem bufferOffset_eq (c : LCtx) : c.bufferOffset = c.S6 + 944 := c.tpEq
theorem base_off (c : LCtx) (hc : c.ok) (i : Nat) (hi : i ≤ 42) (k : Nat) (hk : k ≤ 80) :
    BitVec.ofNat 64 c.bufferOffset + (offL i + BitVec.ofNat 64 k) = BitVec.ofNat 64 (c.blk i + k) := by
  obtain ⟨-, -, -, -, hlo, hhi, -⟩ := hc
  have := lowerSlot_props i hi
  rw [c.bufferOffset_eq]
  unfold offL blk
  rw [ofNat_add_off _ _ _ _ (by omega) (by omega), show c.S6 + 944 + lowerSlot i - 1464 = c.S6 - 520 + lowerSlot i by
    omega]
theorem base_off0 (c : LCtx) (hc : c.ok) (i : Nat) (hi : i ≤ 42) :
    BitVec.ofNat 64 c.bufferOffset + offL i = BitVec.ofNat 64 (c.blk i) := by
  obtain ⟨-, -, -, -, hlo, hhi, -⟩ := hc
  have := lowerSlot_props i hi
  rw [c.bufferOffset_eq]
  unfold offL blk
  rw [ofNat_add_off0 _ _ _ (by omega) (by omega), show c.S6 + 944 + lowerSlot i - 1464 = c.S6 - 520 + lowerSlot i by
    omega]
/-- The hash destination register of an interior step (`gOut`). -/
theorem oAt_eval (c : LCtx) (hc : c.ok) (i : Nat) (hi : i ≤ 42) (x : Word) (hx : x = BitVec.ofNat 64 (c.blk i)) :
    x + gOut (lowerG i) = BitVec.ofNat 64 (c.oAt i) := by
  have hb := c.blk_props hc i hi
  subst hx
  unfold oAt
  cases hg : lowerG i
  · simp only [Bool.false_eq_true, if_false]
    rw [show gOut false = BitVec.ofNat 64 48 from rfl, ofNat_add_ofNat]
  · simp only [if_true]
    rw [show gOut true = BitVec.ofNat 64 18446744073709551600 by unfold gOut; rfl, BitVec.ofNat_add_ofNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show c.blk i + 18446744073709551600 = (c.blk i - 16) + 2^64 by omega,
      Nat.add_mod_right]
theorem known_get (c : LCtx) {s : MachineState} (h : ∀ p ∈ c.known, s.getReg p.1 = p.2) {r : Reg} {v : Word}
    (hm : (r, v) ∈ c.known) : s.getReg r = v := h _ hm
theorem w0_hdr0 (c : LCtx) (hc : c.ok) (i m : Nat) (hi : i ≤ 42) (hm : m < 8) :
    BitVec.ofNat 64 (c.w0 i + 256 * T3.lowerStepCode m) = (chainHeader c.lay c.tree c.leaf (i + c.koff) m).extractLsb' 0 64 := by
  rw [chainHeader_low_bounded _ _ _ _ _ (by have := hc.2.2.1; omega) hm
    hc.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.1]
  congr 1; unfold w0; omega
theorem w0_lt (c : LCtx) (hc : c.ok) (i m : Nat) (hi : i ≤ 42) (hm : m < 256) : c.w0 i + 256 * m < 2 ^ 64 := by
  obtain ⟨-, -, hk, -⟩ := hc
  have hh := packedHi_lt c.lay c.tree c.leaf
  unfold w0 packedPrefix; omega
theorem w1_lt (c : LCtx) : c.w1 < 2 ^ 64 := hdr1_lt _ _
set_option maxRecDepth 20000 in
theorem chain_hashInput (c : LCtx) (hc : c.ok) (i m : Nat) (hi : i ≤ 42) (hm : m < 8) (v : Digest)
    (t : MachineState) (h10 : t.getReg .x10 = BitVec.ofNat 64 (c.blk i))
    (h11 : t.getReg .x11 = BitVec.ofNat 64 (64 * (0 + 1)))
    (hp0 : DigAt t (c.pad0At i) (c.pad0 i)) (hp1 : DigAt t (c.pad1At i) (c.pad1 i))
    (h16 : t.getMem (BitVec.ofNat 64 (c.blk i + 16)) = BitVec.ofNat 64 (c.w0 i + 256 * T3.lowerStepCode m))
    (h24 : t.getMem (BitVec.ofNat 64 (c.blk i + 24)) = c.padHeader i)
    (hv : DigAt t (c.vAt i) v) :
    hashInput t = toQ (chainInputL c.lay c.tree c.leaf (i + c.koff) m (c.pad0 i) (c.pad1 i) (c.padHeader i) v
      (lowerG i)) := by
  obtain ⟨h64, hlo, hhi⟩ := c.blk_props hc i hi
  apply hashInput_toQ t _ 0 (c.blk i) (chainInputL_length _ _ _ _ _ _ _ _ _ _) h10 (by omega) (by omega) h11
    (by norm_num)
  rw [wordsOf_chainInputL, show 8 * (0 + 1) = 2 + (2 + (2 + 2)) from rfl, readWords_add, readWords_add,
    readWords_add, readWords_two, readWords_two, readWords_two, readWords_two]
  rw [vAt_eq] at hv
  simp only [pad0At, pad1At] at hp0 hp1
  split
  · rename_i hg
    simp only [hg, if_true, Nat.add_zero] at hv hp0 hp1
    rw [hv.1, hv.2, show c.blk i + 8 * 2 = c.blk i + 16 by ring, h16,
      show c.blk i + 16 + 8 = c.blk i + 24 by ring, h24,
      show c.blk i + 16 + 8 * 2 = c.blk i + 32 by ring, hp0.1, hp0.2,
      show c.blk i + 32 + 8 * 2 = c.blk i + 48 by ring, hp1.1, hp1.2, w0_hdr0 c hc i m hi hm]
    rfl
  · rename_i hg
    simp only [hg, Bool.false_eq_true, if_false, Nat.add_zero] at hv hp0 hp1
    rw [hp0.1, hp0.2, show c.blk i + 8 * 2 = c.blk i + 16 by ring, h16,
      show c.blk i + 16 + 8 = c.blk i + 24 by ring, h24,
      show c.blk i + 16 + 8 * 2 = c.blk i + 32 by ring, hp1.1, hp1.2,
      show c.blk i + 32 + 8 * 2 = c.blk i + 48 by ring, hv.1, hv.2, w0_hdr0 c hc i m hi hm]
    rfl
end LCtx
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
namespace LCtx
theorem orig_frame {c : LCtx} {s0 t : MachineState} {W : Nat → Prop} (hF : Frame s0 t W) (h0 : c.Orig0 s0)
    (hc : c.ok) {i k : Nat} (hi : c.i0 ≤ i ∧ i ≤ 42) (hk : k < 8) (hW : ¬ W (c.blk i + 8 * k)) :
    OrigW c.w t (c.blk i + 8 * k) := by
  have := (c.blk_props hc i hi.2)
  unfold OrigW
  rw [hF _ (by omega) hW]
  exact h0.1 i hi.1 hi.2 k hk
/-- Pairing stage 1: no chain processed before chain `i` (nor a buffer write) touched chain `i`'s block. -/
theorem notWr_block (c : LCtx) (hc : c.ok) {i A : Nat} (hi : c.i0 ≤ i ∧ i ≤ 42) (h1 : c.blk i ≤ A)
    (h2 : A < c.blk i + 64) : ¬ c.Wr i A := by
  have hbb := c.block_before_buffer i c.i0 hi.2
  have harea := c.bufferArea_slot
  have hls := lowerSlot_props i hi.2
  rintro (h | ⟨j, -, hji, hj⟩ | h)
  · omega
  · rcases c.chainWr_disj hji hi.2 hj with h' | h' <;> omega
  · have : 0 < i := h.2.1
    have := hls.2.2.2 this
    unfold blk at h1 h2
    omega
theorem orig_at {c : LCtx} {s0 t : MachineState} {W : Nat → Prop} (hF : Frame s0 t W) (h0 : c.Orig0 s0)
    (hc : c.ok) {i A : Nat} (hi : c.i0 ≤ i ∧ i ≤ 42) (hA1 : c.blk i ≤ A) (hA2 : A + 8 ≤ c.blk i + 64)
    (hA8 : (A - c.blk i) % 8 = 0) (hW : ¬ W A) : OrigW c.w t A := by
  have e : A = c.blk i + 8 * ((A - c.blk i) / 8) := by omega
  rw [e] at hW ⊢
  exact orig_frame hF h0 hc hi (by omega) hW
theorem dig_at {c : LCtx} {s0 t : MachineState} {W : Nat → Prop} (hF : Frame s0 t W) (h0 : c.Orig0 s0)
    (hc : c.ok) {i A : Nat} (hi : c.i0 ≤ i ∧ i ≤ 42) (hA1 : c.blk i ≤ A) (hA2 : A + 16 ≤ c.blk i + 64)
    (hA8 : (A - c.blk i) % 8 = 0) (hW0 : ¬ W A) (hW1 : ¬ W (A + 8)) :
    DigAt t A (ClaudeWCT.W9.T3M.wdig c.w (A - Verify.WIT)) := by
  have hb := c.blk_props hc i hi.2
  exact DigAt_origW (orig_at hF h0 hc hi hA1 (by omega) hA8 hW0) (orig_at hF h0 hc hi (by omega) (by omega)
    (by omega) hW1) (by omega)
theorem pads_at {c : LCtx} {s0 t : MachineState} (hc : c.ok) (h0 : c.Orig0 s0) {i : Nat}
    (hi : c.i0 ≤ i ∧ i ≤ 42) (hF : Frame s0 t (c.WrIn i)) :
    DigAt t (c.pad0At i) (c.pad0 i) ∧ DigAt t (c.pad1At i) (c.pad1 i) := by
  have hb := c.blk_props hc i hi.2
  unfold pad0 pad1
  by_cases hg : lowerG i = true
  · have e0 : c.pad0At i = c.blk i + 32 := by simp [pad0At, hg]
    have e1 : c.pad1At i = c.blk i + 48 := by simp [pad1At, hg]
    have nc : ∀ A, c.chainWr i A → A < c.blk i + 24 := by
      intro A h; unfold chainWr oAt at h; simp only [hg, if_true] at h; omega
    have nW : ∀ A, c.blk i + 32 ≤ A → A < c.blk i + 64 → ¬ c.WrIn i A := by
      intro A h1 h2 hw
      rcases hw with hw | hw
      · exact c.notWr_block hc hi (by omega) h2 hw
      · have := nc A hw; omega
    rw [e0, e1]
    exact ⟨dig_at hF h0 hc hi (by omega) (by omega) (by omega) (nW _ (by omega) (by omega)) (nW _ (by omega) (by omega)),
      dig_at hF h0 hc hi (by omega) (by omega) (by omega) (nW _ (by omega) (by omega)) (nW _ (by omega) (by omega))⟩
  · have e0 : c.pad0At i = c.blk i := by simp [pad0At, hg]
    have e1 : c.pad1At i = c.blk i + 32 := by simp [pad1At, hg]
    have nc : ∀ A, c.chainWr i A → (c.blk i + 16 ≤ A ∧ A < c.blk i + 24) ∨ c.blk i + 48 ≤ A := by
      intro A h; unfold chainWr oAt at h; simp only [hg, Bool.false_eq_true, if_false] at h; omega
    have nW : ∀ A, c.blk i ≤ A → A < c.blk i + 48 → (A < c.blk i + 16 ∨ c.blk i + 32 ≤ A) → ¬ c.WrIn i A := by
      intro A h1 h2 h3 hw
      rcases hw with hw | hw
      · exact c.notWr_block hc hi h1 (by omega) hw
      · have := nc A hw; omega
    rw [e0, e1]
    exact ⟨dig_at hF h0 hc hi (by omega) (by omega) (by omega) (nW _ (by omega) (by omega) (by omega))
        (nW _ (by omega) (by omega) (by omega)),
      dig_at hF h0 hc hi (by omega) (by omega) (by omega) (nW _ (by omega) (by omega) (by omega))
        (nW _ (by omega) (by omega) (by omega))⟩
theorem rungPc_succ (c : LCtx) (i m : Nat) (hd : c.dig i ≤ m) : c.rungPc i (m + 1) = c.rungPc i m + 2 := by
  unfold rungPc; split_ifs <;> omega
theorem dig_lt (c : LCtx) (hc : c.ok) (i : Nat) (hi : i < 42) : c.dig i < 8 := by
  unfold dig; split_ifs <;> omega
theorem dig42 (c : LCtx) : c.dig 42 = c.ck := by unfold dig; simp
set_option maxHeartbeats 1000000 in
theorem rungPc_end (c : LCtx) (i : Nat) (hi : i ≤ 42) (hd : c.dig i < 7) : c.rungPc i 6 + rLen i 6 + 1 = c.endPc i := by
  have hl : rLen i 6 = if i = 0 then 1 else 2 := by unfold rLen; by_cases h : i = 0 <;> simp [h]
  rw [hl]
  by_cases h42 : i = 42
  · subst h42
    have e := c.dig42
    unfold rungPc endPc startPc partLen
    simp only [show ¬ (42 % 3 = 0 ∧ (42 : Nat) ≠ 42) by decide +kernel, if_false, if_true, e,
      if_neg (show (42 : Nat) ≠ 0 by decide)] at hd ⊢
    split_ifs <;> omega
  · have e0 : i % 3 = 0 → c.dig (3 * (i / 3)) = c.dig i := fun h => by rw [show 3 * (i / 3) = i by omega]
    have e1 : i % 3 = 1 → c.dig (3 * (i / 3) + 1) = c.dig i := fun h => by rw [show 3 * (i / 3) + 1 = i by omega]
    have e2 : i % 3 = 2 → c.dig (3 * (i / 3) + 2) = c.dig i := fun h => by rw [show 3 * (i / 3) + 2 = i by omega]
    have hd0 : c.dig (3 * (i / 3)) < 8 := by unfold dig; split_ifs <;> omega
    have hd1 : c.dig (3 * (i / 3) + 1) < 8 := by unfold dig; split_ifs <;> omega
    have hd2 : c.dig (3 * (i / 3) + 2) < 8 := by unfold dig; split_ifs <;> omega
    have hk0 : c.kOf (i / 3) % 8 = c.dig (3 * (i / 3)) := by unfold kOf; omega
    have hk1 : c.kOf (i / 3) / 8 % 8 = c.dig (3 * (i / 3) + 1) := by unfold kOf; omega
    have hk2 : c.kOf (i / 3) / 64 = c.dig (3 * (i / 3) + 2) := by unfold kOf; omega
    have h0n : i = 0 → lowRowInl (i / 3) (c.kOf (i / 3)) = false := fun h => by
      subst h; simp [lowRowInl, ClaudeWCT.WCT9.CanonicalPolicy.lowRowInl, ClaudeWCT.WCT9.CanonicalPolicy.lowInlMask]
    cases hri : lowRowInl (i / 3) (c.kOf (i / 3))
    · have hrf : lowRowInl (i / 3) (c.kOf (i / 3)) ≠ true := by rw [hri]; decide
      by_cases hm0 : i % 3 = 0
      · have hc : i % 3 = 0 ∧ i ≠ 42 ∧ (!lowRowInl (i / 3) (c.kOf (i / 3))) = true := ⟨hm0, h42, by rw [hri]; rfl⟩
        have := e0 hm0
        simp only [rungPc, endPc, tb, tB, pcB, if_pos hc, if_neg h42, if_pos hm0, if_neg hrf]
        split_ifs <;> omega
      · have hc : ¬(i % 3 = 0 ∧ i ≠ 42 ∧ (!lowRowInl (i / 3) (c.kOf (i / 3))) = true) := fun h => hm0 h.1
        by_cases hm1 : i % 3 = 1
        · have := e1 hm1
          simp only [rungPc, endPc, startPc, tB, tC, pcC, partLen, if_neg hc, if_neg h42, if_neg hm0, if_pos hm1, if_neg hrf]
          split_ifs <;> omega
        · have hm2 : i % 3 = 2 := by omega
          have := e2 hm2
          simp only [rungPc, endPc, startPc, tC, tX, pcX, partLen, if_neg hc, if_neg h42, if_neg hm0, if_neg hm1, if_neg hrf]
          split_ifs <;> omega
    · have hi0 : i ≠ 0 := fun h => by rw [h0n h] at hri; cases hri
      have hc : ¬(i % 3 = 0 ∧ i ≠ 42 ∧ (!lowRowInl (i / 3) (c.kOf (i / 3))) = true) := by simp [hri]
      by_cases hm0 : i % 3 = 0
      · have := e0 hm0
        simp only [rungPc, endPc, startPc, tB, lowInlB, hk0, hk1, hk2, partLen, if_neg hc, if_neg h42, if_pos hm0, if_pos hri, if_neg hi0]
        split_ifs <;> omega
      · by_cases hm1 : i % 3 = 1
        · have := e1 hm1
          simp only [rungPc, endPc, startPc, tB, tC, lowInlC, hk0, hk1, hk2, partLen, if_neg hc, if_neg h42, if_neg hm0, if_pos hm1, if_pos hri, if_neg hi0]
          split_ifs <;> omega
        · have hm2 : i % 3 = 2 := by omega
          have := e2 hm2
          simp only [rungPc, endPc, startPc, tC, tX, lowInlX, hk0, hk1, hk2, partLen, if_neg hc, if_neg h42, if_neg hm0, if_neg hm1, if_pos hri, if_neg hi0]
          split_ifs <;> omega
theorem prehash_step (c : LCtx) (hc : c.ok) (s0 : MachineState) (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (h0 : c.Orig0 s0) (i m : Nat) (hi : c.i0 ≤ i ∧ i ≤ 42) (hm : m ≤ 6) (hd : c.dig i ≤ m)
    (acc : List Digest) (v : Digest) (t : MachineState) (ht : c.PreHash s0 i acc m v t) :
    t.getReg .x5 = 0 ∧ hashArgumentsValid t = true ∧
      hashInput t = toQ (chainInputL c.lay c.tree c.leaf (i + c.koff) m (c.pad0 i) (c.pad1 i) (c.padHeader i) v
        (lowerG i)) ∧
      ∀ a : BitVec 256,
        (m < 6 → c.StepInv s0 i acc (m + 1) (Verify.vHalf (stepHigh i m) a) (writeHash t a)) ∧
        (m = 6 → c.EndInv s0 i (acc ++ [Verify.vHalf (stepHigh i m) a]) (writeHash t a)) := by
  obtain ⟨⟨hR, hF, hS⟩, hlen, h25, h16, h24, hv, h10, h12, hpc, -⟩ := ht
  have hb := c.blk_props hc i hi.2
  have hbb := c.block_before_buffer i c.i0 hi.2
  have ho := c.oAt_props hc i hi.2
  have hs := c.bufferSlot_props i hi.2
  have hs0 := c.bufferSlot_props 0 (by omega)
  have hw0 := c.outSlot_zero
  have hwi : i ≠ 0 → c.outSlot i = c.bufferSlot i := c.outSlot_ne i
  have kr : ∀ r v, (r, v) ∈ c.known → r ∉ chainRegs → t.getReg r = v := fun r v hm hn =>
    (hR r hn).trans (hk _ hm)
  have t5 : t.getReg .x5 = 0 := kr _ _ (by simp [known]) (by decide +kernel)
  have t11 : t.getReg .x11 = BitVec.ofNat 64 64 := kr _ _ (by simp [known]) (by decide +kernel)
  obtain ⟨p0, p1⟩ := pads_at hc h0 hi hF
  have hwb : c.outSlot i % 8 = 0 ∧ c.outSlot i + 32 ≤ 26240 := by
    by_cases hi0 : i = 0
    · subst hi0; omega
    · rw [hwi hi0]; omega
  refine ⟨t5, ?_, ?_, ?_⟩
  · apply hashArgs_const t (c.blk i) 64 (if m = 6 then c.outSlot i else c.oAt i) h10 t11 h12 (by omega)
      (by omega) (by omega)
    · split <;> omega
    · split <;> omega
  · exact c.chain_hashInput hc i m hi.2 (by omega) v t h10 t11 p0 p1 h16 h24 hv
  · intro a
    have hdst : ∀ (B : Nat), t.getReg .x12 = BitVec.ofNat 64 B → B + 32 < 2 ^ 64 →
        Frame t (writeHash t a) (fun A => B ≤ A ∧ A < B + 32) := fun B hB hB' => Frame.writeHash t a B hB hB'
    refine ⟨fun hm6 => ?_, fun hm6 => ?_⟩
    ·
      have d12 : t.getReg .x12 = BitVec.ofNat 64 (c.oAt i) := by rw [h12, if_neg (by omega)]
      have fr := hdst _ d12 (by omega)
      have fW : Frame s0 (writeHash t a) (c.WrIn i) := (hF.trans fr).mono (by
        intro A _ h; rcases h with h | h
        · exact h
        · right; right; exact h)
      have fget : ∀ A, A < 2 ^ 64 → ¬ (c.oAt i ≤ A ∧ A < c.oAt i + 32) →
          (writeHash t a).getMem (BitVec.ofNat 64 A) = t.getMem (BitVec.ofNat 64 A) := fun A hA hn => fr A hA hn
      have hhdr : c.oAt i + 32 ≤ c.blk i + 16 ∨ c.blk i + 32 ≤ c.oAt i := by
        unfold oAt; cases lowerG i <;> simp <;> omega
      have hnew : DigAt (writeHash t a) (c.vAt i) (Verify.vHalf (stepHigh i m) a) := by
        rw [stepHigh_lt i m (by omega)]
        cases hg : lowerG i
        · rw [(ho.2.2.2.2.2.2 hg).symm, Verify.vHalf_false]
          exact DigAt.writeHash_lo t a _ d12 (by omega)
        · rw [(ho.2.2.2.2.2.1 hg).symm, Verify.vHalf_true]
          exact DigAt.writeHash_hi t a _ d12 (by omega)
      refine ⟨⟨fun x hx => by rw [getReg_writeHash]; exact hR x hx, fW, fun j hj => ?_⟩, hlen,
        h25, ⟨?_, ?_, ?_⟩, hnew,
        by rw [getReg_writeHash]; exact h10, by rw [getReg_writeHash]; exact d12, ?_⟩
      · have hj' := hS j hj
        have hsj := c.bufferSlot_props (c.i0 + j) (by omega)
        have hgap := c.block_gap_buffer i (c.i0 + j) (by omega) (by omega)
        have : c.oAt i + 32 ≤ c.blk i + 80 := by unfold oAt; cases lowerG i <;> simp <;> omega
        exact hj'.frame fr (by omega) (by omega) (by omega)
      · have hc8 := lowerStepCode_lt8 (show m < 8 by omega)
        rw [fget _ (by omega) (by omega), h16, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (c.w0_lt hc i (T3.lowerStepCode m) hi.2 (by omega))]
        unfold w0 packedPrefix; have := hc.2.2.1; omega
      · have hc8 := lowerStepCode_lt8 (show m < 8 by omega)
        rw [fget _ (by omega) (by omega), h16, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (c.w0_lt hc i (T3.lowerStepCode m) hi.2 (by omega))]
        unfold w0 packedPrefix; have := hc.2.2.1; omega
      · rw [fget _ (by omega) (by omega)]; exact h24
      · rw [pc_writeHash, hpc, show rLen i m = 1 from if_neg (by omega), c.rungPc_succ i m hd, show (4 : Word) = BitVec.ofNat 64 4 from rfl,
          ofNat_add_ofNat]
        congr 1
    ·
      subst hm6
      have d12 : t.getReg .x12 = BitVec.ofNat 64 (c.outSlot i) := by rw [h12, if_pos rfl]
      have fr := hdst _ d12 (by omega)
      have hpcE : (writeHash t a).pc = pcOf (c.endPc i) := by
        have hd7 : c.dig i < 7 := by omega
        rw [pc_writeHash, hpc, ← c.rungPc_end i hi.2 hd7, show (4 : Word) = BitVec.ofNat 64 4 from rfl,
          ofNat_add_ofNat]
        congr 1
      by_cases hi0 : i = 0
      · subst hi0
        have hz : c.i0 = 0 := by omega
        have hacc : acc.length = 0 := by omega
        have fW : Frame s0 (writeHash t a) (c.Wr (0 + 1)) := (hF.trans fr).mono (by
          intro A _ h
          rcases h with h | h
          · exact c.WrIn_next 0 A hi.1 hi.2 h
          · exact c.bufferWr_hash0 A hz h.1 h.2)
        refine ⟨⟨fun x hx => by rw [getReg_writeHash]; exact hR x hx, fW, fun j hj => ?_⟩, by simp [hlen]; omega,
          h25, hpcE⟩
        rw [List.length_append, List.length_singleton] at hj
        have hj2 : j = acc.length := by omega
        subst hj2
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
          show c.i0 + acc.length = 0 by omega]
        have hh : stepHigh 0 6 = true := by decide
        rw [hh, Verify.vHalf_true, ← hw0]
        exact DigAt.writeHash_hi t a _ d12 (by omega)
      · have d12' : t.getReg .x12 = BitVec.ofNat 64 (c.bufferSlot i) := by rw [d12, hwi hi0]
        have fr' := hdst _ d12' (by omega)
        have fW : Frame s0 (writeHash t a) (c.Wr (i + 1)) := (hF.trans fr').mono (by
          intro A _ h
          rcases h with h | h
          · exact c.WrIn_next i A hi.1 hi.2 h
          · exact c.bufferWr_hash i A hi.1 (by omega) (by omega) h.1 h.2)
        have hh : stepHigh i 6 = false := by unfold stepHigh; simp [hi0]
        rw [hh, Verify.vHalf_false]
        refine ⟨⟨fun x hx => by rw [getReg_writeHash]; exact hR x hx, fW, fun j hj => ?_⟩, by simp [hlen]; omega,
          h25, hpcE⟩
        · rw [List.length_append, List.length_singleton] at hj
          by_cases hjl : j < acc.length
          · have hj' := hS j hjl
            have hsj := c.bufferSlot_props (c.i0 + j) (by omega)
            have hgap := c.block_gap_buffer i (c.i0 + j) (by omega) (by omega)
            have hmono : c.bufferSlot (c.i0 + j) + 16 ≤ c.bufferSlot i := by unfold bufferSlot slotL; split_ifs <;> omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl, ← List.getD_eq_getElem?_getD]
            exact hj'.frame fr' (by omega) (by omega) (by omega)
          · have hj2 : j = acc.length := by omega
            subst hj2
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
              show c.i0 + acc.length = i by omega]
            exact DigAt.writeHash_lo t a _ d12' (by omega)
end LCtx
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
namespace LCtx
/-- C47 (A5): the rung of step `m >= 1` stores the honest step code `lowerStepCode m` (step 5: the zero register;
step 3: `s3 = K`, low byte 3). -/
theorem posE_eval (c : LCtx) {s0 s : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (hR : ∀ x ∉ chainRegs, s.getReg x = s0.getReg x) (m : Nat) (h0 : 0 < m) (hm : m ≤ 6) :
    ((posE m).eval s).truncate 8 = (BitVec.ofNat 64 (T3.lowerStepCode m)).truncate 8 := by
  have kr : ∀ r v, (r, v) ∈ c.known → r ∉ chainRegs → s.getReg r = v := fun r v hm hn =>
    (hR r hn).trans (hk _ hm)
  interval_cases m
  · rw [show (posE 1).eval s=s.getReg .x9 from rfl, kr .x9 0x7fc01 (by simp [known]) (by decide)]
    rfl
  · exact (congrArg (fun v : Word => v.truncate 8) (kr .x13 989954 (by simp [known]) (by decide))).trans rfl
  · exact (congrArg (fun v : Word => v.truncate 8) (kr .x19 3872399363 (by simp [known]) (by decide))).trans rfl
  · exact (congrArg (fun v : Word => v.truncate 8) (kr .x20 863236 (by simp [known]) (by decide))).trans rfl
  · rfl
  · exact (congrArg (fun v : Word => v.truncate 8) (kr .x26 3459609196449497094 (by simp [known]) (by decide))).trans rfl
theorem w0_low (c : LCtx) (hc : c.ok) (i m : Nat) (hi : i ≤ 42) (hm : m < 256) :
    (BitVec.ofNat 64 (c.w0 i + 256 * m)).toNat % 256 = 128 + i + c.koff ∧
      (BitVec.ofNat 64 (c.w0 i + 256 * m)).toNat / 2 ^ 16 = packedHi c.lay c.tree c.leaf := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (c.w0_lt hc i m hi hm)]
  have := hc.2.2.1
  unfold w0 packedPrefix; constructor <;> omega
/-- N7g (R1): chain 0's working pointer `x12` already is its output slot, so its last rung needs no `addi`. -/
theorem oAt_zero (c : LCtx) (hc : c.ok) : c.oAt 0 = c.outSlot 0 := by
  obtain ⟨-, -, -, -, hlo, -⟩ := hc
  have e := c.bufferOffset_eq
  unfold oAt outSlot blk lowerG lowerSlot outL
  simp only [show (0 : Nat) % 2 = 1 ↔ False by decide, decide_false, if_true, Bool.false_eq_true, if_false]
  omega
theorem rung_piece (c : LCtx) (hc : c.ok) {s0 : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (i m p : Nat) (hi : i ≤ 42) (h0 : 0 < m) (hm : m ≤ 6) (hp : p < 257214)
    (hrun : vrun p 3 = some (rungRB m (if m = 6 ∧ i ≠ 0 then some (outL i) else none) p)) (s : MachineState)
    (hpc : s.pc = pcOf p) (hR : ∀ x ∉ chainRegs, s.getReg x = s0.getReg x)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (c.blk i)) (hH : c.HdrOk i s) :
    ∃ t, Steps vimage s (rLen i m) (rLen i m) t ∧ fetch vimage t = some (.base .ECALL) ∧
      (∀ x, x ≠ .x12 → t.getReg x = s.getReg x) ∧
      (m = 6 ∧ i ≠ 0 → t.getReg .x12 = BitVec.ofNat 64 (c.outSlot i)) ∧
      (¬ (m = 6 ∧ i ≠ 0) → t.getReg .x12 = s.getReg .x12) ∧
      t.getMem (BitVec.ofNat 64 (c.blk i + 16)) = BitVec.ofNat 64 (c.w0 i + 256 * T3.lowerStepCode m) ∧
      Frame s t (fun A => A = c.blk i + 16) ∧ t.pc = pcOf (p + rLen i m) := by
  have hb := c.blk_props hc i hi
  set r := rungRB m (if m = 6 ∧ i ≠ 0 then some (outL i) else none) p with hr
  have hobl : ∀ o ∈ r.st.obl, o.holds s := by
    simp only [hr, rungRB, List.mem_cons, List.not_mem_nil, or_false]
    rintro o (rfl | rfl)
    · show ((E.reg .x10).eval s).toNat % 8 = 0
      simp only [E.eval, h10, BitVec.toNat_ofNat]; omega
    · show accessValid (Addr.eval s ⟨some (.reg .x10), 17⟩) 1 = true
      simp only [Addr.eval, E.eval, h10]
      rw [show (17 : Word) = BitVec.ofNat 64 17 from rfl, ofNat_add_ofNat]
      exact valid_ofNat _ _ (by omega) (by omega)
  have hst := piece_steps hrun hp s hpc hobl
  have hec := piece_ecall hrun hp s hobl (by simp [hr, rungRB])
  have hn : r.steps = rLen i m ∧ r.cycles = rLen i m := by
    simp only [hr, rungRB, rLen]; split <;> simp_all
  rw [hn.1, hn.2] at hst
  have hkeep := rungRB_keeps m (if m = 6 ∧ i ≠ 0 then some (outL i) else none) p
  have key : (⟨some (.reg .x10), 16⟩ : Addr).eval s = BitVec.ofNat 64 (c.blk i + 16) := by
    simp only [Addr.eval, E.eval, h10]
    rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, ofNat_add_ofNat]
  have tmem : ∀ A, A < 2 ^ 64 → (r.toState s).getMem (BitVec.ofNat 64 A) =
      if A = c.blk i + 16 then
        StoreKind.merge .b (s.getMem (BitVec.ofNat 64 (c.blk i + 16))) 1 (BitVec.ofNat 64 (T3.lowerStepCode m))
      else s.getMem (BitVec.ofNat 64 A) := by
    intro A hA
    rw [Result.toState_getMem]
    simp only [hr, rungRB]
    rw [memEval_one s _ _ (c.blk i + 16) A key (by omega) hA]
    split
    · have e1 : (addC (E.reg .x10) 16).eval s = BitVec.ofNat 64 (c.blk i + 16) := by
        rw [addC_eval]; simp only [E.eval, h10]
        rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, ofNat_add_ofNat]
      simp only [E.eval, BinOp.eval]
      rw [e1]
      simp only [StoreKind.merge, c.posE_eval hk hR m h0 hm]
    · rfl
  refine ⟨r.toState s, hst, hec, fun x hx => hkeep.reg s (by simpa using hx), fun h6 => ?_, fun h6 => ?_, ?_,
    fun A hA hn => ?_, ?_⟩
  · rw [Result.toState_getReg]
    simp only [hr, rungRB, if_pos h6]
    rw [RegFile.get_set_self _ _ (by decide +kernel)]
    exact c.bufferE_eval' ((hR .x4 (by decide +kernel)).trans (hk (.x4, BitVec.ofNat 64 c.bufferOffset) (by simp [known]))) (outL i)
  · rw [Result.toState_getReg]
    simp only [hr, rungRB, if_neg h6]
    rw [RegFile.init_get_eval]
  · rw [tmem _ (by omega), if_pos rfl]
    obtain ⟨hl, hj, -⟩ := hH
    have := c.lay.isLt
    have hkoff := hc.2.2.1
    have hc8 := lowerStepCode_lt8 (show m < 8 by omega)
    rw [stepByte _ _ _ _ (by omega) (by omega) (packedHi_lt _ _ _) hl hj]
    congr 1; unfold w0 packedPrefix; ring
  · rw [tmem _ hA, if_neg hn]
  · rw [Result.toState_pc]; simp only [hr, rungRB, rLen]
    by_cases h6 : m = 6 ∧ i ≠ 0 <;> simp [h6, E.eval]
end LCtx
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
namespace LCtx
theorem not_mem_sub {x : Reg} {ws : List Reg} (hx : x ∉ chainRegs) (h : ws ⊆ chainRegs) : x ∉ ws :=
  fun hm => hx (h hm)
theorem w0_low0 (c : LCtx) (hc : c.ok) (i : Nat) (hi : i ≤ 42) :
    (BitVec.ofNat 64 (c.w0 i)).toNat % 256 = 128 + i + c.koff ∧
      (BitVec.ofNat 64 (c.w0 i)).toNat / 2 ^ 16 = packedHi c.lay c.tree c.leaf := by
  have := c.w0_low hc i 0 hi (by omega)
  rwa [Nat.mul_zero, Nat.add_zero] at this
theorem rung_step (c : LCtx) (hc : c.ok) {s0 : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (i m : Nat) (hi : c.i0 ≤ i ∧ i ≤ 42) (h0 : 0 < m) (hm : m ≤ 6) (hp : c.rungPc i m < 257214)
    (hrun : vrun (c.rungPc i m) 3 = some (rungRB m (if m = 6 ∧ i ≠ 0 then some (outL i) else none) (c.rungPc i m)))
    (acc : List Digest) (v : Digest) (s : MachineState) (hs : c.StepInv s0 i acc m v s) :
    ∃ t, Steps vimage s (rLen i m) (rLen i m) t ∧ c.PreHash s0 i acc m v t := by
  obtain ⟨⟨hR, hF, hS⟩, hlen, h25, hH, hv, h10, h12, hpc⟩ := hs
  have hb := c.blk_props hc i hi.2
  have hbb := c.block_before_buffer i c.i0 hi.2
  obtain ⟨t, hst, hec, hreg, h12a, h12b, h16, hfr, hpc'⟩ :=
    c.rung_piece hc hk i m (c.rungPc i m) hi.2 h0 hm hp hrun s hpc hR h10 hH
  have hvb := c.vAt_bound i
  have hs := c.bufferSlot_props i hi.2
  refine ⟨t, hst, ⟨⟨fun x hx => ?_, (hF.trans hfr).mono ?_, fun j hj => ?_⟩, hlen, ?_, h16, ?_, ?_, ?_, ?_, ?_, hec⟩⟩
  · rw [hreg x (ne_of_not_mem hx (by simp [chainRegs]))]; exact hR x hx
  · intro A _ h; rcases h with h | h
    · exact h
    · right; left; omega
  · have hsj := c.bufferSlot_props (c.i0 + j) (by omega)
    have hgap := c.block_gap_buffer i (c.i0 + j) (by omega) (by omega)
    exact (hS j hj).frame hfr (by omega) (by omega) (by omega)
  · exact h25
  · rw [hfr _ (by omega) (by omega)]; exact hH.2.2
  · exact hv.frame hfr (by omega) (by omega) (by omega)
  · rw [hreg _ (by decide +kernel)]; exact h10
  · by_cases h6 : m = 6 ∧ i ≠ 0
    · rw [h12a h6, if_pos h6.1]
    · rw [h12b h6, h12]
      by_cases hm6 : m = 6
      · rw [if_pos hm6, show i = 0 by omega, c.oAt_zero hc]
      · rw [if_neg hm6]
  · rw [hpc']
theorem val_at {c : LCtx} {s0 t : MachineState} (hc : c.ok) (h0 : c.Orig0 s0) {i : Nat} (hi : c.i0 ≤ i ∧ i ≤ 42)
    (hF : Frame s0 t (c.Wr i)) : DigAt t (c.vAt i) (c.val i) := by
  unfold val
  rw [vAt_eq]
  cases hg : lowerG i <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
    exact dig_at hF h0 hc hi (by omega) (by omega) (by omega) (c.notWr_block hc hi (by omega) (by omega))
      (c.notWr_block hc hi (by omega) (by omega))
theorem Wr_mono (c : LCtx) (i : Nat) (A : Nat) (h : c.Wr i A) : c.WrIn i A := Or.inl h
theorem bv385 (a b : Nat) :
    BitVec.ofNat 64 a + (BitVec.ofNat 64 b - BitVec.ofNat 64 18446744073709551488) = BitVec.ofNat 64 (a + 128 + b) := by
  rewrite [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 18446744073709551488) = BitVec.ofNat 64 128 by decide,
    ofNat_add_ofNat, ofNat_add_ofNat]
  apply congrArg (BitVec.ofNat 64)
  omega
theorem header_load (c : LCtx) {s : MachineState} (i d : Nat)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 c.x28v) :
    (hLoad i d).eval s = BitVec.ofNat 64 (c.w0 i + 256 * T3.lowerStepCode d) := by
  rewrite [hLoad, addC_eval]
  show s.getReg .x28 + (BitVec.ofNat 64 (i + 256 * T3.lowerStepCode d) - BitVec.ofNat 64 18446744073709551488) = _
  rewrite [h28, bv385]
  apply congrArg (BitVec.ofNat 64)
  unfold w0 LCtx.x28v packedPrefix
  omega
theorem padHeader_at {c : LCtx} {s0 t : MachineState} (hc : c.ok) (h0 : c.Orig0 s0)
    {i : Nat} (hi : c.i0 ≤ i ∧ i ≤ 42) (hF : Frame s0 t (c.Wr i)) :
    t.getMem (BitVec.ofNat 64 (c.blk i + 24)) = c.padHeader i := by
  have hb := c.blk_props hc i hi.2
  have h := orig_at hF h0 hc hi (A := c.blk i + 24) (by omega) (by omega) (by omega)
    (c.notWr_block hc hi (by omega) (by omega))
  simpa only [OrigW, padHeader, show c.blk i + 24 - Verify.WIT = c.blk i - Verify.WIT + 24 by omega] using h
theorem fetch_pc_congr {u v : MachineState} (h : u.pc = v.pc) : fetch vimage u = fetch vimage v := by
  unfold fetch; rw [h]
theorem headJ_step (c : LCtx) (hc : c.ok) {s0 : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (h0 : c.Orig0 s0) (i : Nat) (hi : c.i0 ≤ i ∧ i ≤ 42) (hd : c.dig i < 7)
    (hp0 : c.startPc i < 257214) (hp1 : c.rungPc i (c.dig i) + rLen i (c.dig i) < 257214)
    (hrun1 : vrun (c.startPc i) 7 = some (headJHB .x4 (offL i) (c.rungPc i (c.dig i) + rLen i (c.dig i)) i
      (c.dig i) (hSlot i (c.dig i)) (lowerG i)))
    (hrun2 : vrun (c.rungPc i (c.dig i) + rLen i (c.dig i)) 1 =
      some (ecallR (c.rungPc i (c.dig i) + rLen i (c.dig i))))
    (acc : List Digest) (s : MachineState) (hs : c.ChainIn s0 i acc s) :
    ∃ t, Steps vimage s 5 5 t ∧ c.PreHash s0 i acc (c.dig i) (c.val i) t := by
  obtain ⟨⟨hR, hF, hS⟩, hlen, h25, hpc⟩ := hs
  have hb := c.blk_props hc i hi.2
  have hbb := c.block_before_buffer i c.i0 hi.2
  have hs := c.bufferSlot_props i hi.2
  have kr : ∀ r v, (r, v) ∈ c.known → r ∉ chainRegs → s.getReg r = v := fun r v hm hn =>
    (hR r hn).trans (hk _ hm)
  have h22 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset := kr _ _ (by simp [known]) (by decide +kernel)
  have h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset := kr _ _ (by simp [known]) (by decide +kernel)
  have keyE : ∀ k, k ≤ 80 → (kAt .x4 (offL i) k).eval s = BitVec.ofNat 64 (c.blk i + k) := by
    intro k hk'
    simp only [kAt, Addr.eval, E.eval, h22]
    exact c.base_off hc i hi.2 k hk'
  set r := headJHB .x4 (offL i) (c.rungPc i (c.dig i) + rLen i (c.dig i)) i (c.dig i) (hSlot i (c.dig i))
    (lowerG i) with hr
  have htable := c.header_load i (c.dig i)
    (kr _ _ (by simp [known]) (by decide +kernel))
  have hobl : ∀ o ∈ r.st.obl, o.holds s := by
    simp only [hr, headJHB, List.mem_cons, List.not_mem_nil, or_false]
    rintro o rfl
    show accessValid ((kAt .x4 (offL i) 16).eval s) 8 = true
    rw [keyE 16 (by omega)]; exact valid_ofNat _ _ (by omega) (by omega)
  have hst := piece_steps hrun1 hp0 s hpc hobl
  have hn : r.steps = 5 ∧ r.cycles = 5 := ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at hst
  have hkeep := headJHB_keeps .x4 (offL i) (c.rungPc i (c.dig i) + rLen i (c.dig i)) i (c.dig i) (hSlot i (c.dig i))
    (lowerG i)
  have a0e : (addC (E.reg .x4) (offL i)).eval s = BitVec.ofNat 64 (c.blk i) := by
    rw [addC_eval]; simp only [E.eval, h22]; exact c.base_off0 hc i hi.2
  have tmem : ∀ A, A < 2 ^ 64 → (r.toState s).getMem (BitVec.ofNat 64 A) =
      if A = c.blk i + 16 then BitVec.ofNat 64 (c.w0 i + 256 * T3.lowerStepCode (c.dig i))
      else s.getMem (BitVec.ofNat 64 A) := by
    intro A hA
    rw [Result.toState_getMem]
    simp only [hr, headJHB]
    rw [memEval_one s _ _ (c.blk i + 16) A (keyE 16 (by omega)) (by omega) hA, htable]
  have hfr : Frame s (r.toState s) (fun A => A = c.blk i + 16) := by
    intro A hA hn
    rw [tmem A hA, if_neg hn]
  have hp24 := padHeader_at hc h0 hi hF
  have hv0 : DigAt s (c.vAt i) (c.val i) := val_at hc h0 hi hF
  have hvb := c.vAt_bound i
  have hpcT : (r.toState s).pc = pcOf (c.rungPc i (c.dig i) + rLen i (c.dig i)) := by
    rw [Result.toState_pc]; simp only [hr, headJHB, E.eval]
  have hec : fetch vimage (r.toState s) = some (.base .ECALL) := by
    have hE := piece_ecall hrun2 hp1 (r.toState s) (by simp [ecallR, SymState.init]) rfl
    rw [← hE]
    apply fetch_pc_congr
    rw [hpcT, Result.toState_pc]; simp only [ecallR, E.eval]
  refine ⟨r.toState s, hst, ⟨⟨fun x hx => (hkeep.reg s (not_mem_sub hx (by decide +kernel))).trans (hR x hx),
    (hF.trans hfr).mono ?_, fun j hj => ?_⟩, hlen, ?_, ?_, ?_, hv0.frame hfr (by omega) (by omega) (by omega),
    ?_, ?_, ?_, hec⟩⟩
  · intro A _ h
    rcases h with h | h
    · exact Or.inl h
    · right; left; omega
  · have hsj := c.bufferSlot_props (c.i0 + j) (by omega)
    have hgap := c.block_gap_buffer i (c.i0 + j) (by omega) (by omega)
    exact (hS j hj).frame hfr (by omega) (by omega) (by omega)
  · exact h25
  · rw [tmem _ (by omega), if_pos rfl]
  · rw [tmem _ (by omega), if_neg (by omega)]; exact hp24
  · rw [Result.toState_getReg]; simp only [hr, headJHB]
    rw [RegFile.get_set_ne _ _ (by decide +kernel), RegFile.get_set_ne _ _ (by decide +kernel), RegFile.get_set_self _ _ (by decide +kernel),
      a0e]
  · rw [Result.toState_getReg]; simp only [hr, headJHB]
    rw [RegFile.get_set_ne _ _ (by decide +kernel), RegFile.get_set_self _ _ (by decide +kernel)]
    by_cases h6 : c.dig i = 6
    · simp only [hSlot, h6, if_true, E.eval]
      exact c.bufferE_eval' h4 (outL i)
    · simp only [hSlot, h6, if_false]
      rw [addC_eval]; exact c.oAt_eval hc i hi.2 _ a0e
  · exact hpcT
end LCtx
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
namespace LCtx
theorem kAt_eval (c : LCtx) (hc : c.ok) {s : MachineState} (h22 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset) (i : Nat)
    (hi : i ≤ 42) (k : Nat) (hk : k ≤ 80) : (kAt .x4 (offL i) k).eval s = BitVec.ofNat 64 (c.blk i + k) := by
  simp only [kAt, Addr.eval, E.eval, h22]
  exact c.base_off hc i hi k hk
theorem lAt_eval (c : LCtx) (hc : c.ok) {s : MachineState} (h22 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset) (i : Nat)
    (hi : i ≤ 42) (k : Nat) (hk : k ≤ 80) : (lAt .x4 (offL i) k).eval s = s.getMem (BitVec.ofNat 64 (c.blk i + k)) := by
  simp only [lAt, E.eval, addC_eval, h22]
  rw [c.base_off hc i hi k hk]
theorem copy_mem (c : LCtx) (hc : c.ok) {s : MachineState} (h22 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset)
    (h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset) (i : Nat)
    (hi : i ≤ 42) (A : Nat) (hA : A < 2 ^ 64) :
    memEval s (copyMemB .x4 (offL i) (slotL i) (lowerG i)) (BitVec.ofNat 64 A) =
      if A = c.bufferSlot i + 8 then s.getMem (BitVec.ofNat 64 (c.vAt i + 8))
      else if A = c.bufferSlot i then s.getMem (BitVec.ofNat 64 (c.vAt i)) else s.getMem (BitVec.ofNat 64 A) := by
  have hs := c.bufferSlot_props i hi
  have hg : gVal (lowerG i) ≤ 48 := by unfold gVal; split <;> omega
  unfold copyMemB
  rw [memEval_two s _ _ _ _ (c.bufferSlot i + 8) (c.bufferSlot i) A (c.bufferAddr_eval h4 i 8) (by simpa using c.bufferAddr_eval h4 i 0) (by omega) (by omega) hA,
    c.lAt_eval hc h22 i hi _ (by omega), c.lAt_eval hc h22 i hi _ (by omega)]
  simp only [vAt, Nat.add_assoc]
theorem copy_obl (c : LCtx) (hc : c.ok) {s : MachineState}
    (h22 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset)
    (h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset) (i : Nat)
    (hi : i ≤ 42) : ∀ o ∈ copyOblB .x4 (offL i) (slotL i) (lowerG i), o.holds s := by
  have hb := c.blk_props hc i hi
  have hg : gVal (lowerG i) = 0 ∨ gVal (lowerG i) = 48 := by unfold gVal; split <;> simp
  have hs := c.bufferSlot_props i hi
  simp only [copyOblB, copyObl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro o ((rfl | rfl) | (rfl | rfl))
  · show accessValid ((⟨some (.reg .x4), BitVec.ofNat 64 (slotL i+8)⟩ : Addr).eval s) 8 = true
    rw [c.bufferAddr_eval h4 i 8]
    exact valid_ofNat _ _ (by omega) (by omega)
  · show accessValid ((⟨some (.reg .x4), BitVec.ofNat 64 (slotL i)⟩ : Addr).eval s) 8 = true
    rw [show (⟨some (.reg .x4), BitVec.ofNat 64 (slotL i)⟩ : Addr).eval s = BitVec.ofNat 64 (c.bufferSlot i) by simpa using c.bufferAddr_eval h4 i 0]
    exact valid_ofNat _ _ (by omega) (by omega)
  · show accessValid ((kAt .x4 (offL i) (gVal (lowerG i) + 8)).eval s) 8 = true
    rw [c.kAt_eval hc h22 i hi _ (by omega)]
    exact valid_ofNat _ _ (by omega) (by omega)
  · show accessValid ((kAt .x4 (offL i) (gVal (lowerG i))).eval s) 8 = true
    rw [c.kAt_eval hc h22 i hi _ (by omega)]
    exact valid_ofNat _ _ (by omega) (by omega)
theorem copy_post (c : LCtx) (hc : c.ok) {s0 s t : MachineState} (h0 : c.Orig0 s0) (i : Nat)
    (hi : c.i0 ≤ i ∧ i ≤ 42) (hiz : 0 < i) (acc : List Digest) (hlen : acc.length = i - c.i0) (hF : Frame s0 s (c.Wr i))
    (hS : ∀ j < acc.length, DigAt s (c.bufferSlot (c.i0 + j)) (acc.getD j 0))
    (h22 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset)
    (h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset)
    (htm : ∀ A, A < 2 ^ 64 → t.getMem (BitVec.ofNat 64 A) =
      memEval s (copyMemB .x4 (offL i) (slotL i) (lowerG i)) (BitVec.ofNat 64 A)) :
    Frame s0 t (c.Wr (i + 1)) ∧ ∀ j < (acc ++ [c.val i]).length,
      DigAt t (c.bufferSlot (c.i0 + j)) ((acc ++ [c.val i]).getD j 0) := by
  have hb := c.blk_props hc i hi.2
  have hbb := c.block_before_buffer i c.i0 hi.2
  have hs := c.bufferSlot_props i hi.2
  have tm : ∀ A, A < 2 ^ 64 → t.getMem (BitVec.ofNat 64 A) =
      if A = c.bufferSlot i + 8 then s.getMem (BitVec.ofNat 64 (c.vAt i + 8))
      else if A = c.bufferSlot i then s.getMem (BitVec.ofNat 64 (c.vAt i)) else s.getMem (BitVec.ofNat 64 A) :=
    fun A hA => (htm A hA).trans (c.copy_mem hc h22 h4 i hi.2 A hA)
  have hfr : Frame s t (fun A => A = c.bufferSlot i + 8 ∨ A = c.bufferSlot i) := by
    intro A hA hn
    rw [tm A hA, if_neg (fun h => hn (Or.inl h)), if_neg (fun h => hn (Or.inr h))]
  refine ⟨(hF.trans hfr).mono ?_, fun j hj => ?_⟩
  · intro A _ h
    have hlo := hc.2.2.2.2.1
    have hsm := c.bufferSlot_mono c.i0 i hi.1
    rcases h with h | h
    · exact c.bufferWr_mono i A h
    · exact c.bufferWr_copy i A hi.1 hiz (by omega) (by omega)
  · rw [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < acc.length
    · have hsj := c.bufferSlot_props (c.i0 + j) (by omega)
      have hgap := c.block_gap_buffer i (c.i0 + j) (by omega) (by omega)
      have hmono : c.bufferSlot (c.i0 + j) + 16 ≤ c.bufferSlot i := by unfold bufferSlot slotL; split_ifs <;> omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl, ← List.getD_eq_getElem?_getD]
      exact (hS j hjl).frame hfr (by omega) (by omega) (by omega)
    · have hj2 : j = acc.length := by omega
      subst hj2
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
        show c.i0 + acc.length = i by omega]
      have hv := val_at hc h0 hi hF
      refine ⟨?_, ?_⟩
      · rw [tm _ (by omega), if_neg (by omega), if_pos rfl]; exact hv.1
      · rw [tm _ (by omega), if_pos rfl]; exact hv.2
theorem copyJ_step (c : LCtx) (hc : c.ok) {s0 : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (h0 : c.Orig0 s0) (i : Nat) (hi : c.i0 ≤ i ∧ i < 42) (hiz : 0 < i) (first : Bool)
    (hfirst : first = true → i = 0 ∧ c.koff = 0) (hfirst' : first = false → i ≠ 0)
    (hp0 : c.startPc i < 257214)
    (hrun : vrun (c.startPc i) 7 = some (copyNB .x4 (offL i) (slotL i) (c.endPc i) (lowerG i)))
    (acc : List Digest) (s : MachineState) (hs : c.ChainIn s0 i acc s) :
    ∃ t, Steps vimage s 5 5 t ∧ c.EndInv s0 i (acc ++ [c.val i]) t := by
  obtain ⟨⟨hR, hF, hS⟩, hlen, h25, hpc⟩ := hs
  have kr : ∀ r v, (r, v) ∈ c.known → r ∉ chainRegs → s.getReg r = v := fun r v hm hn =>
    (hR r hn).trans (hk _ hm)
  have h22 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset := kr _ _ (by simp [known]) (by decide +kernel)
  have h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset := kr _ _ (by simp [known]) (by decide +kernel)
  set r := copyNB .x4 (offL i) (slotL i) (c.endPc i) (lowerG i) with hr
  have hst := piece_steps hrun hp0 s hpc (by simpa [hr, copyNB] using c.copy_obl hc h22 h4 i (by omega))
  have hkeep := copyNB_keeps .x4 (offL i) (slotL i) (c.endPc i) (lowerG i)
  obtain ⟨hF', hS'⟩ := c.copy_post (t := r.toState s) hc h0 i ⟨hi.1, by omega⟩ hiz acc hlen hF hS h22 h4
    (fun A _ => by rw [Result.toState_getMem]; rfl)
  refine ⟨r.toState s, hst, ⟨⟨fun x hx => (hkeep.reg s (not_mem_sub hx (by decide +kernel))).trans (hR x hx), hF', hS'⟩,
    by simp [hlen]; omega, h25, ?_⟩⟩
  rw [Result.toState_pc]; rfl
theorem copyF_step (c : LCtx) (hc : c.ok) {s0 : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (h0 : c.Orig0 s0) (i : Nat) (hi : c.i0 ≤ i ∧ i ≤ 42) (hi0 : i ≠ 0) (hp0 : c.startPc i < 257214)
    (hend : c.startPc i + 4 = c.endPc i)
    (hrun : vrun (c.startPc i) 4 = some (copyFHB .x4 (offL i) (slotL i) (c.startPc i) (lowerG i)))
    (acc : List Digest) (s : MachineState) (hs : c.ChainIn s0 i acc s) :
    ∃ t, Steps vimage s 4 4 t ∧ c.EndInv s0 i (acc ++ [c.val i]) t := by
  obtain ⟨⟨hR, hF, hS⟩, hlen, h25, hpc⟩ := hs
  have kr : ∀ r v, (r, v) ∈ c.known → r ∉ chainRegs → s.getReg r = v := fun r v hm hn =>
    (hR r hn).trans (hk _ hm)
  have h22 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset := kr _ _ (by simp [known]) (by decide +kernel)
  have h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset := kr _ _ (by simp [known]) (by decide +kernel)
  set r := copyFHB .x4 (offL i) (slotL i) (c.startPc i) (lowerG i) with hr
  have hst := piece_steps hrun hp0 s hpc (by simpa [hr, copyFHB] using c.copy_obl hc h22 h4 i (by omega))
  have hkeep := copyFHB_keeps .x4 (offL i) (slotL i) (c.startPc i) (lowerG i)
  obtain ⟨hF', hS'⟩ := c.copy_post (t := r.toState s) hc h0 i ⟨hi.1, by omega⟩ (Nat.pos_of_ne_zero hi0) acc hlen hF hS
    h22 h4 (fun A _ => by rw [Result.toState_getMem]; rfl)
  refine ⟨r.toState s, hst, ⟨⟨fun x hx => (hkeep.reg s (not_mem_sub hx (by decide +kernel))).trans (hR x hx), hF', hS'⟩,
    by simp [hlen]; omega, h25, ?_⟩⟩
  rw [Result.toState_pc]; simp only [hr, copyFHB, E.eval]; rw [hend]
end LCtx
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
namespace LCtx
theorem headR_step (c : LCtx) (hc : c.ok) {s0 : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (h0 : c.Orig0 s0) (i : Nat) (hi : c.i0 ≤ i ∧ i ≤ 42) (hi0 : i ≠ 0) (hd : c.dig i < 7)
    (hp0 : c.startPc i < 257214)
    (hrp : c.rungPc i (c.dig i) + rLen i (c.dig i) = c.startPc i + 4)
    (hrun : vrun (c.startPc i) 8 =
      some (headRVB .x4 (offL i) (c.dig i) (if c.dig i = 6 then some (slotL i) else none) (c.startPc i) i (lowerG i)))
    (acc : List Digest) (s : MachineState) (hs : c.ChainIn s0 i acc s) :
    ∃ t, Steps vimage s 4 4 t ∧ c.PreHash s0 i acc (c.dig i) (c.val i) t := by
  obtain ⟨⟨hR, hF, hS⟩, hlen, h25, hpc⟩ := hs
  have hb := c.blk_props hc i (by omega)
  have hs := c.bufferSlot_props i (by omega)
  have kr : ∀ r v, (r, v) ∈ c.known → r ∉ chainRegs → s.getReg r = v := fun r v hm hn =>
    (hR r hn).trans (hk _ hm)
  have h22 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset := kr _ _ (by simp [known]) (by decide +kernel)
  have h4 : s.getReg .x4 = BitVec.ofNat 64 c.bufferOffset := kr _ _ (by simp [known]) (by decide +kernel)
  have keyE := c.kAt_eval hc h22 i (by omega)
  set r := headRVB .x4 (offL i) (c.dig i) (if c.dig i = 6 then some (slotL i) else none) (c.startPc i) i (lowerG i)
    with hr
  have htable := c.header_load i (c.dig i)
    (kr _ _ (by simp [known]) (by decide +kernel))
  have hobl : ∀ o ∈ r.st.obl, o.holds s := by
    simp only [hr, headRVB, List.mem_cons, List.not_mem_nil, or_false]
    rintro o rfl
    show accessValid ((kAt .x4 (offL i) 16).eval s) 8 = true
    rw [keyE 16 (by omega)]; exact valid_ofNat _ _ (by omega) (by omega)
  have hst := piece_steps hrun hp0 s hpc hobl
  have hec := piece_ecall hrun hp0 s hobl (by simp [hr, headRVB])
  have hn : r.steps = 4 ∧ r.cycles = 4 := ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at hst
  have hkeep := headRVB_keeps .x4 (offL i) (c.dig i) (if c.dig i = 6 then some (slotL i) else none) (c.startPc i) i
    (lowerG i)
  have a0e : (addC (E.reg .x4) (offL i)).eval s = BitVec.ofNat 64 (c.blk i) := by
    rw [addC_eval]; simp only [E.eval, h22]; exact c.base_off0 hc i (by omega)
  have tmem : ∀ A, A < 2 ^ 64 → (r.toState s).getMem (BitVec.ofNat 64 A) =
      if A = c.blk i + 16 then BitVec.ofNat 64 (c.w0 i + 256 * T3.lowerStepCode (c.dig i))
      else s.getMem (BitVec.ofNat 64 A) := by
    intro A hA
    rw [Result.toState_getMem]
    simp only [hr, headRVB]
    rw [memEval_one s _ _ (c.blk i + 16) A (keyE 16 (by omega)) (by omega) hA, htable]
  have hfr : Frame s (r.toState s) (fun A => A = c.blk i + 16) := by
    intro A hA hn
    rw [tmem A hA, if_neg hn]
  have hp24 := padHeader_at hc h0 ⟨hi.1, by omega⟩ hF
  have hv0 : DigAt s (c.vAt i) (c.val i) := val_at hc h0 ⟨hi.1, by omega⟩ hF
  have hvb := c.vAt_bound i
  refine ⟨r.toState s, hst, ⟨⟨fun x hx => (hkeep.reg s (not_mem_sub hx (by decide +kernel))).trans (hR x hx),
    (hF.trans hfr).mono ?_, fun j hj => ?_⟩, hlen, ?_, ?_, ?_, hv0.frame hfr (by omega) (by omega) (by omega),
    ?_, ?_, ?_, hec⟩⟩
  · intro A _ h
    rcases h with h | h
    · exact Or.inl h
    · right; left; omega
  · have hsj := c.bufferSlot_props (c.i0 + j) (by omega)
    have hgap := c.block_gap_buffer i (c.i0 + j) (by omega) (by omega)
    exact (hS j hj).frame hfr (by omega) (by omega) (by omega)
  · exact h25
  · rw [tmem _ (by omega), if_pos rfl]
  · rw [tmem _ (by omega), if_neg (by omega)]; exact hp24
  · rw [Result.toState_getReg]; simp only [hr, headRVB]
    rw [RegFile.get_set_ne _ _ (by decide +kernel), RegFile.get_set_ne _ _ (by decide +kernel), RegFile.get_set_self _ _ (by decide +kernel),
      a0e]
  · rw [Result.toState_getReg]; simp only [hr, headRVB]
    rw [RegFile.get_set_ne _ _ (by decide +kernel), RegFile.get_set_self _ _ (by decide +kernel)]
    by_cases h6 : c.dig i = 6
    · simp only [h6, if_true, E.eval]
      rw [c.outSlot_ne i hi0]
      exact c.bufferE_eval h4 i
    · simp only [h6, if_false]
      rw [addC_eval]; exact c.oAt_eval hc i (by omega) _ a0e
  · rw [Result.toState_pc, hrp]; simp only [hr, headRVB, E.eval]
end LCtx
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
theorem land_mask (n k : Nat) (hk : k ≤ 9) :
    n &&& (512 * (2 ^ k - 1)) = 512 * (n / 512 % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, show (512 : Nat) = 2 ^ 9 by norm_num, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h9 : 9 ≤ j
  · simp only [h9, decide_true, Bool.true_and, show j - 9 + 9 = j by omega]
    by_cases hj : j - 9 < k
    · simp [hj]
    · simp [hj]
  · simp [h9]
theorem even_andNot1' (n : Nat) (h : n % 2 = 0) :
    BitVec.ofNat 64 n &&& ~~~1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
  by_cases h0 : j = 0
  · subst h0; simp; rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, Nat.testBit_zero]; simp [h]
  · simp [h0, hj]
theorem tab_target (a base b off : Nat) (h : off ≤ base) (ha : a + base + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 base + (BitVec.ofNat 64 b - BitVec.ofNat 64 off) =
      BitVec.ofNat 64 (a + (base - off) + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega
theorem field_shl (W s k : Nat) (hs : s ≤ 9) (hk : k ≤ 9) :
    W * 2 ^ s % 2 ^ 64 / 512 % 2 ^ k = W / 2 ^ (9 - s) % 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, show (512 : Nat) = 2 ^ 9 by norm_num,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
  by_cases hj : j < k
  · simp only [hj, decide_true, Bool.true_and, show j + 9 < 64 by omega, show s ≤ j + 9 by omega]
    rw [show j + 9 - s = j + (9 - s) by omega]
  · simp [hj]
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
namespace LCtx
theorem dig8_shift (X t' m : Nat) : X / 8 ^ (3 * t' + m) % 8 = X / 2 ^ (9 * t') / 8 ^ m % 8 := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_add, show (8 : Nat) ^ (3 * t') = 2 ^ (9 * t') by
    rw [show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_mul]; ring_nf]
theorem kOf_eq (c : LCtx) (t : Nat) (ht : t < 14) :
    c.kOf t = (if t < 7 then c.d0 else c.d1).toNat / 2 ^ (9 * (t % 7)) % 512 := by
  unfold kOf dig
  by_cases h7 : t < 7
  · simp only [h7, if_true, show 3 * t < 21 by omega, show 3 * t + 1 < 21 by omega, show 3 * t + 2 < 21 by omega]
    rw [show t % 7 = t by omega]
    have e0 : c.d0.toNat / 8 ^ (3 * t) % 8 = c.d0.toNat / 2 ^ (9 * t) % 8 := by
      have := dig8_shift c.d0.toNat t 0; simpa using this
    rw [e0, dig8_shift, dig8_shift]
    generalize c.d0.toNat / 2 ^ (9 * t) = Y
    norm_num
    omega
  · simp only [h7, if_false, show ¬ 3 * t < 21 by omega, show ¬ 3 * t + 1 < 21 by omega,
      show ¬ 3 * t + 2 < 21 by omega, show 3 * t < 42 by omega, show 3 * t + 1 < 42 by omega,
      show 3 * t + 2 < 42 by omega, if_true]
    rw [show t % 7 = t - 7 by omega, show 3 * t + 1 - 21 = 3 * (t - 7) + 1 by omega,
      show 3 * t + 2 - 21 = 3 * (t - 7) + 2 by omega, show 3 * t - 21 = 3 * (t - 7) by omega]
    have e0 : c.d1.toNat / 8 ^ (3 * (t - 7)) % 8 = c.d1.toNat / 2 ^ (9 * (t - 7)) % 8 := by
      have := dig8_shift c.d1.toNat (t - 7) 0; simpa using this
    rw [e0, dig8_shift, dig8_shift]
    generalize c.d1.toNat / 2 ^ (9 * (t - 7)) = Y
    norm_num
    omega
theorem kOf_lt (c : LCtx) (t : Nat) (ht : t < 14) : c.kOf t < 512 := by
  rw [c.kOf_eq t ht]; exact Nat.mod_lt _ (by norm_num)
theorem x_step (c : LCtx) (hc : c.ok) {s0 : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (t : Nat) (ht : t < 13) (hi : c.i0 ≤ 3 * t + 2) (hp : c.tX (3 * t + 2) < 257214)
    (hrun : vrun (c.tX (3 * t + 2)) 5 = some (xJ (if t + 1 < 7 then .x16 else .x17) (9 * ((t + 1) % 7))
      (if t=0 ∨ t=7 then .x27 else .x9)
      (BitVec.ofNat 64 (lowerImm (t+1)))))
    (acc : List Digest) (s : MachineState) (hs : c.EndInv s0 (3 * t + 2) acc s) :
    ∃ u, Steps vimage s (if 9 * ((t + 1) % 7) = 9 then 2 else 3)
      (if 9 * ((t + 1) % 7) = 9 then 2 else 3) u ∧ c.ChainIn s0 (3 * t + 3) acc u := by
  obtain ⟨⟨hR, hF, hS⟩, hlen, h25, hpc⟩ := hs
  have kr : ∀ r v, (r, v) ∈ c.known → r ∉ chainRegs → s.getReg r = v := fun r v hm hn =>
    (hR r hn).trans (hk _ hm)
  have hpc' : s.pc = pcOf (c.tX (3 * t + 2)) := by
    rw [hpc]; unfold endPc; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  set r := xJ (if t + 1 < 7 then .x16 else .x17) (9 * ((t + 1) % 7))
    (if t=0 ∨ t=7 then .x27 else .x9)
    (BitVec.ofNat 64 (lowerImm (t+1))) with hr
  have hst := piece_steps hrun hp s hpc' (by simp [hr, xJ])
  have hkeep := xJ_keeps (if t + 1 < 7 then .x16 else .x17) (9 * ((t + 1) % 7))
    (if t=0 ∨ t=7 then .x27 else .x9)
    (BitVec.ofNat 64 (lowerImm (t+1)))
  have hW : s.getReg (if t + 1 < 7 then .x16 else .x17) = (if t + 1 < 7 then c.d0 else c.d1) := by
    split
    · exact kr .x16 c.d0 (by simp [known]) (by decide +kernel)
    · exact kr .x17 c.d1 (by simp [known]) (by decide +kernel)
  have h2 : s.getReg (if t=0 ∨ t=7 then .x27 else .x9) =
      BitVec.ofNat 64 (((if 9*((t+1)%7)=9 then 512 else 1024)*(2^9-1)) + if t=0 ∨ t=7 then 0 else 1) := by
    have h6 := kr .x27 0x3fe00 (by simp [known]) (by decide +kernel)
    have h2 := kr .x9 0x7fc01 (by simp [known]) (by decide +kernel)
    split_ifs <;> simp_all <;> omega
  have hm := shE_mask_new s _ _ hW (9 * ((t + 1) % 7)) 9 (by omega) (le_refl _)
  have himm := lowerImm_even (t+1)
  have hk1 := c.kOf_lt (t + 1) (by omega)
  have hrow : ((if t + 1 < 7 then c.d0 else c.d1).toNat / 2 ^ (9 * ((t + 1) % 7)) % 2 ^ 9) = c.kOf (t + 1) := by
    rw [c.kOf_eq (t + 1) (by omega)]; rfl
  refine ⟨r.toState s, hst, ⟨⟨fun x hx => (hkeep.reg s (not_mem_sub hx (by decide +kernel))).trans (hR x hx),
    hF.mono (fun A _ h => by
      have hlo := hc.2.2.2.2.1
      unfold Wr bufferWr at h ⊢; rcases h with h | h | h
      · exact Or.inl h
      · right; left; obtain ⟨j, h1, h2, h3⟩ := h; exact ⟨j, h1, by omega, h3⟩
      · right; right; exact ⟨h.1, by omega, h.2.2⟩), hS⟩, by omega, h25, ?_⟩⟩
  rw [Result.toState_pc]
  simp only [hr, xJ, E.eval, BinOp.eval]
  rw [h2]
  rw [OneRegisterMask.masked_jump_conditional
    ((shE (if t + 1 < 7 then Reg.x16 else Reg.x17) (9 * ((t + 1) % 7))).eval s)
    (BitVec.ofNat 64 (lowerImm (t+1)))
    ((if 9*((t+1)%7)=9 then 512 else 1024)*(2^9-1))
    (by split_ifs <;> decide)
    (by simp only [BitVec.toNat_ofNat]; omega) (t=0 ∨ t=7)]
  have e : ((shE (if t + 1 < 7 then Reg.x16 else Reg.x17) (9 * ((t + 1) % 7))).eval s &&&
      BitVec.ofNat 64 ((if 9*((t+1)%7)=9 then 512 else 1024)*(2^9-1))) =
      BitVec.ofNat 64 ((if 9*((t+1)%7)=9 then 512 else 1024)*c.kOf (t+1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hm,hrow,BitVec.toNat_ofNat]
    symm; apply Nat.mod_eq_of_lt; split_ifs <;> omega
  rw [e, ofNat_add_ofNat, even_andNot1' _ (by split_ifs <;> omega)]
  have e2 : BitVec.ofNat 64 ((if 9*((t+1)%7)=9 then 512 else 1024)*c.kOf (t+1) +
      (lowerImm (t+1))) = pcOf (entW (t+1) (c.kOf (t+1))) := by
    rw [entW_address _ _ (by omega) hk1]
    congr 1
    split_ifs <;> omega
  rw [e2]
  unfold startPc
  rw [if_neg (by omega), if_pos (by omega), show (3*t+3)/3=t+1 by omega]
theorem xbfJ_keeps (w : Reg) (imm : Word) : Keeps (xbfJ w imm) [.x14] := by
  intro x hx
  simp only [xbfJ]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem land_hiMask (X : Nat) (hX : X < 2 ^ 64) : X &&& 18446744073709550592 = X / 2 ^ 10 * 2 ^ 10 := by
  have hM : (18446744073709550592 : Nat) = (2 ^ 54 - 1) * 2 ^ 10 := by norm_num
  rw [hM]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases hi : 10 ≤ i
  · rw [show i - 10 + 10 = i by omega]
    by_cases h64 : i < 64
    · simp [hi, show i - 10 < 54 by omega]
    · have : X.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this]
  · simp [hi]
theorem sra_hi_ok (W : BitVec 64) (h : W.toNat < 2 ^ 63) :
    ((W.sshiftRight 44) &&& 18446744073709550592#64).toNat = 1024 * (W.toNat / 2 ^ 54) := by
  have hm : W.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.sshiftRight_eq_of_msb_false hm, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (18446744073709550592#64).toNat = 18446744073709550592 from rfl,
    land_hiMask _ (by have := W.isLt; rw [Nat.shiftRight_eq_div_pow]; omega), Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul]
  norm_num
  ring
theorem sra_hi_bad (W : BitVec 64) (h : 2 ^ 63 ≤ W.toNat) (imm : Nat) (himm : imm < 2048) :
    (((W.sshiftRight 44) &&& 18446744073709550592#64) + BitVec.ofNat 64 imm &&& ~~~1#64).toNat < 0x1000 ∨
      2 ^ 63 ≤ (((W.sshiftRight 44) &&& 18446744073709550592#64) + BitVec.ofNat 64 imm &&& ~~~1#64).toNat := by
  have hm : W.msb = true := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.sshiftRight_eq_of_msb_true hm]
  have hA : 2 ^ 64 - 2 ^ 20 ≤ (~~~(~~~W >>> 44) &&& 18446744073709550592#64).toNat := by
    rw [BitVec.toNat_and, show (18446744073709550592#64).toNat = 18446744073709550592 from rfl,
      land_hiMask _ (BitVec.isLt _), BitVec.toNat_not, BitVec.toNat_ushiftRight, BitVec.toNat_not]
    have := W.isLt
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hA2 := (~~~(~~~W >>> 44) &&& 18446744073709550592#64).isLt
  generalize (~~~(~~~W >>> 44) &&& 18446744073709550592#64) = A at hA hA2
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, show (1#64).toNat = 1 from rfl]
  have hcl : ∀ Y : Nat, Y < 2 ^ 64 → Y &&& (2 ^ 64 - 1 - 1) ≤ Y ∧ Y - 1 ≤ Y &&& (2 ^ 64 - 1 - 1) := by
    intro Y hY
    refine ⟨Nat.and_le_left, ?_⟩
    have e : (2 ^ 64 - 1 - 1 : Nat) = (2 ^ 63 - 1) * 2 ^ 1 := by norm_num
    rw [e]
    have : Y &&& ((2 ^ 63 - 1) * 2 ^ 1) = Y / 2 ^ 1 * 2 ^ 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_land, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
        Nat.testBit_div_two_pow]
      by_cases hi : 1 ≤ i
      · rw [show i - 1 + 1 = i by omega]
        by_cases h64 : i < 64
        · simp [hi, show i - 1 < 63 by omega]
        · have : Y.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hY (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [this]
      · simp [hi]
    rw [this]; omega
  have := hcl ((A.toNat + imm % 2 ^ 64) % 2 ^ 64) (Nat.mod_lt _ (by norm_num))
  rw [Nat.mod_eq_of_lt (show imm < 2 ^ 64 by omega)] at this ⊢
  omega
theorem xbf_step (c : LCtx) (hc : c.ok) {s0 : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (t : Nat) (ht : t = 5 ∨ t = 12) (hi : c.i0 ≤ 3 * t + 2) (hp : c.tX (3 * t + 2) < 257214)
    (hrun : vrun (c.tX (3 * t + 2)) 4 = some (xbfJ (if t + 1 < 7 then .x16 else .x17)
      (BitVec.ofNat 64 (lowerImm (t+1)))))
    (hmsb : (if t + 1 < 7 then c.d0 else c.d1).toNat < 2 ^ 63)
    (acc : List Digest) (s : MachineState) (hs : c.EndInv s0 (3 * t + 2) acc s) :
    ∃ u, Steps vimage s 3 3 u ∧ c.ChainIn s0 (3 * t + 3) acc u := by
  obtain ⟨⟨hR, hF, hS⟩, hlen, h25, hpc⟩ := hs
  have kr : ∀ r v, (r, v) ∈ c.known → r ∉ chainRegs → s.getReg r = v := fun r v hm hn =>
    (hR r hn).trans (hk _ hm)
  have hpc' : s.pc = pcOf (c.tX (3 * t + 2)) := by
    rw [hpc]; unfold endPc; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  set r := xbfJ (if t + 1 < 7 then .x16 else .x17) (BitVec.ofNat 64 (lowerImm (t+1))) with hr
  have hst := piece_steps hrun hp s hpc' (by simp [hr, xbfJ])
  have hkeep := xbfJ_keeps (if t + 1 < 7 then .x16 else .x17) (BitVec.ofNat 64 (lowerImm (t+1)))
  have hW : s.getReg (if t + 1 < 7 then .x16 else .x17) = (if t + 1 < 7 then c.d0 else c.d1) := by
    split
    · exact kr .x16 c.d0 (by simp [known]) (by decide +kernel)
    · exact kr .x17 c.d1 (by simp [known]) (by decide +kernel)
  have himm := lowerImm_even (t+1)
  have hk1 := c.kOf_lt (t + 1) (by omega)
  have hrow : (if t + 1 < 7 then c.d0 else c.d1).toNat / 2^54 %512 = c.kOf (t+1) := by
    rw [c.kOf_eq (t+1) (by omega)]; rcases ht with rfl|rfl <;> rfl
  have e : ((if t+1<7 then c.d0 else c.d1).sshiftRight 44) &&& (18446744073709550592 : Word) =
      BitVec.ofNat 64 (1024*c.kOf (t+1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (18446744073709550592 : Word) = 18446744073709550592#64 from rfl, sra_hi_ok _ hmsb, ← hrow, Nat.mod_eq_of_lt (show (if t+1<7 then c.d0 else c.d1).toNat / 2^54 < 512 by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨r.toState s, hst, ⟨⟨fun x hx => (hkeep.reg s (not_mem_sub hx (by decide +kernel))).trans (hR x hx),
    hF.mono (fun A _ h => by
      have hlo := hc.2.2.2.2.1
      unfold Wr bufferWr at h ⊢; rcases h with h | h | h
      · exact Or.inl h
      · right; left; obtain ⟨j, h1, h2, h3⟩ := h; exact ⟨j, h1, by omega, h3⟩
      · right; right; exact ⟨h.1, by omega, h.2.2⟩), hS⟩, by omega, h25, ?_⟩⟩
  rw [Result.toState_pc]
  simp only [hr,xbfJ,E.eval,BinOp.eval,hW]
  rw [show ((44:Word).toNat%64)=44 from rfl,e,ofNat_add_ofNat,even_andNot1' _ (by omega)]
  have e2 : BitVec.ofNat 64 (1024*c.kOf (t+1)+(lowerImm (t+1))) = pcOf (entW (t+1) (c.kOf (t+1))) := by
    rw [entW_address _ _ (by omega) hk1]
    rcases ht with rfl|rfl <;> simp <;> congr 1 <;> omega
  rw [e2]
  unfold startPc
  rw [if_neg (by omega),if_pos (by omega),show (3*t+3)/3=t+1 by omega]
end LCtx
end SigGolfCandidate.T3M
namespace SigGolfCandidate.T3M
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3
namespace LCtx
def ChainOut (c : LCtx) (s0 : MachineState) (n : Nat) (acc : List Digest) (s : MachineState) : Prop :=
  c.Base s0 (c.Wr n) acc s ∧ acc.length = n - c.i0 ∧ s.pc = pcOf c.ret
theorem next_inline (c : LCtx) (s0 : MachineState) (i : Nat) (hi : i < 42) (h2 : i % 3 ≠ 2)
    (acc : List Digest) (s : MachineState) (hs : c.EndInv s0 i acc s) : c.ChainIn s0 (i + 1) acc s := by
  obtain ⟨hB, hlen, h25, hpc⟩ := hs
  refine ⟨hB, hlen.trans (by omega), h25, ?_⟩
  rw [hpc]
  simp only [endPc, startPc, show i ≠ 42 by omega, show i + 1 ≠ 42 by omega, if_false]
  by_cases h0 : i % 3 = 0
  · rw [if_pos h0, if_neg (show (i + 1) % 3 ≠ 0 by omega), if_pos (show (i + 1) % 3 = 1 by omega)]
    unfold tB; rw [show (i + 1) / 3 = i / 3 by omega]
    simp only [Nat.add_sub_cancel]
    simp only [show (1 < i+1) ↔ (0 < i) by omega]
  · rw [if_neg h0, if_pos (show i % 3 = 1 by omega), if_neg (show (i + 1) % 3 ≠ 0 by omega),
      if_neg (show (i + 1) % 3 ≠ 1 by omega)]
    unfold tC; rw [show (i + 1) / 3 = i / 3 by omega]
/-- M0 (A0, P2c): the checksum dispatch target for `t4 = 201 - c`. -/
theorem ckDispatch_eq (c : Nat) :
    (201#64 - BitVec.ofNat 64 c) <<< ((11 : Word).toNat % 64) + (-708 : Word) =
      BitVec.ofNat 64 (0x1000 + 4 * ckSlot c) := by
  -- `rw`, not `simp`: the literal simprocs make the kernel recurse too deeply here.
  rw [show (11 : Word).toNat % 64 = 11 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, show (-708 : Word).toNat = 2 ^ 64 - 708 from rfl]
  unfold ckSlot ckSum
  omega
theorem ckSlot_lt8 (c : Nat) (hc : c < 8) : ckSlot c = 101711 - 512 * c := by
  unfold ckSlot ckSum
  interval_cases c <;> rfl
theorem x13_step (c : LCtx) (hc : c.ok) {s0 : MachineState} (hk : ∀ p ∈ c.known, s0.getReg p.1 = p.2)
    (_hi : c.i0 ≤ 41) (hp : c.tX 41 < 257214) (hrun : vrun (c.tX 41) 4 = some ctabX)
    (acc : List Digest) (s : MachineState) (hs : c.EndInv s0 41 acc s) :
    ∃ u, Steps vimage s 2 2 u ∧ c.ChainIn s0 42 acc u := by
  obtain ⟨⟨hR, hF, hS⟩, hlen, h25, hpc⟩ := hs
  have kr : ∀ r v, (r, v) ∈ c.known → r ∉ chainRegs → s.getReg r = v := fun r v hm hn =>
    (hR r hn).trans (hk _ hm)
  have hpc' : s.pc = pcOf (c.tX 41) := by rw [hpc]; unfold endPc; simp
  have hst := piece_steps hrun hp s hpc' (by simp [ctabX])
  have h29 : s.getReg .x29 = 201#64 - BitVec.ofNat 64 c.ck := kr .x29 _ (by simp [known]) (by decide +kernel)
  refine ⟨ctabX.toState s, hst, ⟨⟨fun x hx => (ctabX_keeps.reg s (not_mem_sub hx (by decide +kernel))).trans (hR x hx),
    hF.mono (fun A _ h => by
      have hlo := hc.2.2.2.2.1
      unfold Wr bufferWr at h ⊢; rcases h with h | h | h
      · exact Or.inl h
      · right; left; obtain ⟨j, h1, h2, h3⟩ := h; exact ⟨j, h1, by omega, h3⟩
      · right; right; exact ⟨h.1, by omega, h.2.2⟩), hS⟩, by omega, h25, ?_⟩⟩
  · rw [Result.toState_pc]
    simp only [ctabX, E.eval, BinOp.eval, h29]
    rw [ckDispatch_eq c.ck, even_andNot1' _ (by omega)]
    unfold startPc; simp
theorem endPc_42_lt (c : LCtx) (hck : c.ck < 8) : c.endPc 42 < 257214 := by
  have hs : ckSlot c.ck = 101711 - 512 * c.ck := ckSlot_lt8 c.ck hck
  unfold endPc partLen; simp only [if_true]; rw [hs]; split_ifs <;> omega
theorem ckend_out (c : LCtx) (hc : c.ok) {s0 : MachineState} (acc : List Digest) (s : MachineState)
    (hs : c.EndInv s0 42 acc s) : c.ChainOut s0 43 acc s := by
  obtain ⟨hB, hlen, -, hpc⟩ := hs
  refine ⟨hB, hlen, ?_⟩
  rw [hpc, hc.2.2.2.2.2.2.2.1]
  unfold endPc; simp
end LCtx
end SigGolfCandidate.T3M

namespace SigGolfCandidate.T3M.LCtx
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3

theorem buffer_skip_base (c : LCtx) (hc : c.ok) (s0 s : MachineState) (h0 : c.Orig0 s0)
    (i : Nat) (hi : c.i0 ≤ i ∧ i ≤ 42) (hs : c.bufferSafe i)
    (acc : List Digest) (hlen : acc.length = i-c.i0) (hB : c.Base s0 (c.Wr i) acc s) :
    c.Base s0 (c.Wr (i+1)) (acc ++ [c.bufferVal i]) s := by
  obtain ⟨hR,hF,hA⟩ := hB
  refine ⟨hR, hF.mono (fun A _ h => c.bufferWr_mono i A h), ?_⟩
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hl : j < acc.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, ← List.getD_eq_getElem?_getD]
    exact hA j hl
  · have hj' : j = acc.length := by omega
    subst hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
      show c.i0+acc.length=i by omega]
    exact bufferVal_at hc h0.2 hi hs c.bufferBound_slot hF

theorem buffer_skip_inline (c : LCtx) (hc : c.ok) {s0 s : MachineState} (h0 : c.Orig0 s0)
    (i : Nat) (hi : c.i0 ≤ i ∧ i ≤ 42) (hSafe : c.bufferSafe i)
    (hpc : c.startPc i = c.endPc i) (acc : List Digest) (hs : c.ChainIn s0 i acc s) :
    c.EndInv s0 i (acc ++ [c.bufferVal i]) s := by
  obtain ⟨hB,hlen,h25,hp⟩ := hs
  refine ⟨c.buffer_skip_base hc s0 s h0 i hi hSafe acc hlen hB, ?_, h25, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · rwa [← hpc]

theorem buffer_skip_jump (c : LCtx) (hc : c.ok) {s0 s : MachineState} (h0 : c.Orig0 s0)
    (i : Nat) (hi : c.i0 ≤ i ∧ i ≤ 42) (hSafe : c.bufferSafe i)
    (hp : c.startPc i < 257214) (hrun : vrun (c.startPc i) 1 = some (skipJB (c.endPc i)))
    (acc : List Digest) (hs : c.ChainIn s0 i acc s) :
    ∃ t, Steps vimage s 1 1 t ∧ c.EndInv s0 i (acc ++ [c.bufferVal i]) t := by
  obtain ⟨hB,hlen,h25,hpc⟩ := hs
  set r := skipJB (c.endPc i)
  have hst := piece_steps hrun hp s hpc (by intro o ho; exact (List.not_mem_nil ho).elim)
  have hmem : ∀ A, (r.toState s).getMem A = s.getMem A := by
    intro A
    rw [Result.toState_getMem]
    rfl
  have hreg : ∀ x, (r.toState s).getReg x = s.getReg x := by
    intro x
    rw [Result.toState_getReg]
    exact RegFile.init_get_eval s x
  have hb := c.buffer_skip_base hc s0 s h0 i hi hSafe acc hlen hB
  refine ⟨r.toState s, hst, ⟨fun x hx => (hreg x).trans (hb.1 x hx), ?_, ?_⟩, ?_, h25, ?_⟩
  · intro A hA hn; rw [hmem]; exact hb.2.1 A hA hn
  · intro j hj; rcases hb.2.2 j hj with ⟨h1,h2⟩; exact ⟨(hmem _).trans h1,(hmem _).trans h2⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · rw [Result.toState_pc]; rfl
end SigGolfCandidate.T3M.LCtx
end
-- ==== merged from W9Machine_WctPackedHeader ====
section

set_option autoImplicit false
namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64
/-- C46: the prefix is `index · 2^33 + child · ftsSelMul coord + (2^16 - 2^11 · (coord / 2)) + 0xc0000 · (coord % 2)`.
C51: odd coordinates add `2^19 + 30 · 2^33` (the instance field is `index + 30`). -/
theorem chainPrefix_value (index coord child : Nat) (hk : coord < 9) (hj : child < 128) :
    V3.chainPrefix index coord child = (index + 30 * (coord % 2)) * 2 ^ 33 + child * ClaudeWCT.WCT9.ftsSelMul coord +
      (65536 - 2048 * (coord / 2)) + 524288 * (coord % 2) := by
  unfold V3.chainPrefix
  rw [Nat.mod_eq_of_lt (by omega : coord < 16)]
  ring_nf
theorem chainLow_add (index coord child chain digit : Nat) (h8 : coord ≠ 8) (hc : chain < 6) (hd : digit < 4)
    (h03 : ¬ (chain = 0 ∧ digit = 3)) :
    V3.chainLow index coord child chain digit =
      SigGolfCandidate.T3.ftsBias (V3.chainPrefix index coord child + (256 * chain + digit) + 1) := by
  unfold V3.chainLow
  rw [if_neg (by intro h; exact h03 ⟨by omega, by omega⟩), if_neg h8]
theorem leafLow_eq (index coord child : Nat) (hi : index < 2 ^ 31) (hk : coord < 9) (h8 : coord ≠ 8)
    (hj : child < 128) :
    V3.leafLow index coord child = SigGolfCandidate.T3.ftsBiasN (1541 + V3.chainPrefix index coord child) := by
  rw [chainPrefix_value _ _ _ hk hj]
  unfold V3.leafLow ClaudeWCT.WCT9.ftsLeafLow SigGolfCandidate.T3.ftsBiasN
  rw [if_neg h8, Nat.mod_eq_of_lt (by omega : coord < 16), Nat.mod_eq_of_lt hj,
    Nat.mul_comm (ClaudeWCT.WCT9.ftsSelMul coord) child]
  generalize child * ClaudeWCT.WCT9.ftsSelMul coord = X
  omega
/-- C47: coordinate 8's reflected chain word (`child · 2^20 + 8704 + 256 chain + digit - index · 2^33`) as a word;
C48g: the constant is `G + 6656` (C51: `G' + 6656 = 1045961009583841792`). -/
theorem chainLow8_word (index child chain digit : Nat) (hi : index < 2 ^ 31)
    (h03 : ¬ (chain % 8 = 0 ∧ digit % 4 = 3)) :
    BitVec.ofNat 64 (V3.chainLow index 8 child chain digit) =
      BitVec.ofNat 64 (child * 2 ^ 20 + 1045961009583841792 + 256 * chain + (2 ^ 64 - index * 2 ^ 33) + digit) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold V3.chainLow
  rw [if_neg h03, if_pos rfl]
  omega
/-- C47 / V6: coordinate 8's chain word (other than chain 0 step 3) is its leaf word `+ 508 + 256 chain + digit`. -/
theorem chainLow8_eq (index child chain digit : Nat) (hi : index < 2 ^ 31) (hj : child < 128)
    (h03 : ¬ (chain % 8 = 0 ∧ digit % 4 = 3)) :
    BitVec.ofNat 64 (V3.leafLow index 8 child) +
      (BitVec.ofNat 64 (256 * chain + digit) - BitVec.ofNat 64 18446744073709551108) =
      BitVec.ofNat 64 (V3.chainLow index 8 child chain digit) := by
  rw [show BitVec.ofNat 64 18446744073709551108 = -BitVec.ofNat 64 508 by decide, BitVec.sub_neg,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, chainLow8_word _ _ _ _ hi h03]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold V3.leafLow ClaudeWCT.WCT9.ftsLeafLow
  rw [if_pos rfl, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi]
  omega
theorem wordBias (n : Nat) :
    BitVec.ofNat 64 (SigGolfCandidate.T3.ftsBias n) =
      BitVec.ofNat 64 n + BitVec.ofNat 64 (2^64-1045961009583900161) := by
  calc
    BitVec.ofNat 64 (SigGolfCandidate.T3.ftsBias n) = BitVec.ofNat 64 (n+(2^64-1045961009583900161)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [SigGolfCandidate.T3.ftsBias, BitVec.toNat_ofNat, Nat.mod_mod]
      rw [Nat.add_sub_assoc (by norm_num : 1045961009583900161 ≤ 2^64)]
    _ = _ := BitVec.ofNat_add _ _
theorem wordBiasN (n : Nat) :
    BitVec.ofNat 64 (SigGolfCandidate.T3.ftsBiasN n) =
      BitVec.ofNat 64 n + BitVec.ofNat 64 (2^64-1045961009583902209) := by
  calc
    BitVec.ofNat 64 (SigGolfCandidate.T3.ftsBiasN n) = BitVec.ofNat 64 (n+(2^64-1045961009583902209)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [SigGolfCandidate.T3.ftsBiasN, BitVec.toNat_ofNat, Nat.mod_mod]
      rw [Nat.add_sub_assoc (by norm_num : 1045961009583902209 ≤ 2^64)]
    _ = _ := BitVec.ofNat_add _ _
set_option maxRecDepth 100000 in
theorem packedHeader_eval (s : MachineState) (index coord child chain digit : Nat)
    (hp : s.getReg .x31 = BitVec.ofNat 64 (V3.leafLow index coord child))
    (hi : index < 2 ^ 31) (hk : coord < 9) (hj : child < 128)
    (hc : chain < 6) (hd : digit < 4) (h03 : ¬ (chain = 0 ∧ digit = 3)) :
    (packedHeader chain digit).eval s = BitVec.ofNat 64 (V3.chainLow index coord child chain digit) := by
  simp only [packedHeader, addC_eval, E.eval, hp]
  by_cases h8 : coord = 8
  · subst h8
    exact chainLow8_eq _ _ _ _ hi hj (by intro h; exact h03 ⟨by omega, by omega⟩)
  rw [leafLow_eq _ _ _ hi hk h8 hj, chainLow_add _ _ _ _ _ h8 hc hd h03]
  rw [wordBiasN, wordBias]
  simp only [BitVec.ofNat_add]
  rw [show (BitVec.ofNat 64 (2^64-1045961009583902209)) =
      BitVec.ofNat 64 (2^64-1045961009583900161) + BitVec.ofNat 64 18446744073709551108 - 1540#64 by decide,
    show (1541#64) = 1540#64 + 1#64 by decide]
  abel
theorem packedPos_eval (s : MachineState) (digit : Nat) (hd : digit < 4)
    (h9 : (s.getReg .x9).truncate 8 = 1#8) (h13 : (s.getReg .x13).truncate 8 = 2#8)
    (h19 : (s.getReg .x19).truncate 8 = 3#8) :
    ((packedPos digit).eval s).truncate 8 = (BitVec.ofNat 64 digit).truncate 8 := by
  interval_cases digit <;> simp [packedPos, E.eval, h9, h13, h19]
theorem wct_header_step (k index child t old digit : Nat) (hk : k < 9)
    (hi : index < 2 ^ 31) (hj : child < 128) (ht : t < 6) (ho : old < 4) (hd : digit < 4)
    (ho03 : ¬ (t = 0 ∧ old = 3)) (hd03 : ¬ (t = 0 ∧ digit = 3)) :
    StoreKind.merge .b (BitVec.ofNat 64 (V3.chainLow index k child t old)) 0
      (BitVec.ofNat 64 digit) = BitVec.ofNat 64 (V3.chainLow index k child t digit) := by
  by_cases h8 : k = 8
  · subst h8
    rw [chainLow8_word _ _ _ _ hi (by intro h; exact ho03 ⟨by omega, by omega⟩),
      chainLow8_word _ _ _ _ hi (by intro h; exact hd03 ⟨by omega, by omega⟩)]
    exact mergeByteZero _ old digit (by omega) (by omega) (by omega)
  rw [chainLow_add _ _ _ _ _ h8 ht ho ho03, chainLow_add _ _ _ _ _ h8 ht hd hd03]
  have ha : (V3.chainPrefix index k child + 256*t) % 256 = 0 := by
    rw [chainPrefix_value _ _ _ hk hj]
    have := ClaudeWCT.WCT9.ftsSelMul_mul_mod k child
    generalize child * ClaudeWCT.WCT9.ftsSelMul k = X at *
    omega
  simpa only [Nat.add_assoc] using mergeByteBias
    (V3.chainPrefix index k child + 256*t) old digit ha (by omega) (by omega)
end W9Machine
end
-- ==== merged from W9Machine_WctImage ====
section

namespace W9Machine.Frozen
open SigGolfCandidate.T3M.Images in
def codeChunks : List (List (BitVec 32)) := SigGolfCandidate.T3M.Verify.vChunks
def dataChunks : List (List (BitVec 8)) := [SigGolfCandidate.T3M.Images.verifyData]
def image : SigGolfCandidate.Legacy.Riscv.Image := ⟨codeChunks.flatten, dataChunks.flatten⟩
def chainEntries : List Nat := [195584, 195648, 195712, 195776, 195840, 195904, 195968, 196032, 196096, 196160, 196224, 196288, 196352, 196416, 196480, 196544, 196608, 196672, 196736, 196800, 196864, 196928, 196992, 197056, 197120, 197184, 197248, 197312, 197376, 197440, 197504, 197568, 197632, 197696, 197760, 197824, 197888, 197952, 198016, 198080, 198144, 198208, 198272, 198336, 198400, 198464, 198528, 198592, 198656, 198720, 198784, 198848, 198912, 198976, 199040, 199104, 199168, 199232, 199296, 199360, 199424, 199488, 199552, 199616, 199680, 199744, 199808, 199872, 199936, 200000, 200064, 200128, 200192, 200256, 200320, 200384, 200448, 200512, 200576, 200640, 200704, 200768, 200832, 200896, 200960, 201024, 201088, 201152, 201216, 201280, 201344, 201408, 201472, 201536, 201600, 201664, 201728, 201792, 201856, 201920, 201984, 202048, 202112, 202176, 202240, 0, 202304, 202368, 202432, 0, 0, 202496, 202560, 202624, 202688, 202752, 202816, 202880, 202944, 203008, 203072, 203136, 203200, 0, 0, 203264, 203328, 0, 203392, 203456, 203520, 203584, 203648, 203712, 203776, 203840, 203904, 203968, 204032, 204096, 204160, 204224, 204288, 204352, 204416, 204480, 204544, 204608, 204672, 204736, 204800, 204864, 204928, 204992, 205056, 205120, 205184, 205248, 205312, 205376, 205440, 205504, 205568, 205632, 205696, 205760, 205824, 205888, 205952, 206016, 206080, 206144, 0, 0, 206208, 206272, 0, 206336, 206400, 206464, 206528, 206592, 206656, 206720, 206784, 206848, 0, 206912, 206976, 207040, 207104, 207168, 207232, 207296, 207360, 207424, 207488, 207552, 207616, 207680, 207744, 207808, 207872, 207936, 208000, 208064, 208128, 208192, 208256, 208320, 208384, 208448, 208512, 208576, 208640, 208704, 208768, 208832, 208896, 208960, 209024, 209088, 209152, 209216, 209280, 209344, 209408, 209472, 209536, 209600, 209664, 209728, 209792, 209856, 209920, 209984, 210048, 210112, 210176, 210240, 210304, 210368, 210432, 210496, 210560, 210624, 210688, 210752, 210816, 210880, 210944, 211008, 211072, 211136, 211200, 211264, 211328, 211392, 211456, 211520, 211584, 211648, 211712, 211776, 211840, 211904, 211968, 212032, 212096, 212160, 212224, 212288, 212352, 212416, 212480, 212544, 212608, 212672, 212736, 212800, 0, 212864, 212928, 212992, 0, 0, 213056, 213120, 213184, 213248, 213312, 213376, 213440, 213504, 213568, 213632, 213696, 213760, 0, 0, 213824, 213888, 0, 213952, 214016, 214080, 214144, 214208, 214272, 214336, 214400, 214464, 214528, 214592, 214656, 214720, 214784, 214848, 214912, 214976, 215040, 215104, 215168, 215232, 215296, 215360, 215424, 215488, 0, 0, 0, 215552, 215616, 0, 0, 0, 0, 0, 0, 215680, 215744, 215808, 0, 0, 0, 215872, 0, 0, 0, 215936, 0, 0, 0, 216000, 0, 216064, 216128, 0, 0, 216192, 0, 0, 0, 0, 0, 216256, 216320, 216384, 216448, 0, 0, 216512, 216576, 216640, 216704, 216768, 216832, 216896, 216960, 217024, 0, 0, 0, 217088, 0, 0, 0, 217152, 217216, 217280, 217344, 0, 0, 0, 0, 0, 0, 0, 0, 217408, 217472, 0, 0, 0, 0, 217536, 217600, 0, 217664, 217728, 217792, 217856, 217920, 217984, 0, 218048, 218112, 218176, 218240, 218304, 218368, 0, 218432, 0, 0, 218496, 218560, 0, 218624, 218688, 218752, 218816, 218880, 218944, 219008, 219072, 219136, 219200, 219264, 219328, 219392, 219456, 219520, 219584, 219648, 219712, 219776, 219840, 219904, 219968, 220032, 220096, 220160, 220224, 220288, 220352, 220416, 220480, 220544, 220608, 220672, 220736, 220800, 220864, 0, 0, 220928, 220992, 0, 221056, 221120, 221184, 221248, 221312, 221376, 221440, 221504, 221568, 0, 221632, 221696, 221760, 221824, 221888, 221952, 222016, 222080, 222144, 222208, 222272, 222336, 222400, 222464, 222528, 222592, 222656, 222720, 0, 0, 0, 222784, 0, 0, 0, 222848, 0, 222912, 222976, 0, 0, 223040, 0, 0, 0, 0, 0, 223104, 223168, 0, 0, 0, 0, 223232, 223296, 223360, 223424, 223488, 223552, 223616, 223680, 223744, 0, 0, 223808, 223872, 0, 223936, 224000, 0, 0, 0, 0, 224064, 224128, 0, 224192, 224256, 224320, 224384, 224448, 224512, 224576, 224640, 224704, 224768, 224832, 224896, 224960, 225024, 225088, 225152, 225216, 225280, 225344, 225408, 225472, 225536, 225600, 225664, 225728, 225792, 225856, 225920, 225984, 226048, 226112, 226176, 226240, 226304, 226368, 226432, 226496, 226560, 226624, 226688, 226752, 226816, 226880, 226944, 227008, 227072, 227136, 227200, 227264, 227328, 227392, 227456, 227520, 227584, 227648, 0, 227712, 227776, 227840, 0, 227904, 227968, 0, 228032, 0, 228096, 228160, 228224, 228288, 228352, 228416, 228480, 228544, 228608, 228672, 228736, 228800, 228864, 0, 228928, 228992, 229056, 229120, 229184, 229248, 229312, 229376, 229440, 229504, 229568, 229632, 229696, 229760, 229824, 229888, 229952, 230016, 230080, 230144, 230208, 230272, 230336, 230400, 230464, 230528, 230592, 230656, 230720, 230784, 230848, 230912, 230976, 231040, 231104, 231168, 231232, 231296, 231360, 231424, 231488, 231552]
def layout : W9Machine.Layout := ⟨image, fun r => chainEntries.getD r.val 0, fun j => 246464 + 64*j.val, fun k => [97, 183, 268, 352, 438, 522, 606, 691, 775].getD k.val 0, 0⟩
end W9Machine.Frozen

namespace W9Machine.SharedLayout
/-- The chain proof uses raw child labels. B tables permute their physical
authentication paths internally while retaining raw labels in leaf headers. C48g: the even (A) path of child `c`
starts at word `235811 + 64 c` (offset 35 of the coordinate-8 slot `c`), entered at `childWord + 1`. C51: the odd
(B) path of child `c` starts at word `245185 + 64 c` (bank slot `791 + c`). -/
def childWord (coordinate child : Nat) : Nat :=
  if coordinate < 8 ∧ coordinate % 2 = 0 then 235810 + 64 * child
  else if coordinate = 8 then 235776 + 64 * child
  else 245184 + 64 * child
/-- `start k + length k` of the shared dispatcher (`W9Drv.SharedDispatch`; C48g: the even blocks are one word
shorter); coordinate 8's dispatcher is 9 words
(765..773) after the dispatch hoist, so its children receive `ra = pcOf 774` and return with `320(ra)`. -/
def returnWord (k : Fin 9) : Nat := [303,817,1327,1839,2351,2863,3374,3886,4399].getD k.val 0
def layout (coordinate : Fin 9) : W9Machine.Layout :=
  ⟨Frozen.image, Frozen.layout.chainWord, fun j => childWord coordinate.val j.val, returnWord, 0⟩
theorem image_eq (k : Fin 9) : (layout k).image = Frozen.image := rfl
theorem chain_eq (k : Fin 9) (r : Fin 666) :
    (layout k).chainWord r = Frozen.layout.chainWord r := rfl
end W9Machine.SharedLayout

namespace W9Machine
/-- Verify layouts run the FTS banks unshifted. -/
theorem Frozen.base_eq (k : Fin 9) : Chain.base Frozen.layout k = coordinateBase k := rfl
theorem SharedLayout.base_eq (k k' : Fin 9) : Chain.base (SharedLayout.layout k) k' = coordinateBase k' := rfl
end W9Machine
end
-- ==== merged from W9Machine_WctChainPieces ====
section

namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64
/-- C52+Z / V6: the routine tail. When `seta = true` (chain 0 inactive):
`sd t6,897(s0); addi a0,s0,881; addi a1,zero,128; jalr zero,1794(s7)`.
When `seta = false` (chain 0 ran last and its step 3 already stored `t6` at `897(s0)` and left `a0 = s0 + 881`):
`addi a1,zero,128; jalr zero,1794(s7)`. -/
def leafSetupRel (seta : Bool) : Result :=
  if seta then
    ⟨⟨(RegFile.init.set .x10 (addC (.reg .x8) 881)).set .x11 (.c 128),
      [(kAt .x8 881 16, .reg .x31)],
      [.valid (kAt .x8 881 16) 8]⟩,
      .bin .and (.bin .add (.reg .x23) (.c 1794#64)) (.c (~~~1#64)), .jump, 4, 4⟩
  else
    ⟨⟨RegFile.init.set .x11 (.c 128), [], []⟩,
      .bin .and (.bin .add (.reg .x23) (.c 1794#64)) (.c (~~~1#64)), .jump, 2, 2⟩
inductive ChainPieceKind where
  | head (off dst chain digit : Nat)
  | headK (off chain digit : Nat)
  | headL (off dst : Nat)
  | rung (digit : Nat) (dst : Option Nat)
  | rungL
  | copy (off dst : Nat)
  | jump (target : Nat)
  | leaf (seta : Bool)
  deriving BEq, DecidableEq, Repr
def ChainPieceKind.isLeaf : ChainPieceKind → Bool
  | .leaf _ => true
  | _ => false
structure ChainPiece where
  pc : Nat
  words : List (BitVec 32)
  kind : ChainPieceKind
  deriving Repr
def ChainPiece.result (p : ChainPiece) : Result :=
  match p.kind with
  | .head off dst chain digit =>
      headRHRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) p.pc chain digit
  | .headK off chain digit => headKRel .x8 (BitVec.ofNat 64 (off + 241)) p.pc chain digit
  | .headL off dst => headLRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) p.pc
  | .rung digit dst => rungRRel .x8 digit (dst.map (fun d => BitVec.ofNat 64 (d + 241))) p.pc
  | .rungL => rungLRel p.pc
  | .copy off dst => copyFHRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) p.pc
  | .jump target => ⟨SymState.init, .c (pcOf target), .jump, 1, 1⟩
  | .leaf seta => leafSetupRel seta
def ChainPiece.checked (p : ChainPiece) : Bool :=
  rOK (symRun {} p.words (pcOf p.pc) p.words.length) p.result
end W9Machine
end
-- ==== merged from W9Machine_WctRoutineModel ====
section

section


namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv
def chainEntries : List Nat := Frozen.chainEntries
end W9Machine
end

section



namespace W9Machine
open SigGolfCandidate.T3M
/-- Witness stack: FTS chain `t`'s block offset from `s0 + 241` (C52: H 640 (the leaf block), G 504, F 528, G 400,
F 424, F 320). -/
def ftsOff (t : Nat) : Nat := ClaudeWCT.W9.T3M.wctChainOff t
/-- Where an interior step (and an in-place terminal step) leaves its output: F `off + 48` (the value slot),
G and H `off - 16` (the high half lands on the value at `off`). -/
def ftsOut (t : Nat) : Nat :=
  if ClaudeWCT.WCT9.ftsIsG t || ClaudeWCT.WCT9.ftsIsH t then ftsOff t - 16 else ftsOff t + 48
/-- C53/C54r: the first active chain run after `t` (in the routine's chain order). -/
def nextActive (digits : List Nat) (t : Nat) : Option Nat :=
  (((ClaudeWCT.WCT9.chainOrder digits).dropWhile (· ≠ t)).drop 1).find? fun k => digits.getD k 0 != 0
/-- C55: the last active chain run before `t` (in the routine's chain order). -/
def prevActive (digits : List Nat) (t : Nat) : Option Nat :=
  (((ClaudeWCT.WCT9.chainOrder digits).takeWhile (· ≠ t)).filter fun k => digits.getD k 0 != 0).getLast?
/-- C53: chain `j` is a one-step chain that writes its end slot directly. -/
def directOne (digits : List Nat) (j : Nat) : Bool :=
  decide (1 ≤ j ∧ j ≤ 5 ∧ digits.getD j 0 = 1 ∧ (j = 5 ∨ digits.getD (j + 1) 0 ≠ 0))
/-- C55: chain `p` is an active copy chain (`0 < p < 5`, inactive right neighbour). -/
def isCopy (digits : List Nat) (p : Nat) : Bool :=
  decide (0 < p ∧ p < 5 ∧ digits.getD p 0 ≠ 0 ∧ digits.getD (p + 1) 0 = 0)
def c53SrcRaw (digits : List Nat) (t : Nat) : Bool :=
  decide (0 < t ∧ t < 5 ∧ digits.getD t 0 = 1 ∧ digits.getD (t + 1) 0 = 0) &&
    match nextActive digits t with
    | some j => directOne digits j
    | none => false
/-- C55: one-step copy chain `t` immediately preceded by another copy chain `pa` (not `c53SrcRaw`) reuses
`a2 = ftsOut pa` via `.headK` and copies from `ftsOut pa` to `t`'s leaf slot. -/
def c55Buf (digits : List Nat) (t : Nat) : Option Nat :=
  if decide (0 < t ∧ t < 5 ∧ digits.getD t 0 = 1 ∧ digits.getD (t + 1) 0 = 0) then
    match prevActive digits t with
    | some pa => if isCopy digits pa && !c53SrcRaw digits pa then some (ftsOut pa) else none
    | none => none
  else none
/-- C53: one-step chain `t` (inactive right neighbour, not C55) writes its answer at the end slot of the next active
chain `j` (a direct one-step chain), copies it to its own slot, and `j`'s head reuses `a2`. -/
def c53Src (digits : List Nat) (t : Nat) : Bool :=
  (c55Buf digits t).isNone && c53SrcRaw digits t
def c53Slot (digits : List Nat) (t : Nat) : Nat :=
  match nextActive digits t with
  | some j => 672 + 16 * j
  | none => 0
def c53Sink (digits : List Nat) (j : Nat) : Bool :=
  (List.range' 1 4).any fun i => c53Src digits i && nextActive digits i == some j
/-- `.copy off dst` copies `off + 48`, `off + 56` (the 16 bytes at `ftsOut t`) to the leaf slot.
Stage 2A (V6 + C55): chain 0 step 3 uses `.headL` / `.rungL` (storing `t6` directly), and C55 chains reuse `a2`. -/
def expectedChainKinds (digits : List Nat) (t : Nat) : List ChainPieceKind :=
  let d := digits.getD t 0
  if d = 0 then [] else
  if t = 0 then
    let off := ftsOff 0
    let out := ftsOut 0
    if d = 1 then [.headL off out]
    else
      [.head off out 0 (4 - d)] ++
        ((List.range' (5 - d) (d - 2)).map fun step ↦ .rung step none) ++
        [.rungL]
  else match c55Buf digits t with
  | some buf =>
      [.headK (ftsOff t) t 3, .copy (buf - 48) (672 + 16 * t)]
  | none =>
    if c53Src digits t then
      [.head (ftsOff t) (c53Slot digits t) t 3, .copy (c53Slot digits t - 48) (672 + 16 * t)]
    else if c53Sink digits t then [.headK (ftsOff t) t 3] else
      let off := ftsOff t
      let out := ftsOut t
      let slot := 672 + 16 * t
      let own := 0 < t ∧ t < 5 ∧ digits.getD (t + 1) 0 = 0
      let dst := if own then out else slot
      [.head off (if d = 1 then dst else out) t (4 - d)] ++
        ((List.range' (5 - d) (d - 1)).map fun step ↦
          .rung step (if step = 3 ∧ dst ≠ out then some dst else none)) ++
        (if own then [.copy (out - 48) slot] else [])
/-- C52: chains 1..5 in index order, then chain 0 (in place on the leaf block, it reads chain 1's end), then the
leaf tail (`addi a0` only when chain 0 is inactive). -/
def expectedKinds (digits : List Nat) : List ChainPieceKind :=
  (ClaudeWCT.WCT9.chainOrder digits).flatMap (expectedChainKinds digits) ++ expectedChainKinds digits 0 ++
    [.leaf (decide (digits.getD 0 0 = 0))]
def ChainPiece.isHash (p : ChainPiece) : Bool :=
  match p.kind with
  | .head .. | .headK .. | .headL .. | .rung .. | .rungL => true
  | _ => false
def ChainPiece.totalCycles (p : ChainPiece) : Nat :=
  p.result.cycles + if p.isHash then 8 else 0
def ChainPiece.nextPc (p : ChainPiece) : Nat :=
  match p.kind with
  | .jump target => target
  | _ => p.pc + p.words.length
structure ChainRoutine where
  rank : Nat
  digits : List Nat
  pieces : List ChainPiece
def ChainRoutine.cycles (r : ChainRoutine) : Nat := (r.pieces.map ChainPiece.totalCycles).sum
def ChainRoutine.fuel (r : ChainRoutine) : Nat := (r.pieces.map fun p ↦ p.words.length).sum
def ChainRoutine.checked (r : ChainRoutine) : Bool :=
  decide (r.rank < 666) &&
  (r.digits == (ClaudeWCT.WCT9.compositions 5 6 7).getD r.rank []) &&
  (r.pieces.head?.map ChainPiece.pc == some (chainEntries.getD r.rank 0)) &&
  (r.pieces.filterMap (fun p ↦ match p.kind with | .jump _ => none | k => some k)
    == expectedKinds r.digits) &&
  ((r.pieces.zip r.pieces.tail).all fun pq ↦ pq.2.pc == pq.1.nextPc) &&
  ((r.pieces.filter ChainPiece.isHash).length == 7) &&
  decide (r.cycles ≤ 89) && decide (r.fuel ≤ 40)
end W9Machine
end
end
-- ==== merged from W9Machine_WctChainTrace ====
section

namespace W9Machine
inductive ChainWord where
  | original (offset : Nat)
  | header (chain step : Nat)
  | zero
  | answer (query word : Nat)
  | leafHeader
  deriving BEq, DecidableEq, Repr
structure ChainTrace where
  mem : List (Nat × ChainWord) := []
  input : Nat := 0
  output : Nat := 0
  chain : Nat := 0
  queries : List (List ChainWord) := []
  valid : Bool := true
  deriving Repr
def ChainTrace.read (s : ChainTrace) (off : Nat) : ChainWord :=
  ((s.mem.find? fun p => p.1 == off).map Prod.snd).getD (.original off)
def ChainTrace.put (s : ChainTrace) (off : Nat) (v : ChainWord) : ChainTrace :=
  { s with mem := (off, v) :: s.mem }
def ChainTrace.hash (s : ChainTrace) : ChainTrace :=
  let q := s.queries.length
  let input := (List.range 8).map fun i => s.read (s.input + 8 * i)
  let s := { s with queries := s.queries ++ [input] }
  (List.range 4).foldl (fun s i => s.put (s.output + 8 * i) (.answer q i)) s
def ChainTrace.step (s : ChainTrace) : ChainPieceKind → ChainTrace
  | .head off dst chain digit =>
      let s := s.put (off + 16) (.header chain digit)
      ({ s with input := off, output := dst, chain := chain }).hash
  | .headK off chain digit =>
      let s := s.put (off + 16) (.header chain digit)
      ({ s with input := off, chain := chain }).hash
  | .headL off dst =>
      let s := s.put (off + 16) (.header 0 3)
      ({ s with input := off, output := dst, chain := 0 }).hash
  | .rung digit dst =>
      let headerOk := match s.read (s.input + 16) with
        | .header chain _ => chain == s.chain
        | _ => false
      let s := s.put (s.input + 16) (.header s.chain digit)
      ({ s with output := dst.getD s.output, valid := s.valid && headerOk }).hash
  | .rungL =>
      let s := s.put (s.input + 16) (.header 0 3)
      s.hash
  | .copy off dst =>
      let lo := s.read (off + 48)
      let hi := s.read (off + 56)
      (s.put dst lo).put (dst + 8) hi
  | .jump _ => s
  | .leaf seta => if seta then s.put 656 .leafHeader else s
def chainTrace (r : ChainRoutine) : ChainTrace :=
  r.pieces.foldl (fun s p => s.step p.kind) {}
def traceLeafSlot (t : Nat) : Nat := if t = 0 then 640 else 672 + 16 * t
/-- C52/C54r: the number of queries before chain `t` (order: chains 1..5 in the routine's chain order, then
chain 0). -/
def qBase (digits : List Nat) (t : Nat) : Nat :=
  if t = 0 then ((digits.drop 1).take 5).sum
  else (((ClaudeWCT.WCT9.chainOrder digits).takeWhile (· ≠ t)).map fun c => digits.getD c 0).sum
/-- C52: where chain `t`'s end lies after the routine has run it: chain 0 (H) keeps the high half (answer words 2, 3)
of its last query, the others the low half. -/
def expectedEndpoint (digits : List Nat) (t word : Nat) : ChainWord :=
  if digits.getD t 0 = 0 then .original (traceLeafSlot t + 8 * word)
  else if t = 0 then .answer (qBase digits 0 + digits.getD 0 0 - 1) (word + 2)
  else .answer (qBase digits t + digits.getD t 0 - 1) word
/-- Witness stack: G chains (1, 3) hash `value | header | pad0 | pad1` and their interior steps keep the high half
(answer words 2, 3); F chains hash `pad0 | header | pad1 | value` and keep the low half. C52: chain 0 (H) hashes
`value | header | word 664 | P (672) | E1 (chain 1's end at 688)` and keeps the high half on every step. -/
def chainQueryWords (digits : List Nat) (t j : Nat) : List ChainWord :=
  let off := ftsOff t
  let q := qBase digits t + j
  let hdr := ChainWord.header t (4 - digits.getD t 0 + j)
  if t = 0 then
    [if j = 0 then .original off else .answer (q - 1) 2,
      if j = 0 then .original (off + 8) else .answer (q - 1) 3,
      hdr, .original (off + 24), .original (off + 32), .original (off + 40),
      expectedEndpoint digits 1 0, expectedEndpoint digits 1 1]
  else if ClaudeWCT.WCT9.ftsIsG t then
    [if j = 0 then .original off else .answer (q - 1) 2,
      if j = 0 then .original (off + 8) else .answer (q - 1) 3,
      hdr, .original (off + 24), .original (off + 32), .original (off + 40),
      .original (off + 48), .original (off + 56)]
  else
    [.original off, .original (off + 8), hdr, .original (off + 24),
      .original (off + 32), .original (off + 40),
      if j = 0 then .original (off + 48) else .answer (q - 1) 0,
      if j = 0 then .original (off + 56) else .answer (q - 1) 1]
def chainQs (digits : List Nat) (t : Nat) : List (List ChainWord) :=
  (List.range (digits.getD t 0)).map (chainQueryWords digits t)
def expectedQueries (digits : List Nat) : List (List ChainWord) :=
  (ClaudeWCT.WCT9.chainOrder digits).flatMap (chainQs digits) ++ chainQs digits 0
def ChainRoutine.traceChecked (r : ChainRoutine) : Bool :=
  let s := chainTrace r
  s.valid && (s.queries == expectedQueries r.digits) &&
    ((List.range 6).all fun t => (List.range 2).all fun word =>
      s.read (traceLeafSlot t + 8 * word) == expectedEndpoint r.digits t word) &&
    ((s.read 656 == .leafHeader) || (s.read 656 == .header 0 3)) && (s.read 664 == .original 664) &&
    (s.mem.all fun p => decide (p.1 % 8 = 0 ∧ p.1 + 8 ≤ 784))
end W9Machine
end
-- ==== merged from W9Machine_WctRelativeMem ====
section

section
set_option autoImplicit false
namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64
theorem headRHRel_keeps (rb : Reg) (off dst : Word) (p chain digit : Nat) :
    Keeps (headRHRel rb off dst p chain digit) [.x10, .x12, .x25] := by
  intro x hx
  simp only [headRHRel]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem headKRel_keeps (rb : Reg) (off : Word) (p chain digit : Nat) :
    Keeps (headKRel rb off p chain digit) [.x10, .x25] := by
  intro x hx
  simp only [headKRel]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem headLRel_keeps (rb : Reg) (off dst : Word) (p : Nat) :
    Keeps (headLRel rb off dst p) [.x10, .x12] := by
  intro x hx
  simp only [headLRel]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem rungLRel_keeps (p : Nat) : Keeps (rungLRel p) [] := by
  intro x _; rfl
theorem headLRel_addresses (rb : Reg) (off dst : Word) (p : Nat) (s : MachineState) :
    ((headLRel rb off dst p).toState s).getReg .x10 = s.getReg rb + off ∧
    ((headLRel rb off dst p).toState s).getReg .x12 = s.getReg rb + dst := by
  simp [headLRel, Result.toState_getReg, RegFile.get, RegFile.set, addC_eval, E.eval]
theorem rungRRel_keeps (rb : Reg) (digit : Nat) (dst : Option Word) (p : Nat) :
    Keeps (rungRRel rb digit dst p) [.x12] := by
  intro x hx; cases dst <;> first | rfl | exact RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))
theorem copyFHRel_keeps (rb : Reg) (off dst : Word) (p : Nat) :
    Keeps (copyFHRel rb off dst p) [.x3, .x14] := by
  intro x hx
  simp only [copyFHRel, copyRegs]
  rw [RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp)),
    RegFile.get_set_ne _ _ (ne_of_not_mem hx (by simp))]
theorem headRHRel_addresses (rb : Reg) (off dst : Word) (p chain digit : Nat)
    (s : MachineState) :
    ((headRHRel rb off dst p chain digit).toState s).getReg .x10 = s.getReg rb + off ∧
    ((headRHRel rb off dst p chain digit).toState s).getReg .x12 = s.getReg rb + dst := by
  simp [headRHRel, Result.toState_getReg, RegFile.get, RegFile.set, addC_eval, E.eval]
end W9Machine
end
section
namespace W9Machine
open SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest pad64)
theorem hashInput_blk4 (t : MachineState) (A : Nat) (a b c d : Digest)
    (h10 : t.getReg .x10 = BitVec.ofNat 64 A) (h11 : t.getReg .x11 = BitVec.ofNat 64 64) (hA : A % 8 = 0)
    (hA' : A + 64 < 2 ^ 64) (ha : DigAt t A a) (hb : DigAt t (A + 16) b) (hc : DigAt t (A + 32) c)
    (hd : DigAt t (A + 48) d) : hashInput t = toQ (pad64 (blk4 a b c d)) := by
  rw [pad64_blk4]
  apply hashInput_words8 t _ A (blk4_length _ _ _ _) h10 hA hA' h11
  rw [wordsOf_blk4, ha.1, ha.2, hb.1, hc.1, hd.1, show A + 24 = A + 16 + 8 by omega, hb.2,
    show A + 40 = A + 32 + 8 by omega, hc.2, show A + 56 = A + 48 + 8 by omega, hd.2]
end W9Machine
end
section
namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify SigGolfCandidate.Rv RiscvZkvm.Rv64
open SigGolfCandidate.T3 (Digest pad64)
theorem relative_key (s : MachineState) (rb : Reg) (B off n : Nat)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) :
    (kAt rb (BitVec.ofNat 64 off) n).eval s = BitVec.ofNat 64 (B + off + n) := by
  simp only [kAt, Addr.eval, E.eval, hbase, ofNat_add_ofNat, Nat.add_assoc]
theorem headRHRel_mem (s : MachineState) (rb : Reg) (B off dst p chain digit A : Nat)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) (hhi : B + off + 64 < 2 ^ 64)
    (hA : A < 2 ^ 64) :
    ((headRHRel rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst) p chain digit).toState s).getMem
      (BitVec.ofNat 64 A) =
      if A = B + off + 16 then (packedHeader chain digit).eval s else s.getMem (BitVec.ofNat 64 A) := by
  exact memEval_one s _ _ (B + off + 16) A
    (relative_key s rb B off 16 hbase) (by omega) hA
theorem headKRel_address (rb : Reg) (off : Word) (p chain digit : Nat) (s : MachineState) :
    ((headKRel rb off p chain digit).toState s).getReg .x10 = s.getReg rb + off := by
  simp [headKRel, Result.toState_getReg, RegFile.get, RegFile.set, addC_eval, E.eval]
theorem headKRel_mem (s : MachineState) (rb : Reg) (B off p chain digit A : Nat)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) (hhi : B + off + 64 < 2 ^ 64)
    (hA : A < 2 ^ 64) :
    ((headKRel rb (BitVec.ofNat 64 off) p chain digit).toState s).getMem (BitVec.ofNat 64 A) =
      if A = B + off + 16 then (packedHeader chain digit).eval s else s.getMem (BitVec.ofNat 64 A) := by
  exact memEval_one s _ _ (B + off + 16) A
    (relative_key s rb B off 16 hbase) (by omega) hA
theorem headKRel_frame (s : MachineState) (rb : Reg) (B off p chain digit : Nat)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) (hhi : B + off + 64 < 2 ^ 64) :
    Frame s ((headKRel rb (BitVec.ofNat 64 off) p chain digit).toState s)
      (fun A => A = B + off + 16) := by
  intro A hA hn
  rw [headKRel_mem s rb B off p chain digit A hbase hhi hA, if_neg hn]
theorem headLRel_mem (s : MachineState) (rb : Reg) (B off dst p A : Nat)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) (hhi : B + off + 64 < 2 ^ 64)
    (hA : A < 2 ^ 64) :
    ((headLRel rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst) p).toState s).getMem (BitVec.ofNat 64 A) =
      if A = B + off + 16 then s.getReg .x31 else s.getMem (BitVec.ofNat 64 A) := by
  exact memEval_one s _ _ (B + off + 16) A
    (relative_key s rb B off 16 hbase) (by omega) hA
theorem headLRel_frame (s : MachineState) (rb : Reg) (B off dst p : Nat)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) (hhi : B + off + 64 < 2 ^ 64) :
    Frame s ((headLRel rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst) p).toState s)
      (fun A => A = B + off + 16) := by
  intro A hA hn
  rw [headLRel_mem s rb B off dst p A hbase hhi hA, if_neg hn]
theorem headRHRel_frame (s : MachineState) (rb : Reg) (B off dst p chain digit : Nat)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) (hhi : B + off + 64 < 2 ^ 64) :
    Frame s ((headRHRel rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst) p chain digit).toState s)
      (fun A => A = B + off + 16) := by
  intro A hA hn
  rw [headRHRel_mem s rb B off dst p chain digit A hbase hhi hA,
    if_neg hn]
theorem headRHRel_hashInput (s : MachineState) (rb : Reg) (B off dst p chain digit : Nat)
    (pad0 hdr pad1 value : Digest) (hbase : s.getReg rb = BitVec.ofNat 64 B)
    (halign : (B + off) % 8 = 0) (hhi : B + off + 64 < 2 ^ 64)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hlo : (packedHeader chain digit).eval s = hdr.extractLsb' 0 64)
    (hhigh : s.getMem (BitVec.ofNat 64 (B + off + 24)) = hdr.extractLsb' 64 64)
    (hp0 : DigAt s (B + off) pad0) (hp1 : DigAt s (B + off + 32) pad1)
    (hv : DigAt s (B + off + 48) value) :
    SigGolfCandidate.Legacy.Riscv.hashInput
      ((headRHRel rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst) p chain digit).toState s) =
      toQ (pad64 (blk4 pad0 hdr pad1 value)) := by
  have hf := headRHRel_frame s rb B off dst p chain digit hbase hhi
  refine W9Machine.hashInput_blk4 _ (B + off) pad0 hdr pad1 value
    ?_ ?_ halign hhi (hp0.frame hf (by omega) (by omega) (by omega)) ?_
    (hp1.frame hf (by omega) (by omega) (by omega))
    (hv.frame hf (by omega) (by omega) (by omega))
  · simpa only [hbase, ofNat_add_ofNat] using
      (headRHRel_addresses rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst) p chain digit s).1
  · exact ((headRHRel_keeps rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst)
      p chain digit).reg s (by decide)).trans h11
  · constructor
    · rw [headRHRel_mem s rb B off dst p chain digit (B + off + 16) hbase hhi (by omega),
        if_pos rfl]
      exact hlo
    · rw [headRHRel_mem s rb B off dst p chain digit (B + off + 16 + 8) hbase hhi (by omega),
        if_neg (by omega)]
      simpa only [Nat.add_assoc] using hhigh
end W9Machine
end
end
-- ==== merged from W9Machine_WctTraceMem ====
section

namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64
def TraceMem (value : ChainWord → Word) (B : Nat) (tr : ChainTrace) (s : MachineState) : Prop :=
  ∀ off, off < 784 → s.getMem (BitVec.ofNat 64 (B + off)) = value (tr.read off)
theorem ChainTrace.read_put (tr : ChainTrace) (off x : Nat) (v : ChainWord) :
    (tr.put off v).read x = if x = off then v else tr.read x := by
  by_cases h : x = off
  · subst x; simp [ChainTrace.read, ChainTrace.put]
  · simp [ChainTrace.read, ChainTrace.put, h, show off ≠ x from Ne.symm h]
theorem head_trace_mem (value : ChainWord → Word) (tr : ChainTrace) (s : MachineState)
    (B off dst p chain digit : Nat) (ht : TraceMem value B tr s)
    (hbase : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B) (hB : B + 784 < 2 ^ 64)
    (hoff : off + 64 ≤ 784)
    (hh : (packedHeader chain digit).eval s = value (.header chain digit)) :
    TraceMem value B (tr.put (off + 16) (.header chain digit))
      ((headRHRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) p chain digit).toState s) := by
  intro x hx
  rw [headRHRel_mem s .x8 (B - 241) (off + 241) (dst + 241) p chain digit (B + x) hbase (by omega) (by omega),
    show B - 241 + (off + 241) = B + off by omega]
  simp only [ChainTrace.read_put]
  split_ifs <;> first | exact hh | exact ht x hx | (exfalso; omega)
theorem headK_trace_mem (value : ChainWord → Word) (tr : ChainTrace) (s : MachineState)
    (B off p chain digit : Nat) (ht : TraceMem value B tr s)
    (hbase : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B) (hB : B + 784 < 2 ^ 64)
    (hoff : off + 64 ≤ 784)
    (hh : (packedHeader chain digit).eval s = value (.header chain digit)) :
    TraceMem value B (tr.put (off + 16) (.header chain digit))
      ((headKRel .x8 (BitVec.ofNat 64 (off + 241)) p chain digit).toState s) := by
  intro x hx
  rw [headKRel_mem s .x8 (B - 241) (off + 241) p chain digit (B + x) hbase (by omega) (by omega),
    show B - 241 + (off + 241) = B + off by omega]
  simp only [ChainTrace.read_put]
  split_ifs <;> first | exact hh | exact ht x hx | (exfalso; omega)
theorem headL_trace_mem (value : ChainWord → Word) (tr : ChainTrace) (s : MachineState)
    (B off dst p : Nat) (ht : TraceMem value B tr s)
    (hbase : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B) (hB : B + 784 < 2 ^ 64)
    (hoff : off + 64 ≤ 784)
    (hh : s.getReg .x31 = value (.header 0 3)) :
    TraceMem value B (tr.put (off + 16) (.header 0 3))
      ((headLRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) p).toState s) := by
  intro x hx
  rw [headLRel_mem s .x8 (B - 241) (off + 241) (dst + 241) p (B + x) hbase (by omega) (by omega),
    show B - 241 + (off + 241) = B + off by omega]
  simp only [ChainTrace.read_put]
  split_ifs <;> first | exact hh | exact ht x hx | (exfalso; omega)
end W9Machine
end
-- ==== merged from W9Machine_WctTraceInvariant ====
section

section
namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify SigGolfCandidate.Rv RiscvZkvm.Rv64
open SigGolfCandidate.T3 (Digest pad64)
theorem rungRRel_mem (s : MachineState) (rb : Reg) (digit p A X : Nat) (dst : Option Word)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (hhi : A + 64 < 2 ^ 64)
    (hX : X < 2 ^ 64) (hstep : ((packedPos digit).eval s).truncate 8 = (BitVec.ofNat 64 digit).truncate 8) :
    ((rungRRel rb digit dst p).toState s).getMem (BitVec.ofNat 64 X) =
      if X = A + 16 then StoreKind.merge .b (s.getMem (BitVec.ofNat 64 (A + 16))) 0
        (BitVec.ofNat 64 digit) else s.getMem (BitVec.ofNat 64 X) := by
  have hk : (⟨some (.reg .x10), 16⟩ : Addr).eval s = BitVec.ofNat 64 (A + 16) := by
    simp only [Addr.eval, E.eval, h10]
    exact ofNat_add_ofNat A 16
  have hm := memEval_one s ⟨some (.reg .x10), 16⟩
    (.bin (.st .b 0) (.ld (addC (.reg .x10) 16)) (packedPos digit)) (A + 16) X
    hk (by omega) hX
  have ha : BitVec.ofNat 64 A + (16 : Word) = BitVec.ofNat 64 (A + 16) :=
    ofNat_add_ofNat A 16
  have hmerge (v : Word) : StoreKind.merge .b v 0 ((packedPos digit).eval s) =
      StoreKind.merge .b v 0 (BitVec.ofNat 64 digit) := by
    simp only [StoreKind.merge, hstep]
  simpa only [Result.toState_getMem, rungRRel, E.eval, BinOp.eval, addC_eval, h10,
    hmerge, ha] using hm
theorem rungRRel_frame (s : MachineState) (rb : Reg) (digit p A : Nat) (dst : Option Word)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (hhi : A + 64 < 2 ^ 64)
    (hstep : ((packedPos digit).eval s).truncate 8 = (BitVec.ofNat 64 digit).truncate 8) :
    Frame s ((rungRRel rb digit dst p).toState s) (fun X => X = A + 16) := by
  intro X hX hn
  rw [rungRRel_mem s rb digit p A X dst h10 hhi hX hstep, if_neg hn]
theorem rungLRel_mem (s : MachineState) (p A X : Nat)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (hhi : A + 64 < 2 ^ 64) (hX : X < 2 ^ 64) :
    ((rungLRel p).toState s).getMem (BitVec.ofNat 64 X) =
      if X = A + 16 then s.getReg .x31 else s.getMem (BitVec.ofNat 64 X) := by
  have hk : (⟨some (.reg .x10), 16⟩ : Addr).eval s = BitVec.ofNat 64 (A + 16) := by
    simp only [Addr.eval, E.eval, h10]
    exact ofNat_add_ofNat A 16
  exact memEval_one s _ _ (A + 16) X hk (by omega) hX
theorem rungLRel_frame (s : MachineState) (p A : Nat)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (hhi : A + 64 < 2 ^ 64) :
    Frame s ((rungLRel p).toState s) (fun X => X = A + 16) := by
  intro X hX hn
  rw [rungLRel_mem s p A X h10 hhi hX, if_neg hn]
theorem rungRRel_hashInput (s : MachineState) (rb : Reg) (digit p A : Nat) (dst : Option Word)
    (pad0 hdr pad1 value : Digest) (h10 : s.getReg .x10 = BitVec.ofNat 64 A)
    (halign : A % 8 = 0) (hhi : A + 64 < 2 ^ 64)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hstep : ((packedPos digit).eval s).truncate 8 = (BitVec.ofNat 64 digit).truncate 8)
    (hlo : StoreKind.merge .b (s.getMem (BitVec.ofNat 64 (A + 16))) 0
      (BitVec.ofNat 64 digit) = hdr.extractLsb' 0 64)
    (hhigh : s.getMem (BitVec.ofNat 64 (A + 24)) = hdr.extractLsb' 64 64)
    (hp0 : DigAt s A pad0) (hp1 : DigAt s (A + 32) pad1) (hv : DigAt s (A + 48) value) :
    SigGolfCandidate.Legacy.Riscv.hashInput ((rungRRel rb digit dst p).toState s) =
      toQ (pad64 (blk4 pad0 hdr pad1 value)) := by
  have hf := rungRRel_frame s rb digit p A dst h10 hhi hstep
  refine W9Machine.hashInput_blk4 _ A pad0 hdr pad1 value
    (((rungRRel_keeps rb digit dst p).reg s (by decide)).trans h10)
    (((rungRRel_keeps rb digit dst p).reg s (by decide)).trans h11)
    halign hhi (hp0.frame hf (by omega) (by omega) (by omega)) ?_
    (hp1.frame hf (by omega) (by omega) (by omega))
    (hv.frame hf (by omega) (by omega) (by omega))
  constructor
  · rw [rungRRel_mem s rb digit p A (A + 16) dst h10 hhi (by omega) hstep, if_pos rfl]
    exact hlo
  · rw [rungRRel_mem s rb digit p A (A + 16 + 8) dst h10 hhi (by omega) hstep, if_neg (by omega)]
    simpa only [Nat.add_assoc] using hhigh
end W9Machine
end
section
namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64
open SigGolfCandidate.T3 (Digest)
theorem copyFHRel_mem (s : MachineState) (rb : Reg) (B off dst p A : Nat)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) (hhi : B + dst + 16 < 2 ^ 64)
    (hA : A < 2 ^ 64) :
    ((copyFHRel rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst) p).toState s).getMem
      (BitVec.ofNat 64 A) =
      if A = B + dst + 8 then s.getMem (BitVec.ofNat 64 (B + off + 56)) else
      if A = B + dst then s.getMem (BitVec.ofNat 64 (B + off + 48)) else
      s.getMem (BitVec.ofNat 64 A) := by
  have hm := memEval_two s (kAt rb (BitVec.ofNat 64 dst) 8)
    (kAt rb (BitVec.ofNat 64 dst) 0) (lAt rb (BitVec.ofNat 64 off) 56)
    (lAt rb (BitVec.ofNat 64 off) 48) (B + dst + 8) (B + dst + 0) A
    (relative_key s rb B dst 8 hbase) (relative_key s rb B dst 0 hbase)
    (by omega) (by omega) hA
  simpa only [Result.toState_getMem, copyFHRel, lAt, E.eval, addC_eval, hbase,
    ofNat_add_ofNat, Nat.add_zero, Nat.add_assoc] using hm
theorem copyFHRel_frame (s : MachineState) (rb : Reg) (B off dst p : Nat)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) (hhi : B + dst + 16 < 2 ^ 64) :
    Frame s ((copyFHRel rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst) p).toState s)
      (fun A => A = B + dst ∨ A = B + dst + 8) := by
  intro A hA hn
  rw [copyFHRel_mem s rb B off dst p A hbase hhi hA,
    if_neg (fun h => hn (Or.inr h)), if_neg (fun h => hn (Or.inl h))]
theorem copyFHRel_digest (s : MachineState) (rb : Reg) (B off dst p : Nat) (value : Digest)
    (hbase : s.getReg rb = BitVec.ofNat 64 B) (hhi : B + dst + 16 < 2 ^ 64)
    (hv : DigAt s (B + off + 48) value) :
    DigAt ((copyFHRel rb (BitVec.ofNat 64 off) (BitVec.ofNat 64 dst) p).toState s)
      (B + dst) value := by
  constructor
  · rw [copyFHRel_mem s rb B off dst p (B + dst) hbase hhi (by omega),
      if_neg (by omega), if_pos rfl]
    exact hv.1
  · rw [copyFHRel_mem s rb B off dst p (B + dst + 8) hbase hhi (by omega), if_pos rfl]
    simpa only [Nat.add_assoc] using hv.2
end W9Machine
end
section
namespace W9Machine
theorem ChainTrace.read_hash (tr : ChainTrace) (x : Nat) :
    tr.hash.read x =
      if x = tr.output + 24 then .answer tr.queries.length 3 else
      if x = tr.output + 16 then .answer tr.queries.length 2 else
      if x = tr.output + 8 then .answer tr.queries.length 1 else
      if x = tr.output then .answer tr.queries.length 0 else tr.read x := by
  change ((((tr.put tr.output (.answer tr.queries.length 0)).put (tr.output + 8)
    (.answer tr.queries.length 1)).put (tr.output + 16) (.answer tr.queries.length 2)).put
    (tr.output + 24) (.answer tr.queries.length 3)).read x = _
  simp only [ChainTrace.read_put]
end W9Machine
end
section
namespace W9Machine
set_option maxRecDepth 10000
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify SigGolfCandidate.Rv RiscvZkvm.Rv64
open SigGolfCandidate.Legacy.Riscv
theorem copy_trace_mem (value : ChainWord → Word) (tr : ChainTrace) (s : MachineState)
    (B off dst p : Nat) (ht : TraceMem value B tr s)
    (hbase : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B) (hB : B + 784 < 2 ^ 64)
    (hoff : off + 64 ≤ 784) (hdst : dst + 16 ≤ 784) :
    TraceMem value B ((tr.put dst (tr.read (off + 48))).put (dst + 8) (tr.read (off + 56)))
      ((copyFHRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) p).toState s) := by
  intro x hx
  rw [copyFHRel_mem s .x8 (B - 241) (off + 241) (dst + 241) p (B + x) hbase (by omega) (by omega),
    show B - 241 + (dst + 241) = B + dst by omega, show B - 241 + (off + 241) = B + off by omega]
  simp only [ChainTrace.read_put]
  split_ifs <;> first
  | simpa only [Nat.add_assoc] using ht (off + 56) (by omega)
  | simpa only [Nat.add_assoc] using ht (off + 48) (by omega)
  | exact ht x hx
  | omega
theorem rung_trace_mem (value : ChainWord → Word) (tr : ChainTrace) (s : MachineState)
    (B digit p : Nat) (dst : Option Word) (ht : TraceMem value B tr s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (B + tr.input)) (hB : B + 784 < 2 ^ 64)
    (hi : tr.input + 64 ≤ 784) (hstep : ((packedPos digit).eval s).truncate 8 = (BitVec.ofNat 64 digit).truncate 8)
    (hh : StoreKind.merge .b (s.getMem (BitVec.ofNat 64 (B + tr.input + 16))) 0
      (BitVec.ofNat 64 digit) = value (.header tr.chain digit)) :
    TraceMem value B (tr.put (tr.input + 16) (.header tr.chain digit))
      ((rungRRel .x8 digit dst p).toState s) := by
  intro x hx
  rw [rungRRel_mem s .x8 digit p (B + tr.input) (B + x) dst h10 (by omega) (by omega) hstep]
  simp only [ChainTrace.read_put]
  split_ifs <;> first | exact hh | exact ht x hx | omega
theorem rungL_trace_mem (value : ChainWord → Word) (tr : ChainTrace) (s : MachineState)
    (B p : Nat) (ht : TraceMem value B tr s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (B + tr.input)) (hB : B + 784 < 2 ^ 64)
    (hi : tr.input + 64 ≤ 784) (hh : s.getReg .x31 = value (.header 0 3)) :
    TraceMem value B (tr.put (tr.input + 16) (.header 0 3)) ((rungLRel p).toState s) := by
  intro x hx
  rw [rungLRel_mem s p (B + tr.input) (B + x) h10 (by omega) (by omega)]
  simp only [ChainTrace.read_put]
  split_ifs <;> first | exact hh | exact ht x hx | omega
theorem hash_trace_mem (value : ChainWord → Word) (tr : ChainTrace) (s : MachineState)
    (B : Nat) (ans : BitVec 256) (ht : TraceMem value B tr s)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (B + tr.output)) (hB : B + 784 < 2 ^ 64)
    (ho : tr.output + 32 ≤ 784)
    (ha : ∀ i, i < 4 → value (.answer tr.queries.length i) = ans.extractLsb' (64 * i) 64) :
    TraceMem value B tr.hash (writeHash s ans) := by
  intro x hx
  rw [writeHash_getMem_ofNat s ans (B + tr.output) (B + x) h12 (by omega) (by omega)]
  rw [ChainTrace.read_hash]
  split_ifs <;> first
  | exact (ha 3 (by decide)).symm
  | exact (ha 2 (by decide)).symm
  | exact (ha 1 (by decide)).symm
  | exact (ha 0 (by decide)).symm
  | exact ht x hx
  | omega
end W9Machine
end
section
namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify SigGolfCandidate.Rv RiscvZkvm.Rv64
open SigGolfCandidate.Legacy.Riscv
def ChainWord.available (n : Nat) : ChainWord → Prop
  | .answer q _ => q < n
  | _ => True
def ChainTrace.Available (tr : ChainTrace) : Prop :=
  ∀ off, (tr.read off).available tr.queries.length
def chainValue (base : ChainWord → Word) (answers : List (BitVec 256)) : ChainWord → Word
  | .answer q i => (answers.getD q 0).extractLsb' (64 * i) 64
  | w => base w
theorem ChainWord.available_mono (w : ChainWord) (n m : Nat) (h : w.available n) (hn : n ≤ m) :
    w.available m := by
  cases w <;> simp_all [available]; omega
theorem ChainTrace.available_put (tr : ChainTrace) (off : Nat) (w : ChainWord)
    (h : tr.Available) (hw : w.available tr.queries.length) : (tr.put off w).Available := by
  intro x
  change ((tr.put off w).read x).available tr.queries.length
  rw [read_put]
  split_ifs
  · exact hw
  · exact h x
theorem ChainTrace.available_hash (tr : ChainTrace) (h : tr.Available) : tr.hash.Available := by
  intro x
  have hl : tr.hash.queries.length = tr.queries.length + 1 := by
    change (tr.queries ++ [_]).length = _
    simp only [List.length_append, List.length_singleton]
  rw [hl, read_hash]
  split_ifs
  all_goals first
    | exact Nat.lt_succ_self _
    | exact ChainWord.available_mono _ _ _ (h x) (by omega)
theorem chainValue_append (base : ChainWord → Word) (answers : List (BitVec 256))
    (ans : BitVec 256) (w : ChainWord) (h : w.available answers.length) :
    chainValue base (answers ++ [ans]) w = chainValue base answers w := by
  cases w with
  | answer q i =>
    simp only [ChainWord.available] at h
    simp only [chainValue, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  | original off => rfl
  | header t d => rfl
  | zero => rfl
  | leafHeader => rfl
theorem traceMem_append (base : ChainWord → Word) (answers : List (BitVec 256))
    (ans : BitVec 256) (tr : ChainTrace) (s : MachineState) (B : Nat)
    (ht : TraceMem (chainValue base answers) B tr s) (ha : tr.Available)
    (hn : tr.queries.length = answers.length) :
    TraceMem (chainValue base (answers ++ [ans])) B tr s := by
  intro off ho
  rw [chainValue_append base answers ans (tr.read off) (hn ▸ ha off)]
  exact ht off ho
theorem hash_trace_append (base : ChainWord → Word) (answers : List (BitVec 256))
    (ans : BitVec 256) (tr : ChainTrace) (s : MachineState) (B : Nat)
    (ht : TraceMem (chainValue base answers) B tr s) (ha : tr.Available)
    (hn : tr.queries.length = answers.length)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (B + tr.output))
    (hB : B + 784 < 2 ^ 64) (ho : tr.output + 32 ≤ 784) :
    TraceMem (chainValue base (answers ++ [ans])) B tr.hash (writeHash s ans) := by
  apply hash_trace_mem _ tr s B ans (traceMem_append base answers ans tr s B ht ha hn) h12 hB ho
  intro i hi
  simp [chainValue, hn, List.getD_eq_getElem?_getD]
end W9Machine
end
section
namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify SigGolfCandidate.Rv RiscvZkvm.Rv64
open SigGolfCandidate.Legacy.Riscv
theorem ChainTrace.available_step (tr : ChainTrace) (kind : ChainPieceKind) (h : tr.Available) :
    (tr.step kind).Available := by
  cases kind with
  | head off dst chain digit =>
    apply ChainTrace.available_hash
    exact tr.available_put (off + 16) (.header chain digit) h trivial
  | headK off chain digit =>
    apply ChainTrace.available_hash
    exact tr.available_put (off + 16) (.header chain digit) h trivial
  | headL off dst =>
    apply ChainTrace.available_hash
    exact tr.available_put (off + 16) (.header 0 3) h trivial
  | rung digit dst =>
    apply ChainTrace.available_hash
    exact tr.available_put (tr.input + 16) (.header tr.chain digit) h trivial
  | rungL =>
    apply ChainTrace.available_hash
    exact tr.available_put (tr.input + 16) (.header 0 3) h trivial
  | copy off dst =>
    exact ChainTrace.available_put _ _ _
      (tr.available_put dst (tr.read (off + 48)) h (h _)) (h _)
  | jump target => exact h
  | leaf seta => cases seta <;> first | exact h | exact tr.available_put 656 .leafHeader h trivial
theorem chainTrace_available (r : ChainRoutine) : (chainTrace r).Available := by
  have hfold : ∀ (ps : List ChainPiece) (tr : ChainTrace), tr.Available →
      (ps.foldl (fun s p => s.step p.kind) tr).Available := by
    intro ps
    induction ps with
    | nil => intro tr h; exact h
    | cons p ps ih => intro tr h; exact ih _ (tr.available_step p.kind h)
  exact hfold r.pieces {} (fun _ => trivial)
theorem TraceMem.hashInput (value : ChainWord → Word) (B : Nat) (tr : ChainTrace)
    (s : MachineState) (input : List UInt8) (ht : TraceMem value B tr s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (B + tr.input))
    (h11 : s.getReg .x11 = 64) (hB : B + 784 < 2 ^ 64)
    (hi : tr.input + 64 ≤ 784) (halign : (B + tr.input) % 8 = 0)
    (hlen : input.length = 64)
    (hwords : wordsOf input = ((List.range 8).map fun i => value (tr.read (tr.input + 8 * i)))) :
    SigGolfCandidate.Legacy.Riscv.hashInput s = toQ input := by
  apply hashInput_words8 s input (B + tr.input) hlen h10 halign (by omega) h11
  rw [hwords]
  simp only [List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, Nat.reduceMul,
    Nat.mul_zero, Nat.add_zero]
  have hread : ∀ x, x < 64 → s.getMem (BitVec.ofNat 64 (B + tr.input + x)) =
      value (tr.read (tr.input + x)) := by
    intro x hx
    simpa only [Nat.add_assoc] using ht (tr.input + x) (by omega)
  rw [ht tr.input (by omega), hread 8 (by decide), hread 16 (by decide), hread 24 (by decide),
    hread 32 (by decide), hread 40 (by decide), hread 48 (by decide), hread 56 (by decide)]
end W9Machine
end
end
-- ==== merged from W9Machine_WctChainInvDefs ====
section

set_option autoImplicit false
namespace W9Machine.Chain
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
def originalValue (L : Layout) (u : MachineState) (index : Nat) (k : Fin 9) (j : Fin 128) : ChainWord → Word
  | .original off => u.getMem (BitVec.ofNat 64 (base L k + off))
  | .header t d => BitVec.ofNat 64 (V3.chainLow index k.val j.val t d)
  | .zero => 0
  | .leafHeader => BitVec.ofNat 64 (V3.leafLow index k.val j.val)
  | .answer _ _ => 0
structure Inv (L : Layout) (u : MachineState) (index : Nat) (k : Fin 9) (j : Fin 128)
    (tr : ChainTrace) (answers : List (BitVec 256)) (s : MachineState) : Prop where
  keep : ∀ r, r ∉ clobbers → s.getReg r = u.getReg r
  frame : Frame u s (writes L k)
  memory : TraceMem (chainValue (originalValue L u index k j) answers) (base L k) tr s
  count : tr.queries.length = answers.length
  available : tr.Available
  hashLen : s.getReg .x11 = 64
  pointers : 0 < answers.length →
    s.getReg .x10 = BitVec.ofNat 64 (base L k + tr.input) ∧
    s.getReg .x12 = BitVec.ofNat 64 (base L k + tr.output)
end W9Machine.Chain
end
-- ==== merged from W9Machine_WctWitnessBridge ====
section

set_option autoImplicit false
namespace W9Machine.Chain
open SigGolfCandidate.Legacy.Riscv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.Rv RiscvZkvm.Rv64
theorem Pre.origW {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128}
    {rank : Fin 666} {u : MachineState} (h : Pre L w index k j rank u)
    (off : Nat) (ho : off < 848) (ha : off % 8 = 0) : OrigWD L.shift w u (base L k + off) := by
  have he : base L k + off + L.shift - 0x10A0 = V3.regionOffset k.val + off := by
    simp only [base, coordinateBase, Layout.shift, V3.regionOffset]
    omega
  simpa only [OrigWD, he] using h.witness off ho ha
theorem inv_initial (L : Layout) (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128)
    (rank : Fin 666) (u : MachineState) (hu : Pre L w index k j rank u) :
    Inv L u index k j {} [] u := by
  refine ⟨fun _ _ => rfl, Frame.refl _ _, ?_, rfl, fun _ => trivial, hu.hashLen, ?_⟩
  · intro off ho; rfl
  · intro h; simp at h
end W9Machine.Chain
end
-- ==== merged from W9Machine_WctPlanGuard ====
section

namespace W9Machine
def pieceGuard (tr : ChainTrace) : ChainPieceKind → Bool
  | .head off dst chain digit => decide
      (320 ≤ off ∧ off + 64 ≤ 784 ∧ off % 8 = 0 ∧
       336 ≤ dst ∧ dst + 32 ≤ 784 ∧ dst % 8 = 0 ∧ chain < 6 ∧ digit < 4 ∧ ¬ (chain = 0 ∧ digit = 3))
  | .headK off chain digit => decide
      (0 < tr.queries.length ∧ 320 ≤ off ∧ off + 64 ≤ 784 ∧ off % 8 = 0 ∧
       336 ≤ tr.output ∧ tr.output + 32 ≤ 784 ∧ tr.output % 8 = 0 ∧ chain < 6 ∧ digit < 4 ∧ ¬ (chain = 0 ∧ digit = 3))
  | .headL off dst => decide
      (320 ≤ off ∧ off + 64 ≤ 784 ∧ off % 8 = 0 ∧
       336 ≤ dst ∧ dst + 32 ≤ 784 ∧ dst % 8 = 0)
  | .rung digit dst =>
      decide (0 < tr.queries.length ∧ 320 ≤ tr.input ∧ tr.input + 64 ≤ 784 ∧
        tr.input % 8 = 0 ∧ 336 ≤ dst.getD tr.output ∧ dst.getD tr.output + 32 ≤ 784 ∧
        dst.getD tr.output % 8 = 0 ∧ digit < 4) &&
      match tr.read (tr.input + 16) with
      | .header chain old => decide (chain = tr.chain ∧ chain < 6 ∧ old < 4 ∧ ¬ (chain = 0 ∧ old = 3) ∧ ¬ (chain = 0 ∧ digit = 3))
      | _ => false
  | .rungL => decide
      (0 < tr.queries.length ∧ 320 ≤ tr.input ∧ tr.input + 64 ≤ 784 ∧ tr.input % 8 = 0 ∧
       336 ≤ tr.output ∧ tr.output + 32 ≤ 784 ∧ tr.output % 8 = 0)
  | .copy off dst => decide
      (off + 64 ≤ 784 ∧ off % 8 = 0 ∧ 336 ≤ dst ∧ dst + 16 ≤ 784 ∧ dst % 8 = 0)
  | .jump _ => true
  | .leaf seta => seta || decide (0 < tr.queries.length ∧ tr.input = 640 ∧ tr.read 656 = .header 0 3)
def planGuard : List ChainPiece → ChainTrace → Bool
  | [], _ => false
  | p :: ps, tr =>
      pieceGuard tr p.kind &&
      decide (p.words.length = p.result.steps + if p.isHash then 1 else 0) &&
      match p.kind with
      | .leaf _ => ps.isEmpty
      | _ => (ps.head?.map ChainPiece.pc == some p.nextPc) &&
          planGuard ps (tr.step p.kind)
end W9Machine
end
-- ==== merged from W9Machine_WctImageLink ====
section

namespace W9Machine.Frozen
open SigGolfCandidate.T3M SigGolfCandidate.Rv
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem codeChunks_length : codeChunks.length = 1005 :=
  SigGolfCandidate.T3M.Verify.vChunks_length
theorem codeChunks_ok : (codeChunks.dropLast.all fun c ↦ c.length == 256) = true :=
  SigGolfCandidate.T3M.Verify.vChunks_ok
theorem codeChunks_le : (codeChunks.all fun c ↦ decide (c.length ≤ 256)) = true :=
  SigGolfCandidate.T3M.Verify.vChunks_le
theorem image_code_eq : image.code = SigGolfCandidate.T3M.Images.verifyCode := by
  change SigGolfCandidate.T3M.Verify.vChunks.flatten = _
  exact SigGolfCandidate.T3M.Verify.verifyCode_eq.symm
def codeFrom (p : Nat) : List (BitVec 32) := SigGolfCandidate.T3M.Verify.codeFrom p
theorem codeFrom_eq (p : Nat) (hp : p < 257181) : codeFrom p = image.code.drop p := by
  rw [image_code_eq]
  exact SigGolfCandidate.T3M.Verify.codeFrom_eq p (by omega)
theorem codeFrom_at (p : Nat) (hp : p < 257181) : CodeAt image (pcOf p) (codeFrom p) := by
  have hl : image.code.length ≤ 256 * 1005 := by
    rw [image_code_eq]
    exact SigGolfCandidate.T3M.Verify.verifyCode_length
  have hp' : (pcOf p).toNat = 0x1000 + 4 * p := by
    simp only [pcOf, BitVec.toNat_ofNat]
    omega
  rw [codeFrom_eq p hp]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hp', List.length_drop]
    omega
  · rw [hp', show (0x1000 + 4 * p - 0x1000) / 4 = p by omega]
end W9Machine.Frozen
end
-- ==== merged from W9Machine_WctFetch ====
section

namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64
def sliceChecked (pc : Nat) (words : List (BitVec 32)) : Bool :=
  decide (pc < 257181) && (words == (Frozen.codeFrom pc).take words.length)
theorem slice_at (pc : Nat) (words : List (BitVec 32)) (h : sliceChecked pc words = true) :
    CodeAt Frozen.image (pcOf pc) words := by
  simp only [sliceChecked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hb := Frozen.codeFrom_at pc h.1
  have hpref : words <+: Frozen.codeFrom pc := h.2 ▸ List.take_prefix _ _
  exact ⟨hb.1, hb.2.1, by
    have := hpref.length_le
    have := hb.2.2.1
    omega, hpref.trans hb.2.2.2⟩
theorem chainPiece_steps (p : ChainPiece) (hlink : sliceChecked p.pc p.words = true)
    (hcheck : p.checked = true) (s : MachineState) (hpc : s.pc = pcOf p.pc)
    (hob : ∀ o ∈ p.result.st.obl, o.holds s) :
    Steps Frozen.image s p.result.steps p.result.cycles (p.result.toState s) := by
  exact symRun_sound (rOK_eq hcheck) (slice_at p.pc p.words hlink) s hpc
    ((Oblig.all_iff s _).mpr hob)
theorem chainPiece_ecall (p : ChainPiece) (hlink : sliceChecked p.pc p.words = true)
    (hcheck : p.checked = true) (s : MachineState)
    (hob : ∀ o ∈ p.result.st.obl, o.holds s) (hstop : p.result.stop = .ecall) :
    SigGolfCandidate.Legacy.Riscv.fetch Frozen.image (p.result.toState s) =
      some (.base .ECALL) := by
  exact symRun_ecall (rOK_eq hcheck) (slice_at p.pc p.words hlink) s
    ((Oblig.all_iff s _).mpr hob) hstop
end W9Machine

namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64

theorem chainPiece_steps_at {im : SigGolfCandidate.Legacy.Riscv.Image} (p : ChainPiece)
    (hc : CodeAt im (pcOf p.pc) p.words) (hcheck : p.checked = true)
    (s : MachineState) (hpc : s.pc = pcOf p.pc)
    (hob : ∀ o ∈ p.result.st.obl, o.holds s) :
    Steps im s p.result.steps p.result.cycles (p.result.toState s) := by
  exact symRun_sound (rOK_eq hcheck) hc s hpc ((Oblig.all_iff s _).mpr hob)

theorem chainPiece_ecall_at {im : SigGolfCandidate.Legacy.Riscv.Image} (p : ChainPiece)
    (hc : CodeAt im (pcOf p.pc) p.words) (hcheck : p.checked = true)
    (s : MachineState) (hob : ∀ o ∈ p.result.st.obl, o.holds s)
    (hstop : p.result.stop = .ecall) :
    SigGolfCandidate.Legacy.Riscv.fetch im (p.result.toState s) = some (.base .ECALL) := by
  exact symRun_ecall (rOK_eq hcheck) hc s ((Oblig.all_iff s _).mpr hob) hstop

end W9Machine
end
-- ==== merged from W9Machine_WctJudg ====
section

namespace W9Machine
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv OracleComp SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (M publicHash shortHash pad64 HashOutput Digest)
variable {im : Image}
theorem GoodQFor.mono {s : MachineState} {N C A N' C' A' : Nat} {Q Q' : Prop} {X : OracleComp HashSpec Obs}
    (h : GoodQFor (P := P) im s N C Q A X) (hN : N ≤ N') (hC : C ≤ C') (hQ : Q → Q' ∧ A ≤ A') :
    GoodQFor (P := P) im s N' C' Q' A' X := by
  intro F hF
  obtain ⟨h1, h2⟩ := h F (by omega)
  refine ⟨h1, fun hash => ⟨(h2 hash).1, by have := (h2 hash).2.1; omega, fun hs hok => ?_⟩⟩
  obtain ⟨hq, ha⟩ := (h2 hash).2.2 hs hok
  exact ⟨(hQ hq).1, by have := (hQ hq).2; omega⟩
theorem GoodQFor.congr {s : MachineState} {N C A : Nat} {Q : Prop} {X Y : OracleComp HashSpec Obs}
    (h : GoodQFor (P := P) im s N C Q A X) (hXY : X = Y) : GoodQFor (P := P) im s N C Q A Y := hXY ▸ h
theorem GoodQFor.steps {s t : MachineState} {k c N C A : Nat} {Q : Prop} {X : OracleComp HashSpec Obs}
    (hst : Steps im s k c t) (h : GoodQFor (P := P) im t N C Q A X) : GoodQFor (P := P) im s (N + k) (C + c) Q (A + c) X := by
  intro F hF
  obtain ⟨h1, h2⟩ := h (F - k) (by omega)
  have hF' : F = (F - k) + k := by omega
  refine ⟨?_, fun hash => ?_⟩
  · rw [hst.execute_le (by omega : k ≤ F), Functor.map_map]
    simp only [obs_charge]
    exact h1
  · rw [hF', hst.evalWith hash (F - k)]
    simp only [Execution.charge_exit, Execution.charge_cycles]
    refine ⟨(h2 hash).1, by have := (h2 hash).2.1; omega, fun hs hok => ?_⟩
    obtain ⟨hq, ha⟩ := (h2 hash).2.2 hs hok
    exact ⟨hq, by omega⟩
theorem GoodQFor.steps' {s t : MachineState} {k c N C A N' C' A' : Nat} {Q Q' : Prop}
    {X : OracleComp HashSpec Obs} (hst : Steps im s k c t) (h : GoodQFor (P := P) im t N C Q A X)
    (hN : N + k ≤ N') (hC : C + c ≤ C') (hQ : Q → Q' ∧ A + c ≤ A') : GoodQFor (P := P) im s N' C' Q' A' X :=
  (h.steps hst).mono hN hC hQ
theorem GoodQFor.query {s : MachineState} {N C A : Nat} {Q : Prop} {q : Query}
    {K : BitVec 256 → OracleComp HashSpec Obs}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) (hin : hashInput s = q)
    (h : ∀ a, GoodQFor (P := P) im (writeHash s a) N C Q A (K a)) :
    GoodQFor (P := P) im s (N + 1) (C + 8 * q.blocks) Q (A + 8 * q.blocks)
      (cc (liftM (HashSpec.query q) : OracleComp HashSpec _) K) := by
  intro F hF
  have hF' : F = (F - 1) + 1 := by omega
  refine ⟨?_, fun hash => ?_⟩
  · rw [hF', execute_hash (F - 1) hf ht0 hv, cc_query, map_bind, hin]
    congr 1; funext a
    rw [Functor.map_map, ← (h a (F - 1) (by omega)).1, Functor.map_map]
    congr 1
  · rw [hF', evalWith_hash hash (F - 1) hf ht0 hv, hin]
    obtain ⟨h1, h2, h3⟩ := (h (hash q) (F - 1) (by omega)).2 hash
    simp only [Execution.charge_exit, Execution.charge_cycles]
    refine ⟨h1, by omega, fun hs hok => ?_⟩
    obtain ⟨hq, ha⟩ := h3 hs hok
    exact ⟨hq, by omega⟩
theorem GoodQFor.publicHash_bind {β : Type} {s : MachineState} {N C A : Nat} {Q : Prop}
    {input : List UInt8} {f : HashOutput → M β} {K : β → OracleComp HashSpec Obs}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) (hin : hashInput s = toQ (pad64 input))
    (h : ∀ a, GoodQFor (P := P) im (writeHash s a) N C Q A (ccM (f a) K)) :
    GoodQFor (P := P) im s (N + 1) (C + 8 * (toQ (pad64 input)).blocks) Q (A + 8 * (toQ (pad64 input)).blocks)
      (ccM (publicHash input >>= f) K) := by
  have := GoodQFor.query (P := P) (K := fun a => ccM (f a) K) hf ht0 hv hin h
  rw [cc_query] at this
  rwa [ccM_publicHash_bind]
theorem GoodQFor.shortHash_bind {β : Type} {s : MachineState} {N C A : Nat} {Q : Prop}
    {input : List UInt8} {f : Digest → M β} {K : β → OracleComp HashSpec Obs}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) (hin : hashInput s = toQ (pad64 input))
    (h : ∀ a : BitVec 256, GoodQFor (P := P) im (writeHash s a) N C Q A (ccM (f (a.extractLsb' 0 128)) K)) :
    GoodQFor (P := P) im s (N + 1) (C + 8 * (toQ (pad64 input)).blocks) Q (A + 8 * (toQ (pad64 input)).blocks)
      (ccM (shortHash input >>= f) K) := by
  have := GoodQFor.query (P := P) (K := fun a => ccM (f (a.extractLsb' 0 128)) K) hf ht0 hv hin h
  rw [cc_query] at this
  rwa [ccM_shortHash_bind]
theorem GoodQFor.halt {s : MachineState} {Q : Prop} {A : Nat} (hf : fetch im s = some (.base .ECALL))
    (h5 : s.getReg .x5 = 1) (hQ : s.getReg .x10 = 0 → Q ∧ 1 ≤ A) :
    GoodQFor (P := P) im s 1 1 Q A (pure (decide (s.getReg .x10 = 0), 0)) := by
  intro F hF
  have hF' : F = (F - 1) + 1 := by omega
  refine ⟨?_, fun hash => ?_⟩
  · rw [hF', execute_halt (F - 1) hf h5, map_pure]
    by_cases hx : s.getReg .x10 = 0
    · simp only [obs, hx, if_true]
    · simp only [obs, hx, if_false]; rfl
  · rw [hF', evalWith_halt hash (F - 1) hf h5]
    by_cases hx : s.getReg .x10 = 0
    · simp only [hx, if_true]
      exact ⟨by decide +kernel, le_refl _, fun _ _ => hQ hx⟩
    · simp only [hx, if_false]
      exact ⟨by decide +kernel, le_refl _, fun h _ => absurd h (by decide +kernel)⟩
theorem GoodQFor.reject {s : MachineState} {Q : Prop} {A : Nat} (hf : fetch im s = some (.base .ECALL))
    (h5 : s.getReg .x5 = 1) (h10 : s.getReg .x10 = 1) : GoodQFor (P := P) im s 1 1 Q A (pure (false, 0)) := by
  have := GoodQFor.halt (P := P) (Q := Q) (A := A) hf h5 (fun h => absurd (h10.symm.trans h) (by decide +kernel))
  rwa [h10] at this
theorem GoodQFor.accept {s : MachineState} {Q : Prop} {A : Nat} (hf : fetch im s = some (.base .ECALL))
    (h5 : s.getReg .x5 = 1) (h10 : s.getReg .x10 = 0) (hQ : Q) (hA : 1 ≤ A) :
    GoodQFor (P := P) im s 1 1 Q A (pure (true, 0)) := by
  have := GoodQFor.halt (P := P) (Q := Q) (A := A) hf h5 (fun _ => ⟨hQ, hA⟩)
  rwa [h10] at this
end W9Machine
end
-- ==== merged from W9Machine_WctPlanGood ====
section

section
namespace W9Machine
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv OracleComp SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (M shortHash pad64 Digest)
theorem chainPiece_shortHash {β : Type} (p : ChainPiece)
    (hlink : sliceChecked p.pc p.words = true) (hcheck : p.checked = true)
    (s : MachineState) (hpc : s.pc = pcOf p.pc)
    (hob : ∀ o ∈ p.result.st.obl, o.holds s) (hstop : p.result.stop = .ecall)
    (N C A : Nat) (Q : Prop) (input : List UInt8)
    (f : Digest → M β) (K : β → OracleComp HashSpec Obs)
    (h5 : (p.result.toState s).getReg .x5 = 0)
    (hv : hashArgumentsValid (p.result.toState s) = true)
    (hin : hashInput (p.result.toState s) = toQ (pad64 input))
    (h : ∀ a : BitVec 256, GoodQFor (P := P) Frozen.image (writeHash (p.result.toState s) a)
      N C Q A (ccM (f (a.extractLsb' 0 128)) K)) :
    GoodQFor (P := P) Frozen.image s (N + 1 + p.result.steps)
      (C + 8 * (toQ (pad64 input)).blocks + p.result.cycles) Q
      (A + 8 * (toQ (pad64 input)).blocks + p.result.cycles)
      (ccM (shortHash input >>= f) K) := by
  exact GoodQFor.steps (P := P) (chainPiece_steps p hlink hcheck s hpc hob)
    (GoodQFor.shortHash_bind (P := P) (chainPiece_ecall p hlink hcheck s hob hstop) h5 hv hin h)
end W9Machine
end
section
namespace W9Machine
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify RiscvZkvm.Rv64
def chainPlan : List ChainPiece → MachineState → OracleComp HashSpec MachineState
  | [], s => pure s
  | p :: ps, s =>
      let t := p.result.toState s
      if p.isHash then do
        let ans ← (liftM (HashSpec.query (hashInput t)) : OracleComp HashSpec (BitVec 256))
        chainPlan ps (writeHash t ans)
      else chainPlan ps t
def planFuel : List ChainPiece → Nat
  | [] => 0
  | p :: ps => planFuel ps + p.result.steps + if p.isHash then 1 else 0
def planCycles : List ChainPiece → Nat
  | [] => 0
  | p :: ps => planCycles ps + p.totalCycles
def PlanReady : List ChainPiece → MachineState → (MachineState → Prop) → Prop
  | [], s, post => post s
  | p :: ps, s, post =>
      sliceChecked p.pc p.words = true ∧ p.checked = true ∧ s.pc = pcOf p.pc ∧
      (∀ o ∈ p.result.st.obl, o.holds s) ∧
      (if p.isHash then
        p.result.stop = .ecall ∧ (p.result.toState s).getReg .x5 = 0 ∧
        hashArgumentsValid (p.result.toState s) = true ∧
        (hashInput (p.result.toState s)).blocks = 1 ∧
        ∀ ans, PlanReady ps (writeHash (p.result.toState s) ans) post
      else PlanReady ps (p.result.toState s) post)
theorem chainPlan_good (ps : List ChainPiece) (s : MachineState) (post : MachineState → Prop)
    (hready : PlanReady ps s post) (N C A : Nat) (Q : Prop)
    (K : MachineState → OracleComp HashSpec Obs)
    (hK : ∀ t, post t → GoodQFor (P := P) Frozen.image t N C Q A (K t)) :
    GoodQFor (P := P) Frozen.image s (N + planFuel ps) (C + planCycles ps) Q (A + planCycles ps)
      (cc (chainPlan ps s) K) := by
  induction ps generalizing s with
  | nil => simpa only [chainPlan, planFuel, planCycles, Nat.add_zero, cc_pure] using hK s hready
  | cons p ps ih =>
    obtain ⟨hl, hc, hpc, hob, hr⟩ := hready
    by_cases hh : p.isHash = true
    · rw [if_pos hh] at hr
      obtain ⟨hstop, h5, hv, hb, htail⟩ := hr
      have hq := GoodQFor.query (P := P) (chainPiece_ecall p hl hc s hob hstop) h5 hv rfl
        (fun ans => ih _ (htail ans))
      have hs := GoodQFor.steps (P := P) (chainPiece_steps p hl hc s hpc hob) hq
      simpa only [chainPlan, if_pos hh, cc_bind, planFuel, planCycles,
        ChainPiece.totalCycles, hh, if_true, hb, Nat.mul_one,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
    · rw [if_neg hh] at hr
      have hs := GoodQFor.steps (P := P) (chainPiece_steps p hl hc s hpc hob) (ih _ hr)
      simpa only [chainPlan, if_neg hh, planFuel, planCycles, ChainPiece.totalCycles,
        Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
end W9Machine
end


namespace W9Machine
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M
set_option maxHeartbeats 1000000

def PlanReadyAt (im : Image) : List ChainPiece → MachineState → (MachineState → Prop) → Prop
  | [], s, post => post s
  | p :: ps, s, post =>
      CodeAt im (pcOf p.pc) p.words ∧ p.checked = true ∧ s.pc = pcOf p.pc ∧
      (∀ o ∈ p.result.st.obl, o.holds s) ∧
      (if p.isHash then
        p.result.stop = .ecall ∧ (p.result.toState s).getReg .x5 = 0 ∧
        hashArgumentsValid (p.result.toState s) = true ∧
        (hashInput (p.result.toState s)).blocks = 1 ∧
        ∀ ans, PlanReadyAt im ps (writeHash (p.result.toState s) ans) post
      else PlanReadyAt im ps (p.result.toState s) post)

theorem chainPlan_sim {im : Image} (ps : List ChainPiece) (s : MachineState) (post : MachineState → Prop)
    (hready : PlanReadyAt im ps s post) :
    Sim im s (planCycles ps) (chainPlan ps s) (fun result t => result = t ∧ post t) := by
  induction ps generalizing s with
  | nil => exact Sim.pure ⟨rfl, hready⟩
  | cons p ps ih =>
    obtain ⟨hl, hc, hpc, hob, hr⟩ := hready
    by_cases hh : p.isHash = true
    · rw [if_pos hh] at hr
      obtain ⟨hstop, h5, hv, hb, htail⟩ := hr
      have hq := Sim.query_bind (chainPiece_ecall_at p hl hc s hob hstop) h5 hv rfl
        (fun ans => ih _ (htail ans))
      have hs := Sim.steps (chainPiece_steps_at p hl hc s hpc hob) hq
      simpa only [chainPlan, if_pos hh, planCycles, ChainPiece.totalCycles, hh, if_true, hb,
        Nat.mul_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
    · rw [if_neg hh] at hr
      have hs := Sim.steps (chainPiece_steps_at p hl hc s hpc hob) (ih _ hr)
      simpa only [chainPlan, if_neg hh, planCycles, ChainPiece.totalCycles,
        Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

end W9Machine
end
-- ==== merged from W9Machine_WctChainControl ====
section

namespace W9Machine
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
def terminalTrace : List ChainPiece → ChainTrace → ChainTrace
  | [], tr => tr
  | p :: ps, tr => if p.kind.isLeaf then tr else terminalTrace ps (tr.step p.kind)
def PlanLinked (ps : List ChainPiece) : Prop :=
  ∀ p ∈ ps, sliceChecked p.pc p.words = true ∧ p.checked = true
theorem chain_next_pc (p : ChainPiece) (s : MachineState) (ans : BitVec 256)
    (hl : p.kind.isLeaf = false)
    (hw : p.words.length = p.result.steps + if p.isHash then 1 else 0) :
    (if p.isHash then writeHash (p.result.toState s) ans else p.result.toState s).pc =
      pcOf p.nextPc := by
  cases p with
  | mk pc words kind =>
    cases kind with
    | head off dst chain digit =>
      simp only [ChainPiece.result, ChainPiece.isHash, headRHRel, if_true] at hw
      change (writeHash ((headRHRel .x8 _ _ pc chain digit).toState s) ans).pc = pcOf (pc + words.length)
      rw [writeHash_pc]
      change pcOf (pc + 4) + 4 = _
      rw [SigGolfCandidate.T3M.pcOf_add4]
      congr 1
      omega
    | headK off chain digit =>
      simp only [ChainPiece.result, ChainPiece.isHash, headKRel, if_true] at hw
      change (writeHash ((headKRel .x8 _ pc chain digit).toState s) ans).pc = pcOf (pc + words.length)
      rw [writeHash_pc]
      change pcOf (pc + 3) + 4 = _
      rw [SigGolfCandidate.T3M.pcOf_add4]
      congr 1
      omega
    | headL off dst =>
      simp only [ChainPiece.result, ChainPiece.isHash, headLRel, if_true] at hw
      change (writeHash ((headLRel .x8 _ _ pc).toState s) ans).pc = pcOf (pc + words.length)
      rw [writeHash_pc]
      change pcOf (pc + 3) + 4 = _
      rw [SigGolfCandidate.T3M.pcOf_add4]
      congr 1
      omega
    | rung digit dst =>
      cases dst <;>
        simp only [ChainPiece.result, ChainPiece.isHash, rungRRel, Option.map,
          Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true] at hw
      all_goals
        simp only [ChainPiece.isHash, if_true, writeHash_pc, ChainPiece.result,
          rungRRel, Option.map, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true,
          Result.toState_pc, E.eval, ChainPiece.nextPc]
        rw [SigGolfCandidate.T3M.pcOf_add4]
        congr 1
        omega
    | rungL =>
      simp only [ChainPiece.result, ChainPiece.isHash, rungLRel, if_true] at hw
      change (writeHash ((rungLRel pc).toState s) ans).pc = pcOf (pc + words.length)
      rw [writeHash_pc]
      change pcOf (pc + 1) + 4 = _
      rw [SigGolfCandidate.T3M.pcOf_add4]
      congr 1
      omega
    | copy off dst =>
      simp only [ChainPiece.result, ChainPiece.isHash, copyFHRel, Bool.false_eq_true, if_false, Nat.add_zero] at hw
      change pcOf (pc + 4) = pcOf (pc + words.length)
      rw [hw]
    | jump target => rfl
    | leaf _ => simp [ChainPieceKind.isLeaf] at hl
end W9Machine
end
-- ==== merged from W9Machine_WctTraceProgram ====
section

namespace W9Machine
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (M publicHash)
open SphincsSecurity (bytesLE)
def wordBytes (ws : List Word) : List UInt8 := ws.flatMap (bytesLE 8)
def pieceQuery (tr : ChainTrace) (p : ChainPiece) : List ChainWord :=
  (tr.step p.kind).queries.getD tr.queries.length []
def planQueries : List ChainPiece → ChainTrace → List (List ChainWord)
  | [], _ => []
  | p :: ps, tr =>
      if p.isHash then pieceQuery tr p :: planQueries ps (tr.step p.kind)
      else planQueries ps (tr.step p.kind)
def traceProgram (base : ChainWord → Word) : List (List ChainWord) → List (BitVec 256) →
    M (List (BitVec 256))
  | [], answers => pure answers
  | q :: qs, answers => do
      let ans ← publicHash (wordBytes (q.map (chainValue base answers)))
      traceProgram base qs (answers ++ [ans])
theorem wordBytes_length (ws : List Word) : (wordBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordBytes, List.flatMap_cons, List.length_append, SphincsSecurity.bytesLE_length,
      List.length_cons] at *
    omega
theorem wordsOf_wordBytes (ws : List Word) : wordsOf (wordBytes ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change wordsOf (bytesLE 8 w ++ wordBytes ws) = w :: ws
    rw [wordsOf_append8 _ _ (SphincsSecurity.bytesLE_length _ _), readLE_bytesLE]
    simpa using congrArg (w :: ·) ih
theorem wordBytes_wordsOf (input : List UInt8) (n : Nat) (hn : input.length = 8 * n) :
    wordBytes (wordsOf input) = input := by
  have hl : (wordBytes (wordsOf input)).length = 8 * n := by
    rw [wordBytes_length, length_wordsOf n input hn]
  apply readLE_inj (hl.trans hn.symm)
  rw [← wordsToNat_wordsOf n _ hl, wordsOf_wordBytes, wordsToNat_wordsOf n input hn]
theorem ChainTrace.step_queries (tr : ChainTrace) (p : ChainPiece) :
    (tr.step p.kind).queries = tr.queries ++ if p.isHash then [pieceQuery tr p] else [] := by
  have qhash (t : ChainTrace) : t.hash.queries = t.queries ++
      [(List.range 8).map fun i => t.read (t.input + 8 * i)] := rfl
  cases p with
  | mk pc words kind =>
    cases kind with
    | leaf seta => cases seta <;> simp [pieceQuery, ChainTrace.step, ChainPiece.isHash, ChainTrace.put]
    | _ => simp [pieceQuery, ChainTrace.step, ChainPiece.isHash, qhash,
        ChainTrace.put, List.getD_eq_getElem?_getD]
theorem planQueries_spec (ps : List ChainPiece) (tr : ChainTrace) :
    (ps.foldl (fun t p => t.step p.kind) tr).queries = tr.queries ++ planQueries ps tr := by
  induction ps generalizing tr with
  | nil => simp only [List.foldl_nil, planQueries, List.append_nil]
  | cons p ps ih =>
    rw [List.foldl_cons, ih, tr.step_queries p]
    simp only [planQueries]
    split_ifs <;> simp only [List.append_nil, List.append_assoc, List.singleton_append]
end W9Machine
end
-- ==== merged from W9Machine_WctChainSplit ====
section

set_option autoImplicit false
namespace W9Machine.Chain
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest M)
/-- C52: chain 0's end is the high half of its last answer; the queries run chains 1..5, then chain 0. -/
def sourceEnds (w : WBytes) (k : Fin 9) (rank : Fin 666)
    (answers : List (BitVec 256)) : List Digest :=
  (List.range 6).map fun t =>
    let digits := ClaudeWCT.WCT9.codeword rank
    if digits.getD t 0 = 0 then wdig w (V3.regionOffset k.val + V3.leafSlot t)
    else if t = 0 then (answers.getD (qBase digits 0 + digits.getD 0 0 - 1) 0).extractLsb' 128 128
    else (answers.getD (qBase digits t + digits.getD t 0 - 1) 0).extractLsb' 0 128
def SourceEquivalent : Prop :=
  ∀ (L : Layout) (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128) (rank : Fin 666)
    (u : MachineState), Pre L w index k j rank u →
    (do
      let answers ← traceProgram (originalValue L u index k j)
        (expectedQueries (ClaudeWCT.WCT9.codeword rank)) []
      pure (sourceEnds w k rank answers) : M (List Digest)) = program w index k j rank
def EndpointsCorrect : Prop :=
  ∀ (L : Layout) (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128) (rank : Fin 666)
    (u s : MachineState) (tr : ChainTrace) (answers : List (BitVec 256)),
    Pre L w index k j rank u → Inv L u index k j tr answers s →
    (∀ t, t < 6 → ∀ word, word < 2 →
      tr.read (traceLeafSlot t + 8 * word) =
        expectedEndpoint (ClaudeWCT.WCT9.codeword rank) t word) →
    ∀ t, t < 6 →
      DigAt s (base L k + traceLeafSlot t) ((sourceEnds w k rank answers).getD t 0)
end W9Machine.Chain
end
-- ==== merged from W9Machine_WctRoutineReady ====
section

section
namespace W9Machine
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
theorem chainPiece_steps_cycles (p : ChainPiece) : p.result.steps = p.result.cycles := by
  cases p with
  | mk pc words kind =>
    cases kind with
    | leaf seta => cases seta <;> rfl
    | _ => rfl
theorem planFuel_le_cycles (ps : List ChainPiece) : planFuel ps ≤ planCycles ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    simp only [planFuel, planCycles, ChainPiece.totalCycles, chainPiece_steps_cycles]
    split_ifs <;> omega
theorem planCycles_eq (r : ChainRoutine) : planCycles r.pieces = r.cycles := by
  unfold ChainRoutine.cycles
  induction r.pieces with
  | nil => rfl
  | cons p ps ih => simpa only [planCycles, List.map_cons, List.sum_cons, Nat.add_comm] using congrArg (· + p.totalCycles) ih
theorem ChainRoutine.checked_cycles (r : ChainRoutine) (h : r.checked = true) : r.cycles ≤ 89 := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2
theorem chainRoutine_good (r : ChainRoutine) (hr : r.checked = true)
    (s : MachineState) (post : MachineState → Prop) (hready : PlanReady r.pieces s post)
    (N C A : Nat) (Q : Prop) (K : MachineState → OracleComp HashSpec Obs)
    (hK : ∀ t, post t → GoodQFor (P := P) Frozen.image t N C Q A (K t)) :
    GoodQFor (P := P) Frozen.image s (N + 89) (C + 89) Q (A + 89)
      (cc (chainPlan r.pieces s) K) := by
  have hc := r.checked_cycles hr
  have hp := planCycles_eq r
  have hf := planFuel_le_cycles r.pieces
  exact (chainPlan_good r.pieces s post hready N C A Q K hK).mono
    (by omega) (by omega) (fun h => ⟨h, by omega⟩)
end W9Machine
end
section
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
structure RoutineReady (rank : Fin 666) (r : ChainRoutine) : Prop where
  guard : planGuard r.pieces {} = true
  linked : PlanLinked r.pieces
  entry : r.pieces.head?.map ChainPiece.pc = some (chainEntries.getD rank.val 0)
  queries : planQueries r.pieces {} = expectedQueries (ClaudeWCT.WCT9.codeword rank)
  endpoints : ∀ t, t < 6 → ∀ word, word < 2 →
    (terminalTrace r.pieces {}).read (traceLeafSlot t + 8 * word) =
      expectedEndpoint (ClaudeWCT.WCT9.codeword rank) t word
  pad : (terminalTrace r.pieces {}).read 664 = .original 664 ∧
    (terminalTrace r.pieces {}).read 672 = .original 672 ∧
    (terminalTrace r.pieces {}).read 680 = .original 680
  cycles : planCycles r.pieces ≤ 89
def terminalChecked (r : ChainRoutine) : Bool :=
  (planQueries r.pieces {} == expectedQueries r.digits) &&
    ((List.range 6).all fun t => (List.range 2).all fun word =>
      (terminalTrace r.pieces {}).read (traceLeafSlot t + 8 * word) ==
        expectedEndpoint r.digits t word) &&
    ((terminalTrace r.pieces {}).read 664 == .original 664) &&
    ((terminalTrace r.pieces {}).read 672 == .original 672) &&
    ((terminalTrace r.pieces {}).read 680 == .original 680)
end W9Machine.Chain
end
end
-- ==== merged from W9Machine_WctN600Assembly ====
section

section









section
namespace W9Machine
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
set_option maxRecDepth 10000
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64
def hLoad (i d : Nat) : E := .ld (addC (.reg .x28) (hOff i d))
theorem leafSetup_keeps (seta : Bool) : Keeps (leafSetupRel seta) [.x25, .x10, .x11] := by
  intro r hr
  cases seta
  · simp only [leafSetupRel, Bool.false_eq_true, if_false]
    rw [RegFile.get_set_ne _ _ (ne_of_not_mem hr (by simp))]
  · simp only [leafSetupRel, if_true]
    rw [RegFile.get_set_ne _ _ (ne_of_not_mem hr (by simp)),
      RegFile.get_set_ne _ _ (ne_of_not_mem hr (by simp))]
theorem leafSetup_mem (seta : Bool) (s : MachineState) (B A : Nat)
    (hbase : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B) (hhi : B + 784 < 2 ^ 64) (hA : A < 2 ^ 64) :
    ((leafSetupRel seta).toState s).getMem (BitVec.ofNat 64 A) =
      if seta = true ∧ A = B + 656 then s.getReg .x31 else s.getMem (BitVec.ofNat 64 A) := by
  cases seta
  · simp only [Bool.false_eq_true, false_and, if_false, leafSetupRel, Result.toState_getMem]
    rfl
  · have hk : (kAt .x8 881 16).eval s = BitVec.ofNat 64 (B + 656) := by
      change s.getReg .x8 + 897 = _; rw [hbase]; exact (ofNat_add_ofNat (B - 241) 897).trans (by congr 1; omega)
    simp only [true_and, leafSetupRel, if_true, Result.toState_getMem]
    exact memEval_one s _ _ (B + 656) A hk (by omega) hA
theorem leaf_trace_mem (seta : Bool) (value : ChainWord → Word) (tr : ChainTrace) (s : MachineState) (B : Nat)
    (ht : TraceMem value B tr s) (hbase : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B)
    (hB : B + 784 < 2 ^ 64) (hh : s.getReg .x31 = value .leafHeader) :
    TraceMem value B (tr.step (.leaf seta)) ((leafSetupRel seta).toState s) := by
  intro x hx
  rw [leafSetup_mem seta s B (B + x) hbase hl8 hB (by omega)]
  cases seta
  · simp only [Bool.false_eq_true, false_and, if_false, ChainTrace.step]
    exact ht x hx
  · simp only [true_and, ChainTrace.step, if_true, ChainTrace.read_put]
    split_ifs <;> first | omega | exact hh | exact ht x hx
theorem leafSetup_regs (seta : Bool) (s : MachineState) (B : Nat)
    (hbase : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B) :
    ((leafSetupRel seta).toState s).getReg .x10 =
      (if seta then BitVec.ofNat 64 (B + 640) else s.getReg .x10) ∧
    ((leafSetupRel seta).toState s).getReg .x11 = 128 ∧
    ((leafSetupRel seta).toState s).pc = (s.getReg .x23 + 1794#64) &&& ~~~1#64 := by
  cases seta
  · simp only [leafSetupRel, Bool.false_eq_true, if_false, Result.toState_getReg, Result.toState_pc,
      RegFile.get, RegFile.set, E.eval, BinOp.eval]
    exact ⟨rfl, trivial, trivial⟩
  · simp only [leafSetupRel, if_true, Result.toState_getReg, Result.toState_pc,
      RegFile.get, RegFile.set, addC_eval, E.eval, BinOp.eval, hbase]
    exact ⟨(ofNat_add_ofNat (B - 241) 881).trans (by congr 1; omega), trivial, trivial⟩
end W9Machine
end
section
namespace W9Machine
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify SigGolfCandidate.Rv RiscvZkvm.Rv64
def wctChainClobbers : List Reg := [.x3, .x10, .x11, .x12, .x14, .x25]
theorem chainPiece_keeps (p : ChainPiece) : Keeps p.result wctChainClobbers := by
  intro r hr
  have hsmall : ∀ ws : List Reg, (∀ x ∈ ws, x ∈ wctChainClobbers) → r ∉ ws := by
    intro ws h hmem; exact hr (h r hmem)
  cases p with
  | mk pc words kind =>
    cases kind with
    | head off dst chain digit =>
      exact headRHRel_keeps _ _ _ _ _ _ r
        (hsmall _ (by simp [wctChainClobbers]))
    | headK off chain digit =>
      exact headKRel_keeps _ _ _ _ _ r
        (hsmall _ (by simp [wctChainClobbers]))
    | headL off dst =>
      exact headLRel_keeps _ _ _ _ r
        (hsmall _ (by simp [wctChainClobbers]))
    | rung digit dst =>
      exact rungRRel_keeps _ _ _ _ r
        (hsmall _ (by simp [wctChainClobbers]))
    | rungL => rfl
    | copy off dst =>
      exact copyFHRel_keeps _ _ _ _ r
        (hsmall _ (by simp [wctChainClobbers]))
    | jump target => rfl
    | leaf seta => exact leafSetup_keeps seta r (hsmall _ (by simp [wctChainClobbers]))
end W9Machine
end
section
namespace W9Machine
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
set_option maxRecDepth 10000
open SigGolfCandidate.Legacy.Riscv
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify SigGolfCandidate.Rv RiscvZkvm.Rv64
theorem hKey_relative (s : MachineState) (H chain digit : Nat)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (H + 2048))
    (hH : H + 4096 < 2 ^ 64) (hc : chain < 8) (hd : digit < 3) :
    (hKey chain digit).eval s = BitVec.ofNat 64 (H + 64 * chain + 8 * digit) := by
  simp only [hKey, Addr.eval, E.eval, h28, hOff]
  convert ofNat_add_off0 (H + 2048) (64 * chain + 8 * digit) 2048 (by omega) (by omega) using 1 <;> congr 1; omega
theorem headRHRel_obligations (s : MachineState) (B off dst pc chain digit : Nat)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B)
    (hB : B + 784 ≤ 2 ^ 24)
    (haB : B % 8 = 0) (hao : off % 8 = 0)
    (ho : off + 64 ≤ 784) :
    ∀ o ∈ (headRHRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc chain digit).st.obl,
      o.holds s := by
  intro o hm
  simp only [headRHRel, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  change accessValid ((kAt .x8 (BitVec.ofNat 64 (off + 241)) 16).eval s) 8 = true
  rw [relative_key s .x8 (B - 241) (off + 241) 16 h8, show B - 241 + (off + 241) + 16 = B + off + 16 by omega]
  exact valid_ofNat _ _ (by omega) (by omega)
theorem rungRRel_obligations (s : MachineState) (B off digit pc : Nat) (dst : Option Word)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (B + off))
    (hB : B + 784 ≤ 2 ^ 24) (haB : B % 8 = 0) (hao : off % 8 = 0)
    (ho : off + 64 ≤ 784) :
    ∀ o ∈ (rungRRel .x8 digit dst pc).st.obl, o.holds s := by
  intro o hm
  simp only [rungRRel, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · change (s.getReg .x10).toNat % 8 = 0
    rw [h10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : B + off < 2 ^ 64)]
    omega
  · change accessValid ((⟨some (.reg .x10), 16⟩ : Addr).eval s) 1 = true
    have he : (⟨some (.reg .x10), 16⟩ : Addr).eval s = BitVec.ofNat 64 (B + off + 16) := by
      simp only [Addr.eval, E.eval, h10]
      exact ofNat_add_ofNat (B + off) 16
    rw [he]
    exact valid_ofNat _ _ (by omega) (by omega)
theorem headLRel_obligations (s : MachineState) (B off dst pc : Nat)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B)
    (hB : B + 784 ≤ 2 ^ 24)
    (haB : B % 8 = 0) (hao : off % 8 = 0)
    (ho : off + 64 ≤ 784) :
    ∀ o ∈ (headLRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc).st.obl,
      o.holds s := by
  intro o hm
  simp only [headLRel, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  change accessValid ((kAt .x8 (BitVec.ofNat 64 (off + 241)) 16).eval s) 8 = true
  rw [relative_key s .x8 (B - 241) (off + 241) 16 h8, show B - 241 + (off + 241) + 16 = B + off + 16 by omega]
  exact valid_ofNat _ _ (by omega) (by omega)
theorem rungLRel_obligations (s : MachineState) (B off pc : Nat)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (B + off))
    (hB : B + 784 ≤ 2 ^ 24) (haB : B % 8 = 0) (hao : off % 8 = 0)
    (ho : off + 64 ≤ 784) :
    ∀ o ∈ (rungLRel pc).st.obl, o.holds s := by
  intro o hm
  simp only [rungLRel, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  change accessValid ((⟨some (.reg .x10), 16⟩ : Addr).eval s) 8 = true
  have he : (⟨some (.reg .x10), 16⟩ : Addr).eval s = BitVec.ofNat 64 (B + off + 16) := by
    simp only [Addr.eval, E.eval, h10]
    exact ofNat_add_ofNat (B + off) 16
  rw [he]
  exact valid_ofNat _ _ (by omega) (by omega)
theorem copyFHRel_obligations (s : MachineState) (B off dst pc : Nat)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (B - 241)) (hl8 : 241 ≤ B) (hB : B + 784 ≤ 2 ^ 24)
    (haB : B % 8 = 0) (hao : off % 8 = 0) (had : dst % 8 = 0)
    (ho : off + 64 ≤ 784) (hd : dst + 16 ≤ 784) :
    ∀ o ∈ (copyFHRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc).st.obl, o.holds s := by
  intro o hm
  simp only [copyFHRel, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals
    simp only [Oblig.holds, relative_key s .x8 (B - 241) _ _ h8]
    exact valid_ofNat _ _ (by omega) (by omega)
end W9Machine
end
section
set_option autoImplicit false
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
theorem Inv.headerLoad {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128}
    {rank : Fin 666} {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (t d : Nat) (ht : t < 6) (hd : d < 4) (h03 : ¬ (t = 0 ∧ d = 3)) :
    (packedHeader t d).eval s = BitVec.ofNat 64 (V3.chainLow index k.val j.val t d) := by
  exact packedHeader_eval s index k.val j.val t d
    ((hs.keep .x31 (by decide)).trans hu.leafWord) hu.indexBound k.isLt j.isLt ht hd h03
theorem Inv.leafLoad {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128}
    {rank : Fin 666} {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s) :
    s.getReg .x31 = BitVec.ofNat 64 (V3.leafLow index k.val j.val) :=
  (hs.keep .x31 (by decide)).trans hu.leafWord
theorem Inv.header03Load {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128}
    {rank : Fin 666} {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s) :
    s.getReg .x31 = BitVec.ofNat 64 (V3.chainLow index k.val j.val 0 3) := by
  unfold V3.chainLow
  rw [if_pos ⟨rfl, rfl⟩]
  exact hs.leafLoad hu
end W9Machine.Chain
end
section
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
set_option maxRecDepth 20000 in
theorem Inv.rung {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (digit pc old : Nat) (dst : Option Nat) (ans : BitVec 256)
    (hn : 0 < answers.length) (hi : 320 ≤ tr.input ∧ tr.input + 64 ≤ 784)
    (hdst : 336 ≤ dst.getD tr.output ∧ dst.getD tr.output + 32 ≤ 784)
    (hc : tr.chain < 6) (ho : old < 4) (hd : digit < 4)
    (ho03 : ¬ (tr.chain = 0 ∧ old = 3)) (hd03 : ¬ (tr.chain = 0 ∧ digit = 3))
    (hh : tr.read (tr.input + 16) = .header tr.chain old) :
    Inv L u index k j (tr.step (.rung digit dst)) (answers ++ [ans])
      (writeHash ((rungRRel .x8 digit (dst.map (fun d => BitVec.ofNat 64 (d + 241))) pc).toState s) ans) := by
  have hk := k.isLt
  have hB : base L k + 784 < 2 ^ 64 := by unfold base coordinateBase Layout.shift; omega
  have hl8 := hu.baseReg.1
  have hb := (hs.keep .x8 (by decide)).trans hu.baseReg.2
  have hp := hs.pointers hn
  have hstep := packedPos_eval s digit hd
    ((congrArg (fun v : Word => v.truncate 8) (hs.keep .x9 (by decide))).trans hu.stepOne)
    ((congrArg (fun v : Word => v.truncate 8) (hs.keep .x13 (by decide))).trans hu.stepTwo)
    ((congrArg (fun v : Word => v.truncate 8) ((hs.keep .x19 (by decide)).trans (hu.heaps 3 (by decide) (by decide)))).trans (by decide))
  let prepared := (rungRRel .x8 digit (dst.map (fun d => BitVec.ofNat 64 (d + 241))) pc).toState s
  have h12 : prepared.getReg .x12 = BitVec.ofNat 64 (base L k + dst.getD tr.output) := by
    cases dst with
    | none => exact hp.2
    | some d =>
      simp only [prepared, rungRRel, Option.map, Option.getD_some, Result.toState_getReg,
        RegFile.get, RegFile.set, addC_eval, E.eval, hb]
      exact (ofNat_add_ofNat (base L k - 241) (d + 241)).trans (by congr 1; omega)
  have hf : Frame s prepared (writes L k) :=
    (rungRRel_frame s .x8 digit pc (base L k + tr.input) (dst.map (fun d => BitVec.ofNat 64 (d + 241)))
      hp.1 (by omega) hstep).mono (by intro A hA hw; unfold writes; omega)
  have hhash : Frame prepared (writeHash prepared ans) (writes L k) := by
    intro A hA hnot
    rw [writeHash_getMem_ofNat prepared ans (base L k + dst.getD tr.output) A h12 hA (by omega)]
    unfold writes at hnot
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_, ?_, tr.available_step _ hs.available, ?_, ?_⟩
  · intro r hr
    rw [writeHash_getReg]
    exact ((chainPiece_keeps ⟨pc, [], .rung digit dst⟩).reg s hr).trans (hs.keep r hr)
  · exact ((hs.frame.trans hf).trans hhash).mono (by intro A hA hw; rcases hw with (h | h) | h <;> exact h)
  · let th : ChainTrace :=
      { tr.put (tr.input + 16) (.header tr.chain digit) with
        output := dst.getD tr.output,
        valid := tr.valid && (match tr.read (tr.input + 16) with
          | .header chain _ => chain == tr.chain | _ => false) }
    apply hash_trace_append (originalValue L u index k j) answers ans th prepared (base L k)
      ?_ ?_ hs.count h12 hB hdst.2
    · apply rung_trace_mem _ tr s (base L k) digit pc (dst.map (fun d => BitVec.ofNat 64 (d + 241)))
        hs.memory hp.1 hB hi.2 hstep
      rw [show base L k + tr.input + 16 = base L k + (tr.input + 16) by omega,
        hs.memory (tr.input + 16) (by omega), hh]
      exact wct_header_step k.val index j.val tr.chain old digit hk hu.indexBound j.isLt hc ho hd ho03 hd03
    · exact tr.available_put (tr.input + 16) (.header tr.chain digit) hs.available trivial
  · change (tr.queries ++ [_]).length = (answers ++ [ans]).length
    simp only [List.length_append, List.length_singleton, hs.count]
  · rw [writeHash_getReg]
    exact ((rungRRel_keeps .x8 digit (dst.map (fun d => BitVec.ofNat 64 (d + 241))) pc).reg s (by decide)).trans hs.hashLen
  · intro _
    rw [writeHash_getReg, writeHash_getReg]
    exact ⟨((rungRRel_keeps .x8 digit (dst.map (fun d => BitVec.ofNat 64 (d + 241))) pc).reg s (by decide)).trans hp.1, h12⟩
set_option maxRecDepth 20000 in
theorem Inv.rungL {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (pc : Nat) (ans : BitVec 256)
    (hn : 0 < answers.length) (hi : 320 ≤ tr.input ∧ tr.input + 64 ≤ 784)
    (hdst : 336 ≤ tr.output ∧ tr.output + 32 ≤ 784) :
    Inv L u index k j (tr.step .rungL) (answers ++ [ans])
      (writeHash ((rungLRel pc).toState s) ans) := by
  have hk := k.isLt
  have hB : base L k + 784 < 2 ^ 64 := by unfold base coordinateBase Layout.shift; omega
  have hp := hs.pointers hn
  let prepared := (rungLRel pc).toState s
  have h12 : prepared.getReg .x12 = BitVec.ofNat 64 (base L k + tr.output) := hp.2
  have hf : Frame s prepared (writes L k) :=
    (rungLRel_frame s pc (base L k + tr.input) hp.1 (by omega)).mono
      (by intro A hA hw; unfold writes; omega)
  have hhash : Frame prepared (writeHash prepared ans) (writes L k) := by
    intro A hA hnot
    rw [writeHash_getMem_ofNat prepared ans (base L k + tr.output) A h12 hA (by omega)]
    unfold writes at hnot
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_, ?_, tr.available_step _ hs.available, ?_, ?_⟩
  · intro r hr
    rw [writeHash_getReg]
    exact ((chainPiece_keeps ⟨pc, [], .rungL⟩).reg s hr).trans (hs.keep r hr)
  · exact ((hs.frame.trans hf).trans hhash).mono (by intro A hA hw; rcases hw with (h | h) | h <;> exact h)
  · let th : ChainTrace := tr.put (tr.input + 16) (.header 0 3)
    apply hash_trace_append (originalValue L u index k j) answers ans th prepared (base L k)
      ?_ ?_ hs.count h12 hB hdst.2
    · exact rungL_trace_mem _ tr s (base L k) pc hs.memory hp.1 hB hi.2 (hs.header03Load hu)
    · exact tr.available_put (tr.input + 16) (.header 0 3) hs.available trivial
  · change (tr.queries ++ [_]).length = (answers ++ [ans]).length
    simp only [List.length_append, List.length_singleton, hs.count]
  · rw [writeHash_getReg]
    exact hs.hashLen
  · intro _
    rw [writeHash_getReg, writeHash_getReg]
    exact ⟨hp.1, h12⟩
end W9Machine.Chain
end
section
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
set_option maxRecDepth 20000 in
theorem Inv.head {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (off dst pc chain digit : Nat) (ans : BitVec 256)
    (hoff : 320 ≤ off ∧ off + 64 ≤ 784) (hdst : 336 ≤ dst ∧ dst + 32 ≤ 784)
    (hc : chain < 6) (hd : digit < 4) (h03 : ¬ (chain = 0 ∧ digit = 3)) :
    Inv L u index k j (tr.step (.head off dst chain digit)) (answers ++ [ans])
      (writeHash ((headRHRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241))
        pc chain digit).toState s) ans) := by
  have hk := k.isLt
  have hB : base L k + 784 < 2 ^ 64 := by unfold base coordinateBase Layout.shift; omega
  have hl8 := hu.baseReg.1
  have hb := (hs.keep .x8 (by decide)).trans hu.baseReg.2
  have hp := headRHRel_addresses .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241))
    pc chain digit s
  rw [hb, ofNat_add_ofNat, ofNat_add_ofNat, show base L k - 241 + (off + 241) = base L k + off by omega,
    show base L k - 241 + (dst + 241) = base L k + dst by omega] at hp
  let prepared := (headRHRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc chain digit).toState s
  have hf : Frame s prepared (writes L k) :=
    (headRHRel_frame s .x8 (base L k - 241) (off + 241) (dst + 241) pc chain digit hb (by omega)).mono
      (by intro A hA hw; unfold writes; omega)
  have hhash : Frame prepared (writeHash prepared ans) (writes L k) := by
    intro A hA hn
    rw [writeHash_getMem_ofNat prepared ans (base L k + dst) A hp.2 hA (by omega)]
    unfold writes at hn
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_, ?_, tr.available_step _ hs.available, ?_, ?_⟩
  · intro r hr
    rw [writeHash_getReg]
    exact ((chainPiece_keeps ⟨pc, [], .head off dst chain digit⟩).reg s hr).trans (hs.keep r hr)
  · exact ((hs.frame.trans hf).trans hhash).mono (by intro A hA hw; rcases hw with (h | h) | h <;> exact h)
  · let th : ChainTrace :=
      { tr.put (off + 16) (.header chain digit) with
        input := off, output := dst, chain := chain }
    apply hash_trace_append (originalValue L u index k j) answers ans th prepared (base L k)
      ?_ ?_ hs.count hp.2 hB hdst.2
    · exact head_trace_mem _ tr s (base L k) off dst pc chain digit hs.memory hb hl8 hB hoff.2
        (hs.headerLoad hu chain digit hc hd h03)
    · exact tr.available_put _ (.header chain digit) hs.available trivial
  · change (tr.queries ++ [_]).length = (answers ++ [ans]).length
    simp only [List.length_append, List.length_singleton, hs.count]
  · rw [writeHash_getReg]
    exact ((headRHRel_keeps .x8 _ _ pc chain digit).reg s (by decide)).trans hs.hashLen
  · intro _
    rw [writeHash_getReg, writeHash_getReg]
    exact hp
set_option maxRecDepth 20000 in
theorem Inv.headL {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (off dst pc : Nat) (ans : BitVec 256)
    (hoff : 320 ≤ off ∧ off + 64 ≤ 784) (hdst : 336 ≤ dst ∧ dst + 32 ≤ 784) :
    Inv L u index k j (tr.step (.headL off dst)) (answers ++ [ans])
      (writeHash ((headLRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241))
        pc).toState s) ans) := by
  have hk := k.isLt
  have hB : base L k + 784 < 2 ^ 64 := by unfold base coordinateBase Layout.shift; omega
  have hl8 := hu.baseReg.1
  have hb := (hs.keep .x8 (by decide)).trans hu.baseReg.2
  have hp := headLRel_addresses .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc s
  rw [hb, ofNat_add_ofNat, ofNat_add_ofNat, show base L k - 241 + (off + 241) = base L k + off by omega,
    show base L k - 241 + (dst + 241) = base L k + dst by omega] at hp
  let prepared := (headLRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc).toState s
  have hf : Frame s prepared (writes L k) :=
    (headLRel_frame s .x8 (base L k - 241) (off + 241) (dst + 241) pc hb (by omega)).mono
      (by intro A hA hw; unfold writes; omega)
  have hhash : Frame prepared (writeHash prepared ans) (writes L k) := by
    intro A hA hn
    rw [writeHash_getMem_ofNat prepared ans (base L k + dst) A hp.2 hA (by omega)]
    unfold writes at hn
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_, ?_, tr.available_step _ hs.available, ?_, ?_⟩
  · intro r hr
    rw [writeHash_getReg]
    exact ((chainPiece_keeps ⟨pc, [], .headL off dst⟩).reg s hr).trans (hs.keep r hr)
  · exact ((hs.frame.trans hf).trans hhash).mono (by intro A hA hw; rcases hw with (h | h) | h <;> exact h)
  · let th : ChainTrace :=
      { tr.put (off + 16) (.header 0 3) with
        input := off, output := dst, chain := 0 }
    apply hash_trace_append (originalValue L u index k j) answers ans th prepared (base L k)
      ?_ ?_ hs.count hp.2 hB hdst.2
    · exact headL_trace_mem _ tr s (base L k) off dst pc hs.memory hb hl8 hB hoff.2 (hs.header03Load hu)
    · exact tr.available_put _ (.header 0 3) hs.available trivial
  · change (tr.queries ++ [_]).length = (answers ++ [ans]).length
    simp only [List.length_append, List.length_singleton, hs.count]
  · rw [writeHash_getReg]
    exact ((headLRel_keeps .x8 _ _ pc).reg s (by decide)).trans hs.hashLen
  · intro _
    rw [writeHash_getReg, writeHash_getReg]
    exact hp
end W9Machine.Chain
end
section
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
set_option maxRecDepth 20000 in
theorem Inv.headK {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (off pc chain digit : Nat) (ans : BitVec 256) (hn : 0 < answers.length)
    (hoff : 320 ≤ off ∧ off + 64 ≤ 784) (hdst : 336 ≤ tr.output ∧ tr.output + 32 ≤ 784)
    (hc : chain < 6) (hd : digit < 4) (h03 : ¬ (chain = 0 ∧ digit = 3)) :
    Inv L u index k j (tr.step (.headK off chain digit)) (answers ++ [ans])
      (writeHash ((headKRel .x8 (BitVec.ofNat 64 (off + 241)) pc chain digit).toState s) ans) := by
  have hk := k.isLt
  have hB : base L k + 784 < 2 ^ 64 := by unfold base coordinateBase Layout.shift; omega
  have hl8 := hu.baseReg.1
  have hb := (hs.keep .x8 (by decide)).trans hu.baseReg.2
  have hp0 := hs.pointers hn
  let prepared := (headKRel .x8 (BitVec.ofNat 64 (off + 241)) pc chain digit).toState s
  have h10 : prepared.getReg .x10 = BitVec.ofNat 64 (base L k + off) := by
    rw [headKRel_address, hb, ofNat_add_ofNat, show base L k - 241 + (off + 241) = base L k + off by omega]
  have h12 : prepared.getReg .x12 = BitVec.ofNat 64 (base L k + tr.output) :=
    ((headKRel_keeps .x8 _ pc chain digit).reg s (by decide)).trans hp0.2
  have hf : Frame s prepared (writes L k) :=
    (headKRel_frame s .x8 (base L k - 241) (off + 241) pc chain digit hb (by omega)).mono
      (by intro A hA hw; unfold writes; omega)
  have hhash : Frame prepared (writeHash prepared ans) (writes L k) := by
    intro A hA hn
    rw [writeHash_getMem_ofNat prepared ans (base L k + tr.output) A h12 hA (by omega)]
    unfold writes at hn
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_, ?_, tr.available_step _ hs.available, ?_, ?_⟩
  · intro r hr
    rw [writeHash_getReg]
    exact ((chainPiece_keeps ⟨pc, [], .headK off chain digit⟩).reg s hr).trans (hs.keep r hr)
  · exact ((hs.frame.trans hf).trans hhash).mono (by intro A hA hw; rcases hw with (h | h) | h <;> exact h)
  · let th : ChainTrace :=
      { tr.put (off + 16) (.header chain digit) with
        input := off, chain := chain }
    apply hash_trace_append (originalValue L u index k j) answers ans th prepared (base L k)
      ?_ ?_ hs.count h12 hB hdst.2
    · exact headK_trace_mem _ tr s (base L k) off pc chain digit hs.memory hb hl8 hB hoff.2
        (hs.headerLoad hu chain digit hc hd h03)
    · exact tr.available_put _ (.header chain digit) hs.available trivial
  · change (tr.queries ++ [_]).length = (answers ++ [ans]).length
    simp only [List.length_append, List.length_singleton, hs.count]
  · rw [writeHash_getReg]
    exact ((headKRel_keeps .x8 _ pc chain digit).reg s (by decide)).trans hs.hashLen
  · intro _
    rw [writeHash_getReg, writeHash_getReg]
    exact ⟨h10, h12⟩
set_option maxRecDepth 20000 in
theorem Inv.copy {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (off dst pc : Nat) (hoff : off + 64 ≤ 784)
    (hdst : 336 ≤ dst ∧ dst + 16 ≤ 784) :
    Inv L u index k j (tr.step (.copy off dst)) answers
      ((copyFHRel .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc).toState s) := by
  have hk := k.isLt
  have hB : base L k + 784 < 2 ^ 64 := by unfold base coordinateBase Layout.shift; omega
  have hl8 := hu.baseReg.1
  have hb := (hs.keep .x8 (by decide)).trans hu.baseReg.2
  have hf := (copyFHRel_frame s .x8 (base L k - 241) (off + 241) (dst + 241) pc hb (by omega)).mono
    (show ∀ A, A < 2 ^ 64 → A = base L k - 241 + (dst + 241) ∨ A = base L k - 241 + (dst + 241) + 8 → writes L k A from
      by intro A hA hw; unfold writes; omega)
  refine ⟨?_, ?_, ?_, hs.count, tr.available_step _ hs.available, ?_, ?_⟩
  · intro r hr
    exact ((chainPiece_keeps ⟨pc, [], .copy off dst⟩).reg s hr).trans (hs.keep r hr)
  · exact (hs.frame.trans hf).mono (by intro A hA hw; exact hw.elim id id)
  · exact copy_trace_mem _ tr s (base L k) off dst pc hs.memory hb hl8 hB hoff hdst.2
  · exact ((copyFHRel_keeps .x8 _ _ pc).reg s (by decide)).trans hs.hashLen
  · intro hn
    exact ⟨((copyFHRel_keeps .x8 _ _ pc).reg s (by decide)).trans (hs.pointers hn).1,
      ((copyFHRel_keeps .x8 _ _ pc).reg s (by decide)).trans (hs.pointers hn).2⟩
theorem Inv.jump {L : Layout} {index : Nat} {k : Fin 9} {j : Fin 128}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hs : Inv L u index k j tr answers s) (pc target : Nat) :
    Inv L u index k j (tr.step (.jump target)) answers
      ((ChainPiece.result ⟨pc, [], .jump target⟩).toState s) := by
  refine ⟨?_, ?_, ?_, hs.count, hs.available, ?_, ?_⟩
  · intro r hr
    exact ((chainPiece_keeps ⟨pc, [], .jump target⟩).reg s hr).trans (hs.keep r hr)
  · intro A hA hn; exact hs.frame A hA hn
  · intro off ho; exact hs.memory off ho
  · exact hs.hashLen
  · exact hs.pointers
end W9Machine.Chain
end
section
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
set_option maxRecDepth 10000
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
theorem Inv.hashEffect {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (p : ChainPiece) (hh : p.isHash = true) (hg : pieceGuard tr p.kind = true)
    (ans : BitVec 256) :
    Inv L u index k j (tr.step p.kind) (answers ++ [ans]) (writeHash (p.result.toState s) ans) := by
  cases p with
  | mk pc words kind =>
    cases kind with
    | head off dst chain digit =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      obtain ⟨hlo, hhi, _, hdlo, hdhi, _, hc, hd, h03⟩ := hg
      exact hs.head hu off dst pc chain digit ans ⟨hlo, hhi⟩ ⟨hdlo, hdhi⟩ hc hd h03
    | headK off chain digit =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      obtain ⟨hn, hlo, hhi, _, hdlo, hdhi, _, hc, hd, h03⟩ := hg
      exact hs.headK hu off pc chain digit ans (by rw [← hs.count]; exact hn) ⟨hlo, hhi⟩ ⟨hdlo, hdhi⟩ hc hd h03
    | headL off dst =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      obtain ⟨hlo, hhi, _, hdlo, hdhi, _⟩ := hg
      exact hs.headL hu off dst pc ans ⟨hlo, hhi⟩ ⟨hdlo, hdhi⟩
    | rung digit dst =>
      simp only [pieceGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨hn, hilo, hihi, _, hdlo, hdhi, _, hd⟩, hheader⟩ := hg
      cases he : tr.read (tr.input + 16) with
      | header chain old =>
        simp only [he, decide_eq_true_eq] at hheader
        obtain ⟨hechain, hc, ho, ho03, hd03⟩ := hheader
        subst chain
        exact hs.rung hu digit pc old dst ans (by rw [← hs.count]; exact hn)
          ⟨hilo, hihi⟩ ⟨hdlo, hdhi⟩ hc ho hd ho03 hd03 he
      | original off => simp [he] at hheader
      | zero => simp [he] at hheader
      | answer q i => simp [he] at hheader
      | leafHeader => simp [he] at hheader
    | rungL =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      obtain ⟨hn, hilo, hihi, _, hdlo, hdhi, _⟩ := hg
      exact hs.rungL hu pc ans (by rw [← hs.count]; exact hn) ⟨hilo, hihi⟩ ⟨hdlo, hdhi⟩
    | copy off dst => contradiction
    | jump target => contradiction
    | leaf _ => contradiction
theorem Inv.plainEffect {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (p : ChainPiece) (hh : p.isHash = false) (hl : p.kind.isLeaf = false)
    (hg : pieceGuard tr p.kind = true) :
    Inv L u index k j (tr.step p.kind) answers (p.result.toState s) := by
  cases p with
  | mk pc words kind =>
    cases kind with
    | head off dst chain digit => contradiction
    | headK off chain digit => contradiction
    | headL off dst => contradiction
    | rung digit dst => contradiction
    | rungL => contradiction
    | copy off dst =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      exact hs.copy hu off dst pc hg.1 ⟨hg.2.2.1, hg.2.2.2.1⟩
    | jump target => exact hs.jump pc target
    | leaf _ => simp [ChainPieceKind.isLeaf] at hl
theorem Inv.plainObligations {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (p : ChainPiece) (hh : p.isHash = false) (hg : pieceGuard tr p.kind = true) :
    ∀ o ∈ p.result.st.obl, o.holds s := by
  have hk := k.isLt
  have hl8 := hu.baseReg.1
  have hb := (hs.keep .x8 (by decide)).trans hu.baseReg.2
  have hB : base L k + 784 ≤ 2 ^ 24 := by unfold base coordinateBase Layout.shift; omega
  have haB : base L k % 8 = 0 := by unfold base coordinateBase Layout.shift; omega
  cases p with
  | mk pc words kind =>
    cases kind with
    | head off dst chain digit => contradiction
    | headK off chain digit => contradiction
    | headL off dst => contradiction
    | rung digit dst => contradiction
    | rungL => contradiction
    | copy off dst =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      exact copyFHRel_obligations s (base L k) off dst pc hb hl8 hB haB hg.2.1 hg.2.2.2.2
        hg.1 hg.2.2.2.1
    | jump target => intro o ho; contradiction
    | leaf seta =>
      intro o ho
      cases seta
      · simp only [ChainPiece.result, leafSetupRel, Bool.false_eq_true, if_false, List.not_mem_nil] at ho
      · simp only [ChainPiece.result, leafSetupRel, if_true, List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho
        change accessValid (s.getReg .x8 + 897) 8 = true
        rw [hb]
        change accessValid (BitVec.ofNat 64 (base L k - 241) + BitVec.ofNat 64 897) 8 = true
        rw [ofNat_add_ofNat, show base L k - 241 + 897 = base L k + 656 by omega]
        exact valid_ofNat _ _ (by omega) (by omega)
end W9Machine.Chain
end
section
namespace W9Machine
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (pad64)
def prepareTrace (tr : ChainTrace) : ChainPieceKind → ChainTrace
  | .head off dst chain digit =>
      { tr.put (off + 16) (.header chain digit) with
        input := off, output := dst, chain := chain }
  | .headK off chain digit =>
      { tr.put (off + 16) (.header chain digit) with
        input := off, chain := chain }
  | .headL off dst =>
      { tr.put (off + 16) (.header 0 3) with
        input := off, output := dst, chain := 0 }
  | .rung digit dst =>
      { tr.put (tr.input + 16) (.header tr.chain digit) with
        output := dst.getD tr.output,
        valid := tr.valid && (match tr.read (tr.input + 16) with
          | .header chain _ => chain == tr.chain | _ => false) }
  | .rungL =>
      tr.put (tr.input + 16) (.header 0 3)
  | kind => tr.step kind
theorem pieceQuery_prepared (tr : ChainTrace) (p : ChainPiece) (hh : p.isHash = true) :
    pieceQuery tr p = (List.range 8).map fun i =>
      (prepareTrace tr p.kind).read ((prepareTrace tr p.kind).input + 8 * i) := by
  have qhash (t : ChainTrace) : t.hash.queries = t.queries ++
      [(List.range 8).map fun i => t.read (t.input + 8 * i)] := rfl
  cases p with
  | mk pc words kind =>
    cases kind <;> simp only [ChainPiece.isHash, Bool.false_eq_true] at hh
    all_goals first
      | contradiction
      | simp [pieceQuery, ChainTrace.step, qhash, prepareTrace, ChainTrace.put,
          List.getD_eq_getElem?_getD]
    all_goals intro a ha; rfl
theorem preparedQuery (value : ChainWord → Word) (B : Nat) (tr : ChainTrace)
    (p : ChainPiece) (s : MachineState) (hh : p.isHash = true)
    (hm : TraceMem value B (prepareTrace tr p.kind) s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (B + (prepareTrace tr p.kind).input))
    (h11 : s.getReg .x11 = 64) (hB : B + 784 < 2 ^ 64)
    (hi : (prepareTrace tr p.kind).input + 64 ≤ 784)
    (ha : (B + (prepareTrace tr p.kind).input) % 8 = 0) :
    hashInput s = toQ (pad64 (wordBytes ((pieceQuery tr p).map value))) ∧
    (toQ (pad64 (wordBytes ((pieceQuery tr p).map value)))).blocks = 1 := by
  have hl : (wordBytes ((pieceQuery tr p).map value)).length = 64 := by
    rw [wordBytes_length, List.length_map, pieceQuery_prepared tr p hh,
      List.length_map, List.length_range]
  rw [SigGolfCandidate.T3M.pad64_of_aligned _ (by omega)]
  refine ⟨TraceMem.hashInput value B (prepareTrace tr p.kind) s _ hm h10 h11 hB hi ha hl ?_, ?_⟩
  · rw [wordsOf_wordBytes, pieceQuery_prepared tr p hh, List.map_map]
    rfl
  · rw [blocks_toQ ⟨by omega, by omega⟩, hl]
end W9Machine
end
section
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (pad64)
structure PreparedHash (value : ChainWord → Word) (tr : ChainTrace) (p : ChainPiece)
    (s : MachineState) : Prop where
  obligations : ∀ o ∈ p.result.st.obl, o.holds s
  stop : p.result.stop = .ecall
  mode : (p.result.toState s).getReg .x5 = 0
  valid : hashArgumentsValid (p.result.toState s) = true
  query : hashInput (p.result.toState s) = toQ (pad64 (wordBytes ((pieceQuery tr p).map value)))
  blocks : (toQ (pad64 (wordBytes ((pieceQuery tr p).map value)))).blocks = 1
set_option maxRecDepth 20000 in
theorem Inv.hashReady {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (p : ChainPiece) (hh : p.isHash = true) (hg : pieceGuard tr p.kind = true) :
    PreparedHash (chainValue (originalValue L u index k j) answers) tr p s := by
  have hk := k.isLt
  have hl8 := hu.baseReg.1
  have hb := (hs.keep .x8 (by decide)).trans hu.baseReg.2
  have h5 := (hs.keep .x5 (by decide)).trans hu.hashMode
  have hB : base L k + 784 ≤ 2 ^ 24 := by unfold base coordinateBase Layout.shift; omega
  have hBig : base L k + 784 < 2 ^ 64 := by omega
  have haB : base L k % 8 = 0 := by unfold base coordinateBase Layout.shift; omega
  cases p with
  | mk pc words kind =>
    cases kind with
    | head off dst chain digit =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      obtain ⟨hlo, hhi, halign, hdlo, hdhi, hdalign, hchain, hdigit, h03⟩ := hg
      have hp := headRHRel_addresses .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc chain digit s
      rw [hb, ofNat_add_ofNat, ofNat_add_ofNat, show base L k - 241 + (off + 241) = base L k + off by omega,
        show base L k - 241 + (dst + 241) = base L k + dst by omega] at hp
      have hlen := ((headRHRel_keeps .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc chain digit).reg s (by decide)).trans hs.hashLen
      have hm := head_trace_mem _ tr s (base L k) off dst pc chain digit hs.memory hb hl8 hBig hhi
        (hs.headerLoad hu chain digit hchain hdigit h03)
      have hq := preparedQuery _ (base L k) tr ⟨pc, words, .head off dst chain digit⟩ _ hh hm
        hp.1 hlen hBig hhi (by change (base L k + off) % 8 = 0; omega)
      refine ⟨?_, rfl, ?_, ?_, hq.1, hq.2⟩
      · exact headRHRel_obligations s (base L k) off dst pc chain digit
          hb hl8 hB haB halign hhi
      · exact ((headRHRel_keeps .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc chain digit).reg s (by decide)).trans h5
      · exact hashArgs_const _ (base L k + off) 64 (base L k + dst) hp.1 hlen hp.2
          (by omega) (by decide) (by omega) (by omega) (by omega)
    | headK off chain digit =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      obtain ⟨hn, hlo, hhi, halign, hdlo, hdhi, hdalign, hchain, hdigit, h03⟩ := hg
      have hp0 := hs.pointers (by rw [← hs.count]; exact hn)
      have h10 : ((headKRel .x8 (BitVec.ofNat 64 (off + 241)) pc chain digit).toState s).getReg .x10 =
          BitVec.ofNat 64 (base L k + off) := by
        rw [headKRel_address, hb, ofNat_add_ofNat, show base L k - 241 + (off + 241) = base L k + off by omega]
      have h12 := ((headKRel_keeps .x8 (BitVec.ofNat 64 (off + 241)) pc chain digit).reg s (by decide)).trans hp0.2
      have hlen := ((headKRel_keeps .x8 (BitVec.ofNat 64 (off + 241)) pc chain digit).reg s (by decide)).trans hs.hashLen
      have hm := headK_trace_mem _ tr s (base L k) off pc chain digit hs.memory hb hl8 hBig hhi
        (hs.headerLoad hu chain digit hchain hdigit h03)
      have hq := preparedQuery _ (base L k) tr ⟨pc, words, .headK off chain digit⟩ _ hh hm
        h10 hlen hBig hhi (by change (base L k + off) % 8 = 0; omega)
      refine ⟨?_, rfl, ?_, ?_, hq.1, hq.2⟩
      · intro o hm'
        simp only [ChainPiece.result, headKRel, List.mem_cons, List.not_mem_nil, or_false] at hm'
        subst hm'
        change accessValid ((kAt .x8 (BitVec.ofNat 64 (off + 241)) 16).eval s) 8 = true
        rw [relative_key s .x8 (base L k - 241) (off + 241) 16 hb,
          show base L k - 241 + (off + 241) + 16 = base L k + off + 16 by omega]
        exact valid_ofNat _ _ (by omega) (by omega)
      · exact ((headKRel_keeps .x8 (BitVec.ofNat 64 (off + 241)) pc chain digit).reg s (by decide)).trans h5
      · exact hashArgs_const _ (base L k + off) 64 (base L k + tr.output) h10 hlen h12
          (by omega) (by decide) (by omega) (by omega) (by omega)
    | headL off dst =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      obtain ⟨hlo, hhi, halign, hdlo, hdhi, hdalign⟩ := hg
      have hp := headLRel_addresses .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc s
      rw [hb, ofNat_add_ofNat, ofNat_add_ofNat, show base L k - 241 + (off + 241) = base L k + off by omega,
        show base L k - 241 + (dst + 241) = base L k + dst by omega] at hp
      have hlen := ((headLRel_keeps .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc).reg s (by decide)).trans hs.hashLen
      have hm := headL_trace_mem _ tr s (base L k) off dst pc hs.memory hb hl8 hBig hhi (hs.header03Load hu)
      have hq := preparedQuery _ (base L k) tr ⟨pc, words, .headL off dst⟩ _ hh hm
        hp.1 hlen hBig hhi (by change (base L k + off) % 8 = 0; omega)
      refine ⟨?_, rfl, ?_, ?_, hq.1, hq.2⟩
      · exact headLRel_obligations s (base L k) off dst pc hb hl8 hB haB halign hhi
      · exact ((headLRel_keeps .x8 (BitVec.ofNat 64 (off + 241)) (BitVec.ofNat 64 (dst + 241)) pc).reg s (by decide)).trans h5
      · exact hashArgs_const _ (base L k + off) 64 (base L k + dst) hp.1 hlen hp.2
          (by omega) (by decide) (by omega) (by omega) (by omega)
    | rung digit dst =>
      simp only [pieceGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨hn, hilo, hihi, hai, hdlo, hdhi, had, hd⟩, hheader⟩ := hg
      have hp := hs.pointers (by rw [← hs.count]; exact hn)
      have hstep := packedPos_eval s digit hd
        ((congrArg (fun v : Word => v.truncate 8) (hs.keep .x9 (by decide))).trans hu.stepOne)
        ((congrArg (fun v : Word => v.truncate 8) (hs.keep .x13 (by decide))).trans hu.stepTwo)
        ((congrArg (fun v : Word => v.truncate 8) ((hs.keep .x19 (by decide)).trans (hu.heaps 3 (by decide) (by decide)))).trans (by decide))
      let prepared := (rungRRel .x8 digit (dst.map (fun d => BitVec.ofNat 64 (d + 241))) pc).toState s
      have h10 := ((rungRRel_keeps .x8 digit (dst.map (fun d => BitVec.ofNat 64 (d + 241))) pc).reg s (by decide)).trans hp.1
      have hlen := ((rungRRel_keeps .x8 digit (dst.map (fun d => BitVec.ofNat 64 (d + 241))) pc).reg s (by decide)).trans hs.hashLen
      have h12 : prepared.getReg .x12 = BitVec.ofNat 64 (base L k + dst.getD tr.output) := by
        cases dst with
        | none => exact hp.2
        | some d =>
          simp only [prepared, rungRRel, Option.map, Option.getD_some, Result.toState_getReg,
            RegFile.get, RegFile.set, addC_eval, E.eval, hb]
          exact (ofNat_add_ofNat (base L k - 241) (d + 241)).trans (by congr 1; omega)
      have hm : TraceMem (chainValue (originalValue L u index k j) answers) (base L k)
          (prepareTrace tr (.rung digit dst)) prepared := by
        apply rung_trace_mem _ tr s (base L k) digit pc (dst.map (fun d => BitVec.ofNat 64 (d + 241)))
          hs.memory hp.1 hBig hihi hstep
        cases he : tr.read (tr.input + 16) with
        | header chain old =>
          simp only [he, decide_eq_true_eq] at hheader
          obtain ⟨hechain, hc, ho, ho03, hd03⟩ := hheader
          subst chain
          rw [show base L k + tr.input + 16 = base L k + (tr.input + 16) by omega,
            hs.memory (tr.input + 16) (by omega), he]
          exact wct_header_step k.val index j.val tr.chain old digit hk hu.indexBound j.isLt hc ho hd ho03 hd03
        | original off => simp [he] at hheader
        | zero => simp [he] at hheader
        | answer q i => simp [he] at hheader
        | leafHeader => simp [he] at hheader
      have hq := preparedQuery _ (base L k) tr ⟨pc, words, .rung digit dst⟩ prepared hh hm
        h10 hlen hBig hihi (by change (base L k + tr.input) % 8 = 0; omega)
      refine ⟨?_, rfl, ?_, ?_, hq.1, hq.2⟩
      · exact rungRRel_obligations s (base L k) tr.input digit pc (dst.map (fun d => BitVec.ofNat 64 (d + 241)))
          hp.1 hB haB hai hihi
      · exact ((rungRRel_keeps .x8 digit (dst.map (fun d => BitVec.ofNat 64 (d + 241))) pc).reg s (by decide)).trans h5
      · exact hashArgs_const prepared (base L k + tr.input) 64 (base L k + dst.getD tr.output)
          h10 hlen h12 (by omega) (by decide) (by omega) (by omega) (by omega)
    | rungL =>
      simp only [pieceGuard, decide_eq_true_eq] at hg
      obtain ⟨hn, hilo, hihi, hai, hdlo, hdhi, had⟩ := hg
      have hp := hs.pointers (by rw [← hs.count]; exact hn)
      let prepared := (rungLRel pc).toState s
      have h10 : prepared.getReg .x10 = BitVec.ofNat 64 (base L k + tr.input) := hp.1
      have hlen : prepared.getReg .x11 = 64 := hs.hashLen
      have h12 : prepared.getReg .x12 = BitVec.ofNat 64 (base L k + tr.output) := hp.2
      have hm := rungL_trace_mem _ tr s (base L k) pc hs.memory hp.1 hBig hihi (hs.header03Load hu)
      have hq := preparedQuery _ (base L k) tr ⟨pc, words, .rungL⟩ prepared hh hm
        h10 hlen hBig hihi (by change (base L k + tr.input) % 8 = 0; omega)
      refine ⟨?_, rfl, ?_, ?_, hq.1, hq.2⟩
      · exact rungLRel_obligations s (base L k) tr.input pc hp.1 hB haB hai hihi
      · exact h5
      · exact hashArgs_const prepared (base L k + tr.input) 64 (base L k + tr.output)
          h10 hlen h12 (by omega) (by decide) (by omega) (by omega) (by omega)
    | copy off dst => contradiction
    | jump target => contradiction
    | leaf _ => contradiction
end W9Machine.Chain
end
section
set_option autoImplicit false
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
set_option maxRecDepth 10000
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest)
theorem merkleField_of_frame {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9}
    {j : Fin 128} {rank : Fin 666} {u s : MachineState} (hu : Pre L w index k j rank u)
    (hf : Frame u s (writes L k)) (off : Nat) (ha : off % 8 = 0)
    (ho : off + 16 ≤ 336 ∨ (784 ≤ off ∧ off + 16 ≤ 848)) :
    DigAt s (base L k + off) (wdig w (V3.regionOffset k.val + off)) := by
  have hk := k.isLt
  have h0 := hu.origW off (by omega) ha
  have h1 : OrigWD L.shift w u (base L k + off + 8) := by
    simpa only [Nat.add_assoc] using hu.origW (off + 8) (by omega) (by omega)
  have hdig := DigAt_origWD h0 h1 (by unfold base coordinateBase Layout.shift; omega)
  have he : base L k + off + L.shift - 0x10A0 = V3.regionOffset k.val + off := by
    unfold base coordinateBase Layout.shift V3.regionOffset
    omega
  rw [he] at hdig
  exact hdig.frame hf (by unfold base coordinateBase Layout.shift; omega)
    (by unfold writes; omega) (by unfold writes; omega)
/-- Nested FTS child fields: levels 0..4 below the chain window, level 5 in the fixed block `784..848`. -/
theorem v3_field_bounds : ∀ j : Fin 128, ∀ l : Fin 6,
    V3.sibOff j.val l.val % 8 = 0 ∧
      (V3.sibOff j.val l.val + 16 ≤ 336 ∨ (784 ≤ V3.sibOff j.val l.val ∧ V3.sibOff j.val l.val + 16 ≤ 848)) ∧
    V3.padOff j.val l.val % 8 = 0 ∧
      (V3.padOff j.val l.val + 16 ≤ 336 ∨ (784 ≤ V3.padOff j.val l.val ∧ V3.padOff j.val l.val + 16 ≤ 848)) ∧
    (V3.blkOff j.val l.val + 16) % 8 = 0 ∧
      (V3.blkOff j.val l.val + 16 + 16 ≤ 336 ∨
        (784 ≤ V3.blkOff j.val l.val + 16 ∧ V3.blkOff j.val l.val + 16 + 16 ≤ 848)) := by
  decide +kernel
theorem merklePad_of_frame {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9}
    {j : Fin 128} {rank : Fin 666} {u s : MachineState} (hu : Pre L w index k j rank u)
    (hf : Frame u s (writes L k)) (l : Nat) (hl : l < 6) :
    DigAt s (base L k + V3.padOff j.val l) (V3.nodePad w k.val j.val l) := by
  have hb := v3_field_bounds j ⟨l, hl⟩
  have h := merkleField_of_frame hu hf (V3.padOff j.val l) hb.2.2.1 hb.2.2.2.1
  simpa only [V3.nodePad, wdig] using h
theorem merkleSibling_of_frame {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9}
    {j : Fin 128} {rank : Fin 666} {u s : MachineState} (hu : Pre L w index k j rank u)
    (hf : Frame u s (writes L k)) (l : Nat) (hl : l < 6) :
    DigAt s (base L k + V3.sibOff j.val l) (V3.sibling w k.val j.val l) := by
  have hb := v3_field_bounds j ⟨l, hl⟩
  have h := merkleField_of_frame hu hf (V3.sibOff j.val l) hb.1 hb.2.1
  simpa only [V3.sibling, wdig] using h
theorem merkleTw_of_frame {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9}
    {j : Fin 128} {rank : Fin 666} {u s : MachineState} (hu : Pre L w index k j rank u)
    (hf : Frame u s (writes L k)) (l : Nat) (hl : l < 6) :
    DigAt s (base L k + V3.blkOff j.val l + 16) (V3.nodeTw w k.val j.val l) := by
  have hb := v3_field_bounds j ⟨l, hl⟩
  have h := merkleField_of_frame hu hf (V3.blkOff j.val l + 16) hb.2.2.2.2.1 hb.2.2.2.2.2
  rw [← Nat.add_assoc] at h
  simpa only [V3.nodeTw, wdig, Nat.add_assoc] using h
theorem Inv.leafPost {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128}
    {rank : Fin 666} {u s : MachineState} {tr : ChainTrace} {answers : List (BitVec 256)}
    (hu : Pre L w index k j rank u) (hs : Inv L u index k j tr answers s)
    (seta : Bool) (hg : pieceGuard tr (.leaf seta) = true)
    (ends : List Digest) (hlen : ends.length = 6)
    (hends : ∀ t, t < 6 → DigAt s (base L k + traceLeafSlot t) (ends.getD t 0))
    (hpad : tr.read 664 = .original 664 ∧ tr.read 672 = .original 672 ∧ tr.read 680 = .original 680) :
    Post L w index k j u ends ((leafSetupRel seta).toState s) := by
  have hk := k.isLt
  have hB : base L k + 784 < 2 ^ 64 := by unfold base coordinateBase Layout.shift; omega
  have hl8 := hu.baseReg.1
  have hb := (hs.keep .x8 (by decide)).trans hu.baseReg.2
  let prepared := (leafSetupRel seta).toState s
  have hp := leafSetup_regs seta s (base L k) hb hl8
  have h10 : prepared.getReg .x10 = BitVec.ofNat 64 (base L k + 640) := by
    rw [hp.1]
    cases seta
    · simp only [pieceGuard, Bool.false_or, decide_eq_true_eq] at hg
      have hpt := hs.pointers (by rw [← hs.count]; exact hg.1)
      rw [if_neg (by decide), hpt.1, hg.2.1]
    · rfl
  have hkeep : ∀ r, r ∉ clobbers → prepared.getReg r = u.getReg r := by
    intro r hr
    exact ((chainPiece_keeps ⟨0, [], .leaf seta⟩).reg s hr).trans (hs.keep r hr)
  have hfLeaf : Frame s prepared (fun A => A = base L k + 656) := by
    intro A hA hn
    rw [leafSetup_mem seta s (base L k) A hb hl8 hB hA, if_neg (by simp [hn])]
  have hf : Frame u prepared (writes L k) := (hs.frame.trans hfLeaf).mono
    (by intro A hA hw; rcases hw with h | h; exact h; unfold writes; omega)
  have hend : ∀ t, t < 6 → DigAt prepared (base L k + traceLeafSlot t) (ends.getD t 0) := by
    intro t ht
    apply (hends t ht).frame hfLeaf
    · unfold traceLeafSlot base coordinateBase Layout.shift; split_ifs <;> omega
    · unfold traceLeafSlot; split_ifs <;> omega
    · unfold traceLeafSlot; split_ifs <;> omega
  have hLo : prepared.getMem (BitVec.ofNat 64 (base L k + 656)) =
      BitVec.ofNat 64 (V3.leafLow index k.val j.val) := by
    cases seta
    · simp only [pieceGuard, Bool.false_or, decide_eq_true_eq] at hg
      rw [leafSetup_mem false s (base L k) (base L k + 656) hb hl8 hB (by omega),
        if_neg (by simp), hs.memory 656 (by omega), hg.2.2]
      simp only [chainValue, originalValue, V3.chainLow, V3.leafLow]
      rw [if_pos (by decide)]
    · rw [leafSetup_mem true s (base L k) (base L k + 656) hb hl8 hB (by omega),
        if_pos ⟨rfl, rfl⟩]
      exact hs.leafLoad hu
  have hHi : prepared.getMem (BitVec.ofNat 64 (base L k + 664)) = V3.leafHigh w k.val := by
    rw [hfLeaf (base L k + 664) (by omega) (by omega), hs.memory 664 (by omega), hpad.1]
    exact hu.witness 664 (by decide) (by decide)
  have hSlot1 : DigAt prepared (base L k + 640 + 16 * 1)
      (V3.leafFields k.val index j.val (V3.leafHigh w k.val) (V3.leafPad w k.val) ends 1) := by
    simp only [V3.leafFields, if_neg (show (1 : Nat) ≠ 0 by decide), if_true]
    refine ⟨?_, ?_⟩
    · rw [show base L k + 640 + 16 * 1 = base L k + 656 by omega, hLo, BitVec.extractLsb'_append_eq_right]
    · rw [show base L k + 640 + 16 * 1 + 8 = base L k + 664 by omega, hHi, BitVec.extractLsb'_append_eq_left]
  have hSlot2 : DigAt prepared (base L k + 640 + 16 * 2)
      (V3.leafFields k.val index j.val (V3.leafHigh w k.val) (V3.leafPad w k.val) ends 2) := by
    have hw0 : OrigWD L.shift w u (base L k + 672) := hu.origW 672 (by decide) (by decide)
    have hw1 : OrigWD L.shift w u (base L k + 672 + 8) := by
      simpa only [Nat.add_assoc] using hu.origW 680 (by decide) (by decide)
    have hdig := DigAt_origWD hw0 hw1 (by unfold base coordinateBase Layout.shift; omega)
    have he : base L k + 672 + L.shift - 0x10A0 = V3.regionOffset k.val + 672 := by
      unfold base coordinateBase Layout.shift V3.regionOffset
      omega
    rw [he] at hdig
    have h720 : prepared.getMem (BitVec.ofNat 64 (base L k + 672)) = u.getMem (BitVec.ofNat 64 (base L k + 672)) := by
      rw [hfLeaf (base L k + 672) (by omega) (by omega), hs.memory 672 (by omega), hpad.2.1]
      rfl
    have h728 : prepared.getMem (BitVec.ofNat 64 (base L k + 672 + 8)) =
        u.getMem (BitVec.ofNat 64 (base L k + 672 + 8)) := by
      rw [show base L k + 672 + 8 = base L k + 680 by omega, hfLeaf (base L k + 680) (by omega) (by omega),
        hs.memory 680 (by omega), hpad.2.2]
      rfl
    have hv : V3.leafFields k.val index j.val (V3.leafHigh w k.val) (V3.leafPad w k.val) ends 2 =
        wdig w (V3.regionOffset k.val + 672) := by
      simp only [V3.leafFields, if_neg (show (2 : Nat) ≠ 0 by decide), if_neg (show (2 : Nat) ≠ 1 by decide),
        if_true, V3.leafPad, ClaudeWCT.W9.T3M.wleafPad, ClaudeWCT.W9.T3M.wctLeafBlock,
        ClaudeWCT.W9.T3M.regionBase, V3.regionOffset, wdig]
    rw [hv, show base L k + 640 + 16 * 2 = base L k + 672 by omega]
    exact ⟨h720.trans hdig.1, h728.trans hdig.2⟩
  refine { length := hlen, keep := hkeep, frame := hf, child := ?_ }
  refine {
    indexBound := hu.indexBound, length := hlen, pc := ?_,
    hashMode := (hkeep .x5 (by decide)).trans hu.hashMode,
    baseReg := ⟨hu.baseReg.1, (hkeep .x8 (by decide)).trans hu.baseReg.2⟩,
    hashInput := h10, hashLen := hp.2.1,
    nodeWord := (hkeep .x15 (by decide)).trans hu.nodeWord,
    returnPC := (hkeep .x1 (by decide)).trans hu.returnPC,
    heaps := ?_, heapsO := ?_, leafAt := ?_,
    padAt := fun l hl => merklePad_of_frame hu hf l hl,
    sibAt := fun l hl => merkleSibling_of_frame hu hf l hl,
    twAt := fun l hl => merkleTw_of_frame hu hf l hl }
  · rw [hp.2.2, hs.keep .x23 (by decide), hu.childPC]
  · intro h hlo hhi
    have hn : Child.heapReg h ∉ clobbers := by interval_cases h <;> decide
    exact (hkeep _ hn).trans (hu.heaps h hlo hhi)
  · intro h hlo hhi
    have hn : Child.heapRegO h ∉ clobbers := by interval_cases h <;> decide
    exact (hkeep _ hn).trans (hu.heapsO h hlo hhi)
  · intro i hi
    by_cases h0 : i = 0
    · subst i; simpa [V3.leafFields, traceLeafSlot] using hend 0 (by decide)
    · by_cases h1 : i = 1
      · subst i; exact hSlot1
      · by_cases h2 : i = 2
        · subst i; exact hSlot2
        · have he : base L k + 640 + 16 * i = base L k + traceLeafSlot (i - 2) := by
            unfold traceLeafSlot
            rw [if_neg (by omega)]
            omega
          simpa only [V3.leafFields, if_neg h0, if_neg h1, if_neg h2, he] using hend (i - 2) (by omega)
end W9Machine.Chain
end
section
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
theorem runPlan_good {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u : MachineState} (hu : Pre L w index k j rank u)
    (ps : List ChainPiece) (tr : ChainTrace) (answers : List (BitVec 256)) (s : MachineState)
    (hs : Inv L u index k j tr answers s) (hg : planGuard ps tr = true) (hl : PlanLinked ps)
    (hpc : ∀ p, ps.head? = some p → s.pc = pcOf p.pc)
    (N C A : Nat) (Q : Prop) (K : List (BitVec 256) → OracleComp HashSpec Obs)
    (hK : ∀ answers' s' seta, Inv L u index k j (terminalTrace ps tr) answers' s' →
      pieceGuard (terminalTrace ps tr) (.leaf seta) = true →
      GoodQFor (P := P) Frozen.image ((leafSetupRel seta).toState s') N C Q A (K answers')) :
    GoodQFor (P := P) Frozen.image s (N + planFuel ps) (C + planCycles ps) Q (A + planCycles ps)
      (ccM (traceProgram (originalValue L u index k j) (planQueries ps tr) answers) K) := by
  induction ps generalizing tr answers s with
  | nil => simp [planGuard] at hg
  | cons p ps ih =>
    obtain ⟨hlink, hcheck⟩ := hl p (by simp)
    have hguard := hg
    simp only [planGuard, Bool.and_eq_true, decide_eq_true_eq] at hguard
    obtain ⟨⟨hguard, hw⟩, hrest⟩ := hguard
    by_cases hleaf : p.kind.isLeaf = true
    · obtain ⟨seta, hseta⟩ : ∃ seta, p.kind = .leaf seta := by
        cases h : p.kind <;> simp_all [ChainPieceKind.isLeaf]
      have hnil : ps = [] := by simpa [hseta] using hrest
      subst ps
      have hh : p.isHash = false := by simp [ChainPiece.isHash, hseta]
      have he : p.result = leafSetupRel seta := by simp [ChainPiece.result, hseta]
      have ht := chainPiece_steps p hlink hcheck s (hpc p rfl) (hs.plainObligations hu p hh hguard)
      rw [he] at ht
      have htt : terminalTrace [p] tr = tr := by simp [terminalTrace, hleaf]
      have hc := GoodQFor.steps (P := P) ht (hK answers s seta (by rw [htt]; exact hs)
        (by rw [htt, ← hseta]; exact hguard))
      simpa only [planFuel, planCycles, planQueries, hh, Bool.false_eq_true, if_false,
        traceProgram, ccM_pure, ChainPiece.totalCycles, he,
        Nat.zero_add, Nat.add_zero] using hc
    · have hleaf' : p.kind.isLeaf = false := Bool.eq_false_iff.mpr hleaf
      have htail : ((ps.head?.map ChainPiece.pc == some p.nextPc) &&
          planGuard ps (tr.step p.kind)) = true := by
        cases he : p.kind <;> rw [he] at hleaf' hrest <;> first | exact Bool.noConfusion hleaf' | exact hrest
      simp only [Bool.and_eq_true, beq_iff_eq] at htail
      obtain ⟨hnext, hgtail⟩ := htail
      have hltail : PlanLinked ps := fun q hq => hl q (List.mem_cons_of_mem p hq)
      have hktail : ∀ answers' s' seta, Inv L u index k j (terminalTrace ps (tr.step p.kind)) answers' s' →
          pieceGuard (terminalTrace ps (tr.step p.kind)) (.leaf seta) = true →
          GoodQFor (P := P) Frozen.image ((leafSetupRel seta).toState s') N C Q A (K answers') := by
        intro answers' s' seta h hg'
        have htt : terminalTrace (p :: ps) tr = terminalTrace ps (tr.step p.kind) := by
          simp only [terminalTrace, if_neg hleaf]
        exact hK answers' s' seta (by rw [htt]; exact h) (by rw [htt]; exact hg')
      have hnpc (ans : BitVec 256) : ∀ q, ps.head? = some q →
          (if p.isHash then writeHash (p.result.toState s) ans else p.result.toState s).pc = pcOf q.pc := by
        intro q hq
        have he : q.pc = p.nextPc := by simpa only [hq, Option.map_some, Option.some.injEq] using hnext
        exact (chain_next_pc p s ans hleaf' hw).trans (congrArg pcOf he.symm)
      by_cases hh : p.isHash = true
      · have hr := hs.hashReady hu p hh hguard
        have hc := fun ans => ih (tr.step p.kind) (answers ++ [ans]) _
          (hs.hashEffect hu p hh hguard ans) hgtail hltail
          (by simpa only [if_pos hh] using hnpc ans) hktail
        have hq := GoodQFor.publicHash_bind (P := P)
          (chainPiece_ecall p hlink hcheck s hr.obligations hr.stop)
          hr.mode hr.valid hr.query hc
        have hrun := GoodQFor.steps (P := P) (chainPiece_steps p hlink hcheck s (hpc p rfl) hr.obligations) hq
        simpa only [planFuel, planCycles, planQueries, if_pos hh, traceProgram,
          ChainPiece.totalCycles, hr.blocks, Nat.mul_one, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] using hrun
      · have hfalse : p.isHash = false := Bool.eq_false_iff.mpr hh
        have hc := ih (tr.step p.kind) answers _ (hs.plainEffect hu p hfalse hleaf' hguard)
          hgtail hltail (by simpa only [if_neg hh] using hnpc 0) hktail
        have hrun := GoodQFor.steps (P := P)
          (chainPiece_steps p hlink hcheck s (hpc p rfl) (hs.plainObligations hu p hfalse hguard)) hc
        simpa only [planFuel, planCycles, planQueries, if_neg hh, ChainPiece.totalCycles,
          Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrun
end W9Machine.Chain
end
section
namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
theorem good_of_ready (source : SourceEquivalent) (endpoints : EndpointsCorrect)
    (rank : Fin 666) (r : ChainRoutine) (hr : RoutineReady rank r) : Good Frozen.layout rank (P := P) := by
  intro w index k j u N C A Q K hu hK
  have hpc : ∀ p, r.pieces.head? = some p → u.pc = pcOf p.pc := by
    intro p hp
    have he := hr.entry
    rw [hp] at he
    have he' : p.pc = chainEntries.getD rank.val 0 := Option.some.inj he
    exact hu.pc.trans (congrArg pcOf he'.symm)
  have hk : ∀ answers s seta, Inv Frozen.layout u index k j (terminalTrace r.pieces {}) answers s →
      pieceGuard (terminalTrace r.pieces {}) (.leaf seta) = true →
      GoodQFor (P := P) Frozen.image ((leafSetupRel seta).toState s) N C Q A
        (K (sourceEnds w k rank answers)) := by
    intro answers s seta hs hg
    exact hK _ _ (hs.leafPost hu seta hg _ (by simp [sourceEnds])
      (endpoints Frozen.layout w index k j rank u s _ answers hu hs hr.endpoints) hr.pad)
  have hrun := runPlan_good hu r.pieces {} [] u (inv_initial Frozen.layout w index k j rank u hu)
    hr.guard hr.linked hpc N C A Q (fun answers => K (sourceEnds w k rank answers)) hk
  have hcost := hr.cycles
  have hfuel := planFuel_le_cycles r.pieces
  have hbig := hrun.mono (A' := A + 89) (by omega : N + planFuel r.pieces ≤ N + 89)
    (by omega : C + planCycles r.pieces ≤ C + 89) (fun h => ⟨h, by omega⟩)
  apply hbig.congr
  rw [hr.queries]
  have he := congrArg (fun p => ccM p K) (source Frozen.layout w index k j rank u hu)
  simpa only [ccM_bind, ccM_pure] using he
theorem allGood_of_ready (source : SourceEquivalent) (endpoints : EndpointsCorrect)
    (ready : ∀ rank : Fin 666, ∃ r, RoutineReady rank r) : AllGood Frozen.layout (P := P) := by
  intro rank
  obtain ⟨r, hr⟩ := ready rank
  exact good_of_ready source endpoints rank r hr
end W9Machine.Chain
end
end

section


namespace W9Machine.N600
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open Chain OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
theorem good_of_ready (source : Chain.SourceEquivalent) (endpoints : Chain.EndpointsCorrect)
    (rank : Fin 563) (r : ChainRoutine) (hr : Chain.RoutineReady (embed rank) r)
    (hrankcost : planCycles r.pieces ≤ rankCost rank) : Good Frozen.layout rank (P := P) := by
  intro w index k j u N C A Q K hu hK
  have hpc : ∀ p, r.pieces.head? = some p → u.pc = pcOf p.pc := by
    intro p hp
    have he := hr.entry
    rw [hp] at he
    have he' : p.pc = chainEntries.getD (embed rank).val 0 := Option.some.inj he
    exact hu.pc.trans (congrArg pcOf he'.symm)
  have hk : ∀ answers s seta, Inv Frozen.layout u index k j (terminalTrace r.pieces {}) answers s →
      pieceGuard (terminalTrace r.pieces {}) (.leaf seta) = true →
      GoodQFor (P := P) Frozen.image ((leafSetupRel seta).toState s) N C Q A
        (K (sourceEnds w k (embed rank) answers)) := by
    intro answers s seta hs hg
    exact hK _ _ (hs.leafPost hu seta hg _ (by simp [sourceEnds])
      (endpoints Frozen.layout w index k j (embed rank) u s _ answers hu hs hr.endpoints) hr.pad)
  have hrun := runPlan_good hu r.pieces {} [] u (inv_initial Frozen.layout w index k j (embed rank) u hu)
    hr.guard hr.linked hpc N C A Q (fun answers => K (sourceEnds w k (embed rank) answers)) hk
  have hcost := hr.cycles
  have hfuel := planFuel_le_cycles r.pieces
  have hbig := hrun.mono (A' := A + rankCost rank) (by omega : N + planFuel r.pieces ≤ N + 89)
    (by omega : C + planCycles r.pieces ≤ C + 89) (fun h => ⟨h, by omega⟩)
  apply hbig.congr
  rw [hr.queries]
  have he := congrArg (fun p => ccM p K) (source Frozen.layout w index k j (embed rank) u hu)
  simpa only [ccM_bind, ccM_pure, N600.program, Chain.program] using he
end W9Machine.N600
end

namespace W9Machine.N600
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open Chain OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
theorem good_of_ready_layout (L : Layout)
    (himage : L.image = Frozen.image)
    (hchain : ∀ r, L.chainWord r = Frozen.layout.chainWord r) (source : Chain.SourceEquivalent) (endpoints : Chain.EndpointsCorrect)
    (rank : Fin 563) (r : ChainRoutine) (hr : Chain.RoutineReady (embed rank) r)
    (hrankcost : planCycles r.pieces ≤ rankCost rank) : Good L rank (P := P) := by
  intro w index k j u N C A Q K hu hK
  change (∀ ends t, Post L w index k j u ends t → GoodQFor (P := P) L.image t N C Q A (K ends)) at hK
  rw [himage] at hK ⊢
  have hpc : ∀ p, r.pieces.head? = some p → u.pc = pcOf p.pc := by
    intro p hp
    have he := hr.entry
    rw [hp] at he
    have he' : p.pc = chainEntries.getD (embed rank).val 0 := Option.some.inj he
    exact hu.pc.trans ((congrArg pcOf (hchain (embed rank))).trans (congrArg pcOf he'.symm))
  have hk : ∀ answers s seta, Inv L u index k j (terminalTrace r.pieces {}) answers s →
      pieceGuard (terminalTrace r.pieces {}) (.leaf seta) = true →
      GoodQFor (P := P) Frozen.image ((leafSetupRel seta).toState s) N C Q A
        (K (sourceEnds w k (embed rank) answers)) := by
    intro answers s seta hs hg
    exact hK _ _ (hs.leafPost hu seta hg _ (by simp [sourceEnds])
      (endpoints L w index k j (embed rank) u s _ answers hu hs hr.endpoints) hr.pad)
  have hrun := runPlan_good hu r.pieces {} [] u (inv_initial L w index k j (embed rank) u hu)
    hr.guard hr.linked hpc N C A Q (fun answers => K (sourceEnds w k (embed rank) answers)) hk
  have hcost := hr.cycles
  have hfuel := planFuel_le_cycles r.pieces
  have hbig := hrun.mono (A' := A + rankCost rank) (by omega : N + planFuel r.pieces ≤ N + 89)
    (by omega : C + planCycles r.pieces ≤ C + 89) (fun h => ⟨h, by omega⟩)
  apply hbig.congr
  rw [hr.queries]
  have he := congrArg (fun p => ccM p K) (source L w index k j (embed rank) u hu)
  simpa only [ccM_bind, ccM_pure, N600.program, Chain.program] using he
end W9Machine.N600

namespace W9Machine.Chain
variable {P : SigGolfCandidate.Legacy.Hash → Prop}
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem shared_field_bounds : ∀ j : Fin 128, ∀ l : Fin 6,
    SharedV3.sibOff j.val l.val % 8 = 0 ∧
      (SharedV3.sibOff j.val l.val + 16 ≤ 336 ∨
        (784 ≤ SharedV3.sibOff j.val l.val ∧ SharedV3.sibOff j.val l.val + 16 ≤ 848)) ∧
    (SharedV3.blkOff j.val l.val + 32) % 8 = 0 ∧
      (SharedV3.blkOff j.val l.val + 32 + 16 ≤ 336 ∨
        (784 ≤ SharedV3.blkOff j.val l.val + 32 ∧ SharedV3.blkOff j.val l.val + 32 + 16 ≤ 848)) ∧
    (SharedV3.blkOff j.val l.val + 16) % 8 = 0 ∧
      (SharedV3.blkOff j.val l.val + 16 + 16 ≤ 336 ∨
        (784 ≤ SharedV3.blkOff j.val l.val + 16 ∧ SharedV3.blkOff j.val l.val + 16 + 16 ≤ 848)) := by
  intro j
  fin_cases j <;> decide +kernel

theorem Post.sharedChild {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {raw : Fin 128}
    {rank : Fin 666} {u t : MachineState} {ends : List Digest}
    (hu : Pre L w index k raw rank u) (ht : Post L w index k raw u ends t) :
    SharedChild.Pre L w index k raw ends t := by
  have hj := SharedV3.physical_lt k.val raw.val raw.isLt
  refine ⟨ht.child.indexBound, ht.length, ht.child.pc, ht.child.baseReg,
    ht.child.hashMode, ht.child.hashInput, ht.child.hashLen, ht.child.nodeWord,
    ht.child.returnPC, ht.child.heaps, ht.child.heapsO, ht.child.leafAt, ?_, ?_, ?_⟩
  · intro l hl
    have hb := shared_field_bounds ⟨SharedV3.physical k.val raw.val, hj⟩ ⟨l, hl⟩
    have h := merkleField_of_frame hu ht.frame
      (SharedV3.blkOff (SharedV3.physical k.val raw.val) l + 32) hb.2.2.1 hb.2.2.2.1
    simpa only [SharedV3.nodePad, base, Nat.add_assoc] using h
  · intro l hl
    have hb := shared_field_bounds ⟨SharedV3.physical k.val raw.val, hj⟩ ⟨l, hl⟩
    have h := merkleField_of_frame hu ht.frame
      (SharedV3.sibOff (SharedV3.physical k.val raw.val) l) hb.1 hb.2.1
    simpa only [SharedV3.sibling, base] using h
  · intro l hl
    have hb := shared_field_bounds ⟨SharedV3.physical k.val raw.val, hj⟩ ⟨l, hl⟩
    have h := merkleField_of_frame hu ht.frame
      (SharedV3.blkOff (SharedV3.physical k.val raw.val) l + 16) hb.2.2.2.2.1 hb.2.2.2.2.2
    simpa only [SharedV3.nodeTw, base, Nat.add_assoc] using h
end W9Machine.Chain

namespace W9Machine.Chain
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (M)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem publicHash_sim_bind {β : Type} {im : Image} {sk : BitVec 256} {s : MachineState}
    {input : List UInt8} {W : Nat} {f : BitVec 256 → M β} {Q : β → MachineState → Prop}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = toQ (SigGolfCandidate.T3.pad64 input))
    (h : ∀ a, TBSim im sk (writeHash s a) W (f a) Q) :
    TBSim im sk s (8 * (toQ (SigGolfCandidate.T3.pad64 input)).blocks + W)
      (SigGolfCandidate.T3.publicHash input >>= f) Q := by
  unfold TBSim
  rw [mrealize_bind, mrealize_publicHash]
  exact Sim.query_bind hf ht0 hv hq h

theorem runPlan_tbsim_at {α : Type} {im : Image} {sk : BitVec 256}
    {L : Layout} {w : WBytes} {index : Nat} {k : Fin 9} {j : Fin 128} {rank : Fin 666}
    {u : MachineState} (hu : Pre L w index k j rank u)
    (ps : List ChainPiece) (tr : ChainTrace) (answers : List (BitVec 256)) (s : MachineState)
    (hs : Inv L u index k j tr answers s) (hg : planGuard ps tr = true) (hl : PlanLinked ps)
    (hc : ∀ p ∈ ps, CodeAt im (pcOf p.pc) p.words)
    (hpc : ∀ p, ps.head? = some p → s.pc = pcOf p.pc)
    (W : Nat) (Q : α → MachineState → Prop) (K : List (BitVec 256) → M α)
    (hK : ∀ answers' s' seta, Inv L u index k j (terminalTrace ps tr) answers' s' →
      pieceGuard (terminalTrace ps tr) (.leaf seta) = true →
      TBSim im sk ((leafSetupRel seta).toState s') W (K answers') Q) :
    TBSim im sk s (W + planCycles ps)
      (traceProgram (originalValue L u index k j) (planQueries ps tr) answers >>= K) Q := by
  induction ps generalizing tr answers s with
  | nil => simp [planGuard] at hg
  | cons p ps ih =>
    obtain ⟨hlink, hcheck⟩ := hl p (by simp)
    have hcode := hc p (by simp)
    have hguard := hg
    simp only [planGuard, Bool.and_eq_true, decide_eq_true_eq] at hguard
    obtain ⟨⟨hguard, hw⟩, hrest⟩ := hguard
    by_cases hleaf : p.kind.isLeaf = true
    · obtain ⟨seta, hseta⟩ : ∃ seta, p.kind = .leaf seta := by
        cases h : p.kind <;> simp_all [ChainPieceKind.isLeaf]
      have hnil : ps = [] := by simpa [hseta] using hrest
      subst ps
      have hh : p.isHash = false := by simp [ChainPiece.isHash, hseta]
      have he : p.result = leafSetupRel seta := by simp [ChainPiece.result, hseta]
      have ht := chainPiece_steps_at p hcode hcheck s (hpc p rfl) (hs.plainObligations hu p hh hguard)
      rw [he] at ht
      have htt : terminalTrace [p] tr = tr := by simp [terminalTrace, hleaf]
      have hsim := TBSim.steps ht (hK answers s seta (by rw [htt]; exact hs)
        (by rw [htt, ← hseta]; exact hguard))
      simpa only [planCycles, planQueries, hh, Bool.false_eq_true, if_false,
        traceProgram, pure_bind, ChainPiece.totalCycles, he,
        Nat.zero_add, Nat.add_zero, Nat.add_comm] using hsim
    · have hleaf' : p.kind.isLeaf = false := Bool.eq_false_iff.mpr hleaf
      have htail : ((ps.head?.map ChainPiece.pc == some p.nextPc) &&
          planGuard ps (tr.step p.kind)) = true := by
        cases he : p.kind <;> rw [he] at hleaf' hrest <;> first | exact Bool.noConfusion hleaf' | exact hrest
      simp only [Bool.and_eq_true, beq_iff_eq] at htail
      obtain ⟨hnext, hgtail⟩ := htail
      have hltail : PlanLinked ps := fun q hq => hl q (List.mem_cons_of_mem p hq)
      have hctail : ∀ q ∈ ps, CodeAt im (pcOf q.pc) q.words := fun q hq => hc q (by simp [hq])
      have hktail : ∀ answers' s' seta, Inv L u index k j (terminalTrace ps (tr.step p.kind)) answers' s' →
          pieceGuard (terminalTrace ps (tr.step p.kind)) (.leaf seta) = true →
          TBSim im sk ((leafSetupRel seta).toState s') W (K answers') Q := by
        intro answers' s' seta h hg'
        have htt : terminalTrace (p :: ps) tr = terminalTrace ps (tr.step p.kind) := by
          simp only [terminalTrace, if_neg hleaf]
        exact hK answers' s' seta (by rw [htt]; exact h) (by rw [htt]; exact hg')
      have hnpc (ans : BitVec 256) : ∀ q, ps.head? = some q →
          (if p.isHash then writeHash (p.result.toState s) ans else p.result.toState s).pc = pcOf q.pc := by
        intro q hq
        have he : q.pc = p.nextPc := by simpa only [hq, Option.map_some, Option.some.injEq] using hnext
        exact (chain_next_pc p s ans hleaf' hw).trans (congrArg pcOf he.symm)
      by_cases hh : p.isHash = true
      · have hr := hs.hashReady hu p hh hguard
        have hsim := fun ans => ih (tr.step p.kind) (answers ++ [ans]) _
          (hs.hashEffect hu p hh hguard ans) hgtail hltail hctail
          (by simpa only [if_pos hh] using hnpc ans) hktail
        have hq := publicHash_sim_bind
          (chainPiece_ecall_at p hcode hcheck s hr.obligations hr.stop)
          hr.mode hr.valid hr.query hsim
        have hrun := TBSim.steps (chainPiece_steps_at p hcode hcheck s (hpc p rfl) hr.obligations) hq
        simpa only [planCycles, planQueries, if_pos hh, traceProgram, bind_assoc,
          ChainPiece.totalCycles, hr.blocks, Nat.mul_one, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] using hrun
      · have hfalse : p.isHash = false := Bool.eq_false_iff.mpr hh
        have hsim := ih (tr.step p.kind) answers _ (hs.plainEffect hu p hfalse hleaf' hguard)
          hgtail hltail hctail (by simpa only [if_neg hh] using hnpc 0) hktail
        have hrun := TBSim.steps
          (chainPiece_steps_at p hcode hcheck s (hpc p rfl) (hs.plainObligations hu p hfalse hguard)) hsim
        simpa only [planCycles, planQueries, if_neg hh, ChainPiece.totalCycles,
          Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrun

end W9Machine.Chain

namespace W9Machine.N600
open Chain OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest)
set_option maxHeartbeats 1000000

theorem tbsim_of_ready_layout (L : Layout) (sk : BitVec 256)
    (hchain : ∀ rank, L.chainWord rank = Frozen.layout.chainWord rank)
    (source : Chain.SourceEquivalent) (endpoints : Chain.EndpointsCorrect)
    (rank : Fin 563) (r : ChainRoutine) (hr : Chain.RoutineReady (embed rank) r)
    (hcode : ∀ p ∈ r.pieces, CodeAt L.image (pcOf p.pc) p.words)
    (w : WBytes) (index : Nat) (k : Fin 9) (j : Fin 128) (u : MachineState)
    (hu : Pre L w index k j rank u) :
    TBSim L.image sk u 89 (program w index k j rank) (Post L w index k j u) := by
  have hpc : ∀ p, r.pieces.head? = some p → u.pc = pcOf p.pc := by
    intro p hp
    have he := hr.entry
    rw [hp] at he
    have he' : p.pc = chainEntries.getD (embed rank).val 0 := Option.some.inj he
    exact hu.pc.trans ((congrArg pcOf (hchain (embed rank))).trans (congrArg pcOf he'.symm))
  have hk : ∀ answers s seta, Inv L u index k j (terminalTrace r.pieces {}) answers s →
      pieceGuard (terminalTrace r.pieces {}) (.leaf seta) = true →
      TBSim L.image sk ((leafSetupRel seta).toState s) 0 (pure (sourceEnds w k (embed rank) answers))
        (Post L w index k j u) := by
    intro answers s seta hs hg
    exact TBSim.pure (hs.leafPost hu seta hg _ (by simp [sourceEnds])
      (endpoints L w index k j (embed rank) u s _ answers hu hs hr.endpoints) hr.pad)
  have hrun := runPlan_tbsim_at hu r.pieces {} [] u (inv_initial L w index k j (embed rank) u hu)
    hr.guard hr.linked hcode hpc 0 (Post L w index k j u)
    (fun answers => pure (sourceEnds w k (embed rank) answers)) hk
  have hbig := hrun.mono (by have := hr.cycles; omega : 0 + planCycles r.pieces ≤ 89)
    (fun _ _ h => h)
  apply hbig.of_eq
  rw [hr.queries]
  exact congrArg (mrealize sk) (source L w index k j (embed rank) u hu)

end W9Machine.N600
end
-- ==== merged from W9Machine_WctSourceWords ====
section

set_option autoImplicit false
namespace W9Machine
open SigGolfCandidate.T3M SigGolfCandidate.Rv SigGolfCandidate.T3
open SphincsSecurity (bytesLE)
theorem wordsOf_bytesLE8 (x : BitVec 64) : wordsOf (bytesLE 8 x) = [x] := by
  simpa using wordsOf_bytesLE 1 x
theorem chainInput_length (index coord child chain step : Nat) (a c value : Digest)
    (b : V3.HeaderPad) : (V3.chainInput index coord child chain step a b c value).length = 64 := by
  unfold V3.chainInput
  split <;> simp only [List.length_append, SphincsSecurity.bytesLE_length]
/-- Witness stack: the eight words of an FTS step input, G chains (1, 3) and (C52) the H chain 0
`value | header | a | c`, F chains `a | header | c | value`. -/
theorem wordsOf_chainInput (index coord child chain step : Nat) (a c value : Digest)
    (b : V3.HeaderPad) : wordsOf (V3.chainInput index coord child chain step a b c value) =
      if ClaudeWCT.WCT9.ftsIsG chain || ClaudeWCT.WCT9.ftsIsH chain then
        [value.extractLsb' 0 64, value.extractLsb' 64 64,
         BitVec.ofNat 64 (V3.chainLow index coord child chain step), b,
         a.extractLsb' 0 64, a.extractLsb' 64 64,
         c.extractLsb' 0 64, c.extractLsb' 64 64]
      else
        [a.extractLsb' 0 64, a.extractLsb' 64 64,
         BitVec.ofNat 64 (V3.chainLow index coord child chain step), b,
         c.extractLsb' 0 64, c.extractLsb' 64 64,
         value.extractLsb' 0 64, value.extractLsb' 64 64] := by
  unfold V3.chainInput
  by_cases hG : (ClaudeWCT.WCT9.ftsIsG chain || ClaudeWCT.WCT9.ftsIsH chain) = true
  all_goals first | rw [if_pos hG, if_pos hG] | rw [if_neg hG, if_neg hG]
  all_goals
    rw [wordsOf_append _ _ (by simp only [List.length_append, SphincsSecurity.bytesLE_length]),
      wordsOf_append _ _ (by simp only [List.length_append, SphincsSecurity.bytesLE_length]),
      wordsOf_append _ _ (by simp only [List.length_append, SphincsSecurity.bytesLE_length]),
      wordsOf_append _ _ (by simp only [List.length_append, SphincsSecurity.bytesLE_length])]
    rw [wordsOf_bytesLE16, wordsOf_bytesLE16, wordsOf_bytesLE16, wordsOf_bytesLE8, wordsOf_bytesLE8]
    rfl
end W9Machine
end
-- ==== merged from W9Drv_GateDefs ====
section

namespace W9Drv
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest HashOutput)
abbrev idxOf (a : HashOutput) : Nat := ClaudeWCT.WCT9.digestIndex a
def DigestAt (a : HashOutput) (u : MachineState) : Prop :=
  ∀ k, k < 4 → u.getMem (BitVec.ofNat 64 (8 * k)) = a.extractLsb' (64 * k) 64
def dataBase7 : Nat := 0xffbde0
def stackBase7 : Nat := dataBase7
def rankPad : Word := 0x006000c000060000
structure HeaderBank (u : MachineState) : Prop where
  top : ∀ k, k < 5 → u.getMem (BitVec.ofNat 64 (TOPLOAD + 8 * k)) =
    BitVec.ofNat 64 (topWords.getD k 0)
  top8 : u.getMem (BitVec.ofNat 64 (TOPLOAD - 8)) = BitVec.ofNat 64 24736
structure SetupMask (u : MachineState) : Prop where
  rankPadAt : u.getMem (BitVec.ofNat 64 (stackBase7 + 48)) = rankPad
  child : u.getMem (BitVec.ofNat 64 (dataBase7 + 368)) = BitVec.ofNat 64 0xf1b00
  jt : u.getMem (BitVec.ofNat 64 (dataBase7 + 376)) = BitVec.ofNat 64 0xfff01
  coord : u.getMem (BitVec.ofNat 64 (dataBase7 + 464)) = BitVec.ofNat 64 10879
  gate : u.getMem (BitVec.ofNat 64 (dataBase7 + 352)) = BitVec.ofNat 64 0x1524000000000000
  d0 : u.getMem (BitVec.ofNat 64 dataBase7) = BitVec.ofNat 64 0xfff
structure ForestData (u : MachineState) : Prop where
  /-- Campaign T51: verify data word 2 (bytes 16..23) is the r6 field mask 0xFF00 (only propagated here). -/
  zero0 : u.getMem (BitVec.ofNat 64 (dataBase7 + 16)) = BitVec.ofNat 64 0x7F800
  zero1 : u.getMem (BitVec.ofNat 64 (dataBase7 + 24)) = 0
  header : u.getMem (BitVec.ofNat 64 (dataBase7 + 32)) = BitVec.ofNat 64 0xf01
structure GatePre (pk : Digest) (w : ClaudeWCT.W9.T3M.WBytes) (a : HashOutput) (u : MachineState) : Prop where
  pc : u.pc = pcOf 4
  glob : Glob [(.x5, 0)] w pk u
  len64 : u.getReg .x11 = 64
  forest : ForestData u
  digest : DigestAt a u
  bank : HeaderBank u
  wit : Orig w (fun o => o ≠ 22000) u
  setupMask : SetupMask u
  sp : u.getReg .x2 = BitVec.ofNat 64 stackBase7
end W9Drv

namespace W9Drv.SharedGate
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64
open SigGolfCandidate.Rv SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest HashOutput)
structure SetupMask (u : MachineState) : Prop where
  /-- C42: the FTS OR constant `M` (bits 1, 2 are dropped by every dispatch mask; also heap 6's label in `s10`). -/
  rankPadAt : u.getMem (BitVec.ofNat 64 (stackBase7 + 48)) = BitVec.ofNat 64 0x3003003c000c0006
  /-- C46: the odd path-table base `+ 2` (heap 2's label in `a3`; `s5 = a3 + 3`). -/
  child : u.getMem (BitVec.ofNat 64 (dataBase7 + 368)) = BitVec.ofNat 64 0xf1b02
  jt : u.getMem (BitVec.ofNat 64 (dataBase7 + 376)) = BitVec.ofNat 64 0xfff01
  coord : u.getMem (BitVec.ofNat 64 (dataBase7 + 464)) = BitVec.ofNat 64 10879
  /-- C48g: the gate threshold `G` (also the FTS pair-base constant, `t4`). -/
  gate : u.getMem (BitVec.ofNat 64 (dataBase7 + 352)) = BitVec.ofNat 64 SigGolfCandidate.T3.GateG.gateG
  d0 : u.getMem (BitVec.ofNat 64 dataBase7) = BitVec.ofNat 64 0xfff
  /-- C42: the even path-table base `+ 4` (heap 4's label in `s4`). -/
  aTable : u.getMem (BitVec.ofNat 64 (dataBase7 + 56)) = BitVec.ofNat 64 0xd2c04
  /-- C47: `K = 0xe7404003`: coordinate 8's path-table base `0xe7404` packed above the FTS step-3 code 3 (`s3`). -/
  singleton : u.getMem (BitVec.ofNat 64 (dataBase7 + 64)) = BitVec.ofNat 64 0xe6d02003
  /-- C46/V6: the odd coordinates' child mask `s2` (bits 26..32, forced bits 18, 19, and V6 bit 2). -/
  oddMask : u.getMem (BitVec.ofNat 64 (dataBase7 + 72)) = BitVec.ofNat 64 0x3dfc080004
  /-- V6: the even coordinates' child mask `s11` (bits 20..26 and V6 bit 2). -/
  childMask : u.getMem (BitVec.ofNat 64 (dataBase7 + 80)) = BitVec.ofNat 64 0x7f00004
structure Pre (pk : Digest) (w : ClaudeWCT.W9.T3M.WBytes) (a : HashOutput) (u : MachineState) : Prop where
  pc : u.pc = pcOf 4
  glob : Glob [(.x5, 0)] w pk u
  len64 : u.getReg .x11 = 64
  forest : ForestData u
  digest : DigestAt a u
  bank : HeaderBank u
  wit : Orig w (fun o => o ≠ 22000) u
  setupMask : SetupMask u
  sp : u.getReg .x2 = BitVec.ofNat 64 stackBase7
  /-- C31: t1 (x6) is never written before the top layer; the FTS coordinate stride is an `addi`. -/
  t1zero : u.getReg .x6 = 0
end W9Drv.SharedGate
end
-- ==== merged from W9Machine_WctNestView ====
section

/-!
Nested FTS (r1-1): the witness view of one coordinate.

Tree `n - 1` hands its computed top node to region `n` (the leaf pad or the level-5 Z slot, with junk on the header
in front of it), and the verifier reads tree `n`'s pads from memory. The chain and child contracts are stated for a
witness `w`; for coordinate `n` they are used with `viewW w n u`, the witness whose eight hand-off words of region
`n` are replaced by the memory of `u`. Everything else is the witness itself.
-/

set_option autoImplicit false
namespace W9Machine.V3
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64 SigGolfCandidate.Legacy.Riscv
open SigGolfCandidate.T3 (Digest M shortHash)

def setW64 {n : Nat} (w : BitVec n) (off : Nat) (x : BitVec 64) : BitVec n :=
  w ^^^ (((w.extractLsb' off 64) ^^^ x).setWidth n <<< off)

theorem extract_setW64 {n : Nat} (w : BitVec n) (off o : Nat) (x : BitVec 64) (hoff : off + 64 ≤ n)
    (ho : o + 64 ≤ n) (hdis : o = off ∨ o + 64 ≤ off ∨ off + 64 ≤ o) :
    (setW64 w off x).extractLsb' o 64 = if o = off then x else w.extractLsb' o 64 := by
  unfold setW64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split
  · subst o
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have h1 : off + i < n := by omega
    simp only [h1, show ¬ (off + i < off) by omega, show off + i - off = i by omega, hi, show i < n by omega,
      decide_true, Bool.true_and]
    cases w.getLsbD (off + i) <;> cases x.getLsbD i <;> simp
  · rename_i hne
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have h1 : o + i < n := by omega
    by_cases hlt : o + i < off
    · simp [h1, hlt]
    · have h2 : ¬ (o + i - off < 64) := by omega
      simp [h1, hlt, h2]
      rw [BitVec.getLsbD_of_ge x (o + i - off) (by omega)]
      simp

theorem extract128_of_halves {n : Nat} (v : BitVec n) (d : BitVec 128) (b : Nat)
    (h0 : v.extractLsb' b 64 = d.extractLsb' 0 64) (h1 : v.extractLsb' (b + 64) 64 = d.extractLsb' 64 64) :
    v.extractLsb' b 128 = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hl : i < 64
  · have := congrArg (fun x => x.getLsbD i) h0
    simp only [BitVec.getLsbD_extractLsb', hl, decide_true, Bool.true_and, Nat.zero_add] at this
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    exact this
  · have := congrArg (fun x => x.getLsbD (i - 64)) h1
    simp only [BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, decide_true, Bool.true_and] at this
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [show b + i = b + 64 + (i - 64) by omega, this, show 64 + (i - 64) = i by omega]

theorem extract128_eq {n : Nat} (v w : BitVec n) (b : Nat)
    (h0 : v.extractLsb' b 64 = w.extractLsb' b 64) (h1 : v.extractLsb' (b + 64) 64 = w.extractLsb' (b + 64) 64) :
    v.extractLsb' b 128 = w.extractLsb' b 128 := by
  apply extract128_of_halves
  · rw [h0]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 128 by omega]
  · rw [h1]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show 64 + i < 128 by omega, Nat.add_assoc]

def setWords {n : Nat} (w : BitVec n) (vals : Nat → BitVec 64) : List Nat → BitVec n
  | [] => w
  | o :: os => setW64 (setWords w vals os) o (vals o)

theorem extract_setWords {n : Nat} (w : BitVec n) (vals : Nat → BitVec 64) (os : List Nat) (p : Nat)
    (hos : ∀ o ∈ os, o % 64 = 0 ∧ o + 64 ≤ n) (hp : p % 64 = 0) (hpn : p + 64 ≤ n) :
    (setWords w vals os).extractLsb' p 64 = if p ∈ os then vals p else w.extractLsb' p 64 := by
  induction os with
  | nil => simp [setWords]
  | cons o os ih =>
    have ho := hos o (by simp)
    simp only [setWords]
    rw [extract_setW64 _ _ _ _ ho.2 hpn (by omega)]
    by_cases h : p = o
    · subst h; simp
    · rw [if_neg h, ih (fun o' h' => hos o' (List.mem_cons_of_mem _ h'))]
      simp [h]

/-- Hand-off words of a region: leaf header and pad (`656..688`), level-5 header and Z slot (`800..832`). -/
def handSlots : List Nat := [656, 664, 672, 680, 800, 808, 816, 824]
def isHand (o : Nat) : Prop := (656 ≤ o ∧ o < 688) ∨ (800 ≤ o ∧ o < 832)
instance (o : Nat) : Decidable (isHand o) := by unfold isHand; infer_instance
theorem mem_handSlots {o : Nat} (h8 : o % 8 = 0) : o ∈ handSlots ↔ isHand o := by
  unfold handSlots isHand
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega
def handBits (n : Nat) : List Nat := handSlots.map fun o => 8 * (regionOffset n + o)
/-- The witness seen by coordinate `n` at state `u`: region `n`'s hand-off words read from memory. -/
def viewW (w : WBytes) (n : Nat) (u : MachineState) : WBytes :=
  setWords w (fun b => u.getMem (BitVec.ofNat 64 (0x10A0 + b / 8))) (handBits n)

theorem regionOffset_mod (n : Nat) : regionOffset n % 8 = 0 := by unfold regionOffset; omega
theorem regionOffset_le (n : Nat) : regionOffset n ≤ 6864 := by unfold regionOffset; omega

/-- A 64-bit witness word of the view: memory on region `n`'s hand-off words, the witness elsewhere. -/
theorem view_word (w : WBytes) (n : Nat) (u : MachineState) (p : Nat) (hp : p % 8 = 0) (hpn : p + 8 ≤ 22012) :
    (viewW w n u).extractLsb' (8 * p) 64 =
      if regionOffset n ≤ p ∧ isHand (p - regionOffset n) then u.getMem (BitVec.ofNat 64 (0x10A0 + p))
      else w.extractLsb' (8 * p) 64 := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  unfold viewW
  rw [extract_setWords _ _ _ _ ?_ (by omega) (by omega)]
  · have hmem : 8 * p ∈ handBits n ↔ regionOffset n ≤ p ∧ isHand (p - regionOffset n) := by
      unfold handBits
      simp only [List.mem_map]
      constructor
      · rintro ⟨o, ho, he⟩
        have h8 : o % 8 = 0 := by unfold handSlots at ho; simp at ho; omega
        have hh := (mem_handSlots h8).mp ho
        refine ⟨by omega, ?_⟩
        rw [show p - regionOffset n = o by omega]; exact hh
      · rintro ⟨hle, hh⟩
        refine ⟨p - regionOffset n, (mem_handSlots (by omega)).mpr hh, by omega⟩
    by_cases h : regionOffset n ≤ p ∧ isHand (p - regionOffset n)
    · rw [if_pos (hmem.mpr h), if_pos h, show 8 * p / 8 = p by omega]
    · rw [if_neg (fun h' => h (hmem.mp h')), if_neg h]
  · intro o ho
    unfold handBits handSlots at ho
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    omega

/-- Outside region `n`'s hand-off words the view is the witness. -/
theorem view_dig (w : WBytes) (n : Nat) (u : MachineState) (off : Nat) (h8 : off % 8 = 0)
    (hb : off + 16 ≤ 22012)
    (h0 : ¬ (regionOffset n ≤ off ∧ isHand (off - regionOffset n)))
    (h1 : ¬ (regionOffset n ≤ off + 8 ∧ isHand (off + 8 - regionOffset n))) :
    wdig (viewW w n u) off = wdig w off := by
  unfold wdig ClaudeWCT.W9.T3M.wdig
  apply extract128_eq
  · rw [view_word w n u off h8 (by omega), if_neg h0]
  · rw [show 8 * off + 64 = 8 * (off + 8) by omega, view_word w n u (off + 8) (by omega) (by omega), if_neg h1]

/-- On a hand-off slot pair the view holds the memory digest. -/
theorem view_dig_hand (w : WBytes) (n : Nat) (u : MachineState) (o : Nat) (ho : o = 672 ∨ o = 816) (hn : n ≤ 8)
    (d : Digest) (hd : DigAt u (0x10A0 + regionOffset n + o) d) :
    wdig (viewW w n u) (regionOffset n + o) = d := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  unfold wdig ClaudeWCT.W9.T3M.wdig
  apply extract128_of_halves
  · rw [view_word w n u _ (by omega) (by omega), if_pos ⟨by omega, by unfold isHand; omega⟩]
    rw [← hd.1, Nat.add_assoc]
  · rw [show 8 * (regionOffset n + o) + 64 = 8 * (regionOffset n + o + 8) by omega,
      view_word w n u _ (by omega) (by omega), if_pos ⟨by omega, by unfold isHand; omega⟩]
    rw [← hd.2]
    congr 2
    omega

theorem child_low_bounds : ∀ j : Fin 128, ∀ l : Fin 5,
    sibOff j.val l.val + 16 ≤ 352 ∧ padOff j.val l.val + 16 ≤ 352 ∧ blkOff j.val l.val + 32 ≤ 352 ∧
    sibOff j.val l.val % 8 = 0 ∧ padOff j.val l.val % 8 = 0 ∧ blkOff j.val l.val % 8 = 0 := by
  decide +kernel

theorem view_dig_low (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8) (c : Nat) (hc8 : c % 8 = 0)
    (hc : c + 16 ≤ 656 ∨ (688 ≤ c ∧ c + 16 ≤ 800) ∨ (832 ≤ c ∧ c + 16 ≤ 848)) :
    wdig (viewW w n u) (regionOffset n + c) = wdig w (regionOffset n + c) := by
  have hr := regionOffset_mod n
  have hrl : regionOffset n ≤ 6864 := regionOffset_le n
  apply view_dig w n u _ (by omega) (by omega)
  · intro h; unfold isHand at h; omega
  · intro h; unfold isHand at h; omega

theorem sibling_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8) (j : Fin 128) (l : Nat) :
    sibling (viewW w n u) n j.val l = sibling w n j.val l := by
  unfold sibling
  by_cases hl : l < 5
  · have hb := child_low_bounds j ⟨l, hl⟩
    simp only [Fin.val_mk] at hb
    exact view_dig_low w n u hn _ hb.2.2.2.1 (Or.inl (by omega))
  · have hs : sibOff j.val l = 784 ∨ sibOff j.val l = 832 := by
      unfold sibOff blkOff; rw [if_neg hl]; omega
    rcases hs with hs | hs <;> rw [hs]
    · exact view_dig_low w n u hn _ (by decide) (Or.inr (Or.inl ⟨by decide, by decide⟩))
    · exact view_dig_low w n u hn _ (by decide) (Or.inr (Or.inr ⟨by decide, by decide⟩))

theorem nodePad_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8) (j : Fin 128) (l : Nat) (hl : l < 5) :
    nodePad (viewW w n u) n j.val l = nodePad w n j.val l := by
  have hb := child_low_bounds j ⟨l, hl⟩
  simp only [Fin.val_mk] at hb
  exact view_dig_low w n u hn _ hb.2.2.2.2.1 (Or.inl (by omega))

theorem nodeHPad_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8) (j : Fin 128) (l : Nat) :
    nodeHPad (viewW w n u) n j.val l = nodeHPad w n j.val l := by
  unfold nodeHPad
  by_cases hl : l < 4 ∧ j.val / 2 ^ l % 2 = 1
  · rw [if_pos hl, if_pos hl]
    have hb := child_low_bounds j ⟨l, by omega⟩
    simp only [Fin.val_mk] at hb
    unfold nodeTw
    rw [show regionOffset n + blkOff j.val l + 16 = regionOffset n + (blkOff j.val l + 16) by omega,
      view_dig_low w n u hn _ (by omega) (Or.inl (by omega))]
  · rw [if_neg hl, if_neg hl]

theorem leafPad_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8) (d : Digest)
    (hd : DigAt u (0x10A0 + regionOffset n + 672) d) : leafPad (viewW w n u) n = d :=
  view_dig_hand w n u 672 (Or.inl rfl) hn d hd

theorem nodePad5_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8) (j : Fin 128) (d : Digest)
    (hd : DigAt u (0x10A0 + regionOffset n + 816) d) : nodePad (viewW w n u) n j.val 5 = d := by
  unfold nodePad padOff blkOff
  rw [if_neg (by decide), show regionOffset n + (784 + 32) = regionOffset n + 816 by omega]
  exact view_dig_hand w n u 816 (Or.inr rfl) hn d hd

/-- C52+Z: the leaf header high word (and chain 0's header high word) is the hand-off window word `+664`. -/
theorem leafHigh_view (w : WBytes) (n : Nat) (u : MachineState) :
    leafHigh (viewW w n u) n = u.getMem (BitVec.ofNat 64 (0x10A0 + regionOffset n + 664)) := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  unfold leafHigh
  rw [view_word w n u _ (by omega) (by omega), if_pos ⟨by omega, by unfold isHand; omega⟩, Nat.add_assoc]

/-- The nested child of coordinate `n` read through the view is the tree with the hand-off pads. -/
theorem childProgram_view (w : WBytes) (index : Nat) (k : Fin 9) (u : MachineState) (j : Fin 128)
    (ends : List Digest) (hp : HeaderPad) (padL padZ : Digest)
    (hH : u.getMem (BitVec.ofNat 64 (0x10A0 + regionOffset k.val + 664)) = hp)
    (hL : DigAt u (0x10A0 + regionOffset k.val + 672) padL) (hZ : DigAt u (0x10A0 + regionOffset k.val + 816) padZ) :
    childProgram (viewW w k.val u) index k j ends = childN w index k j ends hp padL padZ := by
  have hn : k.val ≤ 8 := by omega
  unfold childProgram childN
  rw [leafHigh_view w k.val u, hH, leafPad_view w k.val u hn padL hL, nodePad5_view w k.val u hn j padZ hZ]
  simp only [sibling_view w k.val u hn j, nodeHPad_view w k.val u hn j,
    show List.range 5 = [0, 1, 2, 3, 4] from rfl, List.foldlM_cons, List.foldlM_nil,
    nodePad_view w k.val u hn j 0 (by decide), nodePad_view w k.val u hn j 1 (by decide),
    nodePad_view w k.val u hn j 2 (by decide), nodePad_view w k.val u hn j 3 (by decide),
    nodePad_view w k.val u hn j 4 (by decide)]

/-- Witness stack: every FTS chain block but chain 0's (C52: the leaf block at 640) lies in `[320, 656)` of its
region. -/
theorem chainOff_bound (t : Nat) (h0 : t ≠ 0) (ht : t < 6) :
    320 ≤ ClaudeWCT.W9.T3M.wctChainOff t ∧ ClaudeWCT.W9.T3M.wctChainOff t + 64 ≤ 656 ∧
      ClaudeWCT.W9.T3M.wctChainOff t % 8 = 0 := by
  unfold ClaudeWCT.W9.T3M.wctChainOff
  split_ifs <;> omega
theorem chainPadA_zero_off (coord : Nat) :
    chainOffset coord 0 + ClaudeWCT.W9.T3M.wctPad0Off 0 = regionOffset coord + 672 := by
  have h1 : ClaudeWCT.W9.T3M.wctPad0Off 0 = 32 := rfl
  have h2 : ClaudeWCT.W9.T3M.wctChainOff 0 = 640 := rfl
  unfold chainOffset
  omega
theorem chainField_bound (t : Nat) :
    ClaudeWCT.W9.T3M.wctPad0Off t + 16 ≤ 64 ∧ ClaudeWCT.W9.T3M.wctPad0Off t % 8 = 0 ∧
    ClaudeWCT.W9.T3M.wctPad1Off t + 16 ≤ 64 ∧ ClaudeWCT.W9.T3M.wctPad1Off t % 8 = 0 ∧
    ClaudeWCT.W9.T3M.wctValueOff t + 16 ≤ 64 ∧ ClaudeWCT.W9.T3M.wctValueOff t % 8 = 0 := by
  unfold ClaudeWCT.W9.T3M.wctPad0Off ClaudeWCT.W9.T3M.wctPad1Off ClaudeWCT.W9.T3M.wctValueOff
  split_ifs <;> decide

/-- C52: chains 1..5 do not read the hand-off words; chain 0 reads the header-high word `+664` and the leaf pad
`P` (`+672`), which the view takes from memory. -/
theorem chainProgram_view (w : WBytes) (index : Nat) (k : Fin 9) (u : MachineState) (j : Fin 128)
    (rank : Fin 666) (padL : Digest) (hp : HeaderPad)
    (hL : DigAt u (0x10A0 + regionOffset k.val + 672) padL)
    (hH : u.getMem (BitVec.ofNat 64 (0x10A0 + regionOffset k.val + 664)) = hp) :
    chainProgram (viewW w k.val u) index k j rank = chainProgramP w index k j rank padL hp := by
  have hn : k.val ≤ 8 := by omega
  have hrun : ∀ t, t ≠ 0 → t < 6 → chainRun (viewW w k.val u) index k j rank t = chainRun w index k j rank t := by
    intro t h0 ht
    have hb := chainOff_bound t h0 ht
    have hf := chainField_bound t
    have hA : chainPadA (viewW w k.val u) k.val t = chainPadA w k.val t := by
      unfold chainPadA chainOffset
      rw [Nat.add_assoc]
      exact view_dig_low w k.val u hn _ (by omega) (Or.inl (by omega))
    have hC : chainPadC (viewW w k.val u) k.val t = chainPadC w k.val t := by
      unfold chainPadC chainOffset
      rw [Nat.add_assoc]
      exact view_dig_low w k.val u hn _ (by omega) (Or.inl (by omega))
    have hB : chainPadB (viewW w k.val u) k.val t = chainPadB w k.val t := by
      unfold chainPadB chainOffset
      have hr := regionOffset_mod k.val
      have hrl := regionOffset_le k.val
      rw [view_word w k.val u _ (by omega) (by omega), if_neg (by unfold isHand; omega)]
    have hR : ∀ d, reveal (viewW w k.val u) k.val t d = reveal w k.val t d := by
      intro d
      unfold reveal
      split
      · unfold leafSlot
        rw [if_neg h0]
        exact view_dig_low w k.val u hn _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · unfold chainOffset
        rw [Nat.add_assoc]
        exact view_dig_low w k.val u hn _ (by omega) (Or.inl (by omega))
    unfold chainRun
    simp only [hA, hB, hC, hR]
  have hA0 : chainPadA (viewW w k.val u) k.val 0 = padL := by
    unfold chainPadA
    rw [chainPadA_zero_off]
    exact view_dig_hand w k.val u 672 (Or.inl rfl) hn padL hL
  have hB0 : chainPadB (viewW w k.val u) k.val 0 = hp := by
    rw [chainPadB_zero, leafHigh_view, hH]
  have hR0 : ∀ d, reveal (viewW w k.val u) k.val 0 d = reveal w k.val 0 d := by
    intro d
    unfold reveal
    split
    · unfold leafSlot
      rw [if_pos rfl]
      exact view_dig_low w k.val u hn _ (by decide) (Or.inl (by decide))
    · unfold chainOffset
      rw [show ClaudeWCT.W9.T3M.wctChainOff 0 = 640 from rfl, show ClaudeWCT.W9.T3M.wctValueOff 0 = 0 from rfl,
        Nat.add_assoc]
      exact view_dig_low w k.val u hn _ (by decide) (Or.inl (by decide))
  unfold chainProgram chainProgramP
  rw [hA0, hB0]
  rw [ClaudeWCT.WCT9.mapM_congr_mem _ _ _ (fun t ht => by
    have h := (ClaudeWCT.WCT9.mem_chainOrder _ t).mp ht
    exact hrun t (by omega) (by omega))]
  simp only [hR0]

end W9Machine.V3

/-! Incoming pair slots for shared coordinates. Both128-bit outputs may leave
junk in their preceding headers, so the witness view includes those headers. -/
namespace W9Machine.SharedV3
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64 SigGolfCandidate.Legacy.Riscv
open SigGolfCandidate.T3 (Digest M shortHash)
open W9Machine.V3 (setWords extract_setWords extract128_eq extract128_of_halves regionOffset
  chainProgram chainPadA chainPadB chainPadC chainOffset reveal leafSlot chainOff_bound chainField_bound)
def handSlots : List Nat := [144, 152, 160, 168, 656, 664, 672, 680]
def isHand (o : Nat) : Prop := (144 ≤ o ∧ o < 176) ∨ (656 ≤ o ∧ o < 688)
instance (o : Nat) : Decidable (isHand o) := by unfold isHand; infer_instance
theorem mem_handSlots {o : Nat} (h8 : o % 8 = 0) : o ∈ handSlots ↔ isHand o := by
  unfold handSlots isHand
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega
def handBits (n : Nat) : List Nat := handSlots.map fun o => 8 * (regionOffset n + o)
/-- The witness seen by coordinate `n` at state `u`: region `n`'s hand-off words read from memory. -/
def viewW (w : WBytes) (n : Nat) (u : MachineState) : WBytes :=
  setWords w (fun b => u.getMem (BitVec.ofNat 64 (0x10A0 + b / 8))) (handBits n)

theorem regionOffset_mod (n : Nat) : regionOffset n % 8 = 0 := by unfold regionOffset; omega
theorem regionOffset_le (n : Nat) : regionOffset n ≤ 6864 := by unfold regionOffset; omega

/-- A 64-bit witness word of the view: memory on region `n`'s hand-off words, the witness elsewhere. -/
theorem view_word (w : WBytes) (n : Nat) (u : MachineState) (p : Nat) (hp : p % 8 = 0) (hpn : p + 8 ≤ 22012) :
    (viewW w n u).extractLsb' (8 * p) 64 =
      if regionOffset n ≤ p ∧ isHand (p - regionOffset n) then u.getMem (BitVec.ofNat 64 (0x10A0 + p))
      else w.extractLsb' (8 * p) 64 := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  unfold viewW
  rw [extract_setWords _ _ _ _ ?_ (by omega) (by omega)]
  · have hmem : 8 * p ∈ handBits n ↔ regionOffset n ≤ p ∧ isHand (p - regionOffset n) := by
      unfold handBits
      simp only [List.mem_map]
      constructor
      · rintro ⟨o, ho, he⟩
        have h8 : o % 8 = 0 := by unfold handSlots at ho; simp at ho; omega
        have hh := (mem_handSlots h8).mp ho
        refine ⟨by omega, ?_⟩
        rw [show p - regionOffset n = o by omega]; exact hh
      · rintro ⟨hle, hh⟩
        refine ⟨p - regionOffset n, (mem_handSlots (by omega)).mpr hh, by omega⟩
    by_cases h : regionOffset n ≤ p ∧ isHand (p - regionOffset n)
    · rw [if_pos (hmem.mpr h), if_pos h, show 8 * p / 8 = p by omega]
    · rw [if_neg (fun h' => h (hmem.mp h')), if_neg h]
  · intro o ho
    unfold handBits handSlots at ho
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    omega

/-- Outside region `n`'s hand-off words the view is the witness. -/
theorem view_dig (w : WBytes) (n : Nat) (u : MachineState) (off : Nat) (h8 : off % 8 = 0)
    (hb : off + 16 ≤ 22012)
    (h0 : ¬ (regionOffset n ≤ off ∧ isHand (off - regionOffset n)))
    (h1 : ¬ (regionOffset n ≤ off + 8 ∧ isHand (off + 8 - regionOffset n))) :
    wdig (viewW w n u) off = wdig w off := by
  unfold wdig ClaudeWCT.W9.T3M.wdig
  apply extract128_eq
  · rw [view_word w n u off h8 (by omega), if_neg h0]
  · rw [show 8 * off + 64 = 8 * (off + 8) by omega, view_word w n u (off + 8) (by omega) (by omega), if_neg h1]

/-- On a hand-off slot pair the view holds the memory digest. -/
theorem view_dig_hand (w : WBytes) (n : Nat) (u : MachineState) (o : Nat) (ho : o = 672 ∨ o = 160) (hn : n ≤ 8)
    (d : Digest) (hd : DigAt u (0x10A0 + regionOffset n + o) d) :
    wdig (viewW w n u) (regionOffset n + o) = d := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  unfold wdig ClaudeWCT.W9.T3M.wdig
  apply extract128_of_halves
  · rw [view_word w n u _ (by omega) (by omega), if_pos ⟨by omega, by unfold isHand; omega⟩]
    rw [← hd.1, Nat.add_assoc]
  · rw [show 8 * (regionOffset n + o) + 64 = 8 * (regionOffset n + o + 8) by omega,
      view_word w n u _ (by omega) (by omega), if_pos ⟨by omega, by unfold isHand; omega⟩]
    rw [← hd.2]
    congr 2
    omega


def SafeRead (c : Nat) : Prop := c % 8 = 0 ∧
  (c + 16 ≤ 144 ∨ (176 ≤ c ∧ c + 16 ≤ 656) ∨ (688 ≤ c ∧ c + 16 ≤ 848))
instance (c : Nat) : Decidable (SafeRead c) := by unfold SafeRead; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem child_reads : ∀ j : Fin 128, ∀ l : Fin 6,
    SafeRead (sibOff j.val l.val) ∧
    (l.val ≠ 4 → SafeRead (blkOff j.val l.val + 32)) ∧
    (l.val < 4 → SafeRead (blkOff j.val l.val + 16)) := by
  intro j
  fin_cases j <;> decide +kernel

theorem view_dig_safe (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (c : Nat) (hc : SafeRead c) :
    wdig (viewW w n u) (regionOffset n + c) = wdig w (regionOffset n + c) := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  rcases hc with ⟨hc8, hc⟩
  apply view_dig w n u _ (by omega) (by omega)
  · intro h; unfold isHand at h; omega
  · intro h; unfold isHand at h; omega

theorem sibling_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (l : Nat) (hl : l < 6) :
    sibling (viewW w n u) n j.val l = sibling w n j.val l := by
  exact view_dig_safe w n u hn _ (child_reads j ⟨l, hl⟩).1

theorem nodePad_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (l : Nat) (hl : l < 6) (hne : l ≠ 4) :
    nodePad (viewW w n u) n j.val l = nodePad w n j.val l := by
  have h := view_dig_safe w n u hn _ ((child_reads j ⟨l, hl⟩).2.1 hne)
  simpa only [nodePad, Nat.add_assoc] using h

theorem nodeHPad_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (l : Nat) :
    nodeHPad (viewW w n u) n j.val l = nodeHPad w n j.val l := by
  unfold nodeHPad
  by_cases h : l < 4
  · rw [if_pos h, if_pos h]
    have hd := view_dig_safe w n u hn _ ((child_reads j ⟨l, by omega⟩).2.2 h)
    have he : nodeTw (viewW w n u) n j.val l = nodeTw w n j.val l := by
      simpa only [nodeTw, Nat.add_assoc] using hd
    rw [he]
  · rw [if_neg h, if_neg h]

theorem leafPad_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8) (d : Digest)
    (hd : DigAt u (0x10A0 + regionOffset n + 672) d) : leafPad (viewW w n u) n = d :=
  view_dig_hand w n u 672 (Or.inl rfl) hn d hd

theorem nodePad4_view (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (d : Digest) (hd : DigAt u (0x10A0 + regionOffset n + 160) d) :
    nodePad (viewW w n u) n j.val 4 = d := by
  rw [pad4 _ _ _ j.isLt]
  exact view_dig_hand w n u 160 (Or.inr rfl) hn d hd

theorem childInput_view (w : WBytes) (index n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (padR value : Digest) (l : Nat) (hl : l < 6) :
    childInput (viewW w n u) index n j.val padR value l =
      childInput w index n j.val padR value l := by
  unfold childInput
  rw [sibling_view w n u hn j l hl, nodeHPad_view w n u hn j l]
  by_cases h : l = 4
  · simp only [h, ↓reduceIte]
  · rw [if_neg h, if_neg h, nodePad_view w n u hn j l hl h]

/-- C52+Z: the leaf header high word (and chain 0's header high word) is the hand-off window word `+664`. -/
theorem leafHigh_view (w : WBytes) (n : Nat) (u : MachineState) :
    V3.leafHigh (viewW w n u) n = u.getMem (BitVec.ofNat 64 (0x10A0 + regionOffset n + 664)) := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  unfold V3.leafHigh
  rw [view_word w n u _ (by omega) (by omega), if_pos ⟨by omega, by unfold isHand; omega⟩, Nat.add_assoc]

theorem childProgram_view (w : WBytes) (index : Nat) (k : Fin 9) (u : MachineState)
    (raw : Fin 128) (ends : List Digest) (hp : V3.HeaderPad) (padL padR : Digest)
    (hH : u.getMem (BitVec.ofNat 64 (0x10A0 + regionOffset k.val + 664)) = hp)
    (hL : DigAt u (0x10A0 + regionOffset k.val + 672) padL)
    (hR : DigAt u (0x10A0 + regionOffset k.val + 160) padR) :
    childProgram (viewW w k.val u) index k raw ends = childN w index k raw ends hp padL padR := by
  have hn : k.val ≤ 8 := by omega
  let j : Fin 128 := ⟨physical k.val raw.val, physical_lt _ _ raw.isLt⟩
  unfold childProgram
  rw [leafHigh_view w k.val u, hH, leafPad_view w k.val u hn padL hL, nodePad4_view w k.val u hn j padR hR]
  have hi (l : Nat) (hl : l < 6) (value : Digest) :
      childInput (viewW w k.val u) index k.val (physical k.val raw.val) padR value l =
        childInput w index k.val (physical k.val raw.val) padR value l :=
    childInput_view w index k.val u hn j padR value l hl
  unfold childN
  rcases lastLevel_cases k.val with hh | hh
  all_goals simp only [hh, show List.range 4 = [0,1,2,3] from rfl,
    show List.range 5 = [0,1,2,3,4] from rfl, List.foldlM_cons, List.foldlM_nil,
    hi 0 (by decide), hi 1 (by decide), hi 2 (by decide), hi 3 (by decide),
    hi 4 (by decide), hi 5 (by decide)]

/-- C52: chains 1..5 do not read the hand-off words; chain 0 reads the header-high word `+664` and the leaf pad
`P` (`+672`), which the view takes from memory. -/
theorem chainProgram_view (w : WBytes) (index : Nat) (k : Fin 9) (u : MachineState) (j : Fin 128)
    (rank : Fin 666) (padL : Digest) (hp : V3.HeaderPad)
    (hL : DigAt u (0x10A0 + regionOffset k.val + 672) padL)
    (hH : u.getMem (BitVec.ofNat 64 (0x10A0 + regionOffset k.val + 664)) = hp) :
    chainProgram (viewW w k.val u) index k j rank = V3.chainProgramP w index k j rank padL hp := by
  have hn : k.val ≤ 8 := by omega
  have hrun : ∀ t, t ≠ 0 → t < 6 →
      V3.chainRun (viewW w k.val u) index k j rank t = V3.chainRun w index k j rank t := by
    intro t h0 ht
    have hb := chainOff_bound t h0 ht
    have hf := chainField_bound t
    have hA : chainPadA (viewW w k.val u) k.val t = chainPadA w k.val t := by
      unfold chainPadA chainOffset
      rw [Nat.add_assoc]
      exact view_dig_safe w k.val u hn _ (by unfold SafeRead; omega)
    have hC : chainPadC (viewW w k.val u) k.val t = chainPadC w k.val t := by
      unfold chainPadC chainOffset
      rw [Nat.add_assoc]
      exact view_dig_safe w k.val u hn _ (by unfold SafeRead; omega)
    have hB : chainPadB (viewW w k.val u) k.val t = chainPadB w k.val t := by
      unfold chainPadB chainOffset
      have hr := regionOffset_mod k.val
      have hrl := regionOffset_le k.val
      rw [view_word w k.val u _ (by omega) (by omega), if_neg (by unfold isHand; omega)]
    have hR : ∀ d, reveal (viewW w k.val u) k.val t d = reveal w k.val t d := by
      intro d
      unfold reveal
      split
      · unfold leafSlot
        rw [if_neg h0]
        exact view_dig_safe w k.val u hn _ (by unfold SafeRead; omega)
      · unfold chainOffset
        rw [Nat.add_assoc]
        exact view_dig_safe w k.val u hn _ (by unfold SafeRead; omega)
    unfold V3.chainRun
    simp only [hA, hB, hC, hR]
  have hA0 : chainPadA (viewW w k.val u) k.val 0 = padL := by
    unfold chainPadA
    rw [V3.chainPadA_zero_off]
    exact view_dig_hand w k.val u 672 (Or.inl rfl) hn padL hL
  have hB0 : chainPadB (viewW w k.val u) k.val 0 = hp := by
    rw [V3.chainPadB_zero, leafHigh_view, hH]
  have hR0 : ∀ d, reveal (viewW w k.val u) k.val 0 d = reveal w k.val 0 d := by
    intro d
    unfold reveal
    split
    · unfold leafSlot
      rw [if_pos rfl]
      exact view_dig_safe w k.val u hn _ (by decide)
    · unfold chainOffset
      rw [show ClaudeWCT.W9.T3M.wctChainOff 0 = 640 from rfl, show ClaudeWCT.W9.T3M.wctValueOff 0 = 0 from rfl,
        Nat.add_assoc]
      exact view_dig_safe w k.val u hn _ (by decide)
  unfold chainProgram V3.chainProgramP
  rw [hA0, hB0]
  rw [ClaudeWCT.WCT9.mapM_congr_mem _ _ _ (fun t ht => by
    have h := (ClaudeWCT.WCT9.mem_chainOrder _ t).mp ht
    exact hrun t (by omega) (by omega))]
  simp only [hR0]


end W9Machine.SharedV3

namespace W9Machine.SharedV3
/-! Pairing stage 1 (pair1-expand, shared-file change): view lemmas for an arbitrary witness base `B` (verify: `0x10A0`;
expand's FTS initial phase: `0x520`). The unsuffixed declarations above are unchanged; `viewWB 0x10A0 = viewW`. -/
variable (B : Nat)
open SigGolfCandidate.T3M SigGolfCandidate.Rv RiscvZkvm.Rv64 SigGolfCandidate.Legacy.Riscv
open SigGolfCandidate.T3 (Digest M shortHash)
open W9Machine.V3 (setWords extract_setWords extract128_eq extract128_of_halves regionOffset
  chainProgram chainPadA chainPadB chainPadC chainOffset reveal leafSlot chainOff_bound chainField_bound)
/-- The witness seen by coordinate `n` at state `u`: region `n`'s hand-off words read from memory. -/
def viewWB (w : WBytes) (n : Nat) (u : MachineState) : WBytes :=
  setWords w (fun b => u.getMem (BitVec.ofNat 64 (B + b / 8))) (handBits n)

/-- A 64-bit witness word of the view: memory on region `n`'s hand-off words, the witness elsewhere. -/
theorem view_wordB (w : WBytes) (n : Nat) (u : MachineState) (p : Nat) (hp : p % 8 = 0) (hpn : p + 8 ≤ 22012) :
    ((viewWB B) w n u).extractLsb' (8 * p) 64 =
      if regionOffset n ≤ p ∧ isHand (p - regionOffset n) then u.getMem (BitVec.ofNat 64 (B + p))
      else w.extractLsb' (8 * p) 64 := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  unfold viewWB
  rw [extract_setWords _ _ _ _ ?_ (by omega) (by omega)]
  · have hmem : 8 * p ∈ handBits n ↔ regionOffset n ≤ p ∧ isHand (p - regionOffset n) := by
      unfold handBits
      simp only [List.mem_map]
      constructor
      · rintro ⟨o, ho, he⟩
        have h8 : o % 8 = 0 := by unfold handSlots at ho; simp at ho; omega
        have hh := (mem_handSlots h8).mp ho
        refine ⟨by omega, ?_⟩
        rw [show p - regionOffset n = o by omega]; exact hh
      · rintro ⟨hle, hh⟩
        refine ⟨p - regionOffset n, (mem_handSlots (by omega)).mpr hh, by omega⟩
    by_cases h : regionOffset n ≤ p ∧ isHand (p - regionOffset n)
    · rw [if_pos (hmem.mpr h), if_pos h, show 8 * p / 8 = p by omega]
    · rw [if_neg (fun h' => h (hmem.mp h')), if_neg h]
  · intro o ho
    unfold handBits handSlots at ho
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    omega

/-- Outside region `n`'s hand-off words the view is the witness. -/
theorem view_digB (w : WBytes) (n : Nat) (u : MachineState) (off : Nat) (h8 : off % 8 = 0)
    (hb : off + 16 ≤ 22012)
    (h0 : ¬ (regionOffset n ≤ off ∧ isHand (off - regionOffset n)))
    (h1 : ¬ (regionOffset n ≤ off + 8 ∧ isHand (off + 8 - regionOffset n))) :
    wdig ((viewWB B) w n u) off = wdig w off := by
  unfold wdig ClaudeWCT.W9.T3M.wdig
  apply extract128_eq
  · rw [(view_wordB B) w n u off h8 (by omega), if_neg h0]
  · rw [show 8 * off + 64 = 8 * (off + 8) by omega, (view_wordB B) w n u (off + 8) (by omega) (by omega), if_neg h1]

/-- On a hand-off slot pair the view holds the memory digest. -/
theorem view_dig_handB (w : WBytes) (n : Nat) (u : MachineState) (o : Nat) (ho : o = 672 ∨ o = 160) (hn : n ≤ 8)
    (d : Digest) (hd : DigAt u (B + regionOffset n + o) d) :
    wdig ((viewWB B) w n u) (regionOffset n + o) = d := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  unfold wdig ClaudeWCT.W9.T3M.wdig
  apply extract128_of_halves
  · rw [(view_wordB B) w n u _ (by omega) (by omega), if_pos ⟨by omega, by unfold isHand; omega⟩]
    rw [← hd.1, Nat.add_assoc]
  · rw [show 8 * (regionOffset n + o) + 64 = 8 * (regionOffset n + o + 8) by omega,
      (view_wordB B) w n u _ (by omega) (by omega), if_pos ⟨by omega, by unfold isHand; omega⟩]
    rw [← hd.2]
    congr 2
    omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem view_dig_safeB (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (c : Nat) (hc : SafeRead c) :
    wdig ((viewWB B) w n u) (regionOffset n + c) = wdig w (regionOffset n + c) := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  rcases hc with ⟨hc8, hc⟩
  apply (view_digB B) w n u _ (by omega) (by omega)
  · intro h; unfold isHand at h; omega
  · intro h; unfold isHand at h; omega

theorem sibling_viewB (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (l : Nat) (hl : l < 6) :
    sibling ((viewWB B) w n u) n j.val l = sibling w n j.val l := by
  exact (view_dig_safeB B) w n u hn _ (child_reads j ⟨l, hl⟩).1

theorem nodePad_viewB (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (l : Nat) (hl : l < 6) (hne : l ≠ 4) :
    nodePad ((viewWB B) w n u) n j.val l = nodePad w n j.val l := by
  have h := (view_dig_safeB B) w n u hn _ ((child_reads j ⟨l, hl⟩).2.1 hne)
  simpa only [nodePad, Nat.add_assoc] using h

theorem nodeHPad_viewB (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (l : Nat) :
    nodeHPad ((viewWB B) w n u) n j.val l = nodeHPad w n j.val l := by
  unfold nodeHPad
  by_cases h : l < 4
  · rw [if_pos h, if_pos h]
    have hd := (view_dig_safeB B) w n u hn _ ((child_reads j ⟨l, by omega⟩).2.2 h)
    have he : nodeTw ((viewWB B) w n u) n j.val l = nodeTw w n j.val l := by
      simpa only [nodeTw, Nat.add_assoc] using hd
    rw [he]
  · rw [if_neg h, if_neg h]

theorem leafPad_viewB (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8) (d : Digest)
    (hd : DigAt u (B + regionOffset n + 672) d) : leafPad ((viewWB B) w n u) n = d :=
  (view_dig_handB B) w n u 672 (Or.inl rfl) hn d hd

theorem nodePad4_viewB (w : WBytes) (n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (d : Digest) (hd : DigAt u (B + regionOffset n + 160) d) :
    nodePad ((viewWB B) w n u) n j.val 4 = d := by
  rw [pad4 _ _ _ j.isLt]
  exact (view_dig_handB B) w n u 160 (Or.inr rfl) hn d hd

theorem childInput_viewB (w : WBytes) (index n : Nat) (u : MachineState) (hn : n ≤ 8)
    (j : Fin 128) (padR value : Digest) (l : Nat) (hl : l < 6) :
    childInput ((viewWB B) w n u) index n j.val padR value l =
      childInput w index n j.val padR value l := by
  unfold childInput
  rw [(sibling_viewB B) w n u hn j l hl, (nodeHPad_viewB B) w n u hn j l]
  by_cases h : l = 4
  · simp only [h, ↓reduceIte]
  · rw [if_neg h, if_neg h, (nodePad_viewB B) w n u hn j l hl h]

/-- C52+Z: the leaf header high word (and chain 0's header high word) is the hand-off window word `+664`. -/
theorem leafHigh_viewB (w : WBytes) (n : Nat) (u : MachineState) :
    V3.leafHigh ((viewWB B) w n u) n = u.getMem (BitVec.ofNat 64 (B + regionOffset n + 664)) := by
  have hr := regionOffset_mod n
  have hrl := regionOffset_le n
  unfold V3.leafHigh
  rw [(view_wordB B) w n u _ (by omega) (by omega), if_pos ⟨by omega, by unfold isHand; omega⟩, Nat.add_assoc]

theorem childProgram_viewB (w : WBytes) (index : Nat) (k : Fin 9) (u : MachineState)
    (raw : Fin 128) (ends : List Digest) (hp : V3.HeaderPad) (padL padR : Digest)
    (hH : u.getMem (BitVec.ofNat 64 (B + regionOffset k.val + 664)) = hp)
    (hL : DigAt u (B + regionOffset k.val + 672) padL)
    (hR : DigAt u (B + regionOffset k.val + 160) padR) :
    childProgram ((viewWB B) w k.val u) index k raw ends = childN w index k raw ends hp padL padR := by
  have hn : k.val ≤ 8 := by omega
  let j : Fin 128 := ⟨physical k.val raw.val, physical_lt _ _ raw.isLt⟩
  unfold childProgram
  rw [(leafHigh_viewB B) w k.val u, hH, (leafPad_viewB B) w k.val u hn padL hL, (nodePad4_viewB B) w k.val u hn j padR hR]
  have hi (l : Nat) (hl : l < 6) (value : Digest) :
      childInput ((viewWB B) w k.val u) index k.val (physical k.val raw.val) padR value l =
        childInput w index k.val (physical k.val raw.val) padR value l :=
    (childInput_viewB B) w index k.val u hn j padR value l hl
  unfold childN
  rcases lastLevel_cases k.val with hh | hh
  all_goals simp only [hh, show List.range 4 = [0,1,2,3] from rfl,
    show List.range 5 = [0,1,2,3,4] from rfl, List.foldlM_cons, List.foldlM_nil,
    hi 0 (by decide), hi 1 (by decide), hi 2 (by decide), hi 3 (by decide),
    hi 4 (by decide), hi 5 (by decide)]

/-- C52: chains 1..5 do not read the hand-off words; chain 0 reads the header-high word `+664` and the leaf pad
`P` (`+672`), which the view takes from memory. -/
theorem chainProgram_viewB (w : WBytes) (index : Nat) (k : Fin 9) (u : MachineState) (j : Fin 128)
    (rank : Fin 666) (padL : Digest) (hp : V3.HeaderPad)
    (hL : DigAt u (B + regionOffset k.val + 672) padL)
    (hH : u.getMem (BitVec.ofNat 64 (B + regionOffset k.val + 664)) = hp) :
    chainProgram ((viewWB B) w k.val u) index k j rank = V3.chainProgramP w index k j rank padL hp := by
  have hn : k.val ≤ 8 := by omega
  have hrun : ∀ t, t ≠ 0 → t < 6 →
      V3.chainRun ((viewWB B) w k.val u) index k j rank t = V3.chainRun w index k j rank t := by
    intro t h0 ht
    have hb := chainOff_bound t h0 ht
    have hf := chainField_bound t
    have hA : chainPadA ((viewWB B) w k.val u) k.val t = chainPadA w k.val t := by
      unfold chainPadA chainOffset
      rw [Nat.add_assoc]
      exact (view_dig_safeB B) w k.val u hn _ (by unfold SafeRead; omega)
    have hC : chainPadC ((viewWB B) w k.val u) k.val t = chainPadC w k.val t := by
      unfold chainPadC chainOffset
      rw [Nat.add_assoc]
      exact (view_dig_safeB B) w k.val u hn _ (by unfold SafeRead; omega)
    have hB : chainPadB ((viewWB B) w k.val u) k.val t = chainPadB w k.val t := by
      unfold chainPadB chainOffset
      have hr := regionOffset_mod k.val
      have hrl := regionOffset_le k.val
      rw [(view_wordB B) w k.val u _ (by omega) (by omega), if_neg (by unfold isHand; omega)]
    have hR : ∀ d, reveal ((viewWB B) w k.val u) k.val t d = reveal w k.val t d := by
      intro d
      unfold reveal
      split
      · unfold leafSlot
        rw [if_neg h0]
        exact (view_dig_safeB B) w k.val u hn _ (by unfold SafeRead; omega)
      · unfold chainOffset
        rw [Nat.add_assoc]
        exact (view_dig_safeB B) w k.val u hn _ (by unfold SafeRead; omega)
    unfold V3.chainRun
    simp only [hA, hB, hC, hR]
  have hA0 : chainPadA ((viewWB B) w k.val u) k.val 0 = padL := by
    unfold chainPadA
    rw [V3.chainPadA_zero_off]
    exact (view_dig_handB B) w k.val u 672 (Or.inl rfl) hn padL hL
  have hB0 : chainPadB ((viewWB B) w k.val u) k.val 0 = hp := by
    rw [V3.chainPadB_zero, (leafHigh_viewB B), hH]
  have hR0 : ∀ d, reveal ((viewWB B) w k.val u) k.val 0 d = reveal w k.val 0 d := by
    intro d
    unfold reveal
    split
    · unfold leafSlot
      rw [if_pos rfl]
      exact (view_dig_safeB B) w k.val u hn _ (by decide)
    · unfold chainOffset
      rw [show ClaudeWCT.W9.T3M.wctChainOff 0 = 640 from rfl, show ClaudeWCT.W9.T3M.wctValueOff 0 = 0 from rfl,
        Nat.add_assoc]
      exact (view_dig_safeB B) w k.val u hn _ (by decide)
  unfold chainProgram V3.chainProgramP
  rw [hA0, hB0]
  rw [ClaudeWCT.WCT9.mapM_congr_mem _ _ _ (fun t ht => by
    have h := (ClaudeWCT.WCT9.mem_chainOrder _ t).mp ht
    exact hrun t (by omega) (by omega))]
  simp only [hR0]



theorem viewWB_eq (w : WBytes) (n : Nat) (u : MachineState) : viewWB 0x10A0 w n u = viewW w n u := rfl
end W9Machine.SharedV3

end
