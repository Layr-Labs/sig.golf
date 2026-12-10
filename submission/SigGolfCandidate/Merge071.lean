import SigGolfCandidate.Merge069
import SigGolfCandidate.Merge070
set_option debug.skipKernelTC true
set_option linter.all false

-- ==== merged from ClaudeWCT_W9_New_Machine_Expand_PostEnc ====
section

set_option autoImplicit false

namespace ClaudeWCT.W9.Machine.Expand.PostPass
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv SigGolfCandidate.T3M
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ### Table lookups -/
def rowSrc (pairs : List (Nat × Nat)) (q : Nat) : Option Nat :=
  (pairs.reverse.find? (fun e => decide (e.2 = q))).map Prod.fst
def vSrc (A : Nat) : Option Nat := (vTable.reverse.find? (fun e => decide (e.1 = A))).map Prod.snd
def lrowSrc (pairs : List (Nat × Nat)) (q : Nat) : Option Nat :=
  (pairs.reverse.find? (fun e => decide (e.2 = q))).map Prod.fst

theorem rowFun_eq (pairs : List (Nat × Nat)) (M : Nat → Word) (q : Nat) :
    rowFun pairs M (11920 + q) = match rowSrc pairs q with
      | some s => M (0x301000 + s)
      | none => M (11920 + q) := by
  unfold rowFun rowSrc
  have h : (fun e : Nat × Nat => decide (11920 + e.2 = 11920 + q)) = (fun e => decide (e.2 = q)) := by
    funext e; simp
  rw [h]
  cases pairs.reverse.find? (fun e => decide (e.2 = q)) <;> rfl

theorem rowFun_miss (pairs : List (Nat × Nat)) (M : Nat → Word) (A : Nat) (h : ∀ e ∈ pairs, 11920 + e.2 ≠ A) :
    rowFun pairs M A = M A := by
  unfold rowFun
  rw [List.find?_eq_none.mpr (fun e he => by simpa using h e (List.mem_reverse.mp he))]

theorem lrowFun_eq (src dst : Nat) (pairs : List (Nat × Nat)) (M : Nat → Word) (q : Nat) :
    lrowFun src dst pairs M (dst + q) = match lrowSrc pairs q with
      | some s => M (src + s)
      | none => M (dst + q) := by
  unfold lrowFun lrowSrc
  have h : (fun e : Nat × Nat => decide (dst + e.2 = dst + q)) = (fun e => decide (e.2 = q)) := by
    funext e; simp
  rw [h]
  cases pairs.reverse.find? (fun e => decide (e.2 = q)) <;> rfl

theorem vFun_eq (M : Nat → Word) (A : Nat) :
    vFun M A = match vSrc A with
      | some s => M (0x300000 + s)
      | none => M A := by
  unfold vFun vSrc
  cases vTable.reverse.find? (fun e => decide (e.1 = A)) <;> rfl

theorem vTable_dst : ∀ e ∈ vTable, (4128 ≤ e.1 ∧ e.1 < 4176) ∨ (12704 ≤ e.1 ∧ e.1 < 15368) := by decide

theorem vSrc_miss (A : Nat) (h : A < 4128 ∨ (4176 ≤ A ∧ A < 12704) ∨ 15368 ≤ A) : vSrc A = none := by
  unfold vSrc
  rw [List.find?_eq_none.mpr (fun e he => by
    have := vTable_dst e (List.mem_reverse.mp he)
    simp only [decide_eq_true_eq]; omega)]
  rfl

theorem vFun_miss (M : Nat → Word) (A : Nat) (h : A < 4128 ∨ (4176 ≤ A ∧ A < 12704) ∨ 15368 ≤ A) : vFun M A = M A := by
  rw [vFun_eq, vSrc_miss A h]

def vExp (m t : Nat) : Option Nat :=
  if 2 ≤ t ∧ t < 4 then some (64 * (53 - 2 * (24 - m)) + 48 + 8 * (t - 2))
  else if 11 ≤ t then some (64 * (53 - (2 * (24 - m) + 1)) + 48 + 8 * (t - 11)) else none

theorem vSrc_table : ∀ m < 25, ∀ t < 13, vSrc (12768 + 104 * m + 8 * t) = vExp m t := by decide +kernel
theorem vSrc_table50 : ∀ t < 10, vSrc (12688 + 8 * t) = if 2 ≤ t ∧ t < 4 then some (240 + 8 * (t - 2)) else none := by
  decide +kernel

theorem rowsA_dst : ∀ r < 64, ∀ e ∈ rowsA.getD r [], 384 ≤ e.2 ∧ e.2 < 768 := by decide +kernel
theorem rowsB_dst : ∀ r < 64, ∀ e ∈ rowsB.getD r [], e.2 < 384 := by decide +kernel
theorem rowsL1_dst : ∀ r < 128, ∀ e ∈ rowsL1.getD r [], e.2 < 432 := by decide +kernel
theorem rowsL2_dst : ∀ r < 64, ∀ e ∈ rowsL2.getD r [], e.2 < 384 := by decide +kernel
theorem rowsL3_dst : ∀ r < 64, ∀ e ∈ rowsL3.getD r [], e.2 < 368 := by decide +kernel

theorem rowsA_src : ∀ r < 64, ∀ j < 6, ∀ h < 2,
    rowSrc (rowsA.getD r []) (ClaudeWCT.W9.T3M.topSibA r j + 8 * h) = some (OldW.topSibA r j + 8 * h) := by
  decide +kernel
theorem rowsB_src : ∀ r < 64, ∀ j < 6, ∀ h < 2,
    rowSrc (rowsB.getD r []) (ClaudeWCT.W9.T3M.topSibB r j + 8 * h) = some (OldW.topSibB r j + 8 * h) := by
  decide +kernel
theorem rowsA_none : ∀ r < 64, ∀ q < 96,
    (∀ j < 6, 8 * q + 8 ≤ ClaudeWCT.W9.T3M.topSibA r j ∨ ClaudeWCT.W9.T3M.topSibA r j + 16 ≤ 8 * q) →
      rowSrc (rowsA.getD r []) (8 * q) = none := by
  decide +kernel
theorem rowsB_none : ∀ r < 64, ∀ q < 96,
    (∀ j < 6, 8 * q + 8 ≤ ClaudeWCT.W9.T3M.topSibB r j ∨ ClaudeWCT.W9.T3M.topSibB r j + 16 ≤ 8 * q) →
      rowSrc (rowsB.getD r []) (8 * q) = none := by
  decide +kernel
theorem newA_bound : ∀ r < 64, ∀ j < 6,
    384 ≤ ClaudeWCT.W9.T3M.topSibA r j ∧ ClaudeWCT.W9.T3M.topSibA r j + 16 ≤ 768 ∧
      ClaudeWCT.W9.T3M.topSibA r j % 8 = 0 := by decide
theorem newB_bound : ∀ r < 64, ∀ j < 6,
    ClaudeWCT.W9.T3M.topSibB r j + 16 ≤ 384 ∧ ClaudeWCT.W9.T3M.topSibB r j % 8 = 0 := by decide
theorem oldA_bound : ∀ r < 64, ∀ j < 6, OldW.topSibA r j + 16 ≤ 768 ∧ OldW.topSibA r j % 8 = 0 := by decide
theorem oldB_bound : ∀ r < 64, ∀ j < 6, OldW.topSibB r j + 16 ≤ 768 ∧ OldW.topSibB r j % 8 = 0 := by decide

-- Lower-layer path row lookup checks (L1, L2, L3)
def checkRowNone (rows : List (List (Nat × Nat))) (lay : SigGolfCandidate.T3.Layer) (nLeaf nQ h : Nat) : Bool :=
  (List.range nLeaf).all fun r =>
    (List.range nQ).all fun q =>
      if ((List.range h).all fun j =>
            decide (8 * q + 8 ≤ ClaudeWCT.W9.T3M.lowerSibSlot lay r j) ||
            decide (ClaudeWCT.W9.T3M.lowerSibSlot lay r j + 16 ≤ 8 * q)) &&
          (8 * q != ClaudeWCT.W9.T3M.lowerHiSlot lay r) &&
          (8 * q != ClaudeWCT.W9.T3M.lowerCtrSlot lay r)
      then (lrowSrc (rows.getD r []) (8 * q)).isNone
      else true

theorem of_checkRowNone (rows : List (List (Nat × Nat))) (lay : SigGolfCandidate.T3.Layer) (nLeaf nQ h : Nat)
    (hc : checkRowNone rows lay nLeaf nQ h = true) :
    ∀ r < nLeaf, ∀ q < nQ,
      (∀ j < h, 8 * q + 8 ≤ ClaudeWCT.W9.T3M.lowerSibSlot lay r j ∨
        ClaudeWCT.W9.T3M.lowerSibSlot lay r j + 16 ≤ 8 * q) →
      8 * q ≠ ClaudeWCT.W9.T3M.lowerHiSlot lay r →
      8 * q ≠ ClaudeWCT.W9.T3M.lowerCtrSlot lay r →
      lrowSrc (rows.getD r []) (8 * q) = none := by
  intro r hr q hq hsib hhi hctr
  unfold checkRowNone at hc
  have h1 := (List.all_eq_true.mp hc) r (List.mem_range.mpr hr)
  have h2 := (List.all_eq_true.mp h1) q (List.mem_range.mpr hq)
  have hs : ((List.range h).all fun j =>
      decide (8 * q + 8 ≤ ClaudeWCT.W9.T3M.lowerSibSlot lay r j) ||
      decide (ClaudeWCT.W9.T3M.lowerSibSlot lay r j + 16 ≤ 8 * q)) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact hsib j (List.mem_range.mp hj)
  have hh : (8 * q != ClaudeWCT.W9.T3M.lowerHiSlot lay r) = true := bne_iff_ne.mpr hhi
  have hct : (8 * q != ClaudeWCT.W9.T3M.lowerCtrSlot lay r) = true := bne_iff_ne.mpr hctr
  simpa [hs, hh, hct] using h2

theorem rowsL1_sib : ∀ r < 128, ∀ j < 7, ∀ h < 2,
    lrowSrc (rowsL1.getD r []) (ClaudeWCT.W9.T3M.lowerSibSlot 1 r j + 8 * h) = some (OldW.lowerSibSlot 1 r j + 8 * h) := by
  decide +kernel
theorem rowsL1_hi : ∀ r < 128,
    lrowSrc (rowsL1.getD r []) (ClaudeWCT.W9.T3M.lowerHiSlot 1 r) = some (OldW.lowerHiSlot 1 r) := by
  decide +kernel
theorem rowsL1_ctr : ∀ r < 128,
    lrowSrc (rowsL1.getD r []) (ClaudeWCT.W9.T3M.lowerCtrSlot 1 r) = some (OldW.lowerCtrSlot 1 r) := by
  decide +kernel
theorem rowsL1_none : ∀ r < 128, ∀ q < 54,
    (∀ j < 7, 8 * q + 8 ≤ ClaudeWCT.W9.T3M.lowerSibSlot 1 r j ∨ ClaudeWCT.W9.T3M.lowerSibSlot 1 r j + 16 ≤ 8 * q) →
    8 * q ≠ ClaudeWCT.W9.T3M.lowerHiSlot 1 r → 8 * q ≠ ClaudeWCT.W9.T3M.lowerCtrSlot 1 r →
    lrowSrc (rowsL1.getD r []) (8 * q) = none :=
  of_checkRowNone rowsL1 1 128 54 7 (by decide +kernel)

theorem rowsL2_sib : ∀ r < 64, ∀ j < 6, ∀ h < 2,
    lrowSrc (rowsL2.getD r []) (ClaudeWCT.W9.T3M.lowerSibSlot 2 r j + 8 * h) = some (OldW.lowerSibSlot 2 r j + 8 * h) := by
  decide +kernel
theorem rowsL2_hi : ∀ r < 64,
    lrowSrc (rowsL2.getD r []) (ClaudeWCT.W9.T3M.lowerHiSlot 2 r) = some (OldW.lowerHiSlot 2 r) := by
  decide +kernel
theorem rowsL2_ctr : ∀ r < 64,
    lrowSrc (rowsL2.getD r []) (ClaudeWCT.W9.T3M.lowerCtrSlot 2 r) = some (OldW.lowerCtrSlot 2 r) := by
  decide +kernel
theorem rowsL2_none : ∀ r < 64, ∀ q < 48,
    (∀ j < 6, 8 * q + 8 ≤ ClaudeWCT.W9.T3M.lowerSibSlot 2 r j ∨ ClaudeWCT.W9.T3M.lowerSibSlot 2 r j + 16 ≤ 8 * q) →
    8 * q ≠ ClaudeWCT.W9.T3M.lowerHiSlot 2 r → 8 * q ≠ ClaudeWCT.W9.T3M.lowerCtrSlot 2 r →
    lrowSrc (rowsL2.getD r []) (8 * q) = none :=
  of_checkRowNone rowsL2 2 64 48 6 (by decide +kernel)

theorem rowsL3_sib : ∀ r < 64, ∀ j < 6, ∀ h < 2,
    lrowSrc (rowsL3.getD r []) (ClaudeWCT.W9.T3M.lowerSibSlot 3 r j + 8 * h) = some (OldW.lowerSibSlot 3 r j + 8 * h) := by
  decide +kernel
theorem rowsL3_hi : ∀ r < 64,
    lrowSrc (rowsL3.getD r []) (ClaudeWCT.W9.T3M.lowerHiSlot 3 r) = some (OldW.lowerHiSlot 3 r) := by
  decide +kernel
theorem rowsL3_ctr : ∀ r < 64,
    lrowSrc (rowsL3.getD r []) (ClaudeWCT.W9.T3M.lowerCtrSlot 3 r) = some (OldW.lowerCtrSlot 3 r) := by
  decide +kernel
theorem rowsL3_none : ∀ r < 64, ∀ q < 46,
    (∀ j < 6, 8 * q + 8 ≤ ClaudeWCT.W9.T3M.lowerSibSlot 3 r j ∨ ClaudeWCT.W9.T3M.lowerSibSlot 3 r j + 16 ≤ 8 * q) →
    8 * q ≠ ClaudeWCT.W9.T3M.lowerHiSlot 3 r → 8 * q ≠ ClaudeWCT.W9.T3M.lowerCtrSlot 3 r →
    lrowSrc (rowsL3.getD r []) (8 * q) = none :=
  of_checkRowNone rowsL3 3 64 46 6 (by decide +kernel)

/-! ### Stage 2C stage7 memory map lemmas -/
theorem ppMem_eq (leaf idx : Nat) (M : Nat → Word) :
    ppMem leaf idx M =
      lrowFun 0x303800 22888 (rowsL3.getD (idx % 64) [])
        (lrowFun 0x303400 19568 (rowsL2.getD (idx / 64 % 64) [])
          (lrowFun 0x303000 16200 (rowsL1.getD (idx / 4096 % 128) [])
            (rowFun (rowsB.getD (leaf / 64 % 64) [])
              (rowFun (rowsA.getD (leaf % 64) []) (vFun (stage7 M)))))) :=
  rfl

theorem stage7_unfold (M : Nat → Word) : stage7 M =
    zfill (bmv (zfill (zfill (zfill (fcp (fcp (fcp (fcp (bmv (bmv (zfill (bmv (fcp (fcp (fcp (fcp (fcp (fcp (fcp M
      11768 0x300000 432) 11000 0x301000 96) 23744 0x302000 284)
      15224 0x303000 50) 17872 0x303400 40) 20440 0x303800 40) 26072 0x303c00 9)
      23688 2496 367) 26192 6) 20432 1760 281) 17864 1008 281)
      0x3025b0 15384 102) 0x3022e0 18880 86) 0x302000 22200 86) 0x303c28 26240 4)
      16200 54) 19568 48) 22888 46) 10560 1352 958) 11920 433 := rfl

theorem stage7_path (M : Nat → Word) (s : Nat) (hs : s < 768) (h8 : s % 8 = 0) :
    stage7 M (0x301000 + s) = M (11000 + s) := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), show 0x301000 + s - 0x301000 = s by omega,
    fcp_miss _ _ _ _ _ (by omega)]

theorem stage7_chain (M : Nat → Word) (s : Nat) (hs : s < 3456) (h8 : s % 8 = 0) :
    stage7 M (0x300000 + s) = M (11768 + s) := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), show 0x300000 + s - 0x300000 = s by omega]

theorem stage7_lpath1 (M : Nat → Word) (s : Nat) (hs : s < 400) (h8 : s % 8 = 0) :
    stage7 M (0x303000 + s) = M (15224 + s) := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), show 0x303000 + s - 0x303000 = s by omega,
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega)]

theorem stage7_lpath2 (M : Nat → Word) (s : Nat) (hs : s < 320) (h8 : s % 8 = 0) :
    stage7 M (0x303400 + s) = M (17872 + s) := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), show 0x303400 + s - 0x303400 = s by omega,
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega)]

theorem stage7_lpath3 (M : Nat → Word) (s : Nat) (hs : s < 320) (h8 : s % 8 = 0) :
    stage7 M (0x303800 + s) = M (20440 + s) := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega),
    fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), show 0x303800 + s - 0x303800 = s by omega,
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega)]

theorem stage7_top (M : Nat → Word) (q : Nat) (hq : q < 3464) (h8 : q % 8 = 0) : stage7 M (11920 + q) = 0 := by
  rw [stage7_unfold]; exact zfill_hit _ _ _ _ (by omega) (by omega) (by omega)

theorem stage7_lzero1 (M : Nat → Word) (q : Nat) (hq : q < 432) (h8 : q % 8 = 0) : stage7 M (16200 + q) = 0 := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega),
    zfill_hit _ _ _ _ (by omega) (by omega) (by omega)]

theorem stage7_lzero2 (M : Nat → Word) (q : Nat) (hq : q < 384) (h8 : q % 8 = 0) : stage7 M (19568 + q) = 0 := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), zfill_hit _ _ _ _ (by omega) (by omega) (by omega)]

theorem stage7_lzero3 (M : Nat → Word) (q : Nat) (hq : q < 368) (h8 : q % 8 = 0) : stage7 M (22888 + q) = 0 := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_hit _ _ _ _ (by omega) (by omega) (by omega)]

theorem stage7_fts (M : Nat → Word) (o : Nat) (ho : o < 7664) (h8 : o % 8 = 0) :
    stage7 M (4256 + o) = M (2904 + o) := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_hit _ _ _ _ _ (by omega) (by omega) (by omega),
    show 4256 + o - 1352 = 2904 + o by omega,
    zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega)]

theorem stage7_gap0 (M : Nat → Word) (o : Nat) (h1 : 11112 ≤ o) (h2 : o < 11128) (h8 : o % 8 = 0) :
    stage7 M (4256 + o) = 0 := by
  rw [show 4256 + o = 11920 + (o - 7664) by omega]
  exact stage7_top M _ (by omega) (by omega)

theorem stage7_gap1 (M : Nat → Word) (o : Nat) (h1 : 21936 ≤ o) (h2 : o < 21984) (h8 : o % 8 = 0) :
    stage7 M (4256 + o) = 0 := by
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_hit _ _ _ _ (by omega) (by omega) (by omega)]

def lowSrc (o : Nat) : Nat :=
  if o < 11944 then o + 11168
  else if o < 14624 then o + 344
  else if o < 15312 then o + 6952
  else if o < 17944 then o - 408
  else if o < 18632 then o + 2896
  else if o < 21936 then o - 1144
  else o + 1224

theorem stage7_low (M : Nat → Word) (o : Nat)
    (hr : (11128 ≤ o ∧ o < 11944) ∨ (12376 ≤ o ∧ o < 15312) ∨ (15696 ≤ o ∧ o < 18632) ∨
          (19000 ≤ o ∧ o < 21936) ∨ (21984 ≤ o ∧ o < 22016)) (h8 : o % 8 = 0) :
    stage7 M (4256 + o) = M (2904 + lowSrc o) := by
  unfold lowSrc
  rw [stage7_unfold, zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega)]
  by_cases ha : o < 11944
  · rw [if_pos ha, fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), bmv_miss _ _ _ _ _ (by omega),
      bmv_miss _ _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega)]
    exact congrArg M (by omega)
  rw [if_neg ha]
  by_cases hb : o < 14624
  · rw [if_pos hb, fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), bmv_hit _ _ _ _ _ (by omega) (by omega) (by omega),
      bmv_miss _ _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega)]
    exact congrArg M (by omega)
  rw [if_neg hb]
  by_cases hc : o < 15312
  · rw [if_pos hc, fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), fcp_miss _ _ _ _ _ (by omega),
      bmv_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega),
      bmv_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega)]
    exact congrArg M (by omega)
  rw [if_neg hc]
  by_cases hd : o < 17944
  · rw [if_pos hd, fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
      bmv_hit _ _ _ _ _ (by omega) (by omega) (by omega), zfill_miss _ _ _ _ (by omega),
      bmv_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega)]
    exact congrArg M (by omega)
  rw [if_neg hd]
  by_cases he : o < 18632
  · rw [if_pos he, fcp_miss _ _ _ _ _ (by omega), fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
      bmv_miss _ _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega)]
    exact congrArg M (by omega)
  rw [if_neg he]
  by_cases hf : o < 21936
  · rw [if_pos hf, fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
      zfill_miss _ _ _ _ (by omega), bmv_hit _ _ _ _ _ (by omega) (by omega) (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
      fcp_miss _ _ _ _ _ (by omega)]
    exact congrArg M (by omega)
  rw [if_neg hf, fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    bmv_miss _ _ _ _ _ (by omega), zfill_miss _ _ _ _ (by omega), bmv_miss _ _ _ _ _ (by omega),
    fcp_hit _ _ _ _ _ (by omega) (by omega) (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega),
    fcp_miss _ _ _ _ _ (by omega), fcp_miss _ _ _ _ _ (by omega)]
  exact congrArg M (by omega)

theorem ppMem_top (leaf idx : Nat) (M : Nat → Word) (A : Nat) (h : A < 16200) :
    ppMem leaf idx M A =
      rowFun (rowsB.getD (leaf / 64 % 64) []) (rowFun (rowsA.getD (leaf % 64) []) (vFun (stage7 M))) A := by
  rw [ppMem_eq,
    lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL3_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL2_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL1_dst _ (Nat.mod_lt _ (by decide)) e he; omega)]

theorem ppMem_out (leaf idx : Nat) (M : Nat → Word) (A : Nat)
    (h : (4176 ≤ A ∧ A < 11920) ∨ (15368 ≤ A ∧ A < 16200) ∨ (16632 ≤ A ∧ A < 19568) ∨
         (19952 ≤ A ∧ A < 22888) ∨ 23256 ≤ A) :
    ppMem leaf idx M A = stage7 M A := by
  rw [ppMem_eq,
    lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL3_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL2_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL1_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    rowFun_miss _ _ _ (fun e he => by have := rowsB_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    rowFun_miss _ _ _ (fun e he => by have := rowsA_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    vFun_miss _ _ (by omega)]

end ClaudeWCT.W9.Machine.Expand.PostPass

namespace ClaudeWCT.W9.Machine.Expand.PostEnc
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3 (HashOutput Layer LayerSignature height chainCount route readLE)
open SigGolfCandidate.T3M (window window_append_left window_append_right window_flatMap_const window_full
  window_zeros zeros)
open SphincsSecurity (bytesLE bytesLE_length)
open ClaudeWCT.W9.Machine.Expand.PostPass
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem window_window (L : List UInt8) (o m a n : Nat) (h : a + n ≤ m) :
    window (window L o m) a n = window L (o + a) n := by
  unfold window
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem window_split8 (L : List UInt8) (o : Nat) :
    window L o 8 = window L o 4 ++ window L (o + 4) 4 := by
  unfold window
  rw [show (8 : Nat) = 4 + 4 from rfl, List.take_add, List.drop_drop]

theorem zeros_length (n : Nat) : (zeros n).length = n := List.length_replicate ..
theorem readLE_zeros8 : readLE (zeros 8) = 0 := by decide

theorem lsValue_eq {lay : Layer} (ls : LayerSignature lay) (i : Nat) :
    OldW.lsValue ls i = ClaudeWCT.W9.T3M.lsValue ls i := rfl

theorem lowerChainBytes_eq {lay : Layer} (ls : LayerSignature lay) :
    OldW.lowerChainBytes ls = ClaudeWCT.W9.T3M.lowerChainBytes ls := rfl

theorem win_old_lowerChain (N : HashOutput) (w : WCT9.Witness) (lay : Layer) (hl : lay.val ≠ 0) (j : Nat) (hj : j + 8 ≤ 2248) :
    window (OldW.witList N w) (OldW.layerBase lay + 16 * OldW.pathSlots lay + j) 8 =
      window (OldW.lowerChainBytes (w.signature.layers lay)) j 8 := by
  rw [Nat.add_assoc, OldW.win_layerRegion N w lay (16 * OldW.pathSlots lay + j) 8 (by
    have : OldW.chainArea lay = 2248 := by fin_cases lay <;> first | exact absurd rfl hl | rfl
    omega)]
  unfold OldW.layerRegion
  rw [if_neg hl, window_append_right _ _ _ _ (by rw [OldW.lowerPathBytes_length]; omega),
    OldW.lowerPathBytes_length, Nat.add_sub_cancel_left]

theorem win_new_lowerChain (N : HashOutput) (w : WCT9.Witness) (lay : Layer) (hl : lay.val ≠ 0) (j : Nat) (hj : j + 8 ≤ 2248) :
    window (ClaudeWCT.W9.T3M.witList N w) (ClaudeWCT.W9.T3M.layerBase lay + 16 * ClaudeWCT.W9.T3M.pathSlots lay + j) 8 =
      window (ClaudeWCT.W9.T3M.lowerChainBytes (w.signature.layers lay)) j 8 := by
  rw [Nat.add_assoc, ClaudeWCT.W9.T3M.win_layerRegion N w lay (16 * ClaudeWCT.W9.T3M.pathSlots lay + j) 8 (by
    have : ClaudeWCT.W9.T3M.chainArea lay = 2248 := by fin_cases lay <;> first | exact absurd rfl hl | rfl
    omega)]
  unfold ClaudeWCT.W9.T3M.layerRegion
  rw [if_neg hl, window_append_right _ _ _ _ (by rw [ClaudeWCT.W9.T3M.lowerPathBytes_length]; omega),
    ClaudeWCT.W9.T3M.lowerPathBytes_length, Nat.add_sub_cancel_left]

theorem leafBuffer_ext (sig : WCT9.Signature) (lay : Layer) :
    ∃ Z, OldW.leafBufferBytes sig lay = ClaudeWCT.W9.T3M.leafBufferBytes sig lay ++ Z := by
  have key : ∀ (A : List UInt8) (a b : Nat), b ≤ a → A ++ zeros a = (A ++ zeros b) ++ zeros (a - b) := by
    intro A a b h
    rw [List.append_assoc]; congr 1; unfold zeros; rw [← List.replicate_add]; congr 1; omega
  fin_cases lay
  · exact ⟨_, key _ 80 64 (by omega)⟩
  · exact ⟨_, key _ 16 16 (by omega)⟩
  · exact ⟨_, key _ 32 16 (by omega)⟩
  · exact ⟨_, key _ 32 16 (by omega)⟩

theorem leafBuffer_win (sig : WCT9.Signature) (lay : Layer) (j : Nat)
    (h : j + 8 ≤ ClaudeWCT.W9.T3M.leafBufferLen lay) :
    window (OldW.leafBufferBytes sig lay) j 8 = window (ClaudeWCT.W9.T3M.leafBufferBytes sig lay) j 8 := by
  obtain ⟨Z, hZ⟩ := leafBuffer_ext sig lay
  rw [hZ, window_append_left _ _ _ _ (by
    rw [ClaudeWCT.W9.T3M.leafBufferBytes_length]; have := ClaudeWCT.W9.T3M.leafBufferLen_le lay; omega)]

theorem lower_window (N : HashOutput) (w : WCT9.Witness) (o : Nat)
    (hr : (11128 ≤ o ∧ o < 11944) ∨ (12376 ≤ o ∧ o < 15312) ∨ (15696 ≤ o ∧ o < 18632) ∨
          (19000 ≤ o ∧ o < 21936) ∨ (21984 ≤ o ∧ o < 22016)) (h8 : o % 8 = 0) :
    window (ClaudeWCT.W9.T3M.witList N w) o 8 = window (OldW.witList N w) (lowSrc o) 8 := by
  have hchain : ∀ lay : Layer, lay.val ≠ 0 →
      ClaudeWCT.W9.T3M.layerBase lay + 16 * ClaudeWCT.W9.T3M.pathSlots lay ≤ o →
      o + 8 ≤ ClaudeWCT.W9.T3M.layerBase lay + 16 * ClaudeWCT.W9.T3M.pathSlots lay + 2248 →
      lowSrc o = OldW.layerBase lay + 16 * OldW.pathSlots lay + (o - (ClaudeWCT.W9.T3M.layerBase lay + 16 * ClaudeWCT.W9.T3M.pathSlots lay)) →
      window (ClaudeWCT.W9.T3M.witList N w) o 8 = window (OldW.witList N w) (lowSrc o) 8 := by
    intro lay hl hb he hob
    obtain ⟨j, rfl⟩ : ∃ j, o = ClaudeWCT.W9.T3M.layerBase lay + 16 * ClaudeWCT.W9.T3M.pathSlots lay + j :=
      ⟨o - (ClaudeWCT.W9.T3M.layerBase lay + 16 * ClaudeWCT.W9.T3M.pathSlots lay), by omega⟩
    rw [hob, Nat.add_sub_cancel_left, win_new_lowerChain N w lay hl j (by omega),
      win_old_lowerChain N w lay hl j (by omega), lowerChainBytes_eq]
  have hbuf : ∀ lay : Layer, ClaudeWCT.W9.T3M.leafBufferBase lay ≤ o →
      o + 8 ≤ ClaudeWCT.W9.T3M.leafBufferBase lay + ClaudeWCT.W9.T3M.leafBufferLen lay →
      lowSrc o = OldW.leafBufferBase lay + (o - ClaudeWCT.W9.T3M.leafBufferBase lay) →
      ClaudeWCT.W9.T3M.leafBufferLen lay ≤ OldW.leafBufferLen lay →
      window (ClaudeWCT.W9.T3M.witList N w) o 8 = window (OldW.witList N w) (lowSrc o) 8 := by
    intro lay hb he hob hlen
    obtain ⟨j, rfl⟩ : ∃ j, o = ClaudeWCT.W9.T3M.leafBufferBase lay + j :=
      ⟨o - ClaudeWCT.W9.T3M.leafBufferBase lay, by omega⟩
    rw [hob, Nat.add_sub_cancel_left, OldW.win_leafBuffer _ _ _ _ _ (by omega),
      leafBuffer_win _ _ _ (by omega), ClaudeWCT.W9.T3M.win_leafBuffer _ _ _ _ _ (by omega)]
  have ls : ∀ o, lowSrc o = if o < 11944 then o + 11168 else if o < 14624 then o + 344
      else if o < 15312 then o + 6952 else if o < 17944 then o - 408
      else if o < 18632 then o + 2896 else if o < 21936 then o - 1144 else o + 1224 := fun _ => rfl
  by_cases ha : o < 11944
  · exact hbuf 0 (show 11128 ≤ o by omega) (show o + 8 ≤ 11128 + 816 by omega)
      (by rw [ls, if_pos ha]; show o + 11168 = 22296 + (o - 11128); omega) (by decide)
  by_cases hb : o < 14624
  · exact hchain 1 (by decide) (show 12376 ≤ o by omega) (show o + 8 ≤ 12376 + 2248 by omega)
      (by rw [ls, if_neg ha, if_pos hb]; show o + 344 = 12320 + 400 + (o - 12376); omega)
  by_cases hc : o < 15312
  · exact hbuf 1 (show 14624 ≤ o by omega) (show o + 8 ≤ 14624 + 688 by omega)
      (by rw [ls, if_neg ha, if_neg hb, if_pos hc]; show o + 6952 = 21576 + (o - 14624); omega) (by decide)
  by_cases hd : o < 17944
  · exact hchain 2 (by decide) (show 15696 ≤ o by omega) (show o + 8 ≤ 15696 + 2248 by omega)
      (by rw [ls, if_neg ha, if_neg hb, if_neg hc, if_pos hd]; show o - 408 = 14968 + 320 + (o - 15696); omega)
  by_cases he : o < 18632
  · exact hbuf 2 (show 17944 ≤ o by omega) (show o + 8 ≤ 17944 + 688 by omega)
      (by rw [ls, if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_pos he]; show o + 2896 = 20840 + (o - 17944); omega) (by decide)
  by_cases hf : o < 21248
  · exact hchain 3 (by decide) (show 19000 ≤ o by omega) (show o + 8 ≤ 19000 + 2248 by omega)
      (by rw [ls, if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_neg he, if_pos (by omega)]; show o - 1144 = 17536 + 320 + (o - 19000); omega)
  by_cases hg : o < 21936
  · exact hbuf 3 (show 21248 ≤ o by omega) (show o + 8 ≤ 21248 + 688 by omega)
      (by rw [ls, if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_neg he, if_pos hg]; show o - 1144 = 20104 + (o - 21248); omega) (by decide)
  obtain ⟨j, rfl⟩ : ∃ j, o = 21984 + j := ⟨o - 21984, by omega⟩
  rw [ls, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 21984 + j + 1224 = 23208 + j by omega, OldW.win_tail _ _ _ _ (by omega),
    ClaudeWCT.W9.T3M.win_tail _ _ _ _ (by omega)]
  rfl

/-! ### Lower-layer path-word proofs (Stage 2C rowsL1/L2/L3) -/
theorem win_sub (L : List UInt8) (a h : Nat) (hh : h < 2) : window L (a + 8 * h) 8 = window (window L a 16) (8 * h) 8 :=
  (window_window L a 16 (8 * h) 8 (by omega)).symm

theorem new_lowerPath_ctr8 {lay : Layer} (hl : lay.val ≠ 0) {leaf : Nat} (hleaf : leaf < 2 ^ height lay)
    (ls : LayerSignature lay) (ctr : BitVec 32) :
    window (ClaudeWCT.W9.T3M.lowerPathBytes lay leaf ls ctr) (ClaudeWCT.W9.T3M.lowerCtrSlot lay leaf) 8 =
      bytesLE 4 ctr ++ zeros 4 := by
  rw [window_split8, ClaudeWCT.W9.T3M.lowerPath_ctr hl hleaf ls ctr]
  congr 1
  have hr := ClaudeWCT.W9.T3M.lowerPath_rowPad hl hleaf ls ctr
  have hw := window_window (ClaudeWCT.W9.T3M.lowerPathBytes lay leaf ls ctr) (ClaudeWCT.W9.T3M.lowerCtrSlot lay leaf + 4) 12 0 4 (by omega)
  rw [Nat.add_zero] at hw
  rw [← hw, hr, window_zeros _ _ _ (by omega)]

theorem old_lowerPath_ctr8 {lay : Layer} (hl : lay.val ≠ 0) {leaf : Nat} (hleaf : leaf < 2 ^ height lay)
    (ls : LayerSignature lay) (ctr : BitVec 32) :
    window (OldW.lowerPathBytes lay leaf ls ctr) (OldW.lowerCtrSlot lay leaf) 8 =
      bytesLE 4 ctr ++ zeros 4 := by
  rw [window_split8, OldW.lowerPath_ctr hl hleaf ls ctr]
  congr 1
  have hr := OldW.lowerPath_rowPad hl hleaf ls ctr
  have hw := window_window (OldW.lowerPathBytes lay leaf ls ctr) (OldW.lowerCtrSlot lay leaf + 4) 12 0 4 (by omega)
  rw [Nat.add_zero] at hw
  rw [← hw, hr, window_zeros _ _ _ (by omega)]

theorem new_lowerPath_zero8 {lay : Layer} {leaf : Nat} (ls : LayerSignature lay) (ctr : BitVec 32)
    (q : Nat) (hq : q + 8 ≤ 16 * ClaudeWCT.W9.T3M.pathSlots lay) (h8 : q % 8 = 0)
    (hsib : ∀ j : Fin (height lay), q + 8 ≤ ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j.val ∨
      ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j.val + 16 ≤ q)
    (hhi : q ≠ ClaudeWCT.W9.T3M.lowerHiSlot lay leaf)
    (hctr : q ≠ ClaudeWCT.W9.T3M.lowerCtrSlot lay leaf) :
    window (ClaudeWCT.W9.T3M.lowerPathBytes lay leaf ls ctr) q 8 = zeros 8 := by
  have hhi8 : ClaudeWCT.W9.T3M.lowerHiSlot lay leaf % 8 = 0 := by unfold ClaudeWCT.W9.T3M.lowerHiSlot; omega
  have hctr8 : ClaudeWCT.W9.T3M.lowerCtrSlot lay leaf % 8 = 0 := by unfold ClaudeWCT.W9.T3M.lowerCtrSlot; omega
  unfold ClaudeWCT.W9.T3M.lowerPathBytes
  rw [ClaudeWCT.W9.T3M.window_map_range _ _ _ _ hq]
  have hz : ∀ i ∈ List.range 8, ClaudeWCT.W9.T3M.lowerPathByte lay leaf ls ctr (q + i) = 0 := by
    intro i hi
    have hi8 := List.mem_range.mp hi
    rw [ClaudeWCT.W9.T3M.lowerPathByte_free ls ctr (fun j => by have := hsib j; omega),
      if_neg (by omega), if_neg (by omega)]
  rw [List.map_congr_left hz]
  simp [zeros, List.map_const']

theorem lowerPath_word_gen (N : HashOutput) (w : WCT9.Witness) (M0 M1 : Nat → Word)
    (lay : Layer) (hl : lay.val ≠ 0) (src dst : Nat) (pairs : List (Nat × Nat))
    (hsrc_eq : ∀ s, s < 16 * OldW.pathSlots lay → s % 8 = 0 →
      M1 (src + s) = M0 (2904 + (OldW.layerBase lay + s)))
    (hdst_zero : ∀ q, q < 16 * ClaudeWCT.W9.T3M.pathSlots lay → q % 8 = 0 → M1 (dst + q) = 0)
    (hO : ∀ o, OldW.layerBase lay ≤ o → o < OldW.layerBase lay + 16 * OldW.pathSlots lay → o % 8 = 0 →
      M0 (2904 + o) = BitVec.ofNat 64 (readLE (window (OldW.witList N w) o 8)))
    (r : Nat) (hr_eq : r = (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) lay).1)
    (hsib : ∀ j < height lay, ∀ h < 2,
      lrowSrc pairs (ClaudeWCT.W9.T3M.lowerSibSlot lay r j + 8 * h) = some (OldW.lowerSibSlot lay r j + 8 * h))
    (hhi : lrowSrc pairs (ClaudeWCT.W9.T3M.lowerHiSlot lay r) = some (OldW.lowerHiSlot lay r))
    (hctr : lrowSrc pairs (ClaudeWCT.W9.T3M.lowerCtrSlot lay r) = some (OldW.lowerCtrSlot lay r))
    (hnone : ∀ q < 16 * ClaudeWCT.W9.T3M.pathSlots lay / 8,
      (∀ j < height lay, 8 * q + 8 ≤ ClaudeWCT.W9.T3M.lowerSibSlot lay r j ∨
        ClaudeWCT.W9.T3M.lowerSibSlot lay r j + 16 ≤ 8 * q) →
      8 * q ≠ ClaudeWCT.W9.T3M.lowerHiSlot lay r → 8 * q ≠ ClaudeWCT.W9.T3M.lowerCtrSlot lay r →
      lrowSrc pairs (8 * q) = none)
    (q : Nat) (hq : q < 16 * ClaudeWCT.W9.T3M.pathSlots lay) (h8 : q % 8 = 0) :
    lrowFun src dst pairs M1 (dst + q) =
      BitVec.ofNat 64 (readLE (window (ClaudeWCT.W9.T3M.witList N w) (ClaudeWCT.W9.T3M.layerBase lay + q) 8)) := by
  subst hr_eq
  have hlb8 : OldW.layerBase lay % 8 = 0 := by fin_cases lay <;> decide
  set leaf := (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) lay).1
  have hleaf : leaf < 2 ^ height lay := ClaudeWCT.W9.T3M.route_leaf_lt _ lay
  rw [ClaudeWCT.W9.T3M.win_lowerPath N w lay hl q 8 (by omega), lrowFun_eq]
  by_cases hS : ∃ j < height lay, ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j ≤ q ∧ q < ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j + 16
  · obtain ⟨j, hj, h1, h2⟩ := hS
    have hns8 : ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j % 8 = 0 := by
      unfold ClaudeWCT.W9.T3M.lowerSibSlot SigGolfCandidate.T3M.sibOff; split_ifs <;> omega
    have hos8 : OldW.lowerSibSlot lay leaf j % 8 = 0 := by
      unfold OldW.lowerSibSlot SigGolfCandidate.T3M.sibOff; split_ifs <;> omega
    have hosb := OldW.lower_sib_bound lay hl leaf hleaf j hj
    obtain ⟨h, hh, rfl⟩ : ∃ h < 2, q = ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j + 8 * h :=
      ⟨(q - ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j) / 8, by omega, by omega⟩
    rw [hsib j hj h hh]; dsimp only
    rw [hsrc_eq _ (by omega) (by omega), hO _ (by omega) (by omega) (by omega),
      OldW.win_lowerPath N w lay hl _ 8 (by omega),
      win_sub _ _ _ hh, OldW.lowerPath_sib hl hleaf _ _ ⟨j, hj⟩,
      win_sub _ _ _ hh, ClaudeWCT.W9.T3M.lowerPath_sib hl hleaf _ _ ⟨j, hj⟩]
  by_cases hH : q = ClaudeWCT.W9.T3M.lowerHiSlot lay leaf
  · subst hH
    have hob := OldW.lower_pad_bound lay hl leaf hleaf (height lay - 1) (by fin_cases lay <;> decide)
    have ho8 : OldW.lowerHiSlot lay leaf % 8 = 0 := by unfold OldW.lowerHiSlot; omega
    have hlo : OldW.lowerHiSlot lay leaf + 8 ≤ 16 * OldW.pathSlots lay := by unfold OldW.lowerHiSlot; omega
    rw [hhi]; dsimp only
    rw [hsrc_eq _ (by omega) ho8, hO _ (by omega) (by omega) (by omega),
      OldW.win_lowerPath N w lay hl _ 8 hlo,
      OldW.lowerPath_hi hl hleaf _ _, ClaudeWCT.W9.T3M.lowerPath_hi hl hleaf _ _]
  by_cases hC : q = ClaudeWCT.W9.T3M.lowerCtrSlot lay leaf
  · subst hC
    have hob := OldW.lower_pad_bound lay hl leaf hleaf (height lay - 1) (by fin_cases lay <;> decide)
    have ho8 : OldW.lowerCtrSlot lay leaf % 8 = 0 := by unfold OldW.lowerCtrSlot; omega
    have hlo : OldW.lowerCtrSlot lay leaf + 8 ≤ 16 * OldW.pathSlots lay := by unfold OldW.lowerCtrSlot; omega
    rw [hctr]; dsimp only
    rw [hsrc_eq _ (by omega) ho8, hO _ (by omega) (by omega) (by omega),
      OldW.win_lowerPath N w lay hl _ 8 hlo,
      old_lowerPath_ctr8 hl hleaf _ _, new_lowerPath_ctr8 hl hleaf _ _]
  · have hqdiv : 8 * (q / 8) = q := by omega
    have hdisj : ∀ j < height lay, q + 8 ≤ ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j ∨
        ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j + 16 ≤ q := by
      intro j hj
      have hns8 : ClaudeWCT.W9.T3M.lowerSibSlot lay leaf j % 8 = 0 := by
        unfold ClaudeWCT.W9.T3M.lowerSibSlot SigGolfCandidate.T3M.sibOff; split_ifs <;> omega
      by_contra hc; exact hS ⟨j, hj, by omega⟩
    have hn := hnone (q / 8) (by omega) (fun j hj => by rw [hqdiv]; exact hdisj j hj) (by rw [hqdiv]; exact hH) (by rw [hqdiv]; exact hC)
    rw [hqdiv] at hn; rw [hn]; dsimp only
    rw [hdst_zero q hq h8,
      new_lowerPath_zero8 _ _ q (by omega) h8 (fun j => hdisj j.val j.isLt) hH hC, readLE_zeros8]
    rfl

theorem route1_eq (idx : Nat) : (route idx 1).1 = idx / 4096 % 128 := by unfold route; simp [height]
theorem route2_eq (idx : Nat) : (route idx 2).1 = idx / 64 % 64 := by unfold route; simp [height]
theorem route3_eq (idx : Nat) : (route idx 3).1 = idx % 64 := by unfold route; simp [height]

theorem top_miss_ge (leaf : Nat) (M : Nat → Word) (A : Nat) (hA : 15368 ≤ A) :
    rowFun (rowsB.getD (leaf / 64 % 64) []) (rowFun (rowsA.getD (leaf % 64) []) (vFun (stage7 M))) A = stage7 M A := by
  rw [rowFun_miss _ _ _ (fun e he => by have := rowsB_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    rowFun_miss _ _ _ (fun e he => by have := rowsA_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    vFun_miss _ _ (by omega)]

theorem l1_path_word (N : HashOutput) (w : WCT9.Witness) (M : Nat → Word)
    (hO : ∀ o, 12320 ≤ o → o < 12720 → o % 8 = 0 →
      M (2904 + o) = BitVec.ofNat 64 (readLE (window (OldW.witList N w) o 8)))
    (q : Nat) (hq : q < 432) (h8 : q % 8 = 0) :
    ppMem (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1
      (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) M (16200 + q) =
      BitVec.ofNat 64 (readLE (window (ClaudeWCT.W9.T3M.witList N w) (11944 + q) 8)) := by
  set idx := SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)
  rw [ppMem_eq,
    lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL3_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
    lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL2_dst _ (Nat.mod_lt _ (by decide)) e he; omega)]
  have hrlt : idx / 4096 % 128 < 128 := Nat.mod_lt _ (by decide)
  exact lowerPath_word_gen N w M _ 1 (by decide) 0x303000 16200 (rowsL1.getD (idx / 4096 % 128) [])
    (fun s hs hs8 => by rw [top_miss_ge _ M _ (by omega), stage7_lpath1 M s hs hs8]; congr 1; show 15224 + s = 2904 + (12320 + s); omega)
    (fun q' hq' hq8 => by rw [top_miss_ge _ M _ (by omega), stage7_lzero1 M q' hq' hq8])
    hO (idx / 4096 % 128) (route1_eq idx).symm
    (fun j hj h hh => rowsL1_sib _ hrlt j hj h hh) (rowsL1_hi _ hrlt) (rowsL1_ctr _ hrlt)
    (fun q' hq' hs' hh' hc' => rowsL1_none _ hrlt q' hq' hs' hh' hc') q hq h8

theorem l2_path_word (N : HashOutput) (w : WCT9.Witness) (M : Nat → Word)
    (hO : ∀ o, 14968 ≤ o → o < 15288 → o % 8 = 0 →
      M (2904 + o) = BitVec.ofNat 64 (readLE (window (OldW.witList N w) o 8)))
    (q : Nat) (hq : q < 384) (h8 : q % 8 = 0) :
    ppMem (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1
      (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) M (19568 + q) =
      BitVec.ofNat 64 (readLE (window (ClaudeWCT.W9.T3M.witList N w) (15312 + q) 8)) := by
  set idx := SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)
  rw [ppMem_eq,
    lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL3_dst _ (Nat.mod_lt _ (by decide)) e he; omega)]
  have hrlt : idx / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  exact lowerPath_word_gen N w M _ 2 (by decide) 0x303400 19568 (rowsL2.getD (idx / 64 % 64) [])
    (fun s hs hs8 => by
      rw [lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL1_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
        top_miss_ge _ M _ (by omega), stage7_lpath2 M s hs hs8]
      congr 1; show 17872 + s = 2904 + (14968 + s); omega)
    (fun q' hq' hq8 => by
      rw [lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL1_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
        top_miss_ge _ M _ (by omega), stage7_lzero2 M q' hq' hq8])
    hO (idx / 64 % 64) (route2_eq idx).symm
    (fun j hj h hh => rowsL2_sib _ hrlt j hj h hh) (rowsL2_hi _ hrlt) (rowsL2_ctr _ hrlt)
    (fun q' hq' hs' hh' hc' => rowsL2_none _ hrlt q' hq' hs' hh' hc') q hq h8

theorem l3_path_word (N : HashOutput) (w : WCT9.Witness) (M : Nat → Word)
    (hO : ∀ o, 17536 ≤ o → o < 17856 → o % 8 = 0 →
      M (2904 + o) = BitVec.ofNat 64 (readLE (window (OldW.witList N w) o 8)))
    (q : Nat) (hq : q < 368) (h8 : q % 8 = 0) :
    ppMem (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1
      (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) M (22888 + q) =
      BitVec.ofNat 64 (readLE (window (ClaudeWCT.W9.T3M.witList N w) (18632 + q) 8)) := by
  set idx := SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)
  rw [ppMem_eq]
  have hrlt : idx % 64 < 64 := Nat.mod_lt _ (by decide)
  exact lowerPath_word_gen N w M _ 3 (by decide) 0x303800 22888 (rowsL3.getD (idx % 64) [])
    (fun s hs hs8 => by
      rw [lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL2_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
        lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL1_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
        top_miss_ge _ M _ (by omega), stage7_lpath3 M s hs hs8]
      congr 1; show 20440 + s = 2904 + (17536 + s); omega)
    (fun q' hq' hq8 => by
      rw [lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL2_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
        lrowFun_miss _ _ _ _ _ (fun e he => by have := rowsL1_dst _ (Nat.mod_lt _ (by decide)) e he; omega),
        top_miss_ge _ M _ (by omega), stage7_lzero3 M q' hq' hq8])
    hO (idx % 64) (route3_eq idx).symm
    (fun j hj h hh => rowsL3_sib _ hrlt j hj h hh) (rowsL3_hi _ hrlt) (rowsL3_ctr _ hrlt)
    (fun q' hq' hs' hh' hc' => rowsL3_none _ hrlt q' hq' hs' hh' hc') q hq h8

/-! ### Top region -/
theorem rowFun_some {pairs : List (Nat × Nat)} {q s : Nat} (M : Nat → Word) (h : rowSrc pairs q = some s) :
    rowFun pairs M (11920 + q) = M (0x301000 + s) := by rw [rowFun_eq, h]
theorem rowFun_none {pairs : List (Nat × Nat)} {q : Nat} (M : Nat → Word) (h : rowSrc pairs q = none) :
    rowFun pairs M (11920 + q) = M (11920 + q) := by rw [rowFun_eq, h]

theorem topPair_win {lay : Layer} (ls : LayerSignature lay) (p t : Nat) (ht : t < 13) :
    window (ClaudeWCT.W9.T3M.topPairBytes ls p) (8 * t) 8 =
      if t < 2 then zeros 8 else if t < 4 then window (bytesLE 16 (ClaudeWCT.W9.T3M.lsValue ls (2 * p))) (8 * t - 16) 8
      else if t < 11 then zeros 8 else window (bytesLE 16 (ClaudeWCT.W9.T3M.lsValue ls (2 * p + 1))) (8 * t - 88) 8 := by
  unfold ClaudeWCT.W9.T3M.topPairBytes
  simp only [List.append_assoc]
  split_ifs with h1 h2 h3
  · rw [window_append_left _ _ _ _ (by rw [zeros_length]; omega), window_zeros _ _ _ (by omega)]
  · rw [window_append_right _ _ _ _ (by rw [zeros_length]; omega), zeros_length,
      window_append_left _ _ _ _ (by rw [bytesLE_length]; omega)]
  · rw [window_append_right _ _ _ _ (by rw [zeros_length]; omega), zeros_length,
      window_append_right _ _ _ _ (by rw [bytesLE_length]; omega), bytesLE_length,
      window_append_left _ _ _ _ (by rw [zeros_length]; omega), window_zeros _ _ _ (by omega)]
  · rw [window_append_right _ _ _ _ (by rw [zeros_length]; omega), zeros_length,
      window_append_right _ _ _ _ (by rw [bytesLE_length]; omega), bytesLE_length,
      window_append_right _ _ _ _ (by rw [zeros_length]; omega), zeros_length]
    congr 1 <;> omega

theorem topChain_win (ls : LayerSignature 0) (m t : Nat) (hm : m < 25) (ht : t < 13) :
    window (ClaudeWCT.W9.T3M.topChainBytes ls) (80 + (104 * m + 8 * t)) 8 =
      window (ClaudeWCT.W9.T3M.topPairBytes ls (24 - m)) (8 * t) 8 := by
  unfold ClaudeWCT.W9.T3M.topChainBytes
  rw [window_append_right _ _ _ _ (by simp [ClaudeWCT.W9.T3M.topPairBytes_length]),
    show 80 + (104 * m + 8 * t) - ((ClaudeWCT.W9.T3M.topPairBytes ls 25).take 80).length = 104 * m + 8 * t by
      simp [ClaudeWCT.W9.T3M.topPairBytes_length],
    window_flatMap_const _ _ 104 (ClaudeWCT.W9.T3M.topPairBytes_length ls) m (by simp; omega) _ _ (by omega)]
  have hidx : ((List.range 25).reverse)[m]'(by simp <;> omega) = 24 - m := by simp <;> omega
  rw [hidx]

theorem topChain_win50 (ls : LayerSignature 0) (t : Nat) (ht : t < 10) :
    window (ClaudeWCT.W9.T3M.topChainBytes ls) (8 * t) 8 = window (ClaudeWCT.W9.T3M.topPairBytes ls 25) (8 * t) 8 := by
  unfold ClaudeWCT.W9.T3M.topChainBytes
  rw [window_append_left _ _ _ _ (by simp [ClaudeWCT.W9.T3M.topPairBytes_length]; omega),
    SigGolfCandidate.T3M.window_take _ _ _ _ (by omega)]

theorem win_topChain (N : HashOutput) (w : WCT9.Witness) (c : Nat) (hc : c + 8 ≤ 2680) :
    window (ClaudeWCT.W9.T3M.witList N w) (7664 + (768 + c)) 8 =
      window (ClaudeWCT.W9.T3M.topChainBytes (w.signature.layers 0)) c 8 := by
  rw [show 7664 + (768 + c) = ClaudeWCT.W9.T3M.layerBase 0 + (768 + c) from rfl,
    ClaudeWCT.W9.T3M.win_layerRegion _ _ _ _ _ (show 768 + c + 8 ≤ 3448 by omega)]
  unfold ClaudeWCT.W9.T3M.layerRegion
  rw [if_pos (show (0 : Layer).val = 0 from rfl),
    window_append_right _ _ _ _ (by rw [ClaudeWCT.W9.T3M.topPathBytes_length]; show 768 ≤ 768 + c; omega),
    ClaudeWCT.W9.T3M.topPathBytes_length, show 768 + c - 16 * ClaudeWCT.W9.T3M.pathSlots 0 = c by
      show 768 + c - 768 = c; omega]

theorem old_chainBlock (i : Nat) (hi : i < 54) : OldW.chainBlock 0 i = 8864 + 64 * (53 - i) := by
  unfold OldW.chainBlock OldW.chainSlot
  rw [if_pos (show (0 : Layer).val = 0 from rfl)]
  have h1 : OldW.layerBase 0 = 8096 := rfl
  have h2 : OldW.pathSlots 0 = 48 := rfl
  rw [h1, h2]

theorem old_value_win (N : HashOutput) (w : WCT9.Witness) (i h : Nat) (hi : i < 54) (hh : h < 2) :
    window (OldW.witList N w) (8864 + 64 * (53 - i) + 48 + 8 * h) 8 =
      window (bytesLE 16 (ClaudeWCT.W9.T3M.lsValue (w.signature.layers 0) i)) (8 * h) 8 := by
  by_cases h51 : i < 51
  · have e := OldW.win_chain N w 0 ⟨i, by simpa [chainCount] using h51⟩ 48 (by omega)
    simp only at e
    rw [old_chainBlock i hi] at e
    rw [win_sub _ _ _ hh, e]
    unfold OldW.chainCell
    rw [if_neg (by rw [OldW.isG_eq_false (Or.inl rfl)]; decide),
      window_append_right _ _ _ _ (by rw [zeros_length]),
      zeros_length, Nat.sub_self, window_full _ _ (bytesLE_length _ _), lsValue_eq]
  · have hv : ClaudeWCT.W9.T3M.lsValue (w.signature.layers 0) i = 0 := by
      unfold ClaudeWCT.W9.T3M.lsValue
      rw [dif_neg (by simpa [chainCount] using h51)]
    rw [hv, ClaudeWCT.WCT9.bytesLE_zero16, show SigGolfCandidate.T3.zero16 = zeros 16 from rfl,
      window_zeros _ _ _ (by omega),
      show 8864 + 64 * (53 - i) + 48 + 8 * h = OldW.layerBase 0 + (768 + (64 * (53 - i) + 48 + 8 * h)) by
        show _ = 8096 + _; omega,
      OldW.win_layerRegion N w 0 _ 8 (by show _ ≤ 16 * 48 + 3456; omega)]
    unfold OldW.layerRegion
    rw [if_pos (show (0 : Layer).val = 0 from rfl),
      window_append_right _ _ _ _ (by rw [OldW.topPathBytes_length, OldW.pathSlots_top]; omega),
      OldW.topPathBytes_length, OldW.pathSlots_top, Nat.add_sub_cancel_left,
      window_append_left _ _ _ _ (by rw [zeros_length]; omega), window_zeros _ _ _ (by omega)]

theorem top_word (N : HashOutput) (w : WCT9.Witness) (M : Nat → Word) (idx : Nat)
    (hO : ∀ o, 8096 ≤ o → o < 12320 → o % 8 = 0 →
      M (2904 + o) = BitVec.ofNat 64 (readLE (window (OldW.witList N w) o 8)))
    (q : Nat) (hq : q < 3448) (h8 : q % 8 = 0) :
    ppMem (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1 idx M (11920 + q) =
      BitVec.ofNat 64 (readLE (window (ClaudeWCT.W9.T3M.witList N w) (7664 + q) 8)) := by
  set leaf := (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) 0).1 with hleaf
  set ls := w.signature.layers 0 with hls
  have hr : leaf % 64 < 64 := Nat.mod_lt _ (by decide)
  have hr' : leaf / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [ppMem_top _ _ _ _ (by omega)]
  by_cases hpath : q < 768
  · have hnew : window (ClaudeWCT.W9.T3M.witList N w) (7664 + q) 8 =
        window (ClaudeWCT.W9.T3M.topPathBytes leaf ls) q 8 := ClaudeWCT.W9.T3M.win_topPath N w q 8 (by omega)
    rw [hnew]
    have hAnone : (¬ ∃ j < 6, ClaudeWCT.W9.T3M.topSibA (leaf % 64) j ≤ q ∧ q < ClaudeWCT.W9.T3M.topSibA (leaf % 64) j + 16) →
        rowSrc (rowsA.getD (leaf % 64) []) q = none := by
      intro hA
      have := rowsA_none _ hr (q / 8) (by omega) (fun j hj => by
        have := newA_bound _ hr j hj; by_contra hc; exact hA ⟨j, hj, by omega⟩)
      rwa [show 8 * (q / 8) = q by omega] at this
    have hBnone : (¬ ∃ j < 6, ClaudeWCT.W9.T3M.topSibB (leaf / 64 % 64) j ≤ q ∧
        q < ClaudeWCT.W9.T3M.topSibB (leaf / 64 % 64) j + 16) → rowSrc (rowsB.getD (leaf / 64 % 64) []) q = none := by
      intro hB
      have := rowsB_none _ hr' (q / 8) (by omega) (fun j hj => by
        have := newB_bound _ hr' j hj; by_contra hc; exact hB ⟨j, hj, by omega⟩)
      rwa [show 8 * (q / 8) = q by omega] at this
    by_cases hA : ∃ j < 6, ClaudeWCT.W9.T3M.topSibA (leaf % 64) j ≤ q ∧ q < ClaudeWCT.W9.T3M.topSibA (leaf % 64) j + 16
    · obtain ⟨j, hj, h1, h2⟩ := hA
      obtain ⟨b1, b2, b3⟩ := newA_bound _ hr j hj
      obtain ⟨c1, c2⟩ := oldA_bound _ hr j hj
      have hB : ¬ ∃ j < 6, ClaudeWCT.W9.T3M.topSibB (leaf / 64 % 64) j ≤ q ∧
          q < ClaudeWCT.W9.T3M.topSibB (leaf / 64 % 64) j + 16 := by
        rintro ⟨j', hj', h1', h2'⟩; have := newB_bound _ hr' j' hj'; omega
      have hBn := hBnone hB
      obtain ⟨h, hh, rfl⟩ : ∃ h < 2, q = ClaudeWCT.W9.T3M.topSibA (leaf % 64) j + 8 * h :=
        ⟨(q - ClaudeWCT.W9.T3M.topSibA (leaf % 64) j) / 8, by omega, by omega⟩
      rw [rowFun_none _ hBn, rowFun_some _ (rowsA_src _ hr j hj h hh), vFun_miss _ _ (by omega),
        stage7_path _ _ (by omega) (by omega),
        show 11000 + (OldW.topSibA (leaf % 64) j + 8 * h) = 2904 + (8096 + (OldW.topSibA (leaf % 64) j + 8 * h)) by omega,
        hO _ (by omega) (by omega) (by omega)]
      have eo := OldW.topPath_sib leaf ls ⟨j, by show j < 12; omega⟩
      have en := ClaudeWCT.W9.T3M.topPath_sib leaf ls ⟨j, by show j < 12; omega⟩
      simp only at eo en
      rw [OldW.topSibSlot_lo hj] at eo
      rw [ClaudeWCT.W9.T3M.topSibSlot_lo hj] at en
      rw [show (8096 : Nat) + (OldW.topSibA (leaf % 64) j + 8 * h) = OldW.layerBase 0 + (OldW.topSibA (leaf % 64) j + 8 * h) from rfl,
        OldW.win_topPath N w _ 8 (by omega), win_sub _ _ _ hh, eo, win_sub _ _ _ hh, en]
    by_cases hB : ∃ j < 6, ClaudeWCT.W9.T3M.topSibB (leaf / 64 % 64) j ≤ q ∧
        q < ClaudeWCT.W9.T3M.topSibB (leaf / 64 % 64) j + 16
    · obtain ⟨j, hj, h1, h2⟩ := hB
      obtain ⟨b1, b2⟩ := newB_bound _ hr' j hj
      obtain ⟨c1, c2⟩ := oldB_bound _ hr' j hj
      obtain ⟨h, hh, rfl⟩ : ∃ h < 2, q = ClaudeWCT.W9.T3M.topSibB (leaf / 64 % 64) j + 8 * h :=
        ⟨(q - ClaudeWCT.W9.T3M.topSibB (leaf / 64 % 64) j) / 8, by omega, by omega⟩
      rw [rowFun_some _ (rowsB_src _ hr' j hj h hh),
        rowFun_miss _ _ _ (fun e he => by have := rowsA_dst _ hr e he; omega), vFun_miss _ _ (by omega),
        stage7_path _ _ (by omega) (by omega),
        show 11000 + (OldW.topSibB (leaf / 64 % 64) j + 8 * h) = 2904 + (8096 + (OldW.topSibB (leaf / 64 % 64) j + 8 * h)) by omega,
        hO _ (by omega) (by omega) (by omega)]
      have eo := OldW.topPath_sib leaf ls ⟨j + 6, by show j + 6 < 12; omega⟩
      have en := ClaudeWCT.W9.T3M.topPath_sib leaf ls ⟨j + 6, by show j + 6 < 12; omega⟩
      simp only at eo en
      rw [OldW.topSibSlot_hi (by omega) (by omega), Nat.add_sub_cancel] at eo
      rw [ClaudeWCT.W9.T3M.topSibSlot_hi (by omega) (by omega), Nat.add_sub_cancel] at en
      rw [show (8096 : Nat) + (OldW.topSibB (leaf / 64 % 64) j + 8 * h) = OldW.layerBase 0 + (OldW.topSibB (leaf / 64 % 64) j + 8 * h) from rfl,
        OldW.win_topPath N w _ 8 (by omega), win_sub _ _ _ hh, eo, win_sub _ _ _ hh, en]
    · rw [rowFun_none _ (hBnone hB), rowFun_none _ (hAnone hA), vFun_miss _ _ (by omega),
        stage7_top _ _ (by omega) h8, ClaudeWCT.W9.T3M.topPath_zero leaf ls (by omega) (fun jj => by
          have hjj := jj.isLt
          by_cases h6 : jj.val < 6
          · rw [ClaudeWCT.W9.T3M.topSibSlot_lo h6]
            have := newA_bound _ hr jj.val h6; by_contra hc; exact hA ⟨jj.val, h6, by omega⟩
          · have h12' : jj.val < 12 := by have : height (0 : Layer) = 12 := rfl; omega
            rw [ClaudeWCT.W9.T3M.topSibSlot_hi (by omega) h12']
            have := newB_bound _ hr' (jj.val - 6) (by omega); by_contra hc; exact hB ⟨jj.val - 6, by omega, by omega⟩),
        readLE_zeros8]
      rfl
  · obtain ⟨c, rfl⟩ : ∃ c, q = 768 + c := ⟨q - 768, by omega⟩
    by_cases h50 : c < 80
    · have ht : c / 8 < 10 := by omega
      have hc : c = 8 * (c / 8) := by omega
      rw [rowFun_miss _ _ _ (fun e he => by have := rowsB_dst _ hr' e he; omega),
        rowFun_miss _ _ _ (fun e he => by have := rowsA_dst _ hr e he; omega), vFun_eq,
        show 11920 + (768 + c) = 12688 + 8 * (c / 8) by omega,
        vSrc_table50 _ ht, win_topChain N w c (by omega), hc, topChain_win50 ls _ ht, topPair_win ls _ _ (by omega)]
      rw [← hc]
      generalize htt : c / 8 = t at ht hc
      by_cases t1 : t < 2
      · rw [if_neg (by omega), if_pos t1]; dsimp only
        rw [show 12688 + 8 * t = 11920 + (768 + 8 * t) by omega, stage7_top _ _ (by omega) (by omega), readLE_zeros8] <;> rfl
      by_cases t2 : t < 4
      · rw [if_pos (by omega), if_neg t1, if_pos t2]; dsimp only
        rw [stage7_chain _ _ (by omega) (by omega),
          show 11768 + (240 + 8 * (t - 2)) = 2904 + (8864 + 64 * (53 - 50) + 48 + 8 * (t - 2)) by omega,
          hO _ (by omega) (by omega) (by omega), old_value_win N w 50 (t - 2) (by omega) (by omega),
          show 8 * (t - 2) = 8 * t - 16 by omega, show 2 * 25 = 50 from rfl, hc, hls]
      · rw [if_neg (by omega), if_neg t1, if_neg t2, if_pos (by omega)]; dsimp only
        rw [show 12688 + 8 * t = 11920 + (768 + 8 * t) by omega, stage7_top _ _ (by omega) (by omega), readLE_zeros8] <;> rfl
    obtain ⟨c, rfl⟩ : ∃ c', c = 80 + c' := ⟨c - 80, by omega⟩
    have hm : c / 104 < 25 := by omega
    have ht : c % 104 / 8 < 13 := by omega
    have hc : c = 104 * (c / 104) + 8 * (c % 104 / 8) := by omega
    rw [rowFun_miss _ _ _ (fun e he => by have := rowsB_dst _ hr' e he; omega),
      rowFun_miss _ _ _ (fun e he => by have := rowsA_dst _ hr e he; omega), vFun_eq,
      show 11920 + (768 + (80 + c)) = 12768 + 104 * (c / 104) + 8 * (c % 104 / 8) by omega,
      vSrc_table _ hm _ ht, win_topChain N w (80 + c) (by omega), hc, topChain_win ls _ _ hm ht, topPair_win ls _ _ ht]
    rw [← hc]
    generalize hmm : c / 104 = m at hm hc
    generalize htt : c % 104 / 8 = t at ht hc
    unfold vExp
    by_cases t1 : t < 2
    · rw [if_neg (by omega), if_neg (by omega), if_pos t1]; dsimp only
      rw [show 12768 + 104 * m + 8 * t = 11920 + (768 + (80 + (104 * m + 8 * t))) by omega,
        stage7_top _ _ (by omega) (by omega), readLE_zeros8] <;> rfl
    by_cases t2 : t < 4
    · rw [if_pos (by omega), if_neg t1, if_pos t2]; dsimp only
      rw [stage7_chain _ _ (by omega) (by omega),
        show 11768 + (64 * (53 - 2 * (24 - m)) + 48 + 8 * (t - 2)) =
          2904 + (8864 + 64 * (53 - 2 * (24 - m)) + 48 + 8 * (t - 2)) by omega,
        hO _ (by omega) (by omega) (by omega), old_value_win N w _ _ (by omega) (by omega),
        show 8 * (t - 2) = 8 * t - 16 by omega]
    by_cases t3 : t < 11
    · rw [if_neg (by omega), if_neg (by omega), if_neg t1, if_neg t2, if_pos t3]; dsimp only
      rw [show 12768 + 104 * m + 8 * t = 11920 + (768 + (80 + (104 * m + 8 * t))) by omega,
        stage7_top _ _ (by omega) (by omega), readLE_zeros8] <;> rfl
    · rw [if_neg (by omega), if_pos (by omega), if_neg t1, if_neg t2, if_neg t3]; dsimp only
      rw [stage7_chain _ _ (by omega) (by omega),
        show 11768 + (64 * (53 - (2 * (24 - m) + 1)) + 48 + 8 * (t - 11)) =
          2904 + (8864 + 64 * (53 - (2 * (24 - m) + 1)) + 48 + 8 * (t - 11)) by omega,
        hO _ (by omega) (by omega) (by omega), old_value_win N w _ _ (by omega) (by omega),
        show 8 * (t - 11) = 8 * t - 88 by omega]
end ClaudeWCT.W9.Machine.Expand.PostEnc
end
-- ==== merged from ClaudeWCT_W9_New_Machine_Expand_PostEncW ====
section

set_option autoImplicit false

namespace ClaudeWCT.W9.Machine.Expand.PostEnc
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3 (HashOutput Layer route readLE)
open SigGolfCandidate.T3M (window)
open ClaudeWCT.W9.Machine.Expand.PostPass
open ClaudeWCT.W9.T3M (choiceByte)
open SigGolfCandidate.T3M (pcOf RegsExcept)
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def oldWord (N : HashOutput) (w : WCT9.Witness) (o : Nat) : Word :=
  BitVec.ofNat 64 (readLE (window (OldW.witList N w) o 8))

theorem ppMem_leaf_congr (l1 l2 idx : Nat) (h : l1 % 4096 = l2 % 4096) (M : Nat → Word) :
    ppMem l1 idx M = ppMem l2 idx M := by
  rw [ppMem_eq, ppMem_eq, show l1 % 64 = l2 % 64 by omega, show l1 / 64 % 64 = l2 / 64 % 64 by omega]

theorem witEnc_word (N : HashOutput) (w : WCT9.Witness) (o : Nat) :
    (ClaudeWCT.W9.T3M.witEnc N w).extractLsb' (8 * o) 64 =
      BitVec.ofNat 64 (readLE (window (ClaudeWCT.W9.T3M.witList N w) o 8)) := by
  unfold ClaudeWCT.W9.T3M.witEnc
  exact ClaudeWCT.W9.T3M.extract_readLE_lt _ 22012 (ClaudeWCT.W9.T3M.witList_readLE_lt N w) o 8

theorem paired_word_tail (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (o : Nat)
    (h1 : 7664 ≤ o) (hc : o + 8 ≤ 11144 ∨ 11144 < o) :
    (ClaudeWCT.W9.T3M.Paired.witEnc output w).extractLsb' (8 * o) 64 =
      BitVec.ofNat 64 (readLE (window (ClaudeWCT.W9.T3M.witList output (ClaudeWCT.W9.T3M.Paired.mainWitness w)) o 8)) := by
  rw [ClaudeWCT.W9.T3M.Paired.word_witEnc_tail output w o h1 hc, witEnc_word]

theorem paired_word_choice (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    (ClaudeWCT.W9.T3M.Paired.witEnc output w).extractLsb' (8 * 11144) 64 =
      replaceByte (BitVec.ofNat 64 (readLE (window (ClaudeWCT.W9.T3M.witList output (ClaudeWCT.W9.T3M.Paired.mainWitness w)) 11144 8)))
        0 (choiceByte w.topHigh).toBitVec := by
  have e := ClaudeWCT.W9.T3M.PairedReadout.choiceWord_witEnc output w
  rw [show 8 * (8 * 1393) = 8 * 11144 by norm_num] at e
  rw [e, witEnc_word]

theorem lowSrc_old (o : Nat)
    (hr : (11128 ≤ o ∧ o < 11944) ∨ (12376 ≤ o ∧ o < 15312) ∨ (15696 ≤ o ∧ o < 18632) ∨
          (19000 ≤ o ∧ o < 21936) ∨ (21984 ≤ o ∧ o < 22016)) (h8 : o % 8 = 0) :
    8096 ≤ lowSrc o ∧ lowSrc o < 23240 ∧ lowSrc o % 8 = 0 ∧ (lowSrc o = 22312 ↔ o = 11144) := by
  unfold lowSrc; split_ifs <;> omega

theorem ppMem_witEnc (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (M : Nat → Word)
    (hF : ∀ j, j < 958 → M (2904 + 8 * j) = (ClaudeWCT.W9.T3M.Paired.witEnc output w).extractLsb' (64 * j) 64)
    (hO : ∀ j, 1012 ≤ j → j < 2905 → j ≠ 2789 →
      M (2904 + 8 * j) = oldWord output (ClaudeWCT.W9.T3M.Paired.mainWitness w) (8 * j))
    (hC : M (2904 + 8 * 2789) =
      replaceByte (oldWord output (ClaudeWCT.W9.T3M.Paired.mainWitness w) (8 * 2789)) 0 (choiceByte w.topHigh).toBitVec)
    (hleaf : leafOf (M 0x20160) % 4096 = (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 % 4096) :
    ∀ k, k < 2752 →
      ppMem (leafOf (M 0x20160)) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) M (4256 + 8 * k) =
        (ClaudeWCT.W9.T3M.Paired.witEnc output w).extractLsb' (64 * k) 64 := by
  intro k hk
  rw [ppMem_leaf_congr _ _ _ hleaf]
  by_cases hfts : k < 958
  · rw [ppMem_out _ _ _ _ (by omega), stage7_fts _ _ (by omega) (by omega), hF k hfts]
  have hO' : ∀ o, 8096 ≤ o → o < 22312 → o % 8 = 0 →
      M (2904 + o) = BitVec.ofNat 64 (readLE (window (OldW.witList output (ClaudeWCT.W9.T3M.Paired.mainWitness w)) o 8)) := by
    intro o h1 h2 h3
    have := hO (o / 8) (by omega) (by omega) (by omega)
    rwa [show 8 * (o / 8) = o by omega] at this
  rw [show 64 * k = 8 * (8 * k) by ring]
  by_cases htop : k < 1389
  · have e := top_word output (ClaudeWCT.W9.T3M.Paired.mainWitness w) M
      (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output))
      (fun o h1 h2 h3 => hO' o h1 (by omega) h3) (8 * k - 7664) (by omega) (by omega)
    rw [show 11920 + (8 * k - 7664) = 4256 + 8 * k by omega, show 7664 + (8 * k - 7664) = 8 * k by omega] at e
    rw [e, paired_word_tail output w (8 * k) (by omega) (by omega)]
  by_cases hz0 : k < 1391
  · rw [ppMem_out _ _ _ _ (by omega), stage7_gap0 _ _ (by omega) (by omega) (by omega),
      paired_word_tail output w (8 * k) (by omega) (by omega),
      ClaudeWCT.W9.T3M.win_gap0 _ _ _ _ (by omega) (by omega), readLE_zeros8] <;> rfl
  by_cases hlp1 : 1493 ≤ k ∧ k < 1547
  · have e := l1_path_word output (ClaudeWCT.W9.T3M.Paired.mainWitness w) M
      (fun o h1 h2 h3 => hO' o (by omega) (by omega) h3) (8 * k - 11944) (by omega) (by omega)
    rw [show 16200 + (8 * k - 11944) = 4256 + 8 * k by omega, show 11944 + (8 * k - 11944) = 8 * k by omega] at e
    rw [e, paired_word_tail output w (8 * k) (by omega) (by omega)]
  by_cases hlp2 : 1914 ≤ k ∧ k < 1962
  · have e := l2_path_word output (ClaudeWCT.W9.T3M.Paired.mainWitness w) M
      (fun o h1 h2 h3 => hO' o (by omega) (by omega) h3) (8 * k - 15312) (by omega) (by omega)
    rw [show 19568 + (8 * k - 15312) = 4256 + 8 * k by omega, show 15312 + (8 * k - 15312) = 8 * k by omega] at e
    rw [e, paired_word_tail output w (8 * k) (by omega) (by omega)]
  by_cases hlp3 : 2329 ≤ k ∧ k < 2375
  · have e := l3_path_word output (ClaudeWCT.W9.T3M.Paired.mainWitness w) M
      (fun o h1 h2 h3 => hO' o (by omega) (by omega) h3) (8 * k - 18632) (by omega) (by omega)
    rw [show 22888 + (8 * k - 18632) = 4256 + 8 * k by omega, show 18632 + (8 * k - 18632) = 8 * k by omega] at e
    rw [e, paired_word_tail output w (8 * k) (by omega) (by omega)]
  by_cases hz1 : 2742 ≤ k ∧ k < 2748
  · rw [ppMem_out _ _ _ _ (by omega), stage7_gap1 _ _ (by omega) (by omega) (by omega),
      paired_word_tail output w (8 * k) (by omega) (by omega),
      ClaudeWCT.W9.T3M.win_gap1 _ _ _ _ (by omega) (by omega), readLE_zeros8] <;> rfl
  · have hr : (11128 ≤ 8 * k ∧ 8 * k < 11944) ∨ (12376 ≤ 8 * k ∧ 8 * k < 15312) ∨
        (15696 ≤ 8 * k ∧ 8 * k < 18632) ∨ (19000 ≤ 8 * k ∧ 8 * k < 21936) ∨
        (21984 ≤ 8 * k ∧ 8 * k < 22016) := by omega
    obtain ⟨b1, b2, b3, b4⟩ := lowSrc_old (8 * k) hr (by omega)
    rw [ppMem_out _ _ _ _ (by omega), stage7_low _ _ hr (by omega)]
    by_cases hch : k = 1393
    · subst hch
      have hd : lowSrc (8 * 1393) = 8 * 2789 := by unfold lowSrc; norm_num
      rw [hd, hC, oldWord, ← hd, ← lower_window output (ClaudeWCT.W9.T3M.Paired.mainWitness w) (8 * 1393) hr (by norm_num),
        show 8 * 1393 = 11144 by norm_num, paired_word_choice]
    · have hne : lowSrc (8 * k) ≠ 22312 := fun h => hch (by have := b4.mp h; omega)
      have := hO (lowSrc (8 * k) / 8) (by omega) (by omega) (by omega)
      rw [show 8 * (lowSrc (8 * k) / 8) = lowSrc (8 * k) by omega] at this
      rw [this, oldWord, ← lower_window output (ClaudeWCT.W9.T3M.Paired.mainWitness w) (8 * k) hr (by omega),
        paired_word_tail output w (8 * k) (by omega) (by omega)]

theorem fts_word_window (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (j : Nat)
    (hj : j < 958) :
    BitVec.ofNat 64 (readLE (window (ClaudeWCT.W9.T3M.Paired.witList output w) (8 * j) 8)) =
      (ClaudeWCT.W9.T3M.Paired.witEnc output w).extractLsb' (64 * j) 64 := by
  unfold ClaudeWCT.W9.T3M.Paired.witEnc
  rw [show 64 * j = 8 * (8 * j) by ring, show (64 : Nat) = 8 * 8 from rfl,
    ClaudeWCT.W9.T3M.PairedReadout.extract_readLE _ 22012 (8 * j) 8 (by omega)]
  rfl

theorem pp_witEnc (s : MachineState) (hpc : s.pc = pcOf 49400) (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness)
    (hF : ∀ j, j < 958 → s.getMem (BitVec.ofNat 64 (2904 + 8 * j)) = (ClaudeWCT.W9.T3M.Paired.witEnc output w).extractLsb' (64 * j) 64)
    (hO : ∀ j, 1012 ≤ j → j < 2905 → j ≠ 2789 →
      s.getMem (BitVec.ofNat 64 (2904 + 8 * j)) = oldWord output (ClaudeWCT.W9.T3M.Paired.mainWitness w) (8 * j))
    (hC : s.getMem (BitVec.ofNat 64 (2904 + 8 * 2789)) =
      replaceByte (oldWord output (ClaudeWCT.W9.T3M.Paired.mainWitness w) (8 * 2789)) 0 (choiceByte w.topHigh).toBitVec)
    (hleaf : leafOf (s.getMem (BitVec.ofNat 64 0x20160)) % 4096 = (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 % 4096)
    (hidx : s.getMem (BitVec.ofNat 64 0x20550) = BitVec.ofNat 64 (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output))) :
    ∃ t, Steps SigGolfCandidate.T3M.Images.expandImage s 18244 ppCycles t ∧ t.pc = pcOf 44961 ∧
      RegsExcept s t [.x6, .x7, .x10, .x28, .x29, .x30] ∧
      (∀ k, k < 2752 → t.getMem (BitVec.ofNat 64 (4256 + 8 * k)) = (ClaudeWCT.W9.T3M.Paired.witEnc output w).extractLsb' (64 * k) 64) ∧
      ∀ A < 2 ^ 64, t.getMem (BitVec.ofNat 64 A) =
        ppMem (leafOf (s.getMem (BitVec.ofNat 64 0x20160))) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output))
          (fun B => s.getMem (BitVec.ofNat 64 B)) A := by
  obtain ⟨t, st, tp, tr, tm⟩ := pp_spec s hpc _ (SigGolfCandidate.T3.hyperIndex_lt _) hidx
  refine ⟨t, st, tp, tr, fun k hk => ?_, tm⟩
  rw [tm (4256 + 8 * k) (by omega)]
  exact ppMem_witEnc output w (fun B => s.getMem (BitVec.ofNat 64 B)) hF hO hC hleaf k hk

theorem ppMem_scratch (leaf idx : Nat) (M : Nat → Word) (A : Nat) (h1 : 0x66700 ≤ A) (h2 : A < 0x66760) :
    ppMem leaf idx M A = M A :=
  ppMem_high leaf idx M A (by omega) (Or.inl (by omega))

theorem pp_scratch (s t : MachineState) (idx : Nat)
    (tm : ∀ A < 2 ^ 64, t.getMem (BitVec.ofNat 64 A) =
      ppMem (leafOf (s.getMem (BitVec.ofNat 64 0x20160))) idx (fun B => s.getMem (BitVec.ofNat 64 B)) A)
    (A : Nat) (h1 : 0x66700 ≤ A) (h2 : A < 0x66760) :
    t.getMem (BitVec.ofNat 64 A) = s.getMem (BitVec.ofNat 64 A) := by
  rw [tm A (by omega), ppMem_scratch _ _ _ _ h1 h2]

end ClaudeWCT.W9.Machine.Expand.PostEnc
end
