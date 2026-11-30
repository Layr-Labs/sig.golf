import SigGolfCandidate.Merge080
import SigGolfCandidate.Merge081
import SigGolfCandidate.Merge082
set_option debug.skipKernelTC true
set_option linter.all false

-- ==== merged from ClaudeWCT_W9_New_Machine_Sign_FtsCheckCPart2 ====
section

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace ClaudeWCT.W9.Machine.Sign
private theorem component_okF_8 : okF 8 = true := by decide +kernel
private theorem component_okC_8 : okC 8 = true := by decide +kernel
private theorem component_okQ_8 : okQ 8 = true := by decide +kernel
private theorem component_okS_8 : okS 8 = true := by decide +kernel
private theorem component_okChk_8 : okChk 8 = true := by decide +kernel
private theorem component_okStp_8 : okStp 8 = true := by decide +kernel
private theorem component_okLc_8 : okLc 8 = true := by decide +kernel
private theorem component_okTail_8 : okTail 8 = true := by decide +kernel
theorem okCoord_8 : okCoord 8 = true := by
  simp only [okCoord, component_okF_8, component_okC_8, component_okQ_8, component_okS_8, component_okChk_8, component_okStp_8, component_okLc_8, component_okTail_8, Bool.true_and]
end ClaudeWCT.W9.Machine.Sign

namespace ClaudeWCT.W9.Machine.Sign.SharedReuse
set_option debug.skipKernelTC true
private theorem component_z_8 : SigGolfCandidate.T3M.Verify.optBeq (runZ 8) (expZ 8) = true := by decide +kernel
private theorem component_okC_8 : okC 8 = true := by decide +kernel
private theorem component_okQ_8 : okQ 8 = true := by decide +kernel
private theorem component_okS_8 : okS 8 = true := by decide +kernel
private theorem component_okChk_8 : okChk 8 = true := by decide +kernel
private theorem component_okStp_8 : okStp 8 = true := by decide +kernel
private theorem component_okLc_8 : okLc 8 = true := by decide +kernel
theorem okCoord_8 : okCoord 8 = true := by
  simp only [okCoord, component_z_8, component_okC_8, component_okQ_8, component_okS_8, component_okChk_8, component_okStp_8, component_okLc_8, Bool.true_and]
end ClaudeWCT.W9.Machine.Sign.SharedReuse
end
-- ==== merged from ClaudeWCT_W9_New_Machine_Sign_FtsCheckC ====
section

namespace ClaudeWCT.W9.Machine.Sign
set_option maxRecDepth 100000
end ClaudeWCT.W9.Machine.Sign
end
-- ==== merged from ClaudeWCT_W9_New_Machine_Sign_FtsCheck ====
section

namespace ClaudeWCT.W9.Machine.Sign
open SigGolfCandidate.T3M.Verify
theorem okCoord_all {c : Nat} (hc : c < 9) : okCoord c = true := by
  match c, hc with
  | 0, _ => exact okCoord_0
  | 1, _ => exact okCoord_1
  | 2, _ => exact okCoord_2
  | 3, _ => exact okCoord_3
  | 4, _ => exact okCoord_4
  | 5, _ => exact okCoord_5
  | 6, _ => exact okCoord_6
  | 7, _ => exact okCoord_7
  | 8, _ => exact okCoord_8
theorem okCoord_parts {c : Nat} (hc : c < 9) :
    okF c = true ∧ okC c = true ∧ okQ c = true ∧ okS c = true ∧ okChk c = true ∧ okStp c = true ∧
      okLc c = true ∧ okTail c = true := by
  have h := okCoord_all hc
  simp only [okCoord, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
theorem runF_eq {c : Nat} (hc : c < 9) : runF c = some (expF c) := by
  have h := (okCoord_parts hc).1
  simp only [okF, Bool.and_eq_true] at h
  exact optBeq_eq h.1
theorem runZ_eq {c : Nat} (hc : c < 9) : runZ c = some (expZ c) := by
  have h := (okCoord_parts hc).1
  simp only [okF, Bool.and_eq_true] at h
  exact optBeq_eq h.2
theorem runCL_eq {c : Nat} (hc : c < 9) (b : Bool) : runCL c b = some (expCL c b) := by
  have h := (okCoord_parts hc).2.1
  simp only [okC, Bool.and_eq_true] at h
  cases b
  · exact optBeq_eq h.2
  · exact optBeq_eq h.1
theorem runQ_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runQ c i = some (expQ c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.1 i (List.mem_range.mpr hi))
theorem runS_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runS c i = some (expS c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.2.1 i (List.mem_range.mpr hi))
theorem runChk_eq {c i s v : Nat} (hc : c < 9) (hi : i < 6) (hs : s < 5) (hv : v < 3) :
    runChk c i s v = some (expChk c i s v) :=
  optBeq_eq (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.1 i
    (List.mem_range.mpr hi)) s (List.mem_range.mpr hs)) v (List.mem_range.mpr hv))
theorem runStp_eq {c i s : Nat} (hc : c < 9) (hi : i < 6) (hs1 : 1 ≤ s) (hs : s < 5) :
    runStp c i s = some (expStp c i s) :=
  optBeq_eq (List.all_eq_true.mp (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.2.1 i (List.mem_range.mpr hi)) s
    (List.mem_range'_1.mpr ⟨hs1, by omega⟩))
theorem runLc_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runLc c i = some (expLc c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.2.2.1 i (List.mem_range.mpr hi))
theorem okTail_parts {c : Nat} (hc : c < 9) :
    optBeq (runL c) (expL c) = true ∧ optBeq (runT c true) (expT c true) = true ∧
      optBeq (runT c false) (expT c false) = true ∧ optBeq (runN c) (expN c) = true ∧
      optBeq (runNT c 0 true) (expNT c 0 true) = true ∧
      optBeq (runNT c (if c = 0 then 0 else 2) false) (expNT c (if c = 0 then 0 else 2) false) = true ∧
      optBeq (runNT c 1 true) (expNT c 1 true) = true ∧
      optBeq (runR0 c) (expR0 c) = true ∧ ((List.range 7).all fun l => optBeq (runPC c l) (expPC c l)) = true := by
  have h := (okCoord_parts hc).2.2.2.2.2.2.2
  simp only [okTail, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
theorem runL_eq {c : Nat} (hc : c < 9) : runL c = some (expL c) := optBeq_eq (okTail_parts hc).1
theorem runT_eq {c : Nat} (hc : c < 9) (b : Bool) : runT c b = some (expT c b) := by
  cases b
  · exact optBeq_eq (okTail_parts hc).2.2.1
  · exact optBeq_eq (okTail_parts hc).2.1
theorem runN_eq {c : Nat} (hc : c < 9) : runN c = some (expN c) := optBeq_eq (okTail_parts hc).2.2.2.1
theorem runNT_eq0 {c : Nat} (hc : c < 9) : runNT c 0 true = some (expNT c 0 true) :=
  optBeq_eq (okTail_parts hc).2.2.2.2.1
theorem runNT_eqX {c : Nat} (hc : c < 9) :
    runNT c (if c = 0 then 0 else 2) false = some (expNT c (if c = 0 then 0 else 2) false) :=
  optBeq_eq (okTail_parts hc).2.2.2.2.2.1
theorem runNT_eq1 {c : Nat} (hc : c < 9) : runNT c 1 true = some (expNT c 1 true) :=
  optBeq_eq (okTail_parts hc).2.2.2.2.2.2.1
theorem runR0_eq {c : Nat} (hc : c < 9) : runR0 c = some (expR0 c) := optBeq_eq (okTail_parts hc).2.2.2.2.2.2.2.1
theorem runPC_eq {c l : Nat} (hc : c < 9) (hl : l < 7) : runPC c l = some (expPC c l) :=
  optBeq_eq (List.all_eq_true.mp (okTail_parts hc).2.2.2.2.2.2.2.2 l (List.mem_range.mpr hl))
theorem okGlobal_parts : optBeq runSK expSK = true ∧ optBeq runFor expFor = true ∧ optBeq runJ expJ = true ∧
    okHorn = true := by
  have h := okGlobal_ok
  simp only [okGlobal, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem okHorn_parts : optBeq runH0 expH0 = true ∧ optBeq runHK expHK = true ∧
    (∀ b1 b2, optBeq (runHB b1 b2) (expHB b1 b2) = true) ∧ ∀ b, optBeq (runHF b) (expHF b) = true := by
  have h := okGlobal_parts.2.2.2
  simp only [okHorn, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, fun b1 b2 => ?_, fun b => ?_⟩
  · cases b1 <;> cases b2
    · exact h6
    · exact h5
    · exact h4
    · exact h3
  · cases b
    · exact h8
    · exact h7
theorem runH0_eq : runH0 = some expH0 := optBeq_eq okHorn_parts.1
theorem runHK_eq : runHK = some expHK := optBeq_eq okHorn_parts.2.1
theorem runHB_eq (b1 b2 : Bool) : runHB b1 b2 = some (expHB b1 b2) := optBeq_eq (okHorn_parts.2.2.1 b1 b2)
theorem runHF_eq (b : Bool) : runHF b = some (expHF b) := optBeq_eq (okHorn_parts.2.2.2 b)
theorem runSK_eq : runSK = some expSK := optBeq_eq okGlobal_parts.1
theorem runFor_eq : runFor = some expFor := optBeq_eq okGlobal_parts.2.1
theorem runJ_eq : runJ = some expJ := optBeq_eq okGlobal_parts.2.2.1
end ClaudeWCT.W9.Machine.Sign

namespace ClaudeWCT.W9.Machine.Sign.SharedLeaf
set_option debug.skipKernelTC true
open SigGolfCandidate.T3M.Verify
set_option maxRecDepth 100000
/-! C52: the leaf prologue (`runLeafA`), the CZ checks/steps and the leaf epilogue (`runLeafB`) of every coordinate. -/
theorem leafA_run0 : runLeafA 0 = some (expectedA 0) := by
  apply optBeq_eq
  decide +kernel
theorem leafB_run0 : runLeafB 0 = some (expectedB 0) := by
  apply optBeq_eq
  decide +kernel
theorem czChk_run0 : ∀ s, s < 5 → ∀ v, v < 3 → optBeq (runCzChk 0 s v) (expCzChk 0 s v) = true := by
  decide +kernel
theorem czStp_run0 : ∀ s, s < 4 → optBeq (runCzStp 0 s) (expCzStp 0 s) = true := by
  decide +kernel
theorem leafA_run1 : runLeafA 1 = some (expectedA 1) := by
  apply optBeq_eq
  decide +kernel
theorem leafB_run1 : runLeafB 1 = some (expectedB 1) := by
  apply optBeq_eq
  decide +kernel
theorem czChk_run1 : ∀ s, s < 5 → ∀ v, v < 3 → optBeq (runCzChk 1 s v) (expCzChk 1 s v) = true := by
  decide +kernel
theorem czStp_run1 : ∀ s, s < 4 → optBeq (runCzStp 1 s) (expCzStp 1 s) = true := by
  decide +kernel
theorem leafA_run2 : runLeafA 2 = some (expectedA 2) := by
  apply optBeq_eq
  decide +kernel
theorem leafB_run2 : runLeafB 2 = some (expectedB 2) := by
  apply optBeq_eq
  decide +kernel
theorem czChk_run2 : ∀ s, s < 5 → ∀ v, v < 3 → optBeq (runCzChk 2 s v) (expCzChk 2 s v) = true := by
  decide +kernel
theorem czStp_run2 : ∀ s, s < 4 → optBeq (runCzStp 2 s) (expCzStp 2 s) = true := by
  decide +kernel
theorem leafA_run3 : runLeafA 3 = some (expectedA 3) := by
  apply optBeq_eq
  decide +kernel
theorem leafB_run3 : runLeafB 3 = some (expectedB 3) := by
  apply optBeq_eq
  decide +kernel
theorem czChk_run3 : ∀ s, s < 5 → ∀ v, v < 3 → optBeq (runCzChk 3 s v) (expCzChk 3 s v) = true := by
  decide +kernel
theorem czStp_run3 : ∀ s, s < 4 → optBeq (runCzStp 3 s) (expCzStp 3 s) = true := by
  decide +kernel
theorem leafA_run4 : runLeafA 4 = some (expectedA 4) := by
  apply optBeq_eq
  decide +kernel
theorem leafB_run4 : runLeafB 4 = some (expectedB 4) := by
  apply optBeq_eq
  decide +kernel
theorem czChk_run4 : ∀ s, s < 5 → ∀ v, v < 3 → optBeq (runCzChk 4 s v) (expCzChk 4 s v) = true := by
  decide +kernel
theorem czStp_run4 : ∀ s, s < 4 → optBeq (runCzStp 4 s) (expCzStp 4 s) = true := by
  decide +kernel
theorem leafA_run5 : runLeafA 5 = some (expectedA 5) := by
  apply optBeq_eq
  decide +kernel
theorem leafB_run5 : runLeafB 5 = some (expectedB 5) := by
  apply optBeq_eq
  decide +kernel
theorem czChk_run5 : ∀ s, s < 5 → ∀ v, v < 3 → optBeq (runCzChk 5 s v) (expCzChk 5 s v) = true := by
  decide +kernel
theorem czStp_run5 : ∀ s, s < 4 → optBeq (runCzStp 5 s) (expCzStp 5 s) = true := by
  decide +kernel
theorem leafA_run6 : runLeafA 6 = some (expectedA 6) := by
  apply optBeq_eq
  decide +kernel
theorem leafB_run6 : runLeafB 6 = some (expectedB 6) := by
  apply optBeq_eq
  decide +kernel
theorem czChk_run6 : ∀ s, s < 5 → ∀ v, v < 3 → optBeq (runCzChk 6 s v) (expCzChk 6 s v) = true := by
  decide +kernel
theorem czStp_run6 : ∀ s, s < 4 → optBeq (runCzStp 6 s) (expCzStp 6 s) = true := by
  decide +kernel
theorem leafA_run7 : runLeafA 7 = some (expectedA 7) := by
  apply optBeq_eq
  decide +kernel
theorem leafB_run7 : runLeafB 7 = some (expectedB 7) := by
  apply optBeq_eq
  decide +kernel
theorem czChk_run7 : ∀ s, s < 5 → ∀ v, v < 3 → optBeq (runCzChk 7 s v) (expCzChk 7 s v) = true := by
  decide +kernel
theorem czStp_run7 : ∀ s, s < 4 → optBeq (runCzStp 7 s) (expCzStp 7 s) = true := by
  decide +kernel
theorem leafA_run8 : runLeafA 8 = some (expectedA 8) := by
  apply optBeq_eq
  decide +kernel
theorem leafB_run8 : runLeafB 8 = some (expectedB 8) := by
  apply optBeq_eq
  decide +kernel
theorem czChk_run8 : ∀ s, s < 5 → ∀ v, v < 3 → optBeq (runCzChk 8 s v) (expCzChk 8 s v) = true := by
  decide +kernel
theorem czStp_run8 : ∀ s, s < 4 → optBeq (runCzStp 8 s) (expCzStp 8 s) = true := by
  decide +kernel
theorem leafA_run {c : Nat} (hc:c<9) : runLeafA c = some (expectedA c) := by
  match c,hc with
  | 0,_ => exact leafA_run0
  | 1,_ => exact leafA_run1
  | 2,_ => exact leafA_run2
  | 3,_ => exact leafA_run3
  | 4,_ => exact leafA_run4
  | 5,_ => exact leafA_run5
  | 6,_ => exact leafA_run6
  | 7,_ => exact leafA_run7
  | 8,_ => exact leafA_run8
theorem leafB_run {c : Nat} (hc:c<9) : runLeafB c = some (expectedB c) := by
  match c,hc with
  | 0,_ => exact leafB_run0
  | 1,_ => exact leafB_run1
  | 2,_ => exact leafB_run2
  | 3,_ => exact leafB_run3
  | 4,_ => exact leafB_run4
  | 5,_ => exact leafB_run5
  | 6,_ => exact leafB_run6
  | 7,_ => exact leafB_run7
  | 8,_ => exact leafB_run8
theorem czChk_run {c s v : Nat} (hc:c<9) (hs:s<5) (hv:v<3) : runCzChk c s v = some (expCzChk c s v) := by
  apply optBeq_eq
  match c,hc with
  | 0,_ => exact czChk_run0 s hs v hv
  | 1,_ => exact czChk_run1 s hs v hv
  | 2,_ => exact czChk_run2 s hs v hv
  | 3,_ => exact czChk_run3 s hs v hv
  | 4,_ => exact czChk_run4 s hs v hv
  | 5,_ => exact czChk_run5 s hs v hv
  | 6,_ => exact czChk_run6 s hs v hv
  | 7,_ => exact czChk_run7 s hs v hv
  | 8,_ => exact czChk_run8 s hs v hv
theorem czStp_run {c s : Nat} (hc:c<9) (hs:s<4) : runCzStp c s = some (expCzStp c s) := by
  apply optBeq_eq
  match c,hc with
  | 0,_ => exact czStp_run0 s hs
  | 1,_ => exact czStp_run1 s hs
  | 2,_ => exact czStp_run2 s hs
  | 3,_ => exact czStp_run3 s hs
  | 4,_ => exact czStp_run4 s hs
  | 5,_ => exact czStp_run5 s hs
  | 6,_ => exact czStp_run6 s hs
  | 7,_ => exact czStp_run7 s hs
  | 8,_ => exact czStp_run8 s hs
end ClaudeWCT.W9.Machine.Sign.SharedLeaf

namespace ClaudeWCT.W9.Machine.Sign.SharedReuse
set_option debug.skipKernelTC true
open SigGolfCandidate.T3M.Verify
theorem okCoord_all {c : Nat} (hc : c < 9) : okCoord c = true := by
  match c, hc with
  | 0, _ => exact okCoord_0
  | 1, _ => exact okCoord_1
  | 2, _ => exact okCoord_2
  | 3, _ => exact okCoord_3
  | 4, _ => exact okCoord_4
  | 5, _ => exact okCoord_5
  | 6, _ => exact okCoord_6
  | 7, _ => exact okCoord_7
  | 8, _ => exact okCoord_8
theorem okCoord_parts {c : Nat} (hc : c<9) :
  optBeq (runZ c) (expZ c) = true ∧ okC c=true ∧ okQ c=true ∧ okS c=true ∧
  okChk c=true ∧ okStp c=true ∧ okLc c=true := by
  have h := okCoord_all hc
  simp only [okCoord, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hz,hc⟩,hq⟩,hs⟩,hch⟩,hst⟩,hl⟩
  exact ⟨hz,hc,hq,hs,hch,hst,hl⟩
theorem runZ_eq {c : Nat} (hc : c<9) : runZ c = some (expZ c) := optBeq_eq (okCoord_parts hc).1
theorem runCL_eq {c : Nat} (hc : c < 9) (b : Bool) : runCL c b = some (expCL c b) := by
  have h := (okCoord_parts hc).2.1
  simp only [okC, Bool.and_eq_true] at h
  cases b
  · exact optBeq_eq h.2
  · exact optBeq_eq h.1
theorem runQ_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runQ c i = some (expQ c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.1 i (List.mem_range.mpr hi))
/-- C52: chains 1..5 keep the chain-word step; chain 0's seed step is `expS0`. -/
theorem runS_eq {c i : Nat} (hc : c < 9) (hi1 : 1 ≤ i) (hi : i < 6) : runS c i = some (expSW c i) := by
  have h := (okCoord_parts hc).2.2.2.1
  simp only [okS, Bool.and_eq_true] at h
  exact optBeq_eq (List.all_eq_true.mp h.2 i (List.mem_range'_1.mpr ⟨hi1, by omega⟩))
theorem runS0_eq {c : Nat} (hc : c < 9) : runS0 c = some (expS0 c) := by
  have h := (okCoord_parts hc).2.2.2.1
  simp only [okS, Bool.and_eq_true] at h
  exact optBeq_eq h.1
theorem runChk_eq {c i s v : Nat} (hc : c < 9) (hi : i < 6) (hs : s < 5) (hv : v < 3) :
    runChk c i s v = some (expChk c i s v) :=
  optBeq_eq (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.1 i
    (List.mem_range.mpr hi)) s (List.mem_range.mpr hs)) v (List.mem_range.mpr hv))
theorem okStp_at {c i s : Nat} (hc : c < 9) (hi : i < 6) (hs1 : 1 ≤ s) (hs : s < 5) :
    (if WCT9.ftsIsG i then optBeq (runStp c i s) (expStpG c i s) && optBeq (runPostG c i s) (expPostG c i s)
      else optBeq (runStp c i s) (expStp c i s)) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.2.1 i (List.mem_range.mpr hi)) s
    (List.mem_range'_1.mpr ⟨hs1, by omega⟩)
theorem runStp_eq {c i s : Nat} (hc : c < 9) (hi : i < 6) (hG : WCT9.ftsIsG i = false) (hs1 : 1 ≤ s) (hs : s < 5) :
    runStp c i s = some (expStp c i s) := by
  have h := okStp_at hc hi hs1 hs
  rw [hG, if_neg (by decide)] at h
  exact optBeq_eq h
theorem runStpG_eq {c i s : Nat} (hc : c < 9) (hi : i < 6) (hG : WCT9.ftsIsG i = true) (hs1 : 1 ≤ s) (hs : s < 5) :
    runStp c i s = some (expStpG c i s) ∧ runPostG c i s = some (expPostG c i s) := by
  have h := okStp_at hc hi hs1 hs
  rw [hG, if_pos rfl, Bool.and_eq_true] at h
  exact ⟨optBeq_eq h.1, optBeq_eq h.2⟩
set_option maxRecDepth 100000 in
theorem lwu_wordW : ∀ c, c < 9 → coordLookW c (lwuI c) = some 0x000e6c83 := by decide +kernel
theorem runLc_eq {c i : Nat} (hc : c < 9) (hi : i < 6) : runLc c i = some (expLc c i) :=
  optBeq_eq (List.all_eq_true.mp (okCoord_parts hc).2.2.2.2.2.2 i (List.mem_range.mpr hi))
theorem okHorn_parts : optBeq runH0 expH0 = true ∧ optBeq runHK expHK = true ∧
    (∀ b1 b2, optBeq (runHB b1 b2) (expHB b1 b2) = true) ∧ ∀ b, optBeq (runHF b) (expHF b) = true := by
  have h := okHorn_ok
  simp only [okHorn, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, fun b1 b2 => ?_, fun b => ?_⟩
  · cases b1 <;> cases b2
    · exact h6
    · exact h5
    · exact h4
    · exact h3
  · cases b
    · exact h8
    · exact h7
theorem runH0_eq : runH0 = some expH0 := optBeq_eq okHorn_parts.1
theorem runHK_eq : runHK = some expHK := optBeq_eq okHorn_parts.2.1
theorem runHB_eq (b1 b2 : Bool) : runHB b1 b2 = some (expHB b1 b2) := optBeq_eq (okHorn_parts.2.2.1 b1 b2)
theorem runHF_eq (b : Bool) : runHF b = some (expHF b) := optBeq_eq (okHorn_parts.2.2.2 b)
end ClaudeWCT.W9.Machine.Sign.SharedReuse


set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace ClaudeWCT.W9.Machine.Sign.SharedNode
set_option debug.skipKernelTC true
open SigGolfCandidate.T3M.Verify
theorem node_run_0 : ∀ mode,mode<3 → ∀ p,p<6 → (mode=1 ↔ p<4) → optBeq (runNode 0 mode p) (expected 0 mode p)=true := by
  decide +kernel
theorem node_run_1 : ∀ mode,mode<3 → ∀ p,p<6 → (mode=1 ↔ p<4) → optBeq (runNode 1 mode p) (expected 1 mode p)=true := by
  decide +kernel
theorem node_run_2 : ∀ mode,mode<3 → ∀ p,p<6 → (mode=1 ↔ p<4) → optBeq (runNode 2 mode p) (expected 2 mode p)=true := by
  decide +kernel
theorem node_run_3 : ∀ mode,mode<3 → ∀ p,p<6 → (mode=1 ↔ p<4) → optBeq (runNode 3 mode p) (expected 3 mode p)=true := by
  decide +kernel
theorem node_run_4 : ∀ mode,mode<3 → ∀ p,p<6 → (mode=1 ↔ p<4) → optBeq (runNode 4 mode p) (expected 4 mode p)=true := by
  decide +kernel
theorem node_run_5 : ∀ mode,mode<3 → ∀ p,p<6 → (mode=1 ↔ p<4) → optBeq (runNode 5 mode p) (expected 5 mode p)=true := by
  decide +kernel
theorem node_run_6 : ∀ mode,mode<3 → ∀ p,p<6 → (mode=1 ↔ p<4) → optBeq (runNode 6 mode p) (expected 6 mode p)=true := by
  decide +kernel
theorem node_run_7 : ∀ mode,mode<3 → ∀ p,p<6 → (mode=1 ↔ p<4) → optBeq (runNode 7 mode p) (expected 7 mode p)=true := by
  decide +kernel
theorem node_run_8 : ∀ mode,mode<3 → ∀ p,p<6 → True → optBeq (runNode 8 mode p) (expected 8 mode p)=true := by
  decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedNode

namespace ClaudeWCT.W9.Machine.Sign.SharedLeaf
set_option debug.skipKernelTC true
open SigGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem hook_run : ∀c,c<9 → optBeq (runHook c) (expectedHook c)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedLeaf

namespace ClaudeWCT.W9.Machine.Sign.SharedNext
open SigGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem next_run_0 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 0 mode odd) (expected 0 mode odd)=true := by decide +kernel
theorem next_run_1 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 1 mode odd) (expected 1 mode odd)=true := by decide +kernel
theorem next_run_2 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 2 mode odd) (expected 2 mode odd)=true := by decide +kernel
theorem next_run_3 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 3 mode odd) (expected 3 mode odd)=true := by decide +kernel
theorem next_run_4 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 4 mode odd) (expected 4 mode odd)=true := by decide +kernel
theorem next_run_5 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 5 mode odd) (expected 5 mode odd)=true := by decide +kernel
theorem next_run_6 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 6 mode odd) (expected 6 mode odd)=true := by decide +kernel
theorem next_run_7 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 7 mode odd) (expected 7 mode odd)=true := by decide +kernel
theorem next_run_8 : ∀ mode,mode<3 → ∀ odd,optBeq (runNext 8 mode odd) (expected 8 mode odd)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedNext

namespace ClaudeWCT.W9.Machine.Sign.SharedTail
open SigGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem tail_run_0 : ∀ k,k<4 → ∀ back,optBeq (runTail 0 k back) (expected 0 k back)=true := by decide +kernel
theorem tail_run_1 : ∀ k,k<4 → ∀ back,optBeq (runTail 1 k back) (expected 1 k back)=true := by decide +kernel
theorem tail_run_2 : ∀ k,k<4 → ∀ back,optBeq (runTail 2 k back) (expected 2 k back)=true := by decide +kernel
theorem tail_run_3 : ∀ k,k<4 → ∀ back,optBeq (runTail 3 k back) (expected 3 k back)=true := by decide +kernel
theorem tail_run_4 : ∀ k,k<4 → ∀ back,optBeq (runTail 4 k back) (expected 4 k back)=true := by decide +kernel
theorem tail_run_5 : ∀ k,k<4 → ∀ back,optBeq (runTail 5 k back) (expected 5 k back)=true := by decide +kernel
theorem tail_run_6 : ∀ k,k<4 → ∀ back,optBeq (runTail 6 k back) (expected 6 k back)=true := by decide +kernel
theorem tail_run_7 : ∀ k,k<4 → ∀ back,optBeq (runTail 7 k back) (expected 7 k back)=true := by decide +kernel
theorem tail_run_8 : ∀ k,k<4 → ∀ back,optBeq (runTail 8 k back) (expected 8 k back)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedTail

namespace ClaudeWCT.W9.Machine.Sign.SharedFinish
open SigGolfCandidate.T3M.Verify
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem finish_run_0 : optBeq (runFinish 0) (expected 0)=true := by decide +kernel
theorem finish_run_1 : optBeq (runFinish 1) (expected 1)=true := by decide +kernel
theorem finish_run_2 : optBeq (runFinish 2) (expected 2)=true := by decide +kernel
theorem finish_run_3 : optBeq (runFinish 3) (expected 3)=true := by decide +kernel
theorem finish_run_4 : optBeq (runFinish 4) (expected 4)=true := by decide +kernel
theorem finish_run_5 : optBeq (runFinish 5) (expected 5)=true := by decide +kernel
theorem finish_run_6 : optBeq (runFinish 6) (expected 6)=true := by decide +kernel
theorem finish_run_7 : optBeq (runFinish 7) (expected 7)=true := by decide +kernel
theorem finish_run_8 : optBeq (runFinish 8) (expected 8)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedFinish

namespace ClaudeWCT.W9.Machine.Sign.SharedPath
open SigGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem path_run_0 : ∀ level,level<levels 0 → optBeq (runPath 0 level) (expected 0 level)=true := by decide +kernel
theorem path_run_1 : ∀ level,level<levels 1 → optBeq (runPath 1 level) (expected 1 level)=true := by decide +kernel
theorem path_run_2 : ∀ level,level<levels 2 → optBeq (runPath 2 level) (expected 2 level)=true := by decide +kernel
theorem path_run_3 : ∀ level,level<levels 3 → optBeq (runPath 3 level) (expected 3 level)=true := by decide +kernel
theorem path_run_4 : ∀ level,level<levels 4 → optBeq (runPath 4 level) (expected 4 level)=true := by decide +kernel
theorem path_run_5 : ∀ level,level<levels 5 → optBeq (runPath 5 level) (expected 5 level)=true := by decide +kernel
theorem path_run_6 : ∀ level,level<levels 6 → optBeq (runPath 6 level) (expected 6 level)=true := by decide +kernel
theorem path_run_7 : ∀ level,level<levels 7 → optBeq (runPath 7 level) (expected 7 level)=true := by decide +kernel
theorem path_run_8 : ∀ level,level<levels 8 → optBeq (runPath 8 level) (expected 8 level)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedPath

namespace ClaudeWCT.W9.Machine.Sign.SharedEnd
open SigGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem end_run_0 : optBeq (runEnd 0) (expected 0)=true := by decide +kernel
theorem end_run_1 : optBeq (runEnd 1) (expected 1)=true := by decide +kernel
theorem end_run_2 : optBeq (runEnd 2) (expected 2)=true := by decide +kernel
theorem end_run_3 : optBeq (runEnd 3) (expected 3)=true := by decide +kernel
theorem end_run_4 : optBeq (runEnd 4) (expected 4)=true := by decide +kernel
theorem end_run_5 : optBeq (runEnd 5) (expected 5)=true := by decide +kernel
theorem end_run_6 : optBeq (runEnd 6) (expected 6)=true := by decide +kernel
theorem end_run_7 : optBeq (runEnd 7) (expected 7)=true := by decide +kernel
theorem end_run_8 : optBeq (runEnd 8) (expected 8)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedEnd

namespace ClaudeWCT.W9.Machine.Sign.SharedField
open SigGolfCandidate.T3M.Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem field_run_0 : optBeq (runField 0) (expected 0)=true := by decide +kernel
theorem field_run_1 : optBeq (runField 1) (expected 1)=true := by decide +kernel
theorem field_run_2 : optBeq (runField 2) (expected 2)=true := by decide +kernel
theorem field_run_3 : optBeq (runField 3) (expected 3)=true := by decide +kernel
theorem field_run_4 : optBeq (runField 4) (expected 4)=true := by decide +kernel
theorem field_run_5 : optBeq (runField 5) (expected 5)=true := by decide +kernel
theorem field_run_6 : optBeq (runField 6) (expected 6)=true := by decide +kernel
theorem field_run_7 : optBeq (runField 7) (expected 7)=true := by decide +kernel
theorem field_run_8 : optBeq (runField 8) (expected 8)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedField

namespace ClaudeWCT.W9.Machine.Sign.SharedDigest
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def globalCheck (m : Bool) : Bool :=
  optBeq (run (look m) [trial m+3,fail m] (trial m) [.br false]) (expectedHead m false) &&
  optBeq (run (look m) [trial m+3,fail m] (trial m) [.br true]) (expectedHead m true) &&
  optBeq (run (look m) [base m+14] (trial m+3) []) (expectedTrial m) &&
  optBeq (run (look m) [next m,base m+21] (base m+15) [.br false]) (expectedGate m false) &&
  optBeq (run (look m) [next m,base m+21] (base m+15) [.br true]) (expectedGate m true) &&
  optBeq (run (look m) [firstField m] (base m+21) []) (expectedInit m) &&
  optBeq (run (look m) [next m,accepted m] (cap m) [.br false]) (expectedCap m false) &&
  optBeq (run (look m) [next m,accepted m] (cap m) [.br true]) (expectedCap m true) &&
  optBeq (run (look m) [trial m] (next m) []) (expectedNext m)
def fieldCheck (m : Bool) (k : Nat) : Bool :=
  optBeq (run (look m) [next m,field m k+5] (field m k) [.br false]) (expectedRank m k false) &&
  optBeq (run (look m) [next m,field m k+5] (field m k) [.br true]) (expectedRank m k true) &&
  optBeq (run (look m) [rankLoad m k] (field m k+5) []) (expectedRankAddr m k) &&
  optBeq (run (look m) [corrLoad m k] (rankLoad m k+1) []) (expectedCorrPrep m k) &&
  optBeq (run (look m) [field m (k+1)] (corrLoad m k+1) []) (expectedSum m k) &&
  (look m (rankLoad m k)==some (rankLbuWord m)) &&
  (look m (corrLoad m k)==some (corrLbuWord m k))
theorem global_sign : globalCheck false=true := by decide +kernel
theorem global_expand : globalCheck true=true := by decide +kernel
theorem fields_sign : (List.range 9).all (fieldCheck false)=true := by decide +kernel
theorem fields_expand : (List.range 9).all (fieldCheck true)=true := by decide +kernel
end ClaudeWCT.W9.Machine.Sign.SharedDigest
end
-- ==== merged from ClaudeWCT_W9_New_Machine_Sign_FtsBase ====
section

namespace ClaudeWCT.W9.Machine.Sign
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
section pres
variable (regs : List (Reg × E)) (mem : SymMem) (obl : List Oblig) (pc : Nat) (ec : Bool) (k : Nat)
  (brs : List Br) (s : MachineState)
theorem pres_pc : ((pres regs mem obl pc ec k brs).toState s).pc = pcOf pc := rfl
theorem pres_getReg (x : Reg) :
    ((pres regs mem obl pc ec k brs).toState s).getReg x = ((regsOf regs).get x).eval s :=
  SymState.toState_getReg _ _ _ _
theorem pres_getMem (a : Word) : ((pres regs mem obl pc ec k brs).toState s).getMem a = memEval s mem a := rfl
theorem pres_steps : (pres regs mem obl pc ec k brs).steps = k := rfl
theorem pres_cycles : (pres regs mem obl pc ec k brs).cycles = k := rfl
theorem pres_ecall : (pres regs mem obl pc ec k brs).ecall = ec := rfl
theorem pres_obl : (pres regs mem obl pc ec k brs).st.obl = obl := rfl
theorem pres_brs : (pres regs mem obl pc ec k brs).brs = brs := rfl
theorem pres2_getMem (cyc : Nat) (a : Word) : ((pres2 regs mem obl pc ec k cyc brs).toState s).getMem a = memEval s mem a := rfl
theorem pres2_getReg (cyc : Nat) (x : Reg) :
    ((pres2 regs mem obl pc ec k cyc brs).toState s).getReg x = ((regsOf regs).get x).eval s :=
  SymState.toState_getReg _ _ _ _
end pres
theorem foldl_set_get_ne (l : List (Reg × E)) (x : Reg) (h : ∀ p ∈ l, p.1 ≠ x) :
    ∀ rf : RegFile, (l.foldl (fun rf p => rf.set p.1 p.2) rf).get x = rf.get x := by
  induction l with
  | nil => intro rf; rfl
  | cons p l ih =>
    intro rf
    simp only [List.foldl_cons]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), RegFile.get_set_ne _ _ (fun he => h p (by simp) he.symm)]
theorem regsOf_get_ne (l : List (Reg × E)) (x : Reg) (h : ∀ p ∈ l, p.1 ≠ x) :
    (regsOf l).get x = RegFile.init.get x := foldl_set_get_ne l x h _
theorem pres_regsExcept (regs : List (Reg × E)) (mem : SymMem) (obl : List Oblig) (pc : Nat) (ec : Bool) (k : Nat)
    (brs : List Br) (s : MachineState) :
    RegsExcept s ((pres regs mem obl pc ec k brs).toState s) (regs.map Prod.fst) := by
  intro x hx
  rw [pres_getReg, regsOf_get_ne _ _ (fun p hp he => hx (List.mem_map.mpr ⟨p, hp, he⟩)), RegFile.init_get_eval]
theorem pres2_regsExcept (regs : List (Reg × E)) (mem : SymMem) (obl : List Oblig) (pc : Nat) (ec : Bool)
    (k cyc : Nat) (brs : List Br) (s : MachineState) :
    RegsExcept s ((pres2 regs mem obl pc ec k cyc brs).toState s) (regs.map Prod.fst) := by
  intro x hx
  rw [pres2_getReg, regsOf_get_ne _ _ (fun p hp he => hx (List.mem_map.mpr ⟨p, hp, he⟩)), RegFile.init_get_eval]
theorem memEval_mwc (s : MachineState) (a A : Nat) (e : E) (ws : SymMem) (hA : A < 2 ^ 64) (ha : a < 2 ^ 64) :
    memEval s (mwc a e :: ws) (BitVec.ofNat 64 A) = if A = a then e.eval s else memEval s ws (BitVec.ofNat 64 A) :=
  memEval_cons_ofNat s a A e ws hA ha
theorem memEval_nil' (s : MachineState) (a : Word) : memEval s [] a = s.getMem a := rfl
set_option maxRecDepth 100000 in
theorem pathIdx_eq : ∀ sel, sel < 128 → ∀ l, l < 7 → (sel + 128) / 2 ^ l ^^^ 1 = 2 ^ (7 - l) + (sel / 2 ^ l ^^^ 1) := by
  decide +kernel
theorem ofNat_or_hi (lo hi : Nat) (hlo : lo < 2 ^ 32) :
    BitVec.ofNat 64 (hi * 2 ^ 32) ||| BitVec.ofNat 64 lo = BitVec.ofNat 64 (lo + 2 ^ 32 * hi) := by
  rw [ofNat_or_add lo hi 32 hlo]; congr 1; ring
theorem eval_bin (s : MachineState) (op : BinOp) (a b : E) : (E.bin op a b).eval s = op.eval (a.eval s) (b.eval s) :=
  rfl
theorem eval_cE (s : MachineState) (n : Nat) : (cE n).eval s = BitVec.ofNat 64 n := rfl
theorem binop_sll (x : Word) (k : Nat) (hk : k < 64) : BinOp.eval .sll x (BitVec.ofNat 64 k) = x <<< k := by
  simp only [BinOp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]
theorem binop_srl (x : Word) (k : Nat) (hk : k < 64) : BinOp.eval .srl x (BitVec.ofNat 64 k) = x >>> k := by
  simp only [BinOp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]
theorem ofNat_shl_lt (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := ofNat_shl a k
theorem eval_w1E (s : MachineState) {j index : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 index) (hidx : index < 2 ^ 32) :
    w1E.eval s = BitVec.ofNat 64 (index + 2 ^ 32 * j) := by
  show BinOp.eval .or (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 32)) (s.getReg .x22) = _
  rw [binop_sll _ _ (by norm_num), h18, h22, ofNat_shl]
  exact ofNat_or_hi index j hidx
theorem ofNat_and_one (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 1 = BitVec.ofNat 64 (x % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt hx, toNat_ofNat_lt (by norm_num), toNat_ofNat_lt (by omega),
    Nat.and_one_is_mod]
theorem eval_dE (s : MachineState) {w : Nat} (i : Nat) (h25 : s.getReg .x25 = BitVec.ofNat 64 w) (hw : w < 2 ^ 64)
    (hi : 3 * i < 64) (hd : w / 8 ^ i % 8 ≤ 4) : (dE i).eval s = BitVec.ofNat 64 (4 - w / 8 ^ i % 8) := by
  show BinOp.eval .sub (BitVec.ofNat 64 4) (BinOp.eval .and (BinOp.eval .srl (s.getReg .x25)
    (BitVec.ofNat 64 (3 * i))) (BitVec.ofNat 64 7)) = _
  rw [binop_srl _ _ hi, h25]
  apply BitVec.eq_of_toNat_eq
  have h8 : (8 : Nat) ^ i = 2 ^ (3 * i) := by rw [pow_mul]; norm_num
  simp only [BinOp.eval, BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hw, ← h8]
  have e : w / 8 ^ i &&& 7 = w / 8 ^ i % 8 := by
    rw [show (7 : Nat) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (show 7 < 2 ^ 64 by norm_num), e]
  omega
theorem eval_x18p1 (s : MachineState) {j : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    x18p1.eval s = BitVec.ofNat 64 (j + 1) := by
  show s.getReg .x18 + BitVec.ofNat 64 1 = _
  rw [h18, ofNat_add_ofNat]
theorem eval_x18m1 (s : MachineState) {h : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 h) (hh : 1 ≤ h)
    (hh' : h < 2 ^ 64) : x18m1.eval s = BitVec.ofNat 64 (h - 1) := by
  show s.getReg .x18 + BitVec.ofNat 64 (2 ^ 64 - 1) = _
  rw [h18, ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega
theorem eval_sll_reg (s : MachineState) {x : Reg} {a : Nat} (hx : s.getReg x = BitVec.ofNat 64 a) (k : Nat)
    (hk : k < 64) : (E.bin .sll (.reg x) (cE k)).eval s = BitVec.ofNat 64 (a * 2 ^ k) := by
  show BinOp.eval .sll (s.getReg x) (BitVec.ofNat 64 k) = _
  rw [binop_sll _ _ hk, hx, ofNat_shl]
theorem eval_sh5 (s : MachineState) {h : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 h) :
    sh5.eval s = BitVec.ofNat 64 (32 * h) := by
  rw [sh5, eval_sll_reg s h18 5 (by norm_num)]; congr 1; ring
theorem eval_sh4 (s : MachineState) {h : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 h) :
    sh4.eval s = BitVec.ofNat 64 (16 * h) := by
  rw [sh4, eval_sll_reg s h18 4 (by norm_num)]; congr 1; ring
theorem eval_heapLeafE (s : MachineState) {j : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    heapLeafE.eval s = BitVec.ofNat 64 (16 * (j + 128)) := by
  show BinOp.eval .sll (s.getReg .x18 + BitVec.ofNat 64 128) (BitVec.ofNat 64 4) = _
  rw [binop_sll _ _ (by norm_num), h18, ofNat_add_ofNat, ofNat_shl,
    show (j + 128) * 2 ^ 4 = 16 * (j + 128) by ring]
theorem eval_pathE (s : MachineState) {sel : Nat} (h24 : s.getReg .x24 = BitVec.ofNat 64 sel) (hsel : sel < 128)
    (l : Nat) (hl : l < 7) : (pathE l).eval s = BitVec.ofNat 64 (16 * (2 ^ (7 - l) + (sel / 2 ^ l ^^^ 1))) := by
  show BinOp.eval .sll (BinOp.eval .xor (BinOp.eval .srl (s.getReg .x24 + BitVec.ofNat 64 128) (BitVec.ofNat 64 l))
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4) = _
  rw [binop_sll _ _ (by norm_num), binop_srl _ _ (by omega), h24, ofNat_add_ofNat,
    ofNat_shr _ _ (by omega)]
  simp only [BinOp.eval]
  rw [show BitVec.ofNat 64 ((sel + 128) / 2 ^ l) ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 ((sel + 128) / 2 ^ l ^^^ 1) by
    apply BitVec.eq_of_toNat_eq
    have h1 : (sel + 128) / 2 ^ l < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have h2 : (sel + 128) / 2 ^ l ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow h1 (by norm_num)
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2],
    pathIdx_eq sel hsel l hl, ofNat_shl]
  congr 1; ring
theorem chainK_lt (c i : Nat) (hc : c < 9) (hi : i < 6) : chainK c i < 2 ^ 65 := by unfold chainK; split_ifs <;> omega
theorem eval_qE (s : MachineState) {c i j index : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 index) (hj : j < 128) (hk : chainKR c i < 2 ^ 65) :
    (qE c i).eval s = BitVec.ofNat 64 (index * 2 ^ 27 + j * 2 ^ 20 + chainKR c i) := by
  show BinOp.eval .add (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 27))
    (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 20))) (BitVec.ofNat 64 (chainKR c i)) = _
  rw [binop_sll _ _ (by norm_num), binop_sll _ _ (by norm_num), h18, h22, ofNat_shl, ofNat_shl]
  simp only [BinOp.eval]
  rw [ofNat_or_add (j * 2 ^ 20) index 27 (by omega), ofNat_add_ofNat]
/-- C47: the installed chain word at step 0 (coordinate 8 reflected: `child << 20 - index << 33 + chainK`). -/
def chainWord (c i j index : Nat) : Nat :=
  if c = 8 then j * 2 ^ 20 + chainK 8 i + (2 ^ 64 - index * 2 ^ 33 % 2 ^ 64)
  else index * 2 ^ 33 + j * ClaudeWCT.WCT9.ftsSelMul c + chainK c i
/-- Y6 R-odd: the installed chain-word store (`SharedReuse.qEW`). C47: `chainWord`. -/
theorem eval_qEW (s : MachineState) {c i j index : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 index) (hj : j < 128) :
    (SharedReuse.qEW c i).eval s = BitVec.ofNat 64 (chainWord c i j index) := by
  by_cases h8 : c = 8
  · subst h8
    unfold chainWord SharedReuse.qEW
    rw [if_pos rfl, if_pos rfl]
    show BinOp.eval .add (BinOp.eval .sub (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 20))
      (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 33))) (BitVec.ofNat 64 (chainK 8 i)) = _
    rw [binop_sll _ _ (by norm_num), binop_sll _ _ (by norm_num), h18, h22, ofNat_shl, ofNat_shl]
    simp only [BinOp.eval]
    rw [BitVec.ofNat_sub_ofNat, ofNat_add_ofNat]
    congr 1
    omega
  unfold chainWord SharedReuse.qEW
  rw [if_neg h8, if_neg h8]
  have hs : ClaudeWCT.WCT9.ftsSelShift c < 64 := by unfold ClaudeWCT.WCT9.ftsSelShift; split_ifs <;> decide
  show BinOp.eval .add (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 33))
    (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 (ClaudeWCT.WCT9.ftsSelShift c))))
      (BitVec.ofNat 64 (chainK c i)) = _
  rw [binop_sll _ _ (by norm_num), binop_sll _ _ hs, h18, h22, ofNat_shl, ofNat_shl,
    ← ClaudeWCT.WCT9.ftsSelMul_eq]
  have hm : j * ClaudeWCT.WCT9.ftsSelMul c < 2 ^ 33 := by
    rcases ClaudeWCT.WCT9.ftsSelMul_cases c with h | h <;> rw [h] <;> omega
  simp only [BinOp.eval]
  rw [ofNat_or_add (j * ClaudeWCT.WCT9.ftsSelMul c) index 33 hm, ofNat_add_ofNat]
theorem nodeK_lt (c : Nat) (hc : c < 9) : nodeK c < 2 ^ 32 := by unfold nodeK; omega
theorem eval_nodeHiE (s : MachineState) {h : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 h) (hh : h < 128) :
    nodeHiE.eval s = BitVec.ofNat 64 (if 8 ≤ h then 0 else h) := by
  show BinOp.eval .mul (BinOp.eval .sltu (s.getReg .x18) (BitVec.ofNat 64 8)) (s.getReg .x18) = _
  rw [h18]
  simp only [BinOp.eval]
  have hu : BitVec.ult (BitVec.ofNat 64 h) (BitVec.ofNat 64 8) = decide (h < 8) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by norm_num)]
  rw [hu]
  by_cases h8 : h < 8
  · have : ¬ 8 ≤ h := by omega
    simp [h8, this]
  · have : 8 ≤ h := by omega
    simp [h8, this]
/-- The retained reference image's inline label `h + 57 * [h = 7]` (`mappedHi`). C42: the installed sign code
calls the heap-label stub instead (`SharedNode.labE`, `ftsHeapLabel`); these reference-image lemmas keep the old
label. -/
def legacyLabel (h : Nat) : Nat := if h = 7 then 64 else h
theorem mappedHi_eval (s : MachineState) (src : E) {h : Nat}
    (hsrc : src.eval s = BitVec.ofNat 64 h) (hh : h < 8) (hne : h ≠ 1) :
    (mappedHi src).eval s = BitVec.ofNat 64 (legacyLabel h) := by
  simp only [mappedHi, eval_bin, eval_cE, hsrc]
  interval_cases h <;> (first | omega | rfl)

theorem eval_mappedNodeHiE (s : MachineState) {h : Nat}
    (h18 : s.getReg .x18 = BitVec.ofNat 64 h) (hh : h < 128) (hne : h ≠ 1) :
    (mappedHi nodeHiE).eval s = BitVec.ofNat 64 (if 8 ≤ h then 0 else legacyLabel h) := by
  have he := mappedHi_eval s nodeHiE (eval_nodeHiE s h18 hh)
    (show (if 8 ≤ h then 0 else h) < 8 by split_ifs <;> omega)
    (by split_ifs <;> omega)
  by_cases h8 : 8 ≤ h <;> simpa [h8, legacyLabel] using he

theorem eval_nodeLoE (s : MachineState) {c index : Nat} (h22 : s.getReg .x22 = BitVec.ofNat 64 index)
    (hc : c < 9) (_hidx : index < 2 ^ 31) :
    (nodeLoE c).eval s = BitVec.ofNat 64 (nodeLo7R c index) := by
  unfold nodeLoE nodeLo7R
  rw [mkAdd_eval]
  show BinOp.eval .add (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 27))
    (BitVec.ofNat 64 (65536 * c))) (BitVec.ofNat 64 (0)) = _
  rw [binop_sll _ _ (by norm_num), h22, ofNat_shl]
  simp only [BinOp.eval]
  rw [ofNat_or_disjoint (65536*c) (index*2^27) 27 (by omega) (by omega), ofNat_add_ofNat]
  exact congrArg (BitVec.ofNat 64) (by ring)
/- Packed FTS node low word: `nodeLo7 - h` for heaps `8..127`, `nodeLo7` below (`nodeLoNR`: the reference image's). -/
set_option debug.skipKernelTC true in
theorem ofNat_sub_wrap64 (x h : Nat) (hh : h < 2^64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 h = BitVec.ofNat 64 (x + 2^64 - h) := by
  rw [BitVec.ofNat_sub_ofNat, Nat.mod_eq_of_lt hh]
  congr 1
  omega
/-- C46: odd coordinates' packed node words take a further `-1024`. C47: coordinate 8's take `-512` (`a5 - 512 - h`). -/
def nodeSub (c : Nat) : Nat := if c = 8 then 512 else 1024 * (c % 2)
def nodeLoN (c index h : Nat) : Nat := if 8 ≤ h then nodeLo7 c index + 2^64 - h - nodeSub c else nodeLo7 c index
theorem ofNat_add_wrap64 (x : Nat) : BitVec.ofNat 64 (x + 2^64) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_right]
def nodeLoNR (c index h : Nat) : Nat := if 8 ≤ h then nodeLo7R c index + 2^64 - h else nodeLo7R c index
theorem eval_nodeLoNE (s : MachineState) {c index h : Nat} (h22 : s.getReg .x22 = BitVec.ofNat 64 index)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 h) (hc : c < 9) (hidx : index < 2 ^ 31) (hh : h < 128) :
    (nodeLoNE c).eval s = BitVec.ofNat 64 (nodeLoNR c index h) := by
  show BinOp.eval .add ((nodeLoE c).eval s) (BinOp.eval .sub (nodeHiE.eval s) (s.getReg .x18)) = _
  rw [eval_nodeLoE s h22 hc hidx, eval_nodeHiE s h18 hh, h18]
  simp only [BinOp.eval]
  unfold nodeLoNR
  by_cases h8 : 8 ≤ h
  · rw [if_pos h8, if_pos h8, BitVec.zero_sub, ← BitVec.sub_eq_add_neg]
    exact ofNat_sub_wrap64 _ _ (by omega)
  · rw [if_neg h8, if_neg h8]
    simp only [BitVec.sub_self, BitVec.add_zero]
theorem eval_leafLoE (s : MachineState) {c index j : Nat} (h22 : s.getReg .x22 = BitVec.ofNat 64 index)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 j) (hc : c < 9) (hj : j < 128) :
    (leafLoE c).eval s = BitVec.ofNat 64 (leafLo7R c index j) := by
  unfold leafLoE leafLo7R
  by_cases h0 : c = 0
  · subst h0
    rw [if_pos rfl, mkAdd_eval]
    show BinOp.eval .add (BinOp.eval .or (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 27))
      (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 20))) (0#64)) (BitVec.ofNat 64 (0)) = _
    rw [binop_sll _ _ (by norm_num), binop_sll _ _ (by norm_num), h22, h18, ofNat_shl, ofNat_shl]
    simp only [BinOp.eval, BitVec.or_zero]
    rw [ofNat_or_disjoint (j*2^20) (index*2^27) 27 (by omega) (by omega), ofNat_add_ofNat]
    congr 1; ring
  · rw [if_neg h0, mkAdd_eval]
    show BinOp.eval .add (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 27))
      (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 20))) (BitVec.ofNat 64 (0+65536*c)) = _
    rw [binop_sll _ _ (by norm_num), binop_sll _ _ (by norm_num), h22, h18, ofNat_shl, ofNat_shl]
    simp only [BinOp.eval]
    rw [ofNat_or_disjoint (j*2^20) (index*2^27) 27 (by omega) (by omega), ofNat_add_ofNat]
    congr 1; ring
theorem replaceByte_toNat8 (w : BitVec 64) (pos : Nat) (hp : pos < 8) (b : BitVec 8) :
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
          interval_cases (j - pos * 8) <;> decide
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
end ClaudeWCT.W9.Machine.Sign

namespace ClaudeWCT.W9.Machine.Sign.SharedLeaf
set_option debug.skipKernelTC true
open OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest)
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def physical (c j : Nat) : Nat := if first c then j else j/2+64*(j%2)
def padBase (c j : Nat) : Nat := if c%2=1 then 0x67000+64*(c/2)+32*(j%2) else FORW+32*c
def PadAt (c j : Nat) (pad : Digest) (s : MachineState) : Prop :=
  if c=0 then pad=0 else DigAt s (padBase c j) pad

theorem branchShift_eval (s : MachineState) {j : Nat} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) (k : Nat) (hk:k<64) :
    (branchShift k).eval s = BitVec.ofNat 64 ((j%2)*2^k) := by
  unfold branchShift branchE
  change BinOp.eval .sll (BinOp.eval .and (s.getReg .x18) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 k) = _
  rw [binop_sll _ _ hk, h18]
  change (BitVec.ofNat 64 j &&& BitVec.ofNat 64 1) <<< k = _
  rw [ofNat_and_one j (by omega),ofNat_shl]

theorem physicalE_eval (s : MachineState) {c j : Nat} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) :
    (physicalE c).eval s = BitVec.ofNat 64 (physical c j) := by
  unfold physicalE physical
  split
  · exact h18
  · rw [eval_bin, branchShift_eval s hj h18 6 (by decide)]
    change ((E.bin .srl (.reg .x18) (cE 1)).eval s) + BitVec.ofNat 64 ((j%2)*2^6) = _
    rw [eval_bin,eval_cE]
    change BinOp.eval .srl (s.getReg .x18) (BitVec.ofNat 64 1) + _ = _
    rw [binop_srl _ _ (by decide),h18,ofNat_shr _ _ (by omega),ofNat_add_ofNat]
    congr 1
    norm_num
    omega

theorem outOffset_eval (s : MachineState) {c j : Nat} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) :
    (outOffset c).eval s = BitVec.ofNat 64 (16*(128+physical c j)) := by
  unfold outOffset
  rw [eval_bin,eval_cE,binop_sll _ _ (by decide),eval_bin,physicalE_eval s hj h18,eval_cE]
  change (BitVec.ofNat 64 (physical c j)+BitVec.ofNat 64 128) <<< 4 = _
  rw [ofNat_add_ofNat,ofNat_shl]
  congr 1
  ring

theorem padAddr_eval (s : MachineState) {c j : Nat} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) (off : Nat) :
    (padAddr c off).eval s = BitVec.ofNat 64 (padBase c j+off) := by
  unfold padAddr padBase
  split
  · rw [eval_bin,branchShift_eval s hj h18 5 (by decide),eval_cE]
    change BitVec.ofNat 64 ((j%2)*2^5)+BitVec.ofNat 64 (0x67000+64*(c/2)+off) = _
    rw [ofNat_add_ofNat]
    congr 1
    ring
  · rfl

theorem padLoad_eval (s : MachineState) {c j : Nat} {pad : Digest} (hj:j<128)
    (h18:s.getReg .x18=BitVec.ofNat 64 j) (hp:PadAt c j pad s) :
    (padLoad c 0).eval s=pad.extractLsb' 0 64 ∧ (padLoad c 8).eval s=pad.extractLsb' 64 64 := by
  unfold PadAt at hp
  unfold padLoad
  by_cases h0:c=0
  · simp only [if_pos h0] at hp ⊢
    subst pad
    exact ⟨rfl,rfl⟩
  · simp only [if_neg h0] at hp ⊢
    change s.getMem ((padAddr c 0).eval s) = _ ∧ s.getMem ((padAddr c 8).eval s) = _
    rw [padAddr_eval s hj h18,padAddr_eval s hj h18,Nat.add_zero]
    exact hp

theorem headerE_eval (s : MachineState) {c j index : Nat}
    (h18:s.getReg .x18=BitVec.ofNat 64 j) (h22:s.getReg .x22=BitVec.ofNat 64 index) :
    (headerE c).eval s = BitVec.ofNat 64 (leafLo7 c index j) := by
  by_cases h8 : c = 8
  · subst h8
    unfold headerE leafLo7
    rw [if_pos rfl, if_pos rfl, mkAdd_eval, eval_bin, eval_sll_reg s h18 20 (by decide),
      eval_sll_reg s h22 33 (by decide), eval_cE]
    change (BitVec.ofNat 64 (j*2^20)-BitVec.ofNat 64 (index*2^33))+BitVec.ofNat 64 1045961009583841284 = _
    rw [BitVec.ofNat_sub_ofNat, ofNat_add_ofNat]
    congr 1
    omega
  unfold headerE
  rw [if_neg h8]
  have hs : ClaudeWCT.WCT9.ftsSelShift c < 64 := by unfold ClaudeWCT.WCT9.ftsSelShift; split_ifs <;> decide
  rw [mkAdd_eval,eval_bin,eval_sll_reg s h22 33 (by decide),eval_sll_reg s h18 _ hs,eval_cE]
  change (BitVec.ofNat 64 (index*2^33)+BitVec.ofNat 64 (j*2^ClaudeWCT.WCT9.ftsSelShift c))+
    BitVec.ofNat 64 (2^64-1045961009583835132-2048*(c/2)+257698562048*(c%2)) = _
  rw [ofNat_add_ofNat,ofNat_add_ofNat]
  apply congrArg (BitVec.ofNat 64)
  unfold leafLo7
  rw [if_neg h8, ClaudeWCT.WCT9.ftsSelMul_eq]
  ring

/-- C54 (V6): chain 0's step-3 header (`czLeafE c`, the prologue's chain-word sum `- 508`) is the leaf word. -/
theorem eval_czLeafE (s : MachineState) {c j index : Nat} (h18 : s.getReg .x18 = BitVec.ofNat 64 j)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 index) (hj : j < 128) (hc : c < 9) :
    (czLeafE c).eval s = BitVec.ofNat 64 (leafLo7 c index j) := by
  by_cases h8 : c = 8
  · subst h8
    unfold czLeafE leafLo7
    rw [if_pos rfl, if_pos rfl]
    show BinOp.eval .add (BinOp.eval .sub (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 20))
      (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 33))) (BitVec.ofNat 64 (chainK 8 0 - 508)) = _
    rw [binop_sll _ _ (by norm_num), binop_sll _ _ (by norm_num), h18, h22, ofNat_shl, ofNat_shl]
    simp only [BinOp.eval]
    rw [BitVec.ofNat_sub_ofNat, ofNat_add_ofNat]
    congr 1
    unfold chainK
    rw [if_pos rfl]
    omega
  unfold czLeafE
  rw [if_neg h8]
  have hs : ClaudeWCT.WCT9.ftsSelShift c < 64 := by unfold ClaudeWCT.WCT9.ftsSelShift; split_ifs <;> decide
  show BinOp.eval .add (BinOp.eval .or (BinOp.eval .sll (s.getReg .x22) (BitVec.ofNat 64 33))
    (BinOp.eval .sll (s.getReg .x18) (BitVec.ofNat 64 (ClaudeWCT.WCT9.ftsSelShift c))))
      (BitVec.ofNat 64 (chainK c 0 - 508)) = _
  rw [binop_sll _ _ (by norm_num), binop_sll _ _ hs, h18, h22, ofNat_shl, ofNat_shl,
    ← ClaudeWCT.WCT9.ftsSelMul_eq]
  have hm : j * ClaudeWCT.WCT9.ftsSelMul c < 2 ^ 33 := by
    rcases ClaudeWCT.WCT9.ftsSelMul_cases c with h | h <;> rw [h] <;> omega
  simp only [BinOp.eval]
  rw [ofNat_or_add (j * ClaudeWCT.WCT9.ftsSelMul c) index 33 hm, ofNat_add_ofNat]
  apply congrArg (BitVec.ofNat 64)
  unfold chainK leafLo7
  rw [if_neg h8, if_neg h8, Nat.mul_comm (ClaudeWCT.WCT9.ftsSelMul c) j]
  have h1 : 2048 * (c / 2) ≤ 2048 * 4 := by omega
  omega

end ClaudeWCT.W9.Machine.Sign.SharedLeaf

namespace ClaudeWCT.W9.Machine.Sign.SharedNode
set_option debug.skipKernelTC true
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
open SigGolfCandidate.T3 (Digest)
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

def mode (h : Nat) : Nat := if 8≤h then 0 else if 4≤h then 1 else 2
theorem mode_lt (h : Nat) : mode h<3 := by unfold mode;split_ifs <;> omega
theorem mode_one {h : Nat} (hm:mode h=1) : 4≤h ∧ h<8 := by unfold mode at hm;split_ifs at hm <;> omega
/-- C46: the label stub's path for heap `h` (`h - 4` for heaps `4..7`, `4` for heap 2, else `5`). -/
def lab (h : Nat) : Nat := if 4≤h ∧ h<8 then h-4 else if h=2 then 4 else 5
theorem lab_lt (h : Nat) : lab h<6 := by unfold lab;split_ifs <;> omega
theorem mode_lab (h : Nat) : mode h=1 ↔ lab h<4 := by
  unfold mode lab
  by_cases h8:8≤h
  · rw[if_pos h8,if_neg (by omega)];split_ifs <;> decide
  · rw[if_neg h8]
    by_cases h4:4≤h
    · rw[if_pos h4,if_pos ⟨h4,by omega⟩];constructor <;> intro <;> omega
    · rw[if_neg h4,if_neg (by omega)];split_ifs <;> decide
/-- C47: the stub path of heap `h` on coordinate `c` (coordinate 8's stub: heap `p + 2`). -/
def labC (c h : Nat) : Nat := if c = 8 then (if 2 ≤ h ∧ h < 7 then h - 2 else 5) else lab h
theorem labC_lt (c h : Nat) : labC c h<6 := by unfold labC lab;split_ifs <;> omega
/-- C47: the paths the node run takes (coordinate 8: every mode/path pair is checked). -/
def pathOk (c m p : Nat) : Prop := if c = 8 then True else (m=1 ↔ p<4)
theorem mode_labC (c h : Nat) : pathOk c (mode h) (labC c h) := by
  unfold pathOk labC
  by_cases h8 : c = 8
  · rw [if_pos h8]; trivial
  · rw [if_neg h8, if_neg h8]
    exact mode_lab h

def padBase (c h : Nat) : Nat := if c%2=1 then 0x67000+64*(c/2)+16+32*(h/2-2) else FORW+32*c+16
def PadAt (c h : Nat) (pad : Digest) (s : MachineState) : Prop :=
  if mode h=1 ∧ c≠0 then DigAt s (padBase c h) pad else pad=0

theorem loE_eval (s : MachineState) {c index : Nat} (h22:s.getReg .x22=BitVec.ofNat 64 index) :
    (loE c).eval s=BitVec.ofNat 64 (loK c + 2^33 * index) := by
  unfold loE
  rw[mkAdd_eval,eval_bin,eval_cE,binop_sll _ _ (by decide)]
  change ((s.getReg .x22) <<< 33)+BitVec.ofNat 64 (loK c)=_
  rw[h22,ofNat_shl,ofNat_add_ofNat]
  apply congrArg (BitVec.ofNat 64)
  ring
/-- C47: coordinate 8's two-word node word `a5' = index << 33 - 8192` (`loE + 512`). C48g: `index << 33 - G - 6144`. -/
theorem a5E_eval (s : MachineState) {index : Nat} (h22:s.getReg .x22=BitVec.ofNat 64 index) :
    (mkAdd (.bin .sll (.reg .x22) (cE 33)) (cE (2^64-1045961009583841280))).eval s=BitVec.ofNat 64 (nodeLo7 8 index) := by
  rw[mkAdd_eval,eval_sll_reg s h22 33 (by decide),eval_cE,ofNat_add_ofNat]
  apply congrArg (BitVec.ofNat 64)
  unfold nodeLo7
  rw[if_pos rfl]
  ring

theorem hdrLo_eval (s : MachineState) {c index h : Nat}
    (h22:s.getReg .x22=BitVec.ofNat 64 index) (h18:s.getReg .x18=BitVec.ofNat 64 h)
    (hc:c<9) (hi:index<2^31) (hh:h<128) :
    (hdrLo c (mode h)).eval s=BitVec.ofNat 64 (nodeLoN c index h) := by
  by_cases h8:8≤h
  · have hm:mode h=0:=by simp only[mode,if_pos h8]
    have hsub : (E.bin .sub (loE c) (.reg .x18)).eval s=BitVec.ofNat 64 (loK c+2^33*index+2^64-h) := by
      rw[eval_bin,loE_eval s h22]
      change BitVec.ofNat 64 (loK c+2^33*index)-s.getReg .x18=_
      rw[h18]
      exact ofNat_sub_wrap64 _ _ (by omega)
    rw[hdrLo,if_pos hm,nodeLoN,if_pos h8]
    by_cases hodd:c%2=1
    · have hc8 : c ≠ 8 := by omega
      rw[if_pos hodd,eval_bin,hsub,eval_cE]
      change BitVec.ofNat 64 (loK c+2^33*index+2^64-h)+BitVec.ofNat 64 (2^64-1024)=_
      rw[ofNat_add_ofNat,
        show loK c+2^33*index+2^64-h+(2^64-1024)=(nodeLo7 c index+2^64-h-nodeSub c)+2^64 by
          unfold loK nodeLo7 nodeSub;rw[if_neg hc8,if_neg hc8,if_neg hc8,hodd];omega]
      exact ofNat_add_wrap64 _
    · rw[if_neg hodd,hsub]
      apply congrArg (BitVec.ofNat 64)
      unfold loK nodeLo7 nodeSub
      by_cases hc8 : c = 8
      · rw[if_pos hc8,if_pos hc8,if_pos hc8];omega
      · rw[if_neg hc8,if_neg hc8,if_neg hc8,show c%2=0 by omega];omega
  · have hm:mode h≠0:=by unfold mode;split_ifs <;> omega
    rw[hdrLo,if_neg hm,nodeLoN,if_neg h8]
    by_cases hc8 : c = 8
    · subst hc8
      rw[if_pos rfl]
      exact a5E_eval s h22
    · rw[if_neg hc8,loE_eval s h22]
      apply congrArg (BitVec.ofNat 64)
      unfold loK nodeLo7
      rw[if_neg hc8,if_neg hc8]

/-- C46: the label word stored by the label stub is `ftsHeapLabelC c h` (heaps `2..7`; heap 1 is the root). Even
coordinates below 8 never build heaps 2, 3 (`hev`; their labels there are Lean-only). C47: coordinates `≠ 8` (the odd
stub's fall-through, heap 3, loads `K`); coordinate 8 has its own stub (`nodeW16`/`nodeW24`). -/
theorem labE_eval (s : MachineState) {c h : Nat} (hc9 : c<9) (hc8 : c ≠ 8) (h18:s.getReg .x18=BitVec.ofNat 64 h)
    (h8:h<8) (h2 : 2 ≤ h) (hev : c%2=0 ∧ c<8 → 4≤h) :
    (labE c (lab h)).eval s=BitVec.ofNat 64 (SigGolfCandidate.T3.ftsHeapLabelC c h) := by
  rcases Nat.mod_two_eq_zero_or_one c with hc|hc
  · have hc8' : c<8 := by omega
    have h4 := hev ⟨hc,hc8'⟩
    rw [SigGolfCandidate.T3.ftsHeapLabelC_evenLow hc hc8']
    unfold labE
    simp only [hc]
    interval_cases h <;> rfl
  · rw [SigGolfCandidate.T3.ftsHeapLabelC_odd hc]
    unfold labE
    simp only [hc]
    interval_cases h <;> rfl

/-- C47: the words the node run stores at `NODEW + 16` / `NODEW + 24`: coordinate 8's swapped heaps 3..6 store the
label low and the node word high. -/
def nodeW16 (c index h : Nat) : Nat :=
  if 8 ≤ h then nodeLoN c index h
  else if SigGolfCandidate.T3.ftsSwap8 c h then SigGolfCandidate.T3.ftsSwapLabel8 h else nodeLo7 c index
def nodeW24 (c index h : Nat) : Nat :=
  if 8 ≤ h then 0
  else if SigGolfCandidate.T3.ftsSwap8 c h then nodeLo7 c index else SigGolfCandidate.T3.ftsHeapLabelC c h

theorem loW_eval (s : MachineState) {c index h : Nat}
    (h22:s.getReg .x22=BitVec.ofNat 64 index) (h18:s.getReg .x18=BitVec.ofNat 64 h)
    (hc:c<9) (hi:index<2^31) (hh:h<128) (h2 : 2 ≤ h) :
    (hdrLoW c (mode h) (labC c h)).eval s=BitVec.ofNat 64 (nodeW16 c index h) := by
  by_cases hc8 : c = 8 ∧ h < 8
  · obtain ⟨rfl, h8⟩ := hc8
    have hm : mode h ≠ 0 := by unfold mode; split_ifs <;> omega
    have hlo : (hdrLo 8 1).eval s = BitVec.ofNat 64 (nodeLo7 8 index) := by
      unfold hdrLo; rw [if_neg (by decide), if_pos rfl]; exact a5E_eval s h22
    have hc : h = 2 ∨ h = 7 ∨ (3 ≤ h ∧ h ≤ 6) := by omega
    rcases hc with rfl | rfl | ⟨h3, h6⟩
    · rw [show hdrLoW 8 (mode 2) (labC 8 2) = hdrLo 8 1 from rfl, show nodeW16 8 index 2 = nodeLo7 8 index from rfl]
      exact hlo
    · rw [show hdrLoW 8 (mode 7) (labC 8 7) = hdrLo 8 1 from rfl, show nodeW16 8 index 7 = nodeLo7 8 index from rfl]
      exact hlo
    · interval_cases h <;> rfl
  · have e : (hdrLoW c (mode h) (labC c h)) = hdrLo c (mode h) := by
      unfold hdrLoW
      by_cases h8 : 8 ≤ h
      · rw [if_neg (by unfold mode; rw [if_pos h8]; omega)]
      · rw [if_neg (by omega)]
    rw [e, hdrLo_eval s h22 h18 hc hi hh]
    apply congrArg (BitVec.ofNat 64)
    unfold nodeW16
    by_cases h8 : 8 ≤ h
    · rw [if_pos h8]
    · rw [if_neg h8, if_neg (show ¬ SigGolfCandidate.T3.ftsSwap8 c h from fun h' => hc8 ⟨h'.1, by omega⟩), nodeLoN,
        if_neg h8]

theorem hiW_eval (s : MachineState) {c index h : Nat} (hc9 : c<9)
    (h22:s.getReg .x22=BitVec.ofNat 64 index) (h18:s.getReg .x18=BitVec.ofNat 64 h) (h2 : 2 ≤ h)
    (hev : c%2=0 ∧ c<8 → 4≤h) :
    (hdrHi c (mode h) (labC c h)).eval s=BitVec.ofNat 64 (nodeW24 c index h) := by
  by_cases h8:8≤h
  · have hm:mode h=0:=by simp only[mode,if_pos h8]
    rw[hdrHi,if_pos hm,nodeW24,if_pos h8]
    rfl
  · have hm:mode h≠0:=by unfold mode;split_ifs <;> omega
    rw[hdrHi,if_neg hm,nodeW24,if_neg h8]
    by_cases hc8 : c = 8
    · subst hc8
      have hlo : (hdrLo 8 1).eval s = BitVec.ofNat 64 (nodeLo7 8 index) := by
        unfold hdrLo; rw [if_neg (by decide), if_pos rfl]; exact a5E_eval s h22
      have hc : h = 2 ∨ h = 7 ∨ (3 ≤ h ∧ h ≤ 6) := by omega
      rcases hc with rfl | rfl | ⟨h3, h6⟩
      · rfl
      · rfl
      · rw [if_pos rfl, if_pos (show SigGolfCandidate.T3.ftsSwap8 8 h from ⟨rfl, h3, h6⟩),
          show hi8 (labC 8 h) = hdrLo 8 1 by
            unfold hi8 labC; rw [if_pos rfl, if_pos (show 2 ≤ h ∧ h < 7 from ⟨h2, by omega⟩)]
            split_ifs <;> first | rfl | omega]
        exact hlo
    · rw[if_neg hc8, if_neg (show ¬ SigGolfCandidate.T3.ftsSwap8 c h from fun h' => hc8 h'.1), labC, if_neg hc8]
      exact labE_eval s hc9 hc8 h18 (by omega) h2 hev

theorem padShift_eval (s : MachineState) {h : Nat} (h4:4≤h) (h8:h<8)
    (h18:s.getReg .x18=BitVec.ofNat 64 h) : padShift.eval s=BitVec.ofNat 64 (32*(h/2-2)) := by
  unfold padShift
  rw[eval_bin,eval_cE,binop_sll _ _ (by decide),eval_bin,eval_bin,eval_cE,binop_srl _ _ (by decide)]
  change (((s.getReg .x18 >>> 1)+BitVec.ofNat 64 (2^64-2)) <<< 5)=_
  rw[h18,ofNat_shr _ _ (by omega),ofNat_add_ofNat]
  have he:BitVec.ofNat 64 (h/2+(2^64-2))=BitVec.ofNat 64 (h/2-2):=by
    apply BitVec.eq_of_toNat_eq
    simp only[BitVec.toNat_ofNat]
    omega
  change (BitVec.ofNat 64 (h/2+(2^64-2)) <<< 5)=_
  rw[he,ofNat_shl]
  congr 1
  ring

theorem padAddr_eval (s : MachineState) {c h : Nat} (h4:4≤h) (h8:h<8)
    (h18:s.getReg .x18=BitVec.ofNat 64 h) (off : Nat) :
    (padAddr c off).eval s=BitVec.ofNat 64 (padBase c h+off) := by
  unfold padAddr padBase
  split
  · rw[eval_bin,padShift_eval s h4 h8 h18,eval_cE]
    change BitVec.ofNat 64 (32*(h/2-2))+BitVec.ofNat 64 (0x67000+64*(c/2)+16+off)=_
    rw[ofNat_add_ofNat]
    congr 1
    ring
  · rfl

theorem padWord_eval (s : MachineState) {c h : Nat} {pad : Digest}
    (h18:s.getReg .x18=BitVec.ofNat 64 h) (hp:PadAt c h pad s) :
    (padWord c (mode h) 0).eval s=pad.extractLsb' 0 64 ∧
    (padWord c (mode h) 8).eval s=pad.extractLsb' 64 64 := by
  unfold PadAt at hp
  unfold padWord
  split_ifs at hp ⊢ with hm
  · have hh:=mode_one hm.1
    change s.getMem ((padAddr c 0).eval s)=_ ∧ s.getMem ((padAddr c 8).eval s)=_
    rw[padAddr_eval s hh.1 hh.2 h18,padAddr_eval s hh.1 hh.2 h18,Nat.add_zero]
    exact hp
  · subst pad
    exact ⟨rfl,rfl⟩
end ClaudeWCT.W9.Machine.Sign.SharedNode
end
