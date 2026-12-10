import SigGolfCandidate.OuterImageTransfers
import SigGolfCandidate.Merge071
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace OuterPostPass
open RiscvZkvm.Rv64 SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv SigGolfCandidate.Rv SigGolfCandidate.T3M
open ClaudeWCT.W9.Machine.Expand.PostPass

theorem outerPostPassCode : PostPassCode OuterImages.expandImage where
  pro1    := OuterImageTransfers.code (b:=49400) (by decide +kernel) code_pro1
  f1      := OuterImageTransfers.code (b:=49406) (by decide +kernel) code_f1
  pro2    := OuterImageTransfers.code (b:=49411) (by decide +kernel) code_pro2
  f2      := OuterImageTransfers.code (b:=49417) (by decide +kernel) code_f2
  sv      := OuterImageTransfers.code (b:=49422) (by decide +kernel) code_sv
  fsv     := OuterImageTransfers.code (b:=49428) (by decide +kernel) code_fsv
  j49433  := OuterImageTransfers.code (b:=49433) (by decide +kernel) code_j49433
  vals    := OuterImageTransfers.code (b:=49469) (by decide +kernel) code_vals
  dA      := OuterImageTransfers.code (b:=50055) (by decide +kernel) code_DA
  dAStub  := OuterImageTransfers.code (b:=88882) (by decide +kernel) code_DAStub
  dB      := OuterImageTransfers.code (b:=50070) (by decide +kernel) code_DB
  j       := OuterImageTransfers.code (b:=50077) (by decide +kernel) code_J
  j54174  := OuterImageTransfers.code (b:=54174) (by decide +kernel) code_J54174
  rowA    := fun r hr => by
    have hb : ∀ i : Fin 64, OuterImageTransfers.Clean (50078 + 32 * i.val) (rowCodeA.getD i.val []).length := by decide +kernel
    have h := hb ⟨r, hr⟩; dsimp only at h
    exact OuterImageTransfers.code (b:=50078 + 32 * r) h (code_rowA r hr)
  rowB    := fun r hr => by
    have hb : ∀ i : Fin 64, OuterImageTransfers.Clean (52126 + 32 * i.val) (rowCodeB.getD i.val []).length := by decide +kernel
    have h := hb ⟨r, hr⟩; dsimp only at h
    exact OuterImageTransfers.code (b:=52126 + 32 * r) h (code_rowB r hr)
  stage2c := OuterImageTransfers.code (b:=90200) (by rw [Images.expandStage2C_length]; decide)
    SigGolfCandidate.T3M.codeAt_expand_stage2c

theorem pp_spec (s : MachineState) (hpc : s.pc = pcOf 49400) (idx : Nat) (hidx_lt : idx < 2 ^ 31)
    (hidx : s.getMem (BitVec.ofNat 64 0x20550) = BitVec.ofNat 64 idx) :
    ∃ t, Steps OuterImages.expandImage s 18244 ppCycles t ∧ t.pc = pcOf 44961 ∧
      RegsExcept s t [.x6, .x7, .x10, .x28, .x29, .x30] ∧
      ∀ A < 2 ^ 64, t.getMem (BitVec.ofNat 64 A) =
        ppMem (leafOf (s.getMem (BitVec.ofNat 64 0x20160))) idx (fun B => s.getMem (BitVec.ofNat 64 B)) A :=
  pp_spec_at outerPostPassCode s hpc idx hidx_lt hidx

#print axioms pp_spec
end OuterPostPass
