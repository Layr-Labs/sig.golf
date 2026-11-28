import SigGolfCandidate.OuterNodeMachinePost
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace OuterNodeRecordBounds
open RiscvZkvm.Rv64 SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv SigGolfCandidate.Rv
open SigGolfCandidate.T3M OuterNodeMachinePost

/-- C48g: `n ||| 2036` for a nibble `n < 16` lies in `[2036, 2047]` (pure-Nat core). -/
theorem or_range (n : Nat) (hn : n < 16) : 2036 ≤ 2036 ||| n ∧ (2036 ||| n) < 2048 := by
  interval_cases n <;> decide

theorem bounds (s : MachineState) : 2^22 ≤ (recordAddr s).toNat ∧ (recordAddr s).toNat < 2^23 ∧
    (recordAddr s).toNat % 8=0 := by
  let n : Word := (s.getMem (s.getReg .x10+16#64) >>> 11) &&& 15#64
  have hn : n.toNat<16 := by
    dsimp only [n]
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have hv : (n ||| 2036#64).toNat=2036 ||| n.toNat := by
    rw [BitVec.toNat_or,Nat.lor_comm]
    rfl
  have hr : recordAddr s=(n ||| 2036#64) <<< 12 := rfl
  have hb := or_range n.toNat hn
  rw [hr,BitVec.toNat_shiftLeft,hv,Nat.shiftLeft_eq]
  have hbig : (2036 ||| n.toNat)*2^12<2^64 := by omega
  rw [Nat.mod_eq_of_lt hbig]
  omega

#print axioms bounds
end OuterNodeRecordBounds
