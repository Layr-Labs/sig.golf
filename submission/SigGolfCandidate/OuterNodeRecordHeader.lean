import SigGolfCandidate.OuterHeaderFields
import SigGolfCandidate.OuterNodeRecordBounds
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace OuterNodeRecordHeader
open RiscvZkvm.Rv64 SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv SigGolfCandidate.Rv
open SigGolfCandidate.T3M OuterNodeMachinePost
open SigGolfCandidate.T3 ClaudeWCT.WCT9

/-- C47: off coordinate 8 (the `b` record slots; coordinate 8's slot is a constant). C48g: the pair base's bits
11..14 are `11 - coord / 2` (low 16 bits `0xD800 - 0x800 p`); the grinder ORs `0x7f4`, so the slot stays
`0x7f0 | (15 - coord / 2)`. C51: bits 11..14 are `7 - coord / 2` (low 16 bits `0xB800 - 0x800 p`, `G'`); the grinder
ORs `0x7f8`, the same slots. -/
theorem nibble_nat (coord index : Nat) (hc9 : coord < 9) (hc8 : coord ≠ 8) :
    (ftsNodeWord coord index).toNat/2048%16=7-coord/2 := by
  rw [ftsNodeWord,BitVec.toNat_ofNat,OuterHeaderFields.pair_of_ne coord hc8,
    Nat.mod_eq_of_lt (show coord<16 by omega)]
  unfold ftsBiasN
  have := Nat.mod_lt index (show 0<2^31 by decide)
  omega

theorem nibble (coord index : Nat) (hc : 1 ≤ coord) (hc9 : coord < 9) (hc8 : coord ≠ 8) (hi : index < 2^31) :
    ((ftsNodeWord coord index >>> 11) &&& 15#64).toNat=7-coord/2 := by
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change ((ftsNodeWord coord index).toNat/2048) &&& (2^4-1)=7-coord/2
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact nibble_nat coord index hc9 hc8

/-- C48g: the slot word for a pair `p ≤ 3` (pure BitVec facts on literals). -/
theorem slot_lit (p : Nat) (hp : p ≤ 3) :
    (BitVec.ofNat 64 (7-p) ||| 2040#64) <<< 12=BitVec.ofNat 64 (8323072+(15-p)*4096) := by
  interval_cases p <;> decide

theorem record_word (coord index : Nat) (hc : 1 ≤ coord) (hc9 : coord < 9) (hc8 : coord ≠ 8) (hi : index < 2^31) :
    ((((ftsNodeWord coord index >>> 11) &&& 15#64) ||| 2040#64) <<< 12)=
      BitVec.ofNat 64 (8323072+(15-coord/2)*4096) := by
  have hn : ((ftsNodeWord coord index >>> 11) &&& 15#64)=BitVec.ofNat 64 (7-coord/2) := by
    apply BitVec.eq_of_toNat_eq
    rw [nibble coord index hc hc9 hc8 hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [hn]
  exact slot_lit (coord/2) (by omega)

theorem record_address (s : MachineState) (coord index : Nat) (hc : 1 ≤ coord) (hc9 : coord < 9) (hc8 : coord ≠ 8)
    (hi : index < 2^31)
    (hword : s.getMem (s.getReg .x10+16#64)=ftsNodeWord coord index) :
    recordAddr s=BitVec.ofNat 64 (8323072+(15-coord/2)*4096) := by
  unfold recordAddr
  rw [hword]
  exact record_word coord index hc hc9 hc8 hi

#print axioms record_address
end OuterNodeRecordHeader
