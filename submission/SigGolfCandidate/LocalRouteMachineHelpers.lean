import SigGolfCandidate.Route16Machine
import SigGolfCandidate.Merge055
import SigGolfCandidate.LocalRouteAddress
set_option debug.skipKernelTC false
set_option linter.all false
namespace LocalRouteMachineHelpers
open RiscvZkvm.Rv64 SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv SigGolfCandidate.Rv
open SigGolfCandidate.T3M
open SigGolfCandidate.Route16Machine (onlyReg eval_congr regState regState_getReg codeAt_split)
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
def poolForLeaf (leaf : Nat) : Nat := 90-ClaudeWCT.WCT9.CanonicalPolicy.topPathSave leaf
def rootFloor (leaf : Nat) : Nat := max 16 (poolForLeaf leaf-71)
theorem rootFloor_eq (leaf : Nat) : rootFloor leaf = SigGolfCandidate.Route16Guard.floor leaf := by
  rw [SigGolfCandidate.Route16Guard.floor_eq_threshold]
  rfl
abbrev guardCode := SigGolfCandidate.Route16Machine.guardCode
abbrev guardTailCode := SigGolfCandidate.Route16Machine.guardTailCode
abbrev expandRootCode := SigGolfCandidate.Route16Machine.expandCode
abbrev expandRootTailCode := SigGolfCandidate.Route16Machine.expandTailCode
/-- Stage 2C: the sign top-floor guard: the jump at 26008 and the relocated block at 28274. -/
def GuardAt (im : Image) : Prop := CodeAt im (pcOf 26008) guardCode ∧ CodeAt im (pcOf 28274) guardTailCode
/-- Stage 2C: the expand top-floor guard: the jump at 88095 and the relocated block at 88480. -/
def ExpandRootAt (im : Image) : Prop :=
  CodeAt im (pcOf 88095) expandRootCode ∧ CodeAt im (pcOf 88480) expandRootTailCode
theorem guard_steps {im : Image} (hc : GuardAt im)
    (s : MachineState) (hp : s.pc=pcOf 26008) (leaf credit : Nat) (hl : leaf<4096)
    (h18 : s.getReg .x18=BitVec.ofNat 64 leaf) (hm : s.getMem 0x66018=BitVec.ofNat 64 credit) :
    ∃ t, Steps im s 64 64 t ∧ t.pc=pcOf 1959 ∧
      t.getReg .x29=BitVec.ofNat 64 (rootFloor leaf) ∧
      t.getReg .x30=BitVec.ofNat 64 credit ∧ RegsExcept s t [.x29,.x30] ∧ Frame s t (fun _=>False) := by
  simpa only [rootFloor_eq] using SigGolfCandidate.Route16Machine.guard_steps hc.1 hc.2 s hp leaf credit hl h18 hm
theorem expandRoot_steps {im : Image} (hc : ExpandRootAt im)
    (s : MachineState) (hp : s.pc=pcOf 88095) (leaf credit : Nat) (hl : leaf<4096)
    (h18 : s.getReg .x18=BitVec.ofNat 64 leaf) (hm : s.getMem 0x66040=BitVec.ofNat 64 credit) :
    ∃ t, Steps im s 64 64 t ∧ t.pc=pcOf 54317 ∧
      t.getReg .x29=BitVec.ofNat 64 (rootFloor leaf) ∧
      t.getReg .x30=BitVec.ofNat 64 credit ∧ RegsExcept s t [.x29,.x30] ∧ Frame s t (fun _=>False) := by
  simpa only [rootFloor_eq] using SigGolfCandidate.Route16Machine.expand_steps hc.1 hc.2 s hp leaf credit hl h18 hm

open ClaudeWCT.WCT9.CanonicalPolicy
theorem extract_word (n k bits : Nat) (hn : n<2^64) (hb : bits<64) :
    (BitVec.ofNat 64 n >>> k) &&& BitVec.ofNat 64 (2^bits-1) =
      BitVec.ofNat 64 ((n/2^k)%2^bits) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2^bits<2^64 := Nat.pow_lt_pow_right (by decide) hb
  have hm : 2^bits-1<2^64 := by omega
  have hresult : (n/2^k)%2^bits<2^64 := (Nat.mod_lt _ (by positivity)).trans hp
  simp only [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hresult,
    Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod]

theorem fin_value {N : Nat} {e : E} {r : Reg} (hr : r ≠ .x0) (he : onlyReg r e = true) {f : Nat → Nat}
    (hchk : ∀ n : Fin N, e.eval (regState (BitVec.ofNat 64 n.val)) = BitVec.ofNat 64 (f n.val))
    (s : MachineState) (x : Nat) (hx : x < N) (hs : s.getReg r = BitVec.ofNat 64 x) :
    e.eval s = BitVec.ofNat 64 (f x) := by
  rw [eval_congr r s (regState (BitVec.ofNat 64 x)) (by rw [hs, regState_getReg _ hr]) e he]
  exact hchk ⟨x, hx⟩

/-- Stage 2C: the masked gate `c + (saved & -(c < r))` for a save of at most 3. -/
theorem gated_word3 (r c saved : Nat) (hr : r<2^64) (hc : c<2^64) (hs : saved≤3) :
    BitVec.ofNat 64 c + (BitVec.ofNat 64 saved &&&
      (0#64 - (if (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 r) then 1#64 else 0#64))) =
    BitVec.ofNat 64 (guardedCredit r c saved) := by
  have hu : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 r) = decide (c<r) := by
    simp only [BitVec.ult_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hr]
  rw [hu]
  have hcS : saved=0 ∨ saved=1 ∨ saved=2 ∨ saved=3 := by omega
  rcases hcS with rfl | rfl | rfl | rfl <;> by_cases h : c<r <;>
    simp [h,guardedCredit,BitVec.ofNat_add]
#print axioms gated_word3

/-! Stage 2C relocated lower-save stubs: jump + load + pure single-register save + masked gate. -/
def expand1Code : List (BitVec 32) := [0x1fc0206f,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13]
def expand1LoadCode : List (BitVec 32) := [0x20e37,0x550e3383,0xc3d393,0x7f3f393]
def expand1SaveCode : List (BitVec 32) := [0x403b313,0x40600333,0x86666e37,0x662e0e13,0xbe1e13,0xc33e0e13,0xbe1e13,0x60e0e13,0xae1e13,0x19ee0e13,0x7e5e33,0x1e7e13,0x6e7e33,0x8e1e13,0x1c383b3,0x80000e37,0xfffe0e13,0xbe1e13,0xc00e0e13,0xbe1e13,0xfa0e0e13,0xae1e13,0xe60e0e13,0x7e5e33,0x1e7e13,0x6e7e33,0x9e1e13,0x1c383b3,0xfff34313,0x79818e37,0x662e0e13,0xbe1e13,0xc33e0e13,0xbe1e13,0x19ae0e13,0xae1e13,0xe61e0e13,0x7e5e33,0x1e7e13,0x6e7e33,0x8e1e13,0x1c383b3,0x67e8e37,0xfffe0e13,0xbe1e13,0xc00e0e13,0xbe1e13,0xe0e13,0xae1e13,0xffee0e13,0x7e5e33,0x1e7e13,0x6e7e33,0x1e1e13,0x83d313,0x1c30333]
def expand1GateCode : List (BitVec 32) := [0x66e37,0x40e3383,0x153be33,0x41c00e33,0x1c37333,0x638333,0x9b5d506f]
def expand1TailCode : List (BitVec 32) := expand1LoadCode ++ expand1SaveCode ++ expand1GateCode
sym_block expand1Jump := symRun {noAlias:=true} expand1Code (pcOf 88106) 10
sym_block expand1Load := symRun {noAlias:=true} expand1LoadCode (pcOf 90281) 10
sym_block expand1Save := symRun {noAlias:=true} expand1SaveCode (pcOf 90285) 80
sym_block expand1Gate := symRun {noAlias:=true} expand1GateCode (pcOf 90341) 20
theorem expand1Save_only : onlyReg .x7 (expand1Save.res.st.regs.get .x6) = true := by decide +kernel
theorem expand1Save_checked : ∀ n : Fin 128,
    (expand1Save.res.st.regs.get .x6).eval (regState (BitVec.ofNat 64 n.val)) =
      BitVec.ofNat 64 (lowerPathSave 1 n.val) := by decide +kernel

def expand2Code : List (BitVec 32) := [0x3900206f,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13]
def expand2LoadCode : List (BitVec 32) := [0x20e37,0x550e3383,0x63d393,0x3f3f393]
def expand2SaveCode : List (BitVec 32) := [0x79818e37,0x662e0e13,0xbe1e13,0xc33e0e13,0xbe1e13,0x60e0e13,0xae1e13,0x19ee0e13,0x7e5e33,0x1e7e13,0x8e1e13,0x1c383b3,0x67e8e37,0xfffe0e13,0xbe1e13,0xc00e0e13,0xbe1e13,0xfa0e0e13,0xae1e13,0xe60e0e13,0x7e5e33,0x1e7e13,0x1e1e13,0x83d393,0x7e0e33,0xe0313]
def expand2GateCode : List (BitVec 32) := [0x66e37,0x48e3383,0x153be33,0x41c00e33,0x1c37333,0x638333,0x961d506f]
def expand2TailCode : List (BitVec 32) := expand2LoadCode ++ expand2SaveCode ++ expand2GateCode
sym_block expand2Jump := symRun {noAlias:=true} expand2Code (pcOf 88072) 10
sym_block expand2Load := symRun {noAlias:=true} expand2LoadCode (pcOf 90348) 10
sym_block expand2Save := symRun {noAlias:=true} expand2SaveCode (pcOf 90352) 40
sym_block expand2Gate := symRun {noAlias:=true} expand2GateCode (pcOf 90378) 20
theorem expand2Save_only : onlyReg .x7 (expand2Save.res.st.regs.get .x6) = true := by decide +kernel
theorem expand2Save_checked : ∀ n : Fin 64,
    (expand2Save.res.st.regs.get .x6).eval (regState (BitVec.ofNat 64 n.val)) =
      BitVec.ofNat 64 (lowerPathSave 2 n.val) := by decide +kernel

def expand3Code : List (BitVec 32) := [0x3f40206f,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13]
def expand3LoadCode : List (BitVec 32) := [0x20e37,0x550e3383,0x3f3f393]
def expand3SaveCode : List (BitVec 32) := [0x7999ae37,0x996e0e13,0xbe1e13,0xccde0e13,0xbe1e13,0xd66e0e13,0xae1e13,0x19ee0e13,0x7e5e33,0x1e7e13,0x8e1e13,0x1c383b3,0x6666e37,0x66ae0e13,0xbe1e13,0x333e0e13,0xbe1e13,0x29ae0e13,0xae1e13,0xe60e0e13,0x7e5e33,0x1e7e13,0x1e1e13,0x83d393,0x7e0e33,0xe0313]
def expand3GateCode : List (BitVec 32) := [0x66e37,0x50e3383,0x153be33,0x41c00e33,0x1c37333,0x638333,0x915d506f]
def expand3TailCode : List (BitVec 32) := expand3LoadCode ++ expand3SaveCode ++ expand3GateCode
sym_block expand3Jump := symRun {noAlias:=true} expand3Code (pcOf 88084) 10
sym_block expand3Load := symRun {noAlias:=true} expand3LoadCode (pcOf 90385) 10
sym_block expand3Save := symRun {noAlias:=true} expand3SaveCode (pcOf 90388) 40
sym_block expand3Gate := symRun {noAlias:=true} expand3GateCode (pcOf 90414) 20
theorem expand3Save_only : onlyReg .x7 (expand3Save.res.st.regs.get .x6) = true := by decide +kernel
theorem expand3Save_checked : ∀ n : Fin 64,
    (expand3Save.res.st.regs.get .x6).eval (regState (BitVec.ofNat 64 n.val)) =
      BitVec.ofNat 64 (lowerPathSave 3 n.val) := by decide +kernel

def signTopCode : List (BitVec 32) := [0x3d11906f,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13]
def signTopLoadCode : List (BitVec 32) := [0x20e37,0x550e3383,0xc3d393,0x7f3f393]
def signTopSaveCode : List (BitVec 32) := [0x403b193,0x403001b3,0x86666e37,0x662e0e13,0xbe1e13,0xc33e0e13,0xbe1e13,0x60e0e13,0xae1e13,0x19ee0e13,0x7e5e33,0x1e7e13,0x3e7e33,0x8e1e13,0x1c383b3,0x80000e37,0xfffe0e13,0xbe1e13,0xc00e0e13,0xbe1e13,0xfa0e0e13,0xae1e13,0xe60e0e13,0x7e5e33,0x1e7e13,0x3e7e33,0x9e1e13,0x1c383b3,0xfff1c193,0x79818e37,0x662e0e13,0xbe1e13,0xc33e0e13,0xbe1e13,0x19ae0e13,0xae1e13,0xe61e0e13,0x7e5e33,0x1e7e13,0x3e7e33,0x8e1e13,0x1c383b3,0x67e8e37,0xfffe0e13,0xbe1e13,0xc00e0e13,0xbe1e13,0xe0e13,0xae1e13,0xffee0e13,0x7e5e33,0x1e7e13,0x3e7e33,0x1e1e13,0x83d193,0x1c181b3]
def signTopGateCode : List (BitVec 32) := [0x66e37,0x18e3383,0x63be33,0x41c00e33,0x1c1f1b3,0x3383b3,0x66e37,0xf99f906f]
def signTopTailCode : List (BitVec 32) := signTopLoadCode ++ signTopSaveCode ++ signTopGateCode
sym_block signTopJump := symRun {noAlias:=true} signTopCode (pcOf 1981) 10
sym_block signTopLoad := symRun {noAlias:=true} signTopLoadCode (pcOf 28337) 10
sym_block signTopSave := symRun {noAlias:=true} signTopSaveCode (pcOf 28341) 80
sym_block signTopGate := symRun {noAlias:=true} signTopGateCode (pcOf 28397) 20
theorem signTopSave_only : onlyReg .x7 (signTopSave.res.st.regs.get .x3) = true := by decide +kernel
theorem signTopSave_checked : ∀ n : Fin 128,
    (signTopSave.res.st.regs.get .x3).eval (regState (BitVec.ofNat 64 n.val)) =
      BitVec.ofNat 64 (lowerPathSave 1 n.val) := by decide +kernel

def signTwoCode : List (BitVec 32) := [0x4fc0206f,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13]
def signTwoLoadCode : List (BitVec 32) := [0x20e37,0x550e3183,0x61d193,0x3f1f193]
def signTwoSaveCode : List (BitVec 32) := [0x79818e37,0x662e0e13,0xbe1e13,0xc33e0e13,0xbe1e13,0x60e0e13,0xae1e13,0x19ee0e13,0x3e5e33,0x1e7e13,0x8e1e13,0x1c181b3,0x67e8e37,0xfffe0e13,0xbe1e13,0xc00e0e13,0xbe1e13,0xfa0e0e13,0xae1e13,0xe60e0e13,0x3e5e33,0x1e7e13,0x1e1e13,0x81d193,0x3e0e33]
def signTwoGateCode : List (BitVec 32) := [0x63b1b3,0x403001b3,0x3e7e33,0x1c383b3,0x66e37,0xa74fa06f]
def signTwoTailCode : List (BitVec 32) := signTwoLoadCode ++ signTwoSaveCode ++ signTwoGateCode
sym_block signTwoJump := symRun {noAlias:=true} signTwoCode (pcOf 26038) 10
sym_block signTwoLoad := symRun {noAlias:=true} signTwoLoadCode (pcOf 28405) 10
sym_block signTwoSave := symRun {noAlias:=true} signTwoSaveCode (pcOf 28409) 40
sym_block signTwoGate := symRun {noAlias:=true} signTwoGateCode (pcOf 28434) 20
theorem signTwoSave_only : onlyReg .x3 (signTwoSave.res.st.regs.get .x28) = true := by decide +kernel
theorem signTwoSave_checked : ∀ n : Fin 64,
    (signTwoSave.res.st.regs.get .x28).eval (regState (BitVec.ofNat 64 n.val)) =
      BitVec.ofNat 64 (lowerPathSave 2 n.val) := by decide +kernel

def signThreeCode : List (BitVec 32) := [0x5580206f,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13,0x13]
def signThreeLoadCode : List (BitVec 32) := [0x20e37,0x550e3183,0x3f1f193]
def signThreeSaveCode : List (BitVec 32) := [0x7999ae37,0x996e0e13,0xbe1e13,0xccde0e13,0xbe1e13,0xd66e0e13,0xae1e13,0x19ee0e13,0x3e5e33,0x1e7e13,0x8e1e13,0x1c181b3,0x6666e37,0x66ae0e13,0xbe1e13,0x333e0e13,0xbe1e13,0x29ae0e13,0xae1e13,0xe60e0e13,0x3e5e33,0x1e7e13,0x1e1e13,0x81d193,0x3e0e33]
def signThreeGateCode : List (BitVec 32) := [0x63b1b3,0x403001b3,0x3e7e33,0x1c383b3,0x66e37,0x9ecfa06f]
def signThreeTailCode : List (BitVec 32) := signThreeLoadCode ++ signThreeSaveCode ++ signThreeGateCode
sym_block signThreeJump := symRun {noAlias:=true} signThreeCode (pcOf 26050) 10
sym_block signThreeLoad := symRun {noAlias:=true} signThreeLoadCode (pcOf 28440) 10
sym_block signThreeSave := symRun {noAlias:=true} signThreeSaveCode (pcOf 28443) 40
sym_block signThreeGate := symRun {noAlias:=true} signThreeGateCode (pcOf 28468) 20
theorem signThreeSave_only : onlyReg .x3 (signThreeSave.res.st.regs.get .x28) = true := by decide +kernel
theorem signThreeSave_checked : ∀ n : Fin 64,
    (signThreeSave.res.st.regs.get .x28).eval (regState (BitVec.ofNat 64 n.val)) =
      BitVec.ofNat 64 (lowerPathSave 3 n.val) := by decide +kernel

theorem expand1_steps {im : Image} (hc : CodeAt im (pcOf 88106) expand1Code)
    (ht : CodeAt im (pcOf 90281) expand1TailCode)
    (s : MachineState) (hp : s.pc=pcOf 88106) (index credit residual : Nat)
    (hi : index<2^64) (hcLt : credit<2^64) (hrLt : residual<2^64)
    (h28 : s.getReg .x28=0x66000#64) (hr : s.getReg .x21=BitVec.ofNat 64 residual)
    (hm : s.getMem 417856#64=BitVec.ofNat 64 credit)
    (hindex : s.getMem 0x20550#64=BitVec.ofNat 64 index) :
    ∃ t, Steps im s 68 68 t ∧ t.pc=pcOf 46936 ∧
      t.getReg .x6=BitVec.ofNat 64 (guardedCredit residual credit
        (lowerPathSave 1 (index/2^12))) ∧
      RegsExcept s t [.x6,.x7,.x28] ∧ Frame s t (fun _=>False) := by
  obtain ⟨h12, hG⟩ := codeAt_split ht
  obtain ⟨hL, hS⟩ := codeAt_split h12
  have hS' : CodeAt im (pcOf 90285) expand1SaveCode := hS
  have hG' : CodeAt im (pcOf 90341) expand1GateCode := hG
  let u0 := expand1Jump.res.toState s
  have su0 : Steps im s 1 1 u0 := symRun_sound expand1Jump hc s hp (by simp [expand1Jump.res,rv_simp])
  have ru0 : RegsExcept s u0 [] := by intro r _; cases r <;> rfl
  let u1 := expand1Load.res.toState u0
  have su1 : Steps im u0 4 4 u1 := symRun_sound expand1Load hL u0 rfl (by simp [expand1Load.res,rv_simp])
  have ru1 : RegsExcept u0 u1 [.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 ((index/2^12)%128) := by
    have h7 := extract_word index 12 7 hi (by decide)
    simp only [show (2:Nat)^7-1=127 from rfl, show (2:Nat)^7=128 from rfl] at h7
    simpa [u1,u0,expand1Load.res,expand1Jump.res,rv_simp,hindex] using h7
  let u2 := expand1Save.res.toState u1
  have su2 : Steps im u1 56 56 u2 := symRun_sound expand1Save hS' u1 rfl (by simp [expand1Save.res,rv_simp])
  have ru2 : RegsExcept u1 u2 [.x6,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u2_6 : u2.getReg .x6 = BitVec.ofNat 64 (lowerPathSave 1 (index/2^12)) := by
    rw [lowerPathSave_one_mod (index/2^12)]
    rw [Result.toState_getReg]
    exact fin_value (by decide) expand1Save_only expand1Save_checked u1 _ (Nat.mod_lt _ (by decide)) u1_7
  let t := expand1Gate.res.toState u2
  have st : Steps im u2 7 7 t := symRun_sound expand1Gate hG' u2 rfl (by simp [expand1Gate.res,rv_simp])
  have rt : RegsExcept u2 t [.x6,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  refine ⟨t, ((su0.trans su1).trans su2).trans st, rfl, ?_, (((ru0.trans ru1).trans ru2).trans rt).mono (by decide), fun _ _ _ => rfl⟩
  have u2_21 : u2.getReg .x21 = BitVec.ofNat 64 residual := (ru2 .x21 (by decide)).trans ((ru1 .x21 (by decide)).trans ((ru0 .x21 (by decide)).trans hr))
  have u2_m : u2.getMem 417856#64 = BitVec.ofNat 64 credit := hm
  have hg := gated_word3 residual credit (lowerPathSave 1 (index/2^12)) hrLt hcLt (lowerPathSave_le_three 1 _)
  simpa [t,expand1Gate.res,rv_simp,u2_6,u2_21,u2_m] using hg
#print axioms expand1_steps

theorem expand2_steps {im : Image} (hc : CodeAt im (pcOf 88072) expand2Code)
    (ht : CodeAt im (pcOf 90348) expand2TailCode)
    (s : MachineState) (hp : s.pc=pcOf 88072) (index credit residual : Nat)
    (hi : index<2^64) (hcLt : credit<2^64) (hrLt : residual<2^64)
    (h28 : s.getReg .x28=0x66000#64) (hr : s.getReg .x21=BitVec.ofNat 64 residual)
    (hm : s.getMem 417864#64=BitVec.ofNat 64 credit)
    (hindex : s.getMem 0x20550#64=BitVec.ofNat 64 index) :
    ∃ t, Steps im s 38 38 t ∧ t.pc=pcOf 46952 ∧
      t.getReg .x6=BitVec.ofNat 64 (guardedCredit residual credit
        (lowerPathSave 2 (index/2^6))) ∧
      RegsExcept s t [.x6,.x7,.x28] ∧ Frame s t (fun _=>False) := by
  obtain ⟨h12, hG⟩ := codeAt_split ht
  obtain ⟨hL, hS⟩ := codeAt_split h12
  have hS' : CodeAt im (pcOf 90352) expand2SaveCode := hS
  have hG' : CodeAt im (pcOf 90378) expand2GateCode := hG
  let u0 := expand2Jump.res.toState s
  have su0 : Steps im s 1 1 u0 := symRun_sound expand2Jump hc s hp (by simp [expand2Jump.res,rv_simp])
  have ru0 : RegsExcept s u0 [] := by intro r _; cases r <;> rfl
  let u1 := expand2Load.res.toState u0
  have su1 : Steps im u0 4 4 u1 := symRun_sound expand2Load hL u0 rfl (by simp [expand2Load.res,rv_simp])
  have ru1 : RegsExcept u0 u1 [.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 ((index/2^6)%64) := by
    have h6 := extract_word index 6 6 hi (by decide)
    simp only [show (2:Nat)^6-1=63 from rfl, show (2:Nat)^6=64 from rfl] at h6
    simpa [u1,u0,expand2Load.res,expand2Jump.res,rv_simp,hindex] using h6
  let u2 := expand2Save.res.toState u1
  have su2 : Steps im u1 26 26 u2 := symRun_sound expand2Save hS' u1 rfl (by simp [expand2Save.res,rv_simp])
  have ru2 : RegsExcept u1 u2 [.x6,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u2_6 : u2.getReg .x6 = BitVec.ofNat 64 (lowerPathSave 2 (index/2^6)) := by
    rw [lowerPathSave_two_mod (index/2^6)]
    rw [Result.toState_getReg]
    exact fin_value (by decide) expand2Save_only expand2Save_checked u1 _ (Nat.mod_lt _ (by decide)) u1_7
  let t := expand2Gate.res.toState u2
  have st : Steps im u2 7 7 t := symRun_sound expand2Gate hG' u2 rfl (by simp [expand2Gate.res,rv_simp])
  have rt : RegsExcept u2 t [.x6,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  refine ⟨t, ((su0.trans su1).trans su2).trans st, rfl, ?_, (((ru0.trans ru1).trans ru2).trans rt).mono (by decide), fun _ _ _ => rfl⟩
  have u2_21 : u2.getReg .x21 = BitVec.ofNat 64 residual := (ru2 .x21 (by decide)).trans ((ru1 .x21 (by decide)).trans ((ru0 .x21 (by decide)).trans hr))
  have u2_m : u2.getMem 417864#64 = BitVec.ofNat 64 credit := hm
  have hg := gated_word3 residual credit (lowerPathSave 2 (index/2^6)) hrLt hcLt (lowerPathSave_le_three 2 _)
  simpa [t,expand2Gate.res,rv_simp,u2_6,u2_21,u2_m] using hg
#print axioms expand2_steps

theorem expand3_steps {im : Image} (hc : CodeAt im (pcOf 88084) expand3Code)
    (ht : CodeAt im (pcOf 90385) expand3TailCode)
    (s : MachineState) (hp : s.pc=pcOf 88084) (index credit residual : Nat)
    (hi : index<2^64) (hcLt : credit<2^64) (hrLt : residual<2^64)
    (h28 : s.getReg .x28=0x66000#64) (hr : s.getReg .x21=BitVec.ofNat 64 residual)
    (hm : s.getMem 417872#64=BitVec.ofNat 64 credit)
    (hindex : s.getMem 0x20550#64=BitVec.ofNat 64 index) :
    ∃ t, Steps im s 37 37 t ∧ t.pc=pcOf 46969 ∧
      t.getReg .x6=BitVec.ofNat 64 (guardedCredit residual credit
        (lowerPathSave 3 (index/2^0))) ∧
      RegsExcept s t [.x6,.x7,.x28] ∧ Frame s t (fun _=>False) := by
  obtain ⟨h12, hG⟩ := codeAt_split ht
  obtain ⟨hL, hS⟩ := codeAt_split h12
  have hS' : CodeAt im (pcOf 90388) expand3SaveCode := hS
  have hG' : CodeAt im (pcOf 90414) expand3GateCode := hG
  let u0 := expand3Jump.res.toState s
  have su0 : Steps im s 1 1 u0 := symRun_sound expand3Jump hc s hp (by simp [expand3Jump.res,rv_simp])
  have ru0 : RegsExcept s u0 [] := by intro r _; cases r <;> rfl
  let u1 := expand3Load.res.toState u0
  have su1 : Steps im u0 3 3 u1 := symRun_sound expand3Load hL u0 rfl (by simp [expand3Load.res,rv_simp])
  have ru1 : RegsExcept u0 u1 [.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 ((index/2^0)%64) := by
    have h6 := extract_word index 0 6 hi (by decide)
    simp only [show (2:Nat)^6-1=63 from rfl, show (2:Nat)^6=64 from rfl, BitVec.ushiftRight_zero] at h6
    simpa [u1,u0,expand3Load.res,expand3Jump.res,rv_simp,hindex] using h6
  let u2 := expand3Save.res.toState u1
  have su2 : Steps im u1 26 26 u2 := symRun_sound expand3Save hS' u1 rfl (by simp [expand3Save.res,rv_simp])
  have ru2 : RegsExcept u1 u2 [.x6,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u2_6 : u2.getReg .x6 = BitVec.ofNat 64 (lowerPathSave 3 (index/2^0)) := by
    rw [lowerPathSave_three_mod (index/2^0)]
    rw [Result.toState_getReg]
    exact fin_value (by decide) expand3Save_only expand3Save_checked u1 _ (Nat.mod_lt _ (by decide)) u1_7
  let t := expand3Gate.res.toState u2
  have st : Steps im u2 7 7 t := symRun_sound expand3Gate hG' u2 rfl (by simp [expand3Gate.res,rv_simp])
  have rt : RegsExcept u2 t [.x6,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  refine ⟨t, ((su0.trans su1).trans su2).trans st, rfl, ?_, (((ru0.trans ru1).trans ru2).trans rt).mono (by decide), fun _ _ _ => rfl⟩
  have u2_21 : u2.getReg .x21 = BitVec.ofNat 64 residual := (ru2 .x21 (by decide)).trans ((ru1 .x21 (by decide)).trans ((ru0 .x21 (by decide)).trans hr))
  have u2_m : u2.getMem 417872#64 = BitVec.ofNat 64 credit := hm
  have hg := gated_word3 residual credit (lowerPathSave 3 (index/2^0)) hrLt hcLt (lowerPathSave_le_three 3 _)
  simpa [t,expand3Gate.res,rv_simp,u2_6,u2_21,u2_m] using hg
#print axioms expand3_steps

theorem signTop_steps {im : Image} (hc : CodeAt im (pcOf 1981) signTopCode)
    (ht : CodeAt im (pcOf 28337) signTopTailCode)
    (s : MachineState) (hp : s.pc=pcOf 1981) (index credit residual : Nat)
    (hi : index<2^64) (hcLt : credit<2^64) (hrLt : residual<2^64)
    (hr : s.getReg .x6=BitVec.ofNat 64 residual) (h28 : s.getReg .x28=0x66000#64) (hm : s.getMem 0x66018#64=BitVec.ofNat 64 credit)
    (hindex : s.getMem 0x20550#64=BitVec.ofNat 64 index) :
    ∃ t, Steps im s 69 69 t ∧ t.pc=pcOf 22234 ∧
      t.getReg .x7=BitVec.ofNat 64 (guardedCredit residual credit
        (lowerPathSave 1 (index/2^12))) ∧ t.getReg .x28=0x66000#64 ∧
      RegsExcept s t [.x3,.x7,.x28] ∧ Frame s t (fun _=>False) := by
  obtain ⟨h12, hG⟩ := codeAt_split ht
  obtain ⟨hL, hS⟩ := codeAt_split h12
  have hS' : CodeAt im (pcOf 28341) signTopSaveCode := hS
  have hG' : CodeAt im (pcOf 28397) signTopGateCode := hG
  let u0 := signTopJump.res.toState s
  have su0 : Steps im s 1 1 u0 := symRun_sound signTopJump hc s hp (by simp [signTopJump.res,rv_simp])
  have ru0 : RegsExcept s u0 [] := by intro r _; cases r <;> rfl
  let u1 := signTopLoad.res.toState u0
  have su1 : Steps im u0 4 4 u1 := symRun_sound signTopLoad hL u0 rfl (by simp [signTopLoad.res,rv_simp])
  have ru1 : RegsExcept u0 u1 [.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 ((index/2^12)%128) := by
    have h7 := extract_word index 12 7 hi (by decide)
    simp only [show (2:Nat)^7-1=127 from rfl, show (2:Nat)^7=128 from rfl] at h7
    simpa [u1,u0,signTopLoad.res,signTopJump.res,rv_simp,hindex] using h7
  let u2 := signTopSave.res.toState u1
  have su2 : Steps im u1 56 56 u2 := symRun_sound signTopSave hS' u1 rfl (by simp [signTopSave.res,rv_simp])
  have ru2 : RegsExcept u1 u2 [.x3,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u2_3 : u2.getReg .x3 = BitVec.ofNat 64 (lowerPathSave 1 (index/2^12)) := by
    rw [lowerPathSave_one_mod (index/2^12)]
    rw [Result.toState_getReg]
    exact fin_value (by decide) signTopSave_only signTopSave_checked u1 _ (Nat.mod_lt _ (by decide)) u1_7
  let t := signTopGate.res.toState u2
  have st : Steps im u2 8 8 t := symRun_sound signTopGate hG' u2 rfl (by simp [signTopGate.res,rv_simp])
  have rt : RegsExcept u2 t [.x3,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  refine ⟨t, ((su0.trans su1).trans su2).trans st, rfl, ?_, rfl, (((ru0.trans ru1).trans ru2).trans rt).mono (by decide), fun _ _ _ => rfl⟩
  have u2_6 : u2.getReg .x6 = BitVec.ofNat 64 residual := (ru2 .x6 (by decide)).trans ((ru1 .x6 (by decide)).trans ((ru0 .x6 (by decide)).trans hr))
  have u2_m : u2.getMem 0x66018#64 = BitVec.ofNat 64 credit := hm
  have hg := gated_word3 residual credit (lowerPathSave 1 (index/2^12)) hrLt hcLt (lowerPathSave_le_three 1 _)
  simpa [t,signTopGate.res,rv_simp,u2_3,u2_6,u2_m] using hg
#print axioms signTop_steps

theorem signTwo_steps {im : Image} (hc : CodeAt im (pcOf 26038) signTwoCode)
    (ht : CodeAt im (pcOf 28405) signTwoTailCode)
    (s : MachineState) (hp : s.pc=pcOf 26038) (index credit residual : Nat)
    (hi : index<2^64) (hcLt : credit<2^64) (hrLt : residual<2^64)
    (hr : s.getReg .x6=BitVec.ofNat 64 residual) (h7 : s.getReg .x7=BitVec.ofNat 64 credit)
    (hindex : s.getMem 0x20550#64=BitVec.ofNat 64 index) :
    ∃ t, Steps im s 36 36 t ∧ t.pc=pcOf 22452 ∧
      t.getReg .x7=BitVec.ofNat 64 (guardedCredit residual credit
        (lowerPathSave 2 (index/2^6))) ∧ t.getReg .x28=0x66000#64 ∧
      RegsExcept s t [.x3,.x7,.x28] ∧ Frame s t (fun _=>False) := by
  obtain ⟨h12, hG⟩ := codeAt_split ht
  obtain ⟨hL, hS⟩ := codeAt_split h12
  have hS' : CodeAt im (pcOf 28409) signTwoSaveCode := hS
  have hG' : CodeAt im (pcOf 28434) signTwoGateCode := hG
  let u0 := signTwoJump.res.toState s
  have su0 : Steps im s 1 1 u0 := symRun_sound signTwoJump hc s hp (by simp [signTwoJump.res,rv_simp])
  have ru0 : RegsExcept s u0 [] := by intro r _; cases r <;> rfl
  let u1 := signTwoLoad.res.toState u0
  have su1 : Steps im u0 4 4 u1 := symRun_sound signTwoLoad hL u0 rfl (by simp [signTwoLoad.res,rv_simp])
  have ru1 : RegsExcept u0 u1 [.x3,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u1_3 : u1.getReg .x3 = BitVec.ofNat 64 ((index/2^6)%64) := by
    have h6 := extract_word index 6 6 hi (by decide)
    simp only [show (2:Nat)^6-1=63 from rfl, show (2:Nat)^6=64 from rfl] at h6
    simpa [u1,u0,signTwoLoad.res,signTwoJump.res,rv_simp,hindex] using h6
  let u2 := signTwoSave.res.toState u1
  have su2 : Steps im u1 25 25 u2 := symRun_sound signTwoSave hS' u1 rfl (by simp [signTwoSave.res,rv_simp])
  have ru2 : RegsExcept u1 u2 [.x3,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u2_28 : u2.getReg .x28 = BitVec.ofNat 64 (lowerPathSave 2 (index/2^6)) := by
    rw [lowerPathSave_two_mod (index/2^6)]
    rw [Result.toState_getReg]
    exact fin_value (by decide) signTwoSave_only signTwoSave_checked u1 _ (Nat.mod_lt _ (by decide)) u1_3
  let t := signTwoGate.res.toState u2
  have st : Steps im u2 6 6 t := symRun_sound signTwoGate hG' u2 rfl (by simp [signTwoGate.res,rv_simp])
  have rt : RegsExcept u2 t [.x3,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  refine ⟨t, ((su0.trans su1).trans su2).trans st, rfl, ?_, rfl, (((ru0.trans ru1).trans ru2).trans rt).mono (by decide), fun _ _ _ => rfl⟩
  have u2_6 : u2.getReg .x6 = BitVec.ofNat 64 residual := (ru2 .x6 (by decide)).trans ((ru1 .x6 (by decide)).trans ((ru0 .x6 (by decide)).trans hr))
  have u2_7 : u2.getReg .x7 = BitVec.ofNat 64 credit := (ru2 .x7 (by decide)).trans ((ru1 .x7 (by decide)).trans ((ru0 .x7 (by decide)).trans h7))
  have hg := gated_word3 residual credit (lowerPathSave 2 (index/2^6)) hrLt hcLt (lowerPathSave_le_three 2 _)
  simpa [t,signTwoGate.res,rv_simp,u2_28,u2_6,u2_7] using hg
#print axioms signTwo_steps

theorem signThree_steps {im : Image} (hc : CodeAt im (pcOf 26050) signThreeCode)
    (ht : CodeAt im (pcOf 28440) signThreeTailCode)
    (s : MachineState) (hp : s.pc=pcOf 26050) (index credit residual : Nat)
    (hi : index<2^64) (hcLt : credit<2^64) (hrLt : residual<2^64)
    (hr : s.getReg .x6=BitVec.ofNat 64 residual) (h7 : s.getReg .x7=BitVec.ofNat 64 credit)
    (hindex : s.getMem 0x20550#64=BitVec.ofNat 64 index) :
    ∃ t, Steps im s 35 35 t ∧ t.pc=pcOf 22452 ∧
      t.getReg .x7=BitVec.ofNat 64 (guardedCredit residual credit
        (lowerPathSave 3 (index/2^0))) ∧ t.getReg .x28=0x66000#64 ∧
      RegsExcept s t [.x3,.x7,.x28] ∧ Frame s t (fun _=>False) := by
  obtain ⟨h12, hG⟩ := codeAt_split ht
  obtain ⟨hL, hS⟩ := codeAt_split h12
  have hS' : CodeAt im (pcOf 28443) signThreeSaveCode := hS
  have hG' : CodeAt im (pcOf 28468) signThreeGateCode := hG
  let u0 := signThreeJump.res.toState s
  have su0 : Steps im s 1 1 u0 := symRun_sound signThreeJump hc s hp (by simp [signThreeJump.res,rv_simp])
  have ru0 : RegsExcept s u0 [] := by intro r _; cases r <;> rfl
  let u1 := signThreeLoad.res.toState u0
  have su1 : Steps im u0 3 3 u1 := symRun_sound signThreeLoad hL u0 rfl (by simp [signThreeLoad.res,rv_simp])
  have ru1 : RegsExcept u0 u1 [.x3,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u1_3 : u1.getReg .x3 = BitVec.ofNat 64 ((index/2^0)%64) := by
    have h6 := extract_word index 0 6 hi (by decide)
    simp only [show (2:Nat)^6-1=63 from rfl, show (2:Nat)^6=64 from rfl, BitVec.ushiftRight_zero] at h6
    simpa [u1,u0,signThreeLoad.res,signThreeJump.res,rv_simp,hindex] using h6
  let u2 := signThreeSave.res.toState u1
  have su2 : Steps im u1 25 25 u2 := symRun_sound signThreeSave hS' u1 rfl (by simp [signThreeSave.res,rv_simp])
  have ru2 : RegsExcept u1 u2 [.x3,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  have u2_28 : u2.getReg .x28 = BitVec.ofNat 64 (lowerPathSave 3 (index/2^0)) := by
    rw [lowerPathSave_three_mod (index/2^0)]
    rw [Result.toState_getReg]
    exact fin_value (by decide) signThreeSave_only signThreeSave_checked u1 _ (Nat.mod_lt _ (by decide)) u1_3
  let t := signThreeGate.res.toState u2
  have st : Steps im u2 6 6 t := symRun_sound signThreeGate hG' u2 rfl (by simp [signThreeGate.res,rv_simp])
  have rt : RegsExcept u2 t [.x3,.x7,.x28] := by intro r hR; cases r <;> simp at hR <;> rfl
  refine ⟨t, ((su0.trans su1).trans su2).trans st, rfl, ?_, rfl, (((ru0.trans ru1).trans ru2).trans rt).mono (by decide), fun _ _ _ => rfl⟩
  have u2_6 : u2.getReg .x6 = BitVec.ofNat 64 residual := (ru2 .x6 (by decide)).trans ((ru1 .x6 (by decide)).trans ((ru0 .x6 (by decide)).trans hr))
  have u2_7 : u2.getReg .x7 = BitVec.ofNat 64 credit := (ru2 .x7 (by decide)).trans ((ru1 .x7 (by decide)).trans ((ru0 .x7 (by decide)).trans h7))
  have hg := gated_word3 residual credit (lowerPathSave 3 (index/2^0)) hrLt hcLt (lowerPathSave_le_three 3 _)
  simpa [t,signThreeGate.res,rv_simp,u2_28,u2_6,u2_7] using hg
#print axioms signThree_steps

def dispatchOneCode : List (BitVec 32) := [0x18e3383,0x100193,0x340863]
sym_block dispatchOne := symRun {noAlias:=true} dispatchOneCode (pcOf 26032) 10
def dispatchTwoCode : List (BitVec 32) := [0x200193,0x2340c63]
sym_block dispatchTwo := symRun {noAlias:=true} dispatchTwoCode (pcOf 26035) 10
def dispatchDefaultCode : List (BitVec 32) := [0xffcfc06f]
sym_block dispatchDefault := symRun {noAlias:=true} dispatchDefaultCode (pcOf 26037) 10
theorem dispatchOne_steps {im : Image} (hc : CodeAt im (pcOf 26032) dispatchOneCode)
    (s : MachineState) (hp : s.pc=pcOf 26032) (lay credit : Nat) (hl : lay<4)
    (h8 : s.getReg .x8=BitVec.ofNat 64 lay) (h28 : s.getReg .x28=0x66000#64)
    (hm : s.getMem 0x66018#64=BitVec.ofNat 64 credit) :
    ∃ t, Steps im s 3 3 t ∧ t.pc=pcOf (if lay=1 then 26038 else 26035) ∧
      t.getReg .x7=BitVec.ofNat 64 credit ∧ RegsExcept s t [.x3,.x7] ∧ Frame s t (fun _=>False) := by
  let t := dispatchOne.res.toState s
  refine ⟨t,symRun_sound dispatchOne hc s hp (by simp [dispatchOne.res,rv_simp,h28] <;> decide),?_,?_,?_,?_⟩
  · interval_cases lay <;> simp [t,dispatchOne.res,rv_simp,h8,pcOf] <;> decide
  · simp [t,dispatchOne.res,rv_simp,h28];exact hm
  · intro r hR;cases r <;> simp at hR <;> rfl
  · intro A ha hn;rfl
#print axioms dispatchOne_steps

theorem dispatchTwo_steps {im : Image} (hc : CodeAt im (pcOf 26035) dispatchTwoCode)
    (s : MachineState) (hp : s.pc=pcOf 26035) (lay : Nat) (hl : lay<4)
    (h8 : s.getReg .x8=BitVec.ofNat 64 lay) :
    ∃ t, Steps im s 2 2 t ∧ t.pc=pcOf (if lay=2 then 26050 else 26037) ∧
      RegsExcept s t [.x3] ∧ Frame s t (fun _=>False) := by
  let t := dispatchTwo.res.toState s
  refine ⟨t,symRun_sound dispatchTwo hc s hp (by simp [dispatchTwo.res,rv_simp]),?_,?_,?_⟩
  · interval_cases lay <;> simp [t,dispatchTwo.res,rv_simp,h8,pcOf] <;> decide
  · intro r hR;cases r <;> simp at hR <;> rfl
  · intro A ha hn;rfl
#print axioms dispatchTwo_steps

theorem dispatchDefault_steps {im : Image} (hc : CodeAt im (pcOf 26037) dispatchDefaultCode)
    (s : MachineState) (hp : s.pc=pcOf 26037) :
    ∃ t, Steps im s 1 1 t ∧ t.pc=pcOf 22452 ∧
      RegsExcept s t [] ∧ Frame s t (fun _=>False) := by
  let t := dispatchDefault.res.toState s
  refine ⟨t,symRun_sound dispatchDefault hc s hp (by simp [dispatchDefault.res,rv_simp]),rfl,?_,?_⟩
  · intro r hR;cases r <;> rfl
  · intro A ha hn;rfl
#print axioms dispatchDefault_steps
end LocalRouteMachineHelpers
