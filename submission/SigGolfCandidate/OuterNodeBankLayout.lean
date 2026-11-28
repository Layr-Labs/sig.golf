import SigGolfCandidate.OuterNodeHelper
import SigGolfCandidate.Merge091
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace OuterNodeBankLayout
open RiscvZkvm.Rv64 SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv SigGolfCandidate.Rv
open SigGolfCandidate.T3M OuterNodeHelper

def bSite (j : Nat) : Nat := W9Drv.SharedBProof.ecIdx j 6
def cSite (j : Nat) : Nat := W9Drv.SharedCProof.ecIdx j 6

def patch (old : List (BitVec 32)) (site : Nat) (helper : List (BitVec 32)) : List (BitVec 32) :=
  old.take site++[0x80006f]++(old.drop (site+1)).take 1++helper++old.drop (site+2+helper.length)

def bWords (j : Nat) : List (BitVec 32) := patch (W9Drv.SharedBProof.childWords j) (bSite j) bCode
/-- C47: the c8 grinder is site dependent (its last word jumps to the absolute word 46862). C48g: the grinder of C
slot `j` (physical block `2 (j % 64) + j / 64`) left the slot (whose words `35..63` now hold the even path of that
block, shared with verify); it sits at `231617 + 32 · block`, in the vacated even path table (expand only, placed by
`OuterImages.expandPatch`). -/
def cHelperAt (j : Nat) : Nat := 231617+32*(2*(j%64)+j/64)
/-- C48g: the c8 path's last `ecall` becomes the far `jal zero,cHelperAt j`. -/
def cJump (j : Nat) : BitVec 32 :=
  SigGolfCandidate.FtsGrind.encJal 0 (SigGolfCandidate.FtsGrind.jOff (W9Drv.SharedCProof.childBase j+cSite j) (cHelperAt j))
/-- C48g: expand's C slot is verify's with one word patched (the site). -/
def cWords (j : Nat) : List (BitVec 32) :=
  (W9Drv.SharedCProof.childWords j).take (cSite j)++[cJump j]++(W9Drv.SharedCProof.childWords j).drop (cSite j+1)
/-- C48g: the grinder's code at its site. -/
def GrindCodeAt (im : Image) (j : Nat) : Prop := CodeAt im (pcOf (cHelperAt j)) (cCode (cHelperAt j))

theorem b_space : ∀ j : Fin 128,
    (W9Drv.SharedBProof.childWords j.val).length=64 ∧ bSite j.val+2+bCode.length≤64 ∧
    ((W9Drv.SharedBProof.childWords j.val).drop (bSite j.val+2)).take bCode.length=
      List.replicate bCode.length 0x13 := by decide +kernel

theorem c_space : ∀ j : Fin 128,
    (W9Drv.SharedCProof.childWords j.val).length=64 ∧ cSite j.val+2≤64 ∧ cHelperAt j.val+25<2^18 ∧
      W9Drv.SharedCProof.childBase j.val+cSite j.val<2^18 := by decide +kernel

theorem b_slices : ∀ j : Fin 128,
    (bWords j.val).length=64 ∧
    ((bWords j.val).drop (bSite j.val+2)).take bCode.length=bCode ∧
    (bWords j.val).take (bSite j.val)=(W9Drv.SharedBProof.childWords j.val).take (bSite j.val) ∧
    (bWords j.val)[bSite j.val]?=some 0x80006f ∧
    (bWords j.val)[bSite j.val+1]?=(W9Drv.SharedBProof.childWords j.val)[bSite j.val+1]? := by decide +kernel

theorem c_slices : ∀ j : Fin 128,
    (cWords j.val).length=64 ∧
    (cWords j.val).take (cSite j.val)=(W9Drv.SharedCProof.childWords j.val).take (cSite j.val) ∧
    (cWords j.val)[cSite j.val]?=some (cJump j.val) ∧
    (cWords j.val)[cSite j.val+1]?=(W9Drv.SharedCProof.childWords j.val)[cSite j.val+1]? := by decide +kernel

theorem b_helper_code {im : Image} (j : Fin 128)
    (hc : CodeAt im (pcOf (W9Drv.SharedBProof.childBase j.val)) (bWords j.val)) :
    CodeAt im (pcOf (W9Drv.SharedBProof.childBase j.val+bSite j.val+2)) bCode := by
  have hs:=b_slices j
  have hb:=b_space j
  have h:=SigGolfCandidate.FtsGrind.codeAt_sub (bSite j.val+2) hc (by rw [hs.1];omega) hs.2.1
  simpa only [Nat.add_assoc] using h

/-- C47: the c8 grinder's `jal` lies below word `2 ^ 18`. -/
theorem c_helper_lt (j : Fin 128) : cHelperAt j.val+25<2^18 := (c_space j).2.2.1

#print axioms b_helper_code
#print axioms c_helper_lt

#print axioms b_space
#print axioms c_space
#print axioms b_slices
#print axioms c_slices
end OuterNodeBankLayout
