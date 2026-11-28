import SigGolfCandidate.OuterImageWindows
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace OuterImageBankA
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv SigGolfCandidate.Rv SigGolfCandidate.T3M W9Machine W9Drv

/-- C48g: the even (A) path of physical block `b` sits in the coordinate-8 slot `cOf b` (the slot of block `b`), at
offsets `35..63`: A word `i ≥ 1` is the slot's word `34 + i` (the A routine's slot word `0` is the C slot's
`jalr zero,2032(ra)`, not part of the routine). -/
def cOf (b : Nat) : Nat := b%2*64+b/2

def sliceOk (b : Nat) : Bool :=
  (List.range (SharedAProof.childWords b).length).all fun i =>
    i == 0 || (OuterNodeBankLayout.cWords (cOf b))[34+i]? == (SharedAProof.childWords b)[i]?

theorem slices : ∀ b : Fin 128,
    SharedCProof.childBase (cOf b.val)+34=SharedAProof.childBase b.val ∧ cOf b.val<128 ∧ sliceOk b.val=true := by
  decide +kernel

theorem code (j : Nat) (hj : j<128) : SharedAProof.ChildCodeAt OuterImages.expandImage j := by
  obtain ⟨hb,hc,hs⟩:=slices ⟨j,hj⟩
  dsimp only at hb hc hs
  intro i w hi0 hi
  have hil : i<(SharedAProof.childWords j).length := (List.getElem?_eq_some_iff.mp hi).1
  have h1:=List.all_eq_true.mp hs i (List.mem_range.mpr hil)
  have hne : (i==0)=false := by simp only [beq_eq_false_iff_ne]; omega
  rw [hne,Bool.false_or,beq_iff_eq,hi] at h1
  have hcode:=OuterImageBanks.c_child ⟨cOf j,hc⟩
  have h2:=W9Drv.SharedBank.copyCodeAt_of (by unfold SharedCProof.childBase cOf; omega) hcode (34+i) w h1
  rw [← hb]
  simpa only [Nat.add_assoc] using h2

#print axioms code
end OuterImageBankA
