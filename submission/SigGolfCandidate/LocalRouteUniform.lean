import Mathlib
set_option debug.skipKernelTC false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open scoped BigOperators
open Finset
namespace ClaudeWCT.Numerics.LocalRouteUniform

def oneSaveTab : List Nat := [0,1,1,1,1,2,2,1,1,2,2,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,2,2,1,1,2,2,1,1,1,1,0]
def twoSaveTab : List Nat := [0,1,1,1,1,2,2,1,1,2,2,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,2,2,1,1,2,2,1,1,1,1,0]
def threeSaveTab : List Nat := [0,1,1,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,1,2,1,2,2,1,1,2,2,1,1,2,2,1,1,2,1,2,1,2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,1,1,0]
def saveATab : List Nat := [0,1,1,1,1,2,2,1,1,2,2,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,2,2,1,1,2,2,1,1,1,1,0]
def saveBTab : List Nat := [0,1,1,1,1,2,2,1,1,2,2,2,2,2,2,1,1,2,2,2,1,2,2,1,2,3,3,2,2,2,2,1,1,2,2,2,2,3,3,2,2,3,3,2,2,2,2,1,1,2,2,2,2,2,2,1,1,2,2,1,1,1,1,0]

def oneSave (n : Nat) : Nat := oneSaveTab.getD (n % 128) 0
def twoSave (n : Nat) : Nat := twoSaveTab.getD (n % 64) 0
def threeSave (n : Nat) : Nat := threeSaveTab.getD (n % 64) 0
def saveA (r : Nat) : Nat := saveATab.getD (r % 64) 0
def saveB (r : Nat) : Nat := saveBTab.getD (r % 64) 0

theorem oneSave_le_three : ∀ i : Fin 128, oneSave i.val ≤ 3 := by decide +kernel
theorem twoSave_le_three : ∀ i : Fin 64, twoSave i.val ≤ 3 := by decide +kernel
theorem threeSave_le_two : ∀ i : Fin 64, threeSave i.val ≤ 2 := by decide +kernel
theorem saveA_le_three : ∀ i : Fin 64, saveA i.val ≤ 3 := by decide +kernel
theorem saveB_le_three : ∀ i : Fin 64, saveB i.val ≤ 3 := by decide +kernel

theorem sum_ternary {n : Nat} (g : Fin n → Nat) (h : ∀ i, g i ≤ 2) (f : Nat → Nat) :
    (∑ i : Fin n, f (g i)) =
      ((univ.filter fun i => g i=0).card)*f 0 + ((univ.filter fun i => g i=1).card)*f 1 +
        ((univ.filter fun i => g i=2).card)*f 2 := by
  have point (i : Fin n) : f (g i) =
      (if g i=0 then f 0 else 0) + (if g i=1 then f 1 else 0) + (if g i=2 then f 2 else 0) := by
    have hi := h i
    have cases : g i=0 ∨ g i=1 ∨ g i=2 := by omega
    rcases cases with hc | hc | hc <;> simp [hc]
  simp_rw [point]
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  simp

theorem sum_quaternary {n : Nat} (g : Fin n → Nat) (h : ∀ i, g i ≤ 3) (f : Nat → Nat) :
    (∑ i : Fin n, f (g i)) =
      ((univ.filter fun i => g i=0).card)*f 0 + ((univ.filter fun i => g i=1).card)*f 1 +
        ((univ.filter fun i => g i=2).card)*f 2 + ((univ.filter fun i => g i=3).card)*f 3 := by
  have point (i : Fin n) : f (g i) =
      (if g i=0 then f 0 else 0) + (if g i=1 then f 1 else 0) +
        (if g i=2 then f 2 else 0) + (if g i=3 then f 3 else 0) := by
    have hi := h i
    have cases : g i=0 ∨ g i=1 ∨ g i=2 ∨ g i=3 := by omega
    rcases cases with hc | hc | hc | hc <;> simp [hc]
  simp_rw [point]
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  simp

theorem one_c0 : ((univ : Finset (Fin 128)).filter fun i => oneSave i.val=0).card=2 := by decide +kernel
theorem one_c1 : ((univ : Finset (Fin 128)).filter fun i => oneSave i.val=1).card=22 := by decide +kernel
theorem one_c2 : ((univ : Finset (Fin 128)).filter fun i => oneSave i.val=2).card=72 := by decide +kernel
theorem one_c3 : ((univ : Finset (Fin 128)).filter fun i => oneSave i.val=3).card=32 := by decide +kernel

theorem two_c0 : ((univ : Finset (Fin 64)).filter fun i => twoSave i.val=0).card=2 := by decide +kernel
theorem two_c1 : ((univ : Finset (Fin 64)).filter fun i => twoSave i.val=1).card=18 := by decide +kernel
theorem two_c2 : ((univ : Finset (Fin 64)).filter fun i => twoSave i.val=2).card=36 := by decide +kernel
theorem two_c3 : ((univ : Finset (Fin 64)).filter fun i => twoSave i.val=3).card=8 := by decide +kernel

theorem three_c0 : ((univ : Finset (Fin 64)).filter fun i => threeSave i.val=0).card=2 := by decide +kernel
theorem three_c1 : ((univ : Finset (Fin 64)).filter fun i => threeSave i.val=1).card=34 := by decide +kernel
theorem three_c2 : ((univ : Finset (Fin 64)).filter fun i => threeSave i.val=2).card=28 := by decide +kernel

theorem saveA_c0 : ((univ : Finset (Fin 64)).filter fun i => saveA i.val=0).card=2 := by decide +kernel
theorem saveA_c1 : ((univ : Finset (Fin 64)).filter fun i => saveA i.val=1).card=18 := by decide +kernel
theorem saveA_c2 : ((univ : Finset (Fin 64)).filter fun i => saveA i.val=2).card=36 := by decide +kernel
theorem saveA_c3 : ((univ : Finset (Fin 64)).filter fun i => saveA i.val=3).card=8 := by decide +kernel

theorem saveB_c0 : ((univ : Finset (Fin 64)).filter fun i => saveB i.val=0).card=2 := by decide +kernel
theorem saveB_c1 : ((univ : Finset (Fin 64)).filter fun i => saveB i.val=1).card=20 := by decide +kernel
theorem saveB_c2 : ((univ : Finset (Fin 64)).filter fun i => saveB i.val=2).card=36 := by decide +kernel
theorem saveB_c3 : ((univ : Finset (Fin 64)).filter fun i => saveB i.val=3).card=6 := by decide +kernel

def sum1 (f : Nat → Nat) : Nat := ∑ i : Fin 128, f (oneSave i.val)
def sum2 (f : Nat → Nat) : Nat := ∑ i : Fin 64, f (twoSave i.val)
def sum3 (f : Nat → Nat) : Nat := ∑ i : Fin 64, f (threeSave i.val)
def sumA (f : Nat → Nat) : Nat := ∑ i : Fin 64, f (saveA i.val)
def sumB (f : Nat → Nat) : Nat := ∑ i : Fin 64, f (saveB i.val)

theorem sum1_eq (f : Nat → Nat) : sum1 f=2*f 0+22*f 1+72*f 2+32*f 3 := by
  unfold sum1; rw [sum_quaternary _ oneSave_le_three, one_c0, one_c1, one_c2, one_c3]
theorem sum2_eq (f : Nat → Nat) : sum2 f=2*f 0+18*f 1+36*f 2+8*f 3 := by
  unfold sum2; rw [sum_quaternary _ twoSave_le_three, two_c0, two_c1, two_c2, two_c3]
theorem sum3_eq (f : Nat → Nat) : sum3 f=2*f 0+34*f 1+28*f 2 := by
  unfold sum3; rw [sum_ternary _ threeSave_le_two, three_c0, three_c1, three_c2]
theorem sumA_eq (f : Nat → Nat) : sumA f=2*f 0+18*f 1+36*f 2+8*f 3 := by
  unfold sumA; rw [sum_quaternary _ saveA_le_three, saveA_c0, saveA_c1, saveA_c2, saveA_c3]
theorem sumB_eq (f : Nat → Nat) : sumB f=2*f 0+20*f 1+36*f 2+6*f 3 := by
  unfold sumB; rw [sum_quaternary _ saveB_le_three, saveB_c0, saveB_c1, saveB_c2, saveB_c3]

def nested (F : Nat → Nat → Nat → Nat → Nat) : Nat :=
  sumB fun a => sumA fun b => sum1 fun c => sum2 fun d => sum3 fun e => F (b+a) c d e

def weighted (F : Nat → Nat → Nat → Nat → Nat) (r d e : Nat) : Nat :=
  2*F r 0 d e+22*F r 1 d e+72*F r 2 d e+32*F r 3 d e

def topWeighted (F : Nat → Nat → Nat → Nat → Nat) (d e : Nat) : Nat :=
  4*weighted F 0 d e+76*weighted F 1 d e+504*weighted F 2 d e+1396*weighted F 3 d e+
    1564*weighted F 4 d e+504*weighted F 5 d e+48*weighted F 6 d e

def w2 : Nat → Nat | 0 => 2 | 1 => 18 | 2 => 36 | _ => 8
def w3 : Nat → Nat | 0 => 2 | 1 => 34 | _ => 28

def totalWeighted (F : Nat → Nat → Nat → Nat → Nat) : Nat :=
  ∑ d : Fin 4, ∑ e : Fin 3, w2 d.val * w3 e.val * topWeighted F d.val e.val

theorem nested_eq (F : Nat → Nat → Nat → Nat → Nat) :
    nested F = totalWeighted F := by
  unfold nested totalWeighted
  simp only [sumB_eq,sumA_eq,sum1_eq,sum2_eq,sum3_eq,Fin.sum_univ_four,Fin.sum_univ_three]
  simp only [Fin.isValue,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, w2, w3, topWeighted, weighted, Nat.reduceAdd]
  ring

#print axioms nested_eq

def evalIndex (F : Nat → Nat → Nat → Nat → Nat) (n : Nat) : Nat :=
  F (saveA (n/524288) + saveB (n/33554432)) (oneSave (n/4096)) (twoSave (n/64)) (threeSave n)

theorem eval_join (F : Nat → Nat → Nat → Nat → Nat)
    (a b : Fin 64) (c : Fin 128) (d e : Fin 64) :
    evalIndex F (((((a.val*64+b.val)*128+c.val)*64+d.val)*64+e.val)) =
      F (saveA b.val + saveB a.val) (oneSave c.val) (twoSave d.val) (threeSave e.val) := by
  let n := ((((a.val*64+b.val)*128+c.val)*64+d.val)*64+e.val)
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have he := e.isLt
  have h0 : n/524288%64=b.val%64 := by dsimp [n]; omega
  have h1' : n/33554432%64=a.val%64 := by dsimp [n]; omega
  have h2 : n/4096%128=c.val%128 := by dsimp [n]; omega
  have h3 : n/64%64=d.val%64 := by dsimp [n]; omega
  have h4 : n%64=e.val%64 := by dsimp [n]; omega
  change evalIndex F n = _
  unfold evalIndex saveA saveB oneSave twoSave threeSave
  simp only [h0,h1',h2,h3,h4]

theorem sum_split (n m : Nat) (f : Nat → Nat) :
    (∑ i : Fin (n*m), f i.val) = ∑ a : Fin n, ∑ b : Fin m, f (a.val*m+b.val) := by
  rw [← (finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m)).sum_comp]
  rw [Fintype.sum_prod_type]
  change (∑ a : Fin n, ∑ b : Fin m, f (b.val+m*a.val)) = _
  simp only [Nat.mul_comm, Nat.add_comm]

theorem index_nested (F : Nat → Nat → Nat → Nat → Nat) :
    (∑ i : Fin (2^31), evalIndex F i.val) = nested F := by
  let f0 := evalIndex F
  let f1 := fun n => ∑ e : Fin 64, f0 (n*64+e.val)
  let f2 := fun n => ∑ d : Fin 64, f1 (n*64+d.val)
  let f3 := fun n => ∑ c : Fin 128, f2 (n*128+c.val)
  let f4 := fun n => ∑ b : Fin 64, f3 (n*64+b.val)
  change (∑ i : Fin ((64*64*128*64)*64), f0 i.val) = _
  rw [sum_split (64*64*128*64) 64 f0]
  change (∑ i : Fin ((64*64*128)*64), f1 i.val) = _
  rw [sum_split (64*64*128) 64 f1]
  change (∑ i : Fin ((64*64)*128), f2 i.val) = _
  rw [sum_split (64*64) 128 f2]
  change (∑ i : Fin (64*64), f3 i.val) = _
  rw [sum_split 64 64 f3]
  dsimp only [f4,f3,f2,f1,f0]
  simp_rw [eval_join]
  unfold nested sumB sumA sum1 sum2 sum3
  rfl

theorem index_uniform (F : Nat → Nat → Nat → Nat → Nat) :
    (∑ i : Fin (2^31), evalIndex F i.val) = totalWeighted F := by
  rw [index_nested,nested_eq]
#print axioms index_uniform
end ClaudeWCT.Numerics.LocalRouteUniform
