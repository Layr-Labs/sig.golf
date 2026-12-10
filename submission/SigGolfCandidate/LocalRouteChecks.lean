import SigGolfCandidate.Merge044
import SigGolfCandidate.LocalRouteNumerics
import SigGolfCandidate.Policy75Safe23
set_option debug.skipKernelTC false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ClaudeWCT.Numerics.LocalRoute.Checks
open ClaudeWCT.WCT9
def row1 (mask : Nat) : Array Nat := Tables.rows1[mask]?.getD #[]
def row2 (mask : Nat) : Array Nat := Tables.rows2[mask]?.getD #[]
def row3 (mask : Nat) : Array Nat := Tables.rows3[mask]?.getD #[]

private def row2Base : Nat → Array Nat
  | 0 => Tables.row2_0 | 1 => Tables.row2_1 | _ => Tables.row2_2

private def row1Base : Nat → Array Nat
  | 0 => Tables.row1_0 | 1 => Tables.row1_1 | 2 => Tables.row1_2 | 3 => Tables.row1_3
  | 4 => Tables.row1_4 | 5 => Tables.row1_5 | 6 => Tables.row1_6 | 7 => Tables.row1_7
  | 8 => Tables.row1_8 | 9 => Tables.row1_9 | 10 => Tables.row1_10 | _ => Tables.row1_11

private theorem row2Base_eq (m : Nat) (hm : m < 3) : row2Base m = row2 m := by
  interval_cases m <;> rfl

private theorem row1Base_eq (m : Nat) (hm : m < 12) : row1Base m = row1 m := by
  interval_cases m <;> rfl

def nextMassShift (hist : List (Nat × Nat)) (floor residual k : Nat) (base : Array Nat) : Nat :=
  (hist.filter (fun e => decide (floor ≤ e.1))).foldl
    (fun n e => n + e.2 * (base[residual - e.1 - k]?.getD 0)) 0

def recurrenceCheckShift (den : Nat) (hist : List (Nat × Nat)) (floor residual k : Nat)
    (base : Array Nat) (value : Nat) : Bool :=
  let mass := ClaudeWCT.Numerics.CanonicalCompression.acceptedMass hist floor
  decide (ClaudeWCT.Numerics.CanonicalCompression.scale ≤ value) && decide (mass ≤ den) &&
    hist.all (fun e => decide (floor ≤ e.1 → residual - e.1 < base.size)) &&
    decide (ClaudeWCT.Numerics.CanonicalCompression.zNum * (den - mass) <
      ClaudeWCT.Numerics.CanonicalCompression.zDen * den) &&
    decide (ClaudeWCT.Numerics.CanonicalCompression.zNum * nextMassShift hist floor residual k base ≤
      value * (ClaudeWCT.Numerics.CanonicalCompression.zDen * den -
        ClaudeWCT.Numerics.CanonicalCompression.zNum * (den - mass)))

private theorem foldl_congr {α β : Type} (l : List α) (f g : β → α → β) (init : β)
    (h : ∀ acc x, x ∈ l → f acc x = g acc x) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h init a (by simp)]
    exact ih _ (fun acc x hx => h acc x (by simp [hx]))

private theorem recurrenceCheck_of_shift (den : Nat) (hist : List (Nat × Nat))
    (floor residual k : Nat) (next base : Array Nat) (value : Nat)
    (hsz : next.size = base.size)
    (hget : ∀ r < base.size, next[r]?.getD 0 = base[r - k]?.getD 0)
    (hchk : recurrenceCheckShift den hist floor residual k base value = true) :
    ClaudeWCT.Numerics.CanonicalCompression.recurrenceCheck den hist floor residual next value = true := by
  unfold ClaudeWCT.Numerics.CanonicalCompression.recurrenceCheck
  unfold recurrenceCheckShift at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hchk
  refine ⟨⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩, ?_⟩
  · simpa only [hsz] using h3
  · have hnm : ClaudeWCT.Numerics.CanonicalCompression.nextMass hist floor residual next =
        nextMassShift hist floor residual k base := by
      unfold ClaudeWCT.Numerics.CanonicalCompression.nextMass nextMassShift
      refine foldl_congr _ _ _ 0 (fun acc e he => ?_)
      simp only [List.mem_filter, decide_eq_true_eq] at he
      have hlt : residual - e.1 < base.size := by
        have := (List.all_eq_true.mp h3) e he.1
        simp only [decide_eq_true_eq] at this
        exact this he.2
      rw [hget _ hlt]
    rw [hnm]; exact h5

private theorem row1_size_all : (List.range 48).all (fun m => decide ((row1 m).size = 72)) = true := by decide +kernel
private theorem row2_size_all : (List.range 12).all (fun m => decide ((row2 m).size = 52)) = true := by decide +kernel
private theorem row3_size_all : (List.range 3).all (fun m => decide ((row3 m).size = 27)) = true := by decide +kernel

private theorem row1_size (m : Nat) (hm : m < 48) : (row1 m).size = 72 := by
  simpa using (List.all_eq_true.mp row1_size_all) m (List.mem_range.mpr hm)
private theorem row2_size (m : Nat) (hm : m < 12) : (row2 m).size = 52 := by
  simpa using (List.all_eq_true.mp row2_size_all) m (List.mem_range.mpr hm)
private theorem row3_size (m : Nat) (hm : m < 3) : (row3 m).size = 27 := by
  simpa using (List.all_eq_true.mp row3_size_all) m (List.mem_range.mpr hm)

private def check1Row (mask : Nat) : Bool :=
  (List.range 72).all (fun r => recurrenceCheckShift ClaudeWCT.Numerics.CanonicalCompression.lowerDen
    (ClaudeWCT.Numerics.CanonicalCompression.stageHistogram 1) (Policy75Safe23.threshold 1 r) r
    (mask / 3) (row2Base (mask % 3)) ((row1Base mask)[r]?.getD 0))

private theorem c1_0 : check1Row 0 = true := by decide +kernel
private theorem c1_1 : check1Row 1 = true := by decide +kernel
private theorem c1_2 : check1Row 2 = true := by decide +kernel
private theorem c1_3 : check1Row 3 = true := by decide +kernel
private theorem c1_4 : check1Row 4 = true := by decide +kernel
private theorem c1_5 : check1Row 5 = true := by decide +kernel
private theorem c1_6 : check1Row 6 = true := by decide +kernel
private theorem c1_7 : check1Row 7 = true := by decide +kernel
private theorem c1_8 : check1Row 8 = true := by decide +kernel
private theorem c1_9 : check1Row 9 = true := by decide +kernel
private theorem c1_10 : check1Row 10 = true := by decide +kernel
private theorem c1_11 : check1Row 11 = true := by decide +kernel

private theorem check1Row_ok (mask : Nat) (hm : mask < 12) : check1Row mask = true := by
  interval_cases mask
  · exact c1_0
  · exact c1_1
  · exact c1_2
  · exact c1_3
  · exact c1_4
  · exact c1_5
  · exact c1_6
  · exact c1_7
  · exact c1_8
  · exact c1_9
  · exact c1_10
  · exact c1_11

theorem check1_at (mask r : Nat) (hm : mask<12) (hr : r<72) :
    ClaudeWCT.Numerics.CanonicalCompression.recurrenceCheck ClaudeWCT.Numerics.CanonicalCompression.lowerDen (ClaudeWCT.Numerics.CanonicalCompression.stageHistogram 1) (Policy75Safe23.threshold 1 r) r (row2 mask) ((row1 mask)[r]?.getD 0) = true := by
  refine recurrenceCheck_of_shift _ _ _ _ (mask / 3) (row2 mask) (row2 (mask % 3)) _ ?_ ?_ ?_
  · rw [row2_size mask hm, row2_size (mask % 3) (by omega)]
  · intro i hi
    rw [row2_size (mask % 3) (by omega)] at hi
    have h := (List.all_eq_true.mp Tables.shift2_checked) mask (List.mem_range.mpr hm)
    have h' := (List.all_eq_true.mp h) i (List.mem_range.mpr hi)
    exact of_decide_eq_true h'
  · have hok := (List.all_eq_true.mp (check1Row_ok mask hm)) r (List.mem_range.mpr hr)
    rwa [row2Base_eq (mask % 3) (by omega), row1Base_eq mask hm] at hok
#print axioms check1_at

private def check2Row (mask : Nat) : Bool :=
  (List.range 52).all (fun r => recurrenceCheckShift ClaudeWCT.Numerics.CanonicalCompression.lowerDen
    (ClaudeWCT.Numerics.CanonicalCompression.stageHistogram 2) (Policy75Safe23.threshold 2 r) r
    mask Tables.row3_0 ((row2Base mask)[r]?.getD 0))

private theorem c2_0 : check2Row 0 = true := by decide +kernel
private theorem c2_1 : check2Row 1 = true := by decide +kernel
private theorem c2_2 : check2Row 2 = true := by decide +kernel

theorem check2_at (mask r : Nat) (hm : mask<3) (hr : r<52) :
    ClaudeWCT.Numerics.CanonicalCompression.recurrenceCheck ClaudeWCT.Numerics.CanonicalCompression.lowerDen (ClaudeWCT.Numerics.CanonicalCompression.stageHistogram 2) (Policy75Safe23.threshold 2 r) r (row3 mask) ((row2 mask)[r]?.getD 0) = true := by
  refine recurrenceCheck_of_shift _ _ _ _ mask (row3 mask) (row3 0) _ ?_ ?_ ?_
  · rw [row3_size mask hm, row3_size 0 (by omega)]
  · intro i hi
    rw [row3_size 0 (by omega)] at hi
    have h := (List.all_eq_true.mp Tables.shift3_checked) mask (List.mem_range.mpr hm)
    have h' := of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))
    simpa [row3, Tables.value3, Nat.mod_one, Nat.div_one] using h'
  · have hok : check2Row mask = true := by
      interval_cases mask
      · exact c2_0
      · exact c2_1
      · exact c2_2
    have hr' := (List.all_eq_true.mp hok) r (List.mem_range.mpr hr)
    rwa [row2Base_eq mask hm] at hr'
#print axioms check2_at

theorem checks3 : (List.range 1).all (fun mask => (List.range 27).all (fun r => ClaudeWCT.Numerics.CanonicalCompression.recurrenceCheck ClaudeWCT.Numerics.CanonicalCompression.lowerDen (ClaudeWCT.Numerics.CanonicalCompression.stageHistogram 3) (Policy75Safe23.threshold 3 r) r (#[ClaudeWCT.Numerics.CanonicalCompression.scale]) (Tables.row3_0[r]?.getD 0))) = true := by decide +kernel

theorem check3_at (mask r : Nat) (hm : mask<1) (hr : r<27) :
    ClaudeWCT.Numerics.CanonicalCompression.recurrenceCheck ClaudeWCT.Numerics.CanonicalCompression.lowerDen (ClaudeWCT.Numerics.CanonicalCompression.stageHistogram 3) (Policy75Safe23.threshold 3 r) r (#[ClaudeWCT.Numerics.CanonicalCompression.scale]) ((row3 mask)[r]?.getD 0) = true := by
  have h0 : mask = 0 := by omega
  subst h0
  have h := (List.all_eq_true.mp checks3) 0 (List.mem_range.mpr hm)
  exact (List.all_eq_true.mp h) r (List.mem_range.mpr hr)
#print axioms check3_at

private def rootRow (p g : Nat) : Bool :=
  (List.range 12).all (fun m =>
    recurrenceCheckShift ClaudeWCT.Numerics.CanonicalCompression.topDen
      ClaudeWCT.Numerics.TopZero.topAcceptedHistogram (max 16 ((84+p)-71)) (84+p)
      g (row1Base m) (Tables.initialAt (84+p) (12*g+m)))

private theorem rc_0_0 : rootRow 0 0 = true := by decide +kernel
private theorem rc_0_1 : rootRow 0 1 = true := by decide +kernel
private theorem rc_0_2 : rootRow 0 2 = true := by decide +kernel
private theorem rc_0_3 : rootRow 0 3 = true := by decide +kernel
private theorem rc_1_0 : rootRow 1 0 = true := by decide +kernel
private theorem rc_1_1 : rootRow 1 1 = true := by decide +kernel
private theorem rc_1_2 : rootRow 1 2 = true := by decide +kernel
private theorem rc_1_3 : rootRow 1 3 = true := by decide +kernel
private theorem rc_2_0 : rootRow 2 0 = true := by decide +kernel
private theorem rc_2_1 : rootRow 2 1 = true := by decide +kernel
private theorem rc_2_2 : rootRow 2 2 = true := by decide +kernel
private theorem rc_2_3 : rootRow 2 3 = true := by decide +kernel
private theorem rc_3_0 : rootRow 3 0 = true := by decide +kernel
private theorem rc_3_1 : rootRow 3 1 = true := by decide +kernel
private theorem rc_3_2 : rootRow 3 2 = true := by decide +kernel
private theorem rc_3_3 : rootRow 3 3 = true := by decide +kernel
private theorem rc_4_0 : rootRow 4 0 = true := by decide +kernel
private theorem rc_4_1 : rootRow 4 1 = true := by decide +kernel
private theorem rc_4_2 : rootRow 4 2 = true := by decide +kernel
private theorem rc_4_3 : rootRow 4 3 = true := by decide +kernel
private theorem rc_5_0 : rootRow 5 0 = true := by decide +kernel
private theorem rc_5_1 : rootRow 5 1 = true := by decide +kernel
private theorem rc_5_2 : rootRow 5 2 = true := by decide +kernel
private theorem rc_5_3 : rootRow 5 3 = true := by decide +kernel
private theorem rc_6_0 : rootRow 6 0 = true := by decide +kernel
private theorem rc_6_1 : rootRow 6 1 = true := by decide +kernel
private theorem rc_6_2 : rootRow 6 2 = true := by decide +kernel
private theorem rc_6_3 : rootRow 6 3 = true := by decide +kernel

private theorem rootRow_ok (p g : Nat) (hp : p < 7) (hg : g < 4) : rootRow p g = true := by
  interval_cases p <;> interval_cases g
  · exact rc_0_0
  · exact rc_0_1
  · exact rc_0_2
  · exact rc_0_3
  · exact rc_1_0
  · exact rc_1_1
  · exact rc_1_2
  · exact rc_1_3
  · exact rc_2_0
  · exact rc_2_1
  · exact rc_2_2
  · exact rc_2_3
  · exact rc_3_0
  · exact rc_3_1
  · exact rc_3_2
  · exact rc_3_3
  · exact rc_4_0
  · exact rc_4_1
  · exact rc_4_2
  · exact rc_4_3
  · exact rc_5_0
  · exact rc_5_1
  · exact rc_5_2
  · exact rc_5_3
  · exact rc_6_0
  · exact rc_6_1
  · exact rc_6_2
  · exact rc_6_3

theorem root_check_at (pool mask : Nat) (hlo : 84≤pool) (hhi : pool≤90) (hm : mask<48) :
    ClaudeWCT.Numerics.CanonicalCompression.recurrenceCheck ClaudeWCT.Numerics.CanonicalCompression.topDen ClaudeWCT.Numerics.TopZero.topAcceptedHistogram (max 16 (pool-71)) pool
      (row1 mask) (Tables.initialAt pool mask) = true := by
  refine recurrenceCheck_of_shift _ _ _ _ (mask / 12) (row1 mask) (row1 (mask % 12)) _ ?_ ?_ ?_
  · rw [row1_size mask hm, row1_size (mask % 12) (by omega)]
  · intro i hi
    rw [row1_size (mask % 12) (by omega)] at hi
    have h := (List.all_eq_true.mp Tables.shift1_checked) mask (List.mem_range.mpr hm)
    have h' := (List.all_eq_true.mp h) i (List.mem_range.mpr hi)
    exact of_decide_eq_true h'
  · have hok := (List.all_eq_true.mp (rootRow_ok (pool - 84) (mask / 12) (by omega) (by omega))) (mask % 12) (List.mem_range.mpr (by omega))
    have he1 : 84 + (pool - 84) = pool := by omega
    have he2 : 12 * (mask / 12) + mask % 12 = mask := by omega
    rw [row1Base_eq (mask % 12) (by omega), he1, he2] at hok
    exact hok
#print axioms root_check_at
end ClaudeWCT.Numerics.LocalRoute.Checks
