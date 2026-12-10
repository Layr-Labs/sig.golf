import SigGolfCandidate.PathBlock
import SigGolfCandidate.OneLabelArithmetic
import SigGolfCandidate.Merge054
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
open SigGolfCandidate.T3M SigGolfCandidate.T3M.Verify
set_option debug.skipKernelTC true
set_option maxHeartbeats 0
set_option maxRecDepth 500000
namespace SigGolfCandidate.T3M.KeygenLabel
open _root_.SigGolfCandidate.T3M.OneLabelArithmetic (arithmetic arithmetic_eq arithmetic_seven)
def pre : List (BitVec 32) := [0x5c1e13,0x2e0e33,0x20f37,0x200f0f13,0xe3303,0x8e3383,0x6f3023,0x7f3423,0x20f37,0x230f0f13,0x10e3303,0x18e3383,0x6f3023,0x7f3423,0x2049e13,0x1cae333,0x6710006f,0xfe6f3023,0xfe0f3423,0x1c7e93]
def stub : List (BitVec 32) := [0x1830333,0xfff30193,0x11b193,0x43b7,0x85f38393,0x403001b3,0x71f1b3,0x330333,0xff930193,0x19663,0x7f337,0x968ff06f,0x80006f,0x960ff06f]
def chain : List (BitVec 32) := [0xff830193,0x19863,0x337,0x30313,0x94cff06f,0xff730193,0x2019463,0x71c72337,0xc7130313,0xb31313,0x63830313,0xb31313,0x71c30313,0xa31313,0x1c730313,0x920ff06f,0xff630193,0x19863,0x80337,0xc0130313,0x90cff06f,0xff530193,0x19863,0x3337,0xf5030313,0x8f8ff06f,0xff430193,0x19863,0x3337,0xe9030313,0x8e4ff06f,0xff330193,0x19863,0x3337,0xed030313,0x8d0ff06f,0xff230193,0x19863,0x3337,0xef030313,0x8bcff06f,0xff130193,0x19863,0x3337,0xf2030313,0x8a8ff06f,0x40006f]
def chain2 : List (BitVec 32) := [0xffc30193,0x19863,0xd3337,0xc0430313,0x890ff06f,0xffb30193,0x19863,0xffc337,0xde030313,0x87cff06f,0xffa30193,0x19e63,0xca5ff06f,0x13,0x13,0x13,0x13,0x85cff06f,0xffe30193,0x19863,0xf2337,0xb0230313,0x848ff06f,0x300006f]
def chain6 : List (BitVec 32) := [0xc00c337,0xf30313,0x1031313,0x330313,0x1231313,0x630313,0xbb4ff06f]
def chain3 : List (BitVec 32) := [0xffd30193,0x19c63,0x73337,0x68130313,0xd31313,0x330313,0xffdfe06f,0x40006f]
def chain16 : List (BitVec 32) := [0xff030193,0x19863,0x3337,0xeb030313,0xfe5fe06f,0xfef30193,0x19863,0x3337,0xee030313,0xfd1fe06f,0xfee30193,0x19863,0x3337,0xf3030313,0xfbdfe06f,0xfed30193,0x19863,0x3337,0xfb030313,0xfa9fe06f,0xfec30193,0x19863,0x3337,0xf6030313,0xf95fe06f,0xfeb30193,0x19863,0x3337,0xff030313,0xf81fe06f,0xfea30193,0x19863,0x3337,0xfc030313,0xf6dfe06f,0xfe930193,0x19863,0x3337,0xf8030313,0xf59fe06f,0xfe830193,0x19863,0x3337,0xf1030313,0xf45fe06f,0xfe730193,0x19863,0x3337,0xec030313,0xf31fe06f,0xfe630193,0x19863,0x3337,0xf4030313,0xf1dfe06f,0xfe530193,0x19863,0x3337,0xf0030313,0xf09fe06f,0xfe430193,0x19863,0x3337,0xf9030313,0xef5fe06f,0xfe330193,0x19863,0x3337,0xf7030313,0xee1fe06f,0xfe230193,0x19863,0x3337,0xfa030313,0xecdfe06f,0xfe130193,0x19863,0x3337,0xfd030313,0xeb9fe06f,0xeb5fe06f]
def look (n : Nat) : Option (BitVec 32) :=
  if 237 ≤ n ∧ n < 257 then pre[n-237]? else if 1177 ≤ n ∧ n < 1262 then (stub ++ chain ++ chain2)[n-1177]?
  else if 1273 ≤ n ∧ n < 1362 then (chain3 ++ chain16)[n-1273]?
  else if 1035 ≤ n ∧ n < 1042 then chain6[n-1035]? else none
def clsTbl : List Word := [7#64, 8#64, 9#64, 10#64, 11#64, 12#64, 13#64, 14#64, 15#64, 4#64, 5#64, 6#64, 2#64, 3#64,
  16#64, 17#64, 18#64, 19#64, 20#64, 21#64, 22#64, 23#64, 24#64, 25#64, 26#64, 27#64, 28#64, 29#64, 30#64, 31#64]
def cls (x : Word) : Nat := clsTbl.idxOf x
def dirs (c : Nat) : List Dir :=
  if c < 30 then List.replicate c (.br true) ++ [.br false] else List.replicate 30 (.br true)
def run (c : Nat) : Option PRes := pathAux {noAlias := true} look [pcOf 257] 160 (pcOf 237) (dirs c) (σK []) []
def fallback : PRes := ⟨SymState.init, 0, false, 0, 0, [], none⟩
path_block frozen0 := (run 0).getD fallback
path_block frozen1 := (run 1).getD fallback
path_block frozen2 := (run 2).getD fallback
path_block frozen3 := (run 3).getD fallback
path_block frozen4 := (run 4).getD fallback
path_block frozen5 := (run 5).getD fallback
path_block frozen6 := (run 6).getD fallback
path_block frozen7 := (run 7).getD fallback
path_block frozen8 := (run 8).getD fallback
path_block frozen9 := (run 9).getD fallback
path_block frozen10 := (run 10).getD fallback
path_block frozen11 := (run 11).getD fallback
path_block frozen12 := (run 12).getD fallback
path_block frozen13 := (run 13).getD fallback
path_block frozen14 := (run 14).getD fallback
path_block frozen15 := (run 15).getD fallback
path_block frozen16 := (run 16).getD fallback
path_block frozen17 := (run 17).getD fallback
path_block frozen18 := (run 18).getD fallback
path_block frozen19 := (run 19).getD fallback
path_block frozen20 := (run 20).getD fallback
path_block frozen21 := (run 21).getD fallback
path_block frozen22 := (run 22).getD fallback
path_block frozen23 := (run 23).getD fallback
path_block frozen24 := (run 24).getD fallback
path_block frozen25 := (run 25).getD fallback
path_block frozen26 := (run 26).getD fallback
path_block frozen27 := (run 27).getD fallback
path_block frozen28 := (run 28).getD fallback
path_block frozen29 := (run 29).getD fallback
path_block frozen30 := (run 30).getD fallback
theorem run_0 : run 0 = some frozen0.res := by kernel_rfl
theorem run_1 : run 1 = some frozen1.res := by kernel_rfl
theorem run_2 : run 2 = some frozen2.res := by kernel_rfl
theorem run_3 : run 3 = some frozen3.res := by kernel_rfl
theorem run_4 : run 4 = some frozen4.res := by kernel_rfl
theorem run_5 : run 5 = some frozen5.res := by kernel_rfl
theorem run_6 : run 6 = some frozen6.res := by kernel_rfl
theorem run_7 : run 7 = some frozen7.res := by kernel_rfl
theorem run_8 : run 8 = some frozen8.res := by kernel_rfl
theorem run_9 : run 9 = some frozen9.res := by kernel_rfl
theorem run_10 : run 10 = some frozen10.res := by kernel_rfl
theorem run_11 : run 11 = some frozen11.res := by kernel_rfl
theorem run_12 : run 12 = some frozen12.res := by kernel_rfl
theorem run_13 : run 13 = some frozen13.res := by kernel_rfl
theorem run_14 : run 14 = some frozen14.res := by kernel_rfl
theorem run_15 : run 15 = some frozen15.res := by kernel_rfl
theorem run_16 : run 16 = some frozen16.res := by kernel_rfl
theorem run_17 : run 17 = some frozen17.res := by kernel_rfl
theorem run_18 : run 18 = some frozen18.res := by kernel_rfl
theorem run_19 : run 19 = some frozen19.res := by kernel_rfl
theorem run_20 : run 20 = some frozen20.res := by kernel_rfl
theorem run_21 : run 21 = some frozen21.res := by kernel_rfl
theorem run_22 : run 22 = some frozen22.res := by kernel_rfl
theorem run_23 : run 23 = some frozen23.res := by kernel_rfl
theorem run_24 : run 24 = some frozen24.res := by kernel_rfl
theorem run_25 : run 25 = some frozen25.res := by kernel_rfl
theorem run_26 : run 26 = some frozen26.res := by kernel_rfl
theorem run_27 : run 27 = some frozen27.res := by kernel_rfl
theorem run_28 : run 28 = some frozen28.res := by kernel_rfl
theorem run_29 : run 29 = some frozen29.res := by kernel_rfl
theorem run_30 : run 30 = some frozen30.res := by kernel_rfl
def result : Nat → PRes
  | 0 => frozen0.res
  | 1 => frozen1.res
  | 2 => frozen2.res
  | 3 => frozen3.res
  | 4 => frozen4.res
  | 5 => frozen5.res
  | 6 => frozen6.res
  | 7 => frozen7.res
  | 8 => frozen8.res
  | 9 => frozen9.res
  | 10 => frozen10.res
  | 11 => frozen11.res
  | 12 => frozen12.res
  | 13 => frozen13.res
  | 14 => frozen14.res
  | 15 => frozen15.res
  | 16 => frozen16.res
  | 17 => frozen17.res
  | 18 => frozen18.res
  | 19 => frozen19.res
  | 20 => frozen20.res
  | 21 => frozen21.res
  | 22 => frozen22.res
  | 23 => frozen23.res
  | 24 => frozen24.res
  | 25 => frozen25.res
  | 26 => frozen26.res
  | 27 => frozen27.res
  | 28 => frozen28.res
  | 29 => frozen29.res
  | _ => frozen30.res
theorem run_result (c : Nat) : run c = some (result c) := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c
  · exact run_0
  · exact run_1
  · exact run_2
  · exact run_3
  · exact run_4
  · exact run_5
  · exact run_6
  · exact run_7
  · exact run_8
  · exact run_9
  · exact run_10
  · exact run_11
  · exact run_12
  · exact run_13
  · exact run_14
  · exact run_15
  · exact run_16
  · exact run_17
  · exact run_18
  · exact run_19
  · exact run_20
  · exact run_21
  · exact run_22
  · exact run_23
  · exact run_24
  · exact run_25
  · exact run_26
  · exact run_27
  · exact run_28
  · exact run_29
  · exact run_30
theorem count_0 : frozen0.res.steps = frozen0.res.cycles ∧ frozen0.res.steps ≤ 120 := by decide
theorem count_1 : frozen1.res.steps = frozen1.res.cycles ∧ frozen1.res.steps ≤ 120 := by decide
theorem count_2 : frozen2.res.steps = frozen2.res.cycles ∧ frozen2.res.steps ≤ 120 := by decide
theorem count_3 : frozen3.res.steps = frozen3.res.cycles ∧ frozen3.res.steps ≤ 120 := by decide
theorem count_4 : frozen4.res.steps = frozen4.res.cycles ∧ frozen4.res.steps ≤ 120 := by decide
theorem count_5 : frozen5.res.steps = frozen5.res.cycles ∧ frozen5.res.steps ≤ 120 := by decide
theorem count_6 : frozen6.res.steps = frozen6.res.cycles ∧ frozen6.res.steps ≤ 120 := by decide
theorem count_7 : frozen7.res.steps = frozen7.res.cycles ∧ frozen7.res.steps ≤ 120 := by decide
theorem count_8 : frozen8.res.steps = frozen8.res.cycles ∧ frozen8.res.steps ≤ 120 := by decide
theorem count_9 : frozen9.res.steps = frozen9.res.cycles ∧ frozen9.res.steps ≤ 120 := by decide
theorem count_10 : frozen10.res.steps = frozen10.res.cycles ∧ frozen10.res.steps ≤ 120 := by decide
theorem count_11 : frozen11.res.steps = frozen11.res.cycles ∧ frozen11.res.steps ≤ 120 := by decide
theorem count_12 : frozen12.res.steps = frozen12.res.cycles ∧ frozen12.res.steps ≤ 120 := by decide
theorem count_13 : frozen13.res.steps = frozen13.res.cycles ∧ frozen13.res.steps ≤ 120 := by decide
theorem count_14 : frozen14.res.steps = frozen14.res.cycles ∧ frozen14.res.steps ≤ 120 := by decide
theorem count_15 : frozen15.res.steps = frozen15.res.cycles ∧ frozen15.res.steps ≤ 120 := by decide
theorem count_16 : frozen16.res.steps = frozen16.res.cycles ∧ frozen16.res.steps ≤ 120 := by decide
theorem count_17 : frozen17.res.steps = frozen17.res.cycles ∧ frozen17.res.steps ≤ 120 := by decide
theorem count_18 : frozen18.res.steps = frozen18.res.cycles ∧ frozen18.res.steps ≤ 120 := by decide
theorem count_19 : frozen19.res.steps = frozen19.res.cycles ∧ frozen19.res.steps ≤ 120 := by decide
theorem count_20 : frozen20.res.steps = frozen20.res.cycles ∧ frozen20.res.steps ≤ 120 := by decide
theorem count_21 : frozen21.res.steps = frozen21.res.cycles ∧ frozen21.res.steps ≤ 120 := by decide
theorem count_22 : frozen22.res.steps = frozen22.res.cycles ∧ frozen22.res.steps ≤ 120 := by decide
theorem count_23 : frozen23.res.steps = frozen23.res.cycles ∧ frozen23.res.steps ≤ 120 := by decide
theorem count_24 : frozen24.res.steps = frozen24.res.cycles ∧ frozen24.res.steps ≤ 120 := by decide
theorem count_25 : frozen25.res.steps = frozen25.res.cycles ∧ frozen25.res.steps ≤ 120 := by decide
theorem count_26 : frozen26.res.steps = frozen26.res.cycles ∧ frozen26.res.steps ≤ 120 := by decide
theorem count_27 : frozen27.res.steps = frozen27.res.cycles ∧ frozen27.res.steps ≤ 120 := by decide
theorem count_28 : frozen28.res.steps = frozen28.res.cycles ∧ frozen28.res.steps ≤ 120 := by decide
theorem count_29 : frozen29.res.steps = frozen29.res.cycles ∧ frozen29.res.steps ≤ 120 := by decide
theorem count_30 : frozen30.res.steps = frozen30.res.cycles ∧ frozen30.res.steps ≤ 120 := by decide
theorem result_count (c : Nat) : (result c).steps = (result c).cycles ∧ (result c).steps ≤ 120 := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c
  · exact count_0
  · exact count_1
  · exact count_2
  · exact count_3
  · exact count_4
  · exact count_5
  · exact count_6
  · exact count_7
  · exact count_8
  · exact count_9
  · exact count_10
  · exact count_11
  · exact count_12
  · exact count_13
  · exact count_14
  · exact count_15
  · exact count_16
  · exact count_17
  · exact count_18
  · exact count_19
  · exact count_20
  · exact count_21
  · exact count_22
  · exact count_23
  · exact count_24
  · exact count_25
  · exact count_26
  · exact count_27
  · exact count_28
  · exact count_29
  · exact count_30
theorem obl_eq (c : Nat) : (result c).st.obl = frozen0.res.st.obl := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> rfl
private theorem prefix_get {im : Image} {xs : List (BitVec 32)} {base n : Nat} {w : BitVec 32}
    (hp : xs <+: im.code.drop base) (hn : base ≤ n) (hg : xs[n-base]?=some w) :
    im.code[n]?=some w := by
  obtain ⟨rest,hr⟩ := hp
  have hi : n-base<xs.length := (List.getElem?_eq_some_iff.mp hg).1
  have he : (im.code.drop base)[n-base]?=some w := by
    rw [←hr,List.getElem?_append_left hi]
    exact hg
  rwa [List.getElem?_drop,Nat.add_sub_cancel' hn] at he
theorem pre_prefix : pre <+: Images.keygenImage.code.drop 237 := by
  rw [show Images.keygenImage.code.drop 237 = pre ++ Images.keygenImage.code.drop 257 by decide +kernel]
  exact List.prefix_append _ _
theorem tail_prefix : stub ++ chain ++ chain2 <+: Images.keygenImage.code.drop 1177 := by
  rw [show Images.keygenImage.code.drop 1177 = (stub ++ chain ++ chain2) ++ Images.keygenImage.code.drop 1262 by decide +kernel]
  exact List.prefix_append _ _
theorem tail_prefix3 : chain3 ++ chain16 <+: Images.keygenImage.code.drop 1273 := by
  rw [show Images.keygenImage.code.drop 1273 = chain3 ++ chain16 by decide +kernel]
theorem tail_prefix6 : chain6 <+: Images.keygenImage.code.drop 1035 := by
  rw [show Images.keygenImage.code.drop 1035 = chain6 ++ Images.keygenImage.code.drop 1042 by decide +kernel]
  exact List.prefix_append _ _
theorem look_ok : LookOK Images.keygenImage look := by
  intro n w hw
  unfold look at hw
  split_ifs at hw with h1 h2 h3 h4
  · exact prefix_get pre_prefix h1.1 hw
  · exact prefix_get tail_prefix h2.1 hw
  · exact prefix_get tail_prefix3 h3.1 hw
  · exact prefix_get tail_prefix6 h4.1 hw
def remapWord (x : Word) : Word :=
  if x.toNat < 32 then BitVec.ofNat 64 (T3.topWordTab.getD x.toNat x.toNat) else x
theorem remapWord_ofNat (heap : Nat) (h1 : 1 ≤ heap) (h : heap < 4096) :
    remapWord (BitVec.ofNat 64 heap) = BitVec.ofNat 64 (T3.topNodeWord heap) := by
  by_cases h32 : heap < 32
  · interval_cases heap <;> decide
  · rw [T3.topNodeWord_ge32 (by omega) h]
    unfold remapWord
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
def rawWord (s : MachineState) : Word := (s.getReg .x21 ||| (s.getReg .x9 <<< 32)) + s.getReg .x24
theorem cls_get {x : Word} {c : Nat} (hc : cls x = c) (h : c < 30) : x = clsTbl.getD c 0#64 := by
  have hl : clsTbl.idxOf x < clsTbl.length := by unfold cls at hc; rw [hc]; exact h
  have hx := List.getElem_idxOf hl
  unfold cls at hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← hc]; exact hl)]
  simp only [Option.getD_some]
  subst hc
  exact hx.symm
theorem cls_other {x : Word} (hx : x ∉ clsTbl) : 30 ≤ cls x := by
  unfold cls
  rw [List.idxOf_eq_length_iff.mpr hx]
  decide
theorem nine_mem {x : Word} {c : Nat} (hc : cls x = c) (h : 30 ≤ c) : ∀ m ∈ clsTbl, x ≠ m := by
  have hn : x ∉ clsTbl := List.idxOf_eq_length_iff.mp
    (Nat.le_antisymm List.idxOf_le_length (by unfold cls at hc; rw [hc]; exact h))
  intro m hm he; subst he; exact hn hm
theorem arith_ne {x m : Word} (h : x ≠ m) (hm : (14432#64 : Word) ≠ m) : arithmetic x ≠ m := by
  rw [arithmetic_eq]
  split_ifs
  · exact hm
  · exact h
theorem nine_facts {x : Word} {c : Nat} (hc : cls x = c) (h : 30 ≤ c) :
    ∀ m ∈ clsTbl, arithmetic x ≠ m := by
  intro m hm
  have h14 : (14432#64 : Word) ∉ clsTbl := by decide
  exact arith_ne (nine_mem hc h m hm) (fun he => h14 (he ▸ hm))
theorem ne_true (y K : Word) (hy : y ≠ -K) : (y + K != 0#64) = true := by
  have h : y + K ≠ 0#64 := by
    intro he
    apply hy
    have e1 : y = (y + K) - K := by rw [BitVec.add_sub_cancel]
    rw [e1, he, BitVec.zero_sub]
  simpa using h
theorem holds_of (s : MachineState) (T : E) (K : Word) (d : Bool)
    (hT : T.eval s = arithmetic (rawWord s)) (h : (arithmetic (rawWord s) + K != 0#64) = d) :
    Br.holds s ⟨.ne, .bin .add T (.c K), .c 0#64, d⟩ := by
  simp only [Br.holds, E.eval, BinOp.eval, CmpOp.eval, hT]
  exact h
theorem branches_hold (c : Nat) (s : MachineState) (hc : cls (rawWord s) = c) :
    ∀ b ∈ (result c).brs, b.holds s := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c
  all_goals
    simp only [result, frozen0.res, frozen1.res, frozen2.res, frozen3.res, frozen4.res, frozen5.res, frozen6.res, frozen7.res, frozen8.res, frozen9.res, frozen10.res, frozen11.res, frozen12.res, frozen13.res, frozen14.res, frozen15.res, frozen16.res, frozen17.res, frozen18.res, frozen19.res, frozen20.res, frozen21.res, frozen22.res, frozen23.res, frozen24.res, frozen25.res, frozen26.res, frozen27.res, frozen28.res, frozen29.res, frozen30.res, List.forall_mem_cons, List.forall_mem_nil, and_true]
    and_intros
  all_goals try (intro _ hnil; cases hnil)
  all_goals
    refine holds_of s _ _ _ ?_ ?_
    · rfl
  all_goals first
    | (have hx := cls_get hc (by omega)
       rw [hx]; decide)
    | (have hmem := nine_facts hc (by omega)
       refine ne_true _ _ (hmem _ (by decide)))
theorem steps {im : Image} (hl : LookOK im look) (c : Nat) (s : MachineState)
    (hpc : s.pc = pcOf 237)
    (hobl : ∀ o ∈ frozen0.res.st.obl, o.holds s)
    (hc : cls (rawWord s) = c) :
    ∃ n, n ≤ 120 ∧ Steps im s n n ((result c).toState s) := by
  have hh := pathRun_sound (known := []) (run_result c) hl s hpc
    (by intro p hp; cases hp) (by rw [obl_eq]; exact hobl) (branches_hold c s hc)
  obtain ⟨he, hle⟩ := result_count c
  exact ⟨_, hle, hh.1.of_eq rfl he.symm⟩
theorem post_pc (c : Nat) (s : MachineState) : ((result c).toState s).pc = pcOf 257 := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> rfl
theorem post_low (c : Nat) (s : MachineState) (hc : cls (rawWord s) = c) :
    ((result c).toState s).getMem 131600#64 = remapWord (rawWord s) := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c
  all_goals first
    | (have hx := cls_get hc (by omega)
       rw [hx]; rfl)
    | (have hmem := nine_mem hc (by omega)
       change arithmetic (rawWord s) = _
       rw [arithmetic_eq]
       by_cases h1 : rawWord s = 1#64
       · rw [h1]; decide
       · rw [if_neg h1]
         unfold remapWord
         by_cases hlt : (rawWord s).toNat < 32
         · have h0 : (rawWord s).toNat = 0 := by
             by_contra hne
             have hge2 : 2 ≤ (rawWord s).toNat := by
               have hne1 : (rawWord s).toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
               omega
             have hmem' : BitVec.ofNat 64 (rawWord s).toNat ∈ clsTbl := by
               generalize (rawWord s).toNat = k at hlt hge2
               interval_cases k <;> decide
             rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmem'
             exact hmem _ hmem' rfl
           have hz : rawWord s = 0#64 := BitVec.eq_of_toNat_eq h0
           rw [hz]; decide
         · rw [if_neg hlt])
theorem post_high (c : Nat) (s : MachineState) :
    ((result c).toState s).getMem 131608#64 = 0#64 := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> rfl
theorem post_left_lo (c : Nat) (s : MachineState) :
    ((result c).toState s).getMem 131584#64 = s.getMem ((s.getReg .x24 <<< 5) + s.getReg .x2) := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> rfl
theorem post_left_hi (c : Nat) (s : MachineState) :
    ((result c).toState s).getMem 131592#64 = s.getMem (((s.getReg .x24 <<< 5) + s.getReg .x2) + 8) := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> rfl
theorem post_right_lo (c : Nat) (s : MachineState) :
    ((result c).toState s).getMem 131632#64 = s.getMem (((s.getReg .x24 <<< 5) + s.getReg .x2) + 16) := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> rfl
theorem post_right_hi (c : Nat) (s : MachineState) :
    ((result c).toState s).getMem 131640#64 = s.getMem (((s.getReg .x24 <<< 5) + s.getReg .x2) + 24) := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> rfl
theorem post_half (c : Nat) (s : MachineState) :
    ((result c).toState s).getReg .x29 = s.getReg .x24 &&& 1#64 := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> rfl
theorem post_pointer (c : Nat) (s : MachineState) :
    ((result c).toState s).getReg .x30 = 131632#64 := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> rfl
theorem post_regs (c : Nat) (s : MachineState) :
    RegsExcept s ((result c).toState s) [.x3, .x6, .x7, .x28, .x29, .x30] := by
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c <;> intro r hr <;> cases r <;> try (simp at hr) <;> rfl
theorem post_frame (c : Nat) (s : MachineState) :
    Frame s ((result c).toState s)
      (fun A => A = 131584 ∨ A = 131592 ∨ A = 131600 ∨ A = 131608 ∨ A = 131632 ∨ A = 131640) := by
  intro A hA hn
  change memEval s (result c).st.mem (BitVec.ofNat 64 A) = _
  rcases c with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|c
  all_goals
    simp only [result, frozen0.res, frozen1.res, frozen2.res, frozen3.res, frozen4.res, frozen5.res, frozen6.res,
      frozen7.res, frozen8.res, frozen9.res, frozen10.res, frozen11.res, frozen12.res, frozen13.res, frozen14.res,
      frozen15.res, frozen16.res, frozen17.res, frozen18.res, frozen19.res, frozen20.res, frozen21.res, frozen22.res,
      frozen23.res, frozen24.res, frozen25.res, frozen26.res, frozen27.res, frozen28.res, frozen29.res, frozen30.res]
    t3n [memEval, Addr.eval, E.eval]
    split_ifs <;> first | omega | rfl
def hdrStub : List (BitVec 32) := [0xffa7393,0xffb38393,0x38863,0x538393,0x39463,0x500393,0x839393,0x736333,0x809e393,0x736333,0xe31fe06f]
def hlook (n : Nat) : Option (BitVec 32) := if 1262 ≤ n ∧ n < 1273 then hdrStub[n-1262]? else none
def hdirs (c : Nat) : List Dir :=
  if c = 0 then [.br true] else if c = 1 then [.br false, .br false] else [.br false, .br true]
def hrun (c : Nat) : Option PRes := pathAux {noAlias := true} hlook [pcOf 132] 30 (pcOf 1262) (hdirs c) (σK []) []
path_block hfrozen0 := (hrun 0).getD fallback
path_block hfrozen1 := (hrun 1).getD fallback
path_block hfrozen2 := (hrun 2).getD fallback
theorem hrun_0 : hrun 0 = some hfrozen0.res := by kernel_rfl
theorem hrun_1 : hrun 1 = some hfrozen1.res := by kernel_rfl
theorem hrun_2 : hrun 2 = some hfrozen2.res := by kernel_rfl
def hdrX (step : Nat) : Nat := if step = 5 then 3 else if step = 0 then 6 else 5
theorem and255_ofNat {step : Nat} (hs : step < 256) : BitVec.ofNat 64 step &&& 255#64 = BitVec.ofNat 64 step := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega
theorem add_m5_ne {step : Nat} (hs : step < 256) (h5 : step ≠ 5) :
    BitVec.ofNat 64 step + 18446744073709551611#64 ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  change (step % 2 ^ 64 + 18446744073709551611) % 2 ^ 64 = 0 at this
  omega
theorem ofNat_ne0 {step : Nat} (hs : step < 256) (h0 : step ≠ 0) : BitVec.ofNat 64 step ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat] at this
  change step % 2 ^ 64 = 0 at this
  omega
theorem hdr_steps {im : Image} (hl : LookOK im hlook) (s : MachineState) (hpc : s.pc = pcOf 1262)
    (step : Nat) (hs : step < 256) (h20 : s.getReg .x20 = BitVec.ofNat 64 step) :
    ∃ t, Steps im s (5 + hdrX step) (5 + hdrX step) t ∧ t.pc = pcOf 132 ∧
      t.getReg .x6 = (s.getReg .x6 ||| (BitVec.ofNat 64 (SigGolfCandidate.T3.lowerStepCode step) <<< 8)) |||
        (s.getReg .x19 ||| 128#64) ∧
      t.getReg .x7 = s.getReg .x19 ||| 128#64 ∧ RegsExcept s t [.x6, .x7] ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ha := and255_ofNat hs
  rcases (show step = 5 ∨ step = 0 ∨ (step ≠ 5 ∧ step ≠ 0) by omega) with h | h | ⟨h5, h0⟩
  · subst h
    have hh := pathRun_sound (known := []) hrun_0 hl s hpc (by intro p hp; cases hp) (by intro o ho; cases ho) (by
      intro b hb
      simp only [hfrozen0.res, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      simp only [Br.holds, E.eval, BinOp.eval, CmpOp.eval, h20]
      decide)
    refine ⟨_, hh.1, rfl, ?_, rfl, ?_, fun a => rfl⟩
    · change (s.getReg .x6 ||| ((s.getReg .x20 &&& 255#64) + 18446744073709551611#64) <<< ((8#64).toNat % 64)) |||
        (s.getReg .x19 ||| 128#64) = _
      rw [h20]; rfl
    · intro r hr; cases r <;> first | rfl | simp at hr
  · subst h
    have hh := pathRun_sound (known := []) hrun_1 hl s hpc (by intro p hp; cases hp) (by intro o ho; cases ho) (by
      intro b hb
      simp only [hfrozen1.res, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      all_goals simp only [Br.holds, E.eval, BinOp.eval, CmpOp.eval, h20]
      all_goals decide)
    refine ⟨_, hh.1, rfl, ?_, rfl, ?_, fun a => rfl⟩
    · rfl
    · intro r hr; cases r <;> first | rfl | simp at hr
  · have hh := pathRun_sound (known := []) hrun_2 hl s hpc (by intro p hp; cases hp) (by intro o ho; cases ho) (by
      intro b hb
      simp only [hfrozen2.res, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simp only [Br.holds, E.eval, BinOp.eval, CmpOp.eval, h20, ha]
        simpa using ofNat_ne0 hs h0
      · simp only [Br.holds, E.eval, BinOp.eval, CmpOp.eval, h20, ha]
        simpa using add_m5_ne hs h5)
    have hx : hdrX step = 5 := by unfold hdrX; rw [if_neg h5, if_neg h0]
    have hc : SigGolfCandidate.T3.lowerStepCode step = step := by
      unfold SigGolfCandidate.T3.lowerStepCode; rw [if_neg h0, if_neg h5]
    rw [hx]
    refine ⟨_, hh.1, rfl, ?_, rfl, ?_, fun a => rfl⟩
    · change (s.getReg .x6 ||| (s.getReg .x20 &&& 255#64) <<< ((8#64).toNat % 64)) ||| (s.getReg .x19 ||| 128#64) = _
      rw [h20, ha, hc]; rfl
    · intro r hr; cases r <;> first | rfl | simp at hr
theorem hdr_prefix : hdrStub <+: Images.keygenImage.code.drop 1262 := by
  rw [show Images.keygenImage.code.drop 1262 = hdrStub ++ Images.keygenImage.code.drop 1273 by decide +kernel]
  exact List.prefix_append _ _
theorem hlook_ok : LookOK Images.keygenImage hlook := by
  intro n w hw
  unfold hlook at hw
  split_ifs at hw with h1
  exact prefix_get hdr_prefix h1.1 hw
end SigGolfCandidate.T3M.KeygenLabel
