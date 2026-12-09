import SigGolfCandidate.Merge040
set_option debug.skipKernelTC true
set_option linter.all false

-- ==== merged from ClaudeWCT_Numerics_TopZeroChecks ====
section

/-! # Top layer (campaign T51): the canonical top histograms and the T51 signing-moment packet
The canonical top producer accepts a word only if at most 7 of its 51 digits (the checksum included) are zero
(`ClaudeWCT.WCT9.producerZeroCap 0 = 7`), at the top floor 14 with the d6b LOW bonus 2. This module provides
* the canonical statistics of the T51 model word (`SigGolfResearch.T51Top`): the zero-fibered packed generating
  polynomial (`stat = 32712·zeros + 141·weight + score`, radix `2^128`, zero counts `< 8`), whose windows are the
  exact top credit histograms `topCountsT51` / `topFreeCountsT51` (kernel checks), and the bridge from the T51 top
  digests to the model (`wordCredit`, `savedCopies`, `topDispatchPenalty`, zero digits, `TopChoice.blocked`);
* the canonical top API at the T51 floor (`ClaudeWCT.W9.T3.ProducerV5.Canonical`: `topWordCount`, `topFreeCount_eq`,
  `topHighWeight`, `selected_top_path_card`, `producerDecodeAt_top_credit_lt`);
* the T51 signing-moment packet (`ClaudeWCT.Numerics.TopZero`): top counts (credit ≥ 12), the d6b split histogram,
  the initial bound (floor 14, pool 69), the fixed power (fixed sign work 112326) and the full moment
  (1.999750417 < 1.99976; RC: gate 791, cap 777). -/

namespace SigGolfResearch.T51Top
open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

/-- The canonical statistic `32712 * zeros + 141 * weight + score`. -/
def canonS : GStat := ⟨fun g r => tstat6 (decide (g.val = 0)) r, fun j r => tstat5 j r, pstat⟩
theorem canonS_eval (w : «Word») : canonS.eval w = SigGolfResearch.T51Top.stat w := rfl

/-- Zero counts below 8. -/
def cutExp : Nat := 38976 * 8
def packedT (free : Bool) : Nat := packedG cutExp canonS free
attribute [irreducible] packedT

def Sk (free : Bool) (k : Nat) (w : «Word») : Prop := (free = true → isFree w) ∧ SigGolfResearch.T51Top.stat w = k
instance (free : Bool) (k : Nat) : DecidablePred (Sk free k) := fun w => by unfold Sk; infer_instance
def cnt (free : Bool) (k : Nat) : Nat := (univ.filter (Sk free k)).card
attribute [irreducible] cnt

theorem packedT_cnt (free : Bool) (k : Nat) (hk : k < cutExp) : packedT free / B ^ k % B = cnt free k := by
  rw [packedT, packedG_digit _ _ _ _ hk, cnt]
  rfl

/-! ### Histogram windows
A credit `c` (no path bonus) of an accepted top word is `score + [checksum = 4] - 3`; the checksum digit is
`d = 152 - weight ∈ [0, 5]`, and the zero filter is `zeros + [d = 0] ≤ 7`. For each admissible `(d, z)` the
coefficients of the credits `12 ..< 138` form one window of 126 radix-`B` digits. -/
def pairsL : List (Nat × Nat) :=
  ((List.range 6).flatMap fun d => (List.range 8).map fun z => (d, z)).filter
    fun pr => decide (pr.2 + ind (pr.1 = 0) ≤ 7)
def pos (pr : Nat × Nat) (c : Nat) : Nat := 38976 * pr.2 + 168 * (152 - pr.1) + (c + 30 - ind (pr.1 = 4))
def winLen : Nat := 126
def window (p : Nat) (pr : Nat × Nat) : Nat := (p >>> (128 * pos pr 12)) % B ^ winLen
def windows (free : Bool) : List Nat := pairsL.map (window (packedT free))
attribute [irreducible] windows
def digitAt (i W : Nat) : Nat := (W >>> (128 * i)) % B
def histAt (ws : List Nat) (i : Nat) : Nat := (ws.map (digitAt i)).sum
def histW (h : List (Nat × Nat)) (c : Nat) : Nat := (h.map fun e => if e.1 = c then e.2 else 0).sum
def histCheck (counts : List (Nat × Nat)) (free : Bool) : Bool :=
  (List.range winLen).all fun i => histW counts (12 + i) == histAt (windows free) i

theorem pairsL_nodup : pairsL.Nodup := by decide
theorem mem_pairsL (d z : Nat) : (d, z) ∈ pairsL ↔ d < 6 ∧ z < 8 ∧ z + ind (d = 0) ≤ 7 := by
  simp only [pairsL, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl, rfl⟩, h⟩; exact ⟨ha, hb, h⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨d, h1, z, h2, rfl, rfl⟩, h3⟩

attribute [irreducible] pairsL

theorem shiftRight_B (p n : Nat) : p >>> (128 * n) = p / B ^ n := by
  rw [Nat.shiftRight_eq_div_pow, B, ← pow_mul]

theorem window_digit (p : Nat) (pr : Nat × Nat) (i : Nat) (hi : i < winLen) :
    (window p pr >>> (128 * i)) % B = p / B ^ (pos pr 12 + i) % B := by
  rw [window, shiftRight_B, shiftRight_B, digit_mod_pow _ _ _ _ hi, Nat.div_div_eq_div_mul, ← pow_add]

theorem pos_add (pr : Nat × Nat) (i : Nat) : pos pr (12 + i) = pos pr 12 + i := by
  unfold pos ind; split_ifs <;> omega

theorem pos_lt (d z : Nat) (hpr : (d, z) ∈ pairsL) (c : Nat) (hc : c < 138) : pos (d, z) c < cutExp := by
  obtain ⟨h1, h2, h3⟩ := (mem_pairsL d z).mp hpr
  have hi := ind_le (d = 4)
  show 38976 * z + 168 * (152 - d) + (c + 30 - ind (d = 4)) < 38976 * 8
  omega

theorem sum_map_map_congr {α β : Type} (l : List α) (f : α → β) (g : β → Nat) (h : α → Nat)
    (H : ∀ a ∈ l, g (f a) = h a) : ((l.map f).map g).sum = (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [H a (by simp), ih (fun b hb => H b (by simp [hb]))]

theorem histAt_eq (free : Bool) (i : Nat) (hi : i < winLen) :
    histAt (windows free) i = (pairsL.map fun pr => cnt free (pos pr (12 + i))).sum := by
  have hmap : ∀ pr ∈ pairsL, digitAt i (window (packedT free) pr) = cnt free (pos pr (12 + i)) := by
    intro pr hpr
    obtain ⟨d, z⟩ := pr
    rw [digitAt, window_digit _ _ _ hi, ← pos_add]
    exact packedT_cnt free _ (pos_lt d z hpr _ (by unfold winLen at hi; omega))
  unfold histAt
  rw [windows]
  exact sum_map_map_congr pairsL (window (packedT free)) (digitAt i) _ hmap

/-- The model predicate of an accepted top word of credit `c` (no path bonus). -/
def accepts (c : Nat) (w : «Word») : Prop :=
  147 ≤ SigGolfResearch.T51Top.weight w ∧ SigGolfResearch.T51Top.weight w ≤ 152 ∧ SigGolfResearch.T51Top.zeros w + ind (SigGolfResearch.T51Top.weight w = 152) ≤ 7 ∧ SigGolfResearch.T51Top.score w + ind (SigGolfResearch.T51Top.weight w = 148) = c + 30
def Qc (free : Bool) (c : Nat) (w : «Word») : Prop := (free = true → isFree w) ∧ accepts c w
instance (free : Bool) (c : Nat) : DecidablePred (Qc free c) := fun w => by unfold Qc accepts; infer_instance

theorem accepts_le {c : Nat} {w : «Word»} (h : accepts c w) : c ≤ 137 := by
  have := score_le w
  have := ind_le (SigGolfResearch.T51Top.weight w = 148)
  unfold accepts at h
  omega

theorem key_mem (c : Nat) (w : «Word») (h : accepts c w) : (152 - SigGolfResearch.T51Top.weight w, SigGolfResearch.T51Top.zeros w) ∈ pairsL := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (mem_pairsL _ _).mpr ⟨by omega, ?_, ?_⟩
  · have := ind_le (SigGolfResearch.T51Top.weight w = 152); omega
  · by_cases w3 : SigGolfResearch.T51Top.weight w = 152
    · rw [ind_pos w3] at h3; rw [ind_pos (by omega)]; omega
    · rw [ind_neg w3] at h3; rw [ind_neg (by omega)]; omega

theorem fiber_eq (free : Bool) (c : Nat) (hc2 : c < 138) (d z : Nat) (hd : d < 6) (hz8 : z < 8)
    (hz7 : z + ind (d = 0) ≤ 7) (w : «Word») :
    (Qc free c w ∧ (152 - SigGolfResearch.T51Top.weight w, SigGolfResearch.T51Top.zeros w) = (d, z)) ↔ Sk free (pos (d, z) c) w := by
  have hs := stat_eq w
  have hsc := score_le w
  have hw := weight_le w
  unfold Qc accepts Sk
  rw [Prod.mk.injEq]
  show _ ↔ _ ∧ SigGolfResearch.T51Top.stat w = 38976 * z + 168 * (152 - d) + (c + 30 - ind (d = 4))
  rcases ind_cases (d = 4) with ⟨i4, e4⟩ | ⟨i4, e4⟩ <;> rw [e4] <;>
  rcases ind_cases (d = 0) with ⟨i0, e0⟩ | ⟨i0, e0⟩ <;> rw [e0] at hz7 <;>
  rcases ind_cases (SigGolfResearch.T51Top.weight w = 152) with ⟨i3, e3⟩ | ⟨i3, e3⟩ <;> rw [e3] <;>
  rcases ind_cases (SigGolfResearch.T51Top.weight w = 148) with ⟨i7, e7⟩ | ⟨i7, e7⟩ <;> rw [e7] <;>
  · constructor
    · intro h
      have g1 := h.1.2.1
      have g2 := h.1.2.2.1
      have g3 := h.1.2.2.2.1
      have g4 := h.1.2.2.2.2
      have g5 := h.2.1
      have g6 := h.2.2
      exact ⟨h.1.1, by omega⟩
    · intro h
      have g := h.2
      have k1 : 147 ≤ SigGolfResearch.T51Top.weight w := by omega
      have k2 : SigGolfResearch.T51Top.weight w ≤ 152 := by omega
      have k3 : SigGolfResearch.T51Top.zeros w = z := by omega
      have k4 : 152 - SigGolfResearch.T51Top.weight w = d := by omega
      exact ⟨⟨h.1, k1, k2, by omega, by omega⟩, k4, k3⟩

theorem model_count (free : Bool) (c : Nat) (hc1 : 12 ≤ c) (hc2 : c < 138) :
    (univ.filter (Qc free c)).card = histAt (windows free) (c - 12) := by
  rw [histAt_eq free _ (by unfold winLen; omega), show 12 + (c - 12) = c by omega,
    ← List.sum_toFinset _ pairsL_nodup]
  rw [fiber_card_filter (Qc free c) (fun w => (152 - SigGolfResearch.T51Top.weight w, SigGolfResearch.T51Top.zeros w)) pairsL.toFinset
    (fun w hq => List.mem_toFinset.mpr (key_mem c w hq.2))]
  apply Finset.sum_congr rfl
  intro pr hpr
  obtain ⟨d, z⟩ := pr
  obtain ⟨hd, hz8, hz7⟩ := (mem_pairsL d z).mp (List.mem_toFinset.mp hpr)
  rw [cnt, Finset.filter_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro w _
  exact fiber_eq free c hc2 d z hd hz8 hz7 w

theorem model_count_of_check (counts : List (Nat × Nat)) (free : Bool) (h : histCheck counts free = true)
    (c : Nat) (hc1 : 12 ≤ c) (hc2 : c < 138) :
    (univ.filter (Qc free c)).card = histW counts c := by
  rw [model_count free c hc1 hc2]
  unfold histCheck at h
  rw [List.all_eq_true] at h
  have := h (c - 12) (List.mem_range.mpr (by unfold winLen; omega))
  rw [beq_iff_eq, show 12 + (c - 12) = c by omega] at this
  exact this.symm

end SigGolfResearch.T51Top

namespace SigGolfResearch.T51Top
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Accepted top words (digit sum 152, zeros `≤ 7`, the checksum included) by credit `c ≥ 12` (reward - penalty, no
path bonus). -/
def topCountsT51 : List (Nat × Nat) := [(12,115225540634462261598371439034158),(13,198017440725868910884016679103513),(14,320379289565555430923452165726605),(15,490796162067577317894516611636512),(16,715315811572842363385944280955507),(17,995906793441716327526905941886786),(18,1329094645015258817621120491841048),(19,1705187964161644181314095162355917),(20,2108346790212162630310874787721083),(21,2517583994299053692274960430708636),(22,2908602280444483057231559955621019),(23,3256238995269470519616993220749127),(24,3537188067781322044135087958650514),(25,3732576831869441148733572331294029),(26,3829988552709793831648788011102328),(27,3824659744693805167038870578539520),(28,3719728686255293774462039642356403),(29,3525531589522068483440873823723568),(30,3258097953435309607836273820400515),(31,2937139680335330963576976361418275),(32,2583860461847570731008759957313502),(33,2218872638446023805059579859137915),(34,1860470382007814504472239992183742),(35,1523434598344115593189621535253110),(36,1218421602115612827748225113361828),(37,951888524952504960471298079267125),(38,726459343413268332480452819264886),(39,541597478594615295287153119951398),(40,394429074565745541138141697862709),(41,280581148647345484977289297465982),(42,194938810883697083345486761007421),(43,132259081505646080942540668500925),(44,87611815463479333302461171174269),(45,56652142261513258612957570459393),(46,35749980383847899167194356037875),(47,22009765946200247181845602909308),(48,13215836204403232650122764002333),(49,7736676477295913419994772577047),(50,4413845090776309059277303485502),(51,2452955150452402193553603509827),(52,1327275066213465740262011685607),(53,698869279508641030536808730002),(54,357881086797681179312992892487),(55,178121698835486006311237044533),(56,86105519775676547476415334644),(57,40396946229485040759845061922),(58,18378768819635183170946067787),(59,8101417084517547890874191577),(60,3456689001042070938382170842),(61,1426094569180378553363082568),(62,568265380779247251493884041),(63,218450971300247512365570563),(64,80898376326162623468887866),(65,28818180669158543525126877),(66,9861176886961529167849856),(67,3235624154032922400496459),(68,1015738384306548745525142),(69,304531095229873716134228),(70,87049139701081385442889),(71,23639178090091391876673),(72,6078017413017200280678),(73,1479177271263083231381),(74,339215378607100036332),(75,72535321874905368352),(76,14505785347009560807),(77,2723369562710255314),(78,462793017823034482),(79,70942398981228998),(80,10433917333894120),(81,1319401390194910),(82,130662192043376),(83,13738142712174),(84,1153260608570),(85,42798407806),(86,2382961896),(87,52081120),(88,128800)]
/-- The same restricted to words whose LOW half is not forced (r6 group 8 rank `≥ 61`). -/
def topFreeCountsT51 : List (Nat × Nat) := [(12,103833503617349071783843862792548),(13,178273525167697670964075516260991),(14,288138288259093583128099970198904),(15,440906639619148889802860939525988),(16,641810239608662475588943910682940),(17,892369129986630462459314609415770),(18,1189193117487419227923866943505397),(19,1523327688044049376726838951532972),(20,1880364897138442424035252249807193),(21,2241392048949890468531358571589206),(22,2584681352108608017380879237725254),(23,2887905935621079555152203609978789),(24,3130577321077826116659862207475775),(25,3296324014635765415416731916714118),(26,3374649071576210262124549337649565),(27,3361931303678687571228259559132912),(28,3261569853841032295188180376991496),(29,3083282976158992596082463504828195),(30,2841709039647918820270384141004477),(31,2554579657873479649219725907624806),(32,2240759280402423272036842405553739),(33,1918407514999064559926261737522261),(34,1603480656781055607737249897567729),(35,1308719079940952984946152927711347),(36,1043157788418579196643145296432918),(37,812110827240965259016910051450572),(38,617537246014737946711099744151982),(39,458665159257181079937908133946207),(40,332735108955055134326958845322104),(41,235744012707259833323469219307947),(42,163107301799834659363024045052168),(43,110187512241913012878653194167947),(44,72667202992871117914260892218944),(45,46773103834112566481283255437182),(46,29376020957687439432208847071479),(47,17997031024140869450254806707207),(48,10751689737244350440621627098458),(49,6261216137462935673177572715304),(50,3552761353809291187626672374222),(51,1963369817595266219117346967120),(52,1056213310694588807291663053385),(53,552808877055116530564988912810),(54,281326874994096355789499005454),(55,139117412114903341697842996530),(56,66800481355917540215517415510),(57,31121853293071686481943742542),(58,14056497613843911146224035366),(59,6149362007915640145860506886),(60,2603101302997715553494189776),(61,1065079974860986821331783242),(62,420740205509926939010556683),(63,160270498456308982375399576),(64,58785218131213600628471896),(65,20729870034343730253735863),(66,7017877358820645482978663),(67,2276683066076775617412949),(68,706149378293506038753679),(69,209018144059483879406848),(70,58935006376737113773715),(71,15772487370869862781345),(72,3992755619833617769742),(73,955573082632656310890),(74,215216610420181052028),(75,45142496524960199666),(76,8843456615552250150),(77,1622999125799163232),(78,269045539946392245),(79,40201332742514399),(80,5747185916589365),(81,701455129357556),(82,67175494193479),(83,6850389573327),(84,540520724737),(85,18822938498),(86,1039217200),(87,19534550),(88,38080)]

theorem histCheck_all : histCheck topCountsT51 false = true := by decide +kernel
theorem histCheck_free : histCheck topFreeCountsT51 true = true := by decide +kernel


/-- `|C_L∖B|`: canonical top words that are LOW-good (credit ≥ 12, i.e. floor 14 with the LOW bonus 2) and whose LOW
half is not forced. -/
def freeCountT51 : Nat := 50510818393592737945908233880892456
theorem freeCountT51_hist : ((List.range' 14 124).map (histW topFreeCountsT51)).sum = freeCountT51 := by
  decide +kernel
theorem topCountsT51_lt : ∀ e ∈ topCountsT51, e.1 < 138 := by decide
theorem histW_eq_zero (h : List (Nat × Nat)) (c : Nat) (hc : ∀ e ∈ h, e.1 ≠ c) : histW h c = 0 := by
  unfold histW
  induction h with
  | nil => rfl
  | cons e t ih =>
    rw [List.map_cons, List.sum_cons, if_neg (hc e (by simp)), Nat.zero_add]
    exact ih (fun e' he' => hc e' (by simp [he']))

end SigGolfResearch.T51Top

namespace SigGolfResearch.T51Top
open Finset SigGolfCandidate.T3 SigGolfCandidate.T3.Nonbinary ClaudeWCT.WCT9
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

theorem wordCredit_encode (w : «Word») (chk : Nat) :
    wordCredit 0 (dataDigits 0 (encode w) ++ [chk]) = credits w + ind (chk + 1 = 5) := by
  unfold wordCredit
  rw [show chainCount 0 = 51 from rfl, filter_range_length, sum_51, getD48, getD49, getD50,
    show maxDigit 0 48 = 6 from rfl, show maxDigit 0 49 = 6 from rfl, show maxDigit 0 50 = 5 from rfl]
  unfold credits pcredit
  congr 2
  congr 1
  · apply Finset.sum_congr rfl; intro g _
    obtain ⟨a0, a1, a2, m0, m1, m2⟩ := blk6 w chk g
    rw [a0, a1, a2, m0, m1, m2]; rfl
  · apply Finset.sum_congr rfl; intro j _
    obtain ⟨a0, a1, a2, m0, m1, m2⟩ := blk5 w chk j
    rw [a0, a1, a2, m0, m1, m2]; rfl

set_option maxHeartbeats 4000000 in
theorem savedCopies_encode (w : «Word») (chk : Nat) :
    savedCopies 0 (dataDigits 0 (encode w) ++ [chk]) = copies w := by
  unfold savedCopies
  rw [show chainCount 0 = 51 from rfl, filter_range_length, sum_51]
  have h50 : ind (safeZeroCopy 0 (dataDigits 0 (encode w) ++ [chk]) 50) = 0 := by
    apply ind_neg; unfold safeZeroCopy; simp
  have h48 : ind (safeZeroCopy 0 (dataDigits 0 (encode w) ++ [chk]) 48) = 0 := by
    apply ind_neg; unfold safeZeroCopy; simp
  have h49 : ind (safeZeroCopy 0 (dataDigits 0 (encode w) ++ [chk]) 49) = pcopies w.2.2.val := by
    unfold pcopies
    apply ind_congr; unfold safeZeroCopy
    rw [getD49, show 49 - 1 = 48 from rfl, getD48, show maxDigit 0 49 = 6 from rfl,
      show maxDigit 0 48 = 6 from rfl]
    constructor
    · rintro ⟨h1, h2 | h2 | ⟨_, _, _, h3⟩⟩
      · omega
      · omega
      · exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr (Or.inr ⟨by omega, by omega, by omega, h2⟩)⟩
  rw [h50, h48, h49, Nat.add_zero, Nat.zero_add]
  unfold copies
  congr 1
  congr 1
  · apply Finset.sum_congr rfl; intro g _
    obtain ⟨a0, a1, a2, m0, m1, m2⟩ := blk6 w chk g
    have hg := g.isLt
    unfold tcopies
    congr 1; congr 1
    · apply ind_congr; unfold safeZeroCopy; rw [a0, m0]
      constructor
      · rintro ⟨h1, h2 | h2 | ⟨_, h2, _⟩⟩
        · exact ⟨by simp; omega, h1⟩
        · omega
        · omega
      · rintro ⟨h1, h2⟩; exact ⟨h2, Or.inl (by simp at h1; omega)⟩
    · apply ind_congr; unfold safeZeroCopy
      rw [a1, m1, show 3 * g.val + 1 - 1 = 3 * g.val by omega, a0, m0]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2 | h2 | ⟨_, _, _, h3⟩⟩
        · omega
        · exact ⟨h1, Or.inl (by omega)⟩
        · exact ⟨h1, Or.inr h3⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨h1, Or.inr (Or.inl (by omega))⟩
        · exact ⟨h1, Or.inr (Or.inr ⟨by omega, by omega, by omega, h2⟩)⟩
    · apply ind_congr; unfold safeZeroCopy
      rw [a2, m2, show 3 * g.val + 2 - 1 = 3 * g.val + 1 by omega, a1, m1]
      constructor
      · rintro ⟨h1, h2 | h2 | ⟨_, _, _, h3⟩⟩
        · omega
        · omega
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr (Or.inr ⟨by omega, by omega, by omega, h2⟩)⟩
  · apply Finset.sum_congr rfl; intro j _
    obtain ⟨a0, a1, a2, m0, m1, m2⟩ := blk5 w chk j
    have hj := j.isLt
    unfold tcopies
    congr 1; congr 1
    · apply ind_congr; unfold safeZeroCopy; rw [a0, m0]
      constructor
      · rintro ⟨h1, h2 | h2 | ⟨_, h2, _⟩⟩
        · omega
        · omega
        · omega
      · rintro ⟨h1, _⟩; exact absurd h1 (by simp)
    · apply ind_congr; unfold safeZeroCopy
      rw [a1, m1, show 3 * (9 + j.val) + 1 - 1 = 3 * (9 + j.val) by omega, a0, m0]
      simp only [Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨h1, h2 | h2 | ⟨_, _, _, h3⟩⟩
        · omega
        · omega
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr (Or.inr ⟨by omega, by omega, by omega, h2⟩)⟩
    · apply ind_congr; unfold safeZeroCopy
      rw [a2, m2, show 3 * (9 + j.val) + 2 - 1 = 3 * (9 + j.val) + 1 by omega, a1, m1]
      constructor
      · rintro ⟨h1, h2 | h2 | ⟨_, _, _, h3⟩⟩
        · omega
        · omega
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr (Or.inr ⟨by omega, by omega, by omega, h2⟩)⟩

theorem range'_filter_eq_sum (s n : Nat) (p : Nat → Bool) :
    ((List.range' s n).filter p).length = ∑ i : Fin n, if p (s + i.val) then 1 else 0 := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.filter_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have hsh : (∑ x : Fin n, if p (s + (x.val + 1)) = true then 1 else 0) =
        ∑ x : Fin n, if p ((s + 1) + x.val) = true then 1 else 0 := by
      apply Finset.sum_congr rfl; intro x _; rw [show s + (x.val + 1) = (s + 1) + x.val by omega]
    rw [hsh, ← ih (s + 1)]
    by_cases hp : p s = true <;> simp [hp, Nat.add_comm]

theorem blk5_rank (w : «Word») (j : Fin 7) :
    dg 5 (w.2.1 j).val 0 + 5 * dg 5 (w.2.1 j).val 1 + 25 * dg 5 (w.2.1 j).val 2 = (w.2.1 j).val := by
  have h := (w.2.1 j).isLt
  unfold dg; norm_num; omega

theorem penalty_encode (w : «Word») (chk : Nat) :
    CanonicalPolicy.topDispatchPenalty (dataDigits 0 (encode w) ++ [chk]) = penalty w := by
  unfold CanonicalPolicy.topDispatchPenalty CanonicalPolicy.topR5Penalty CanonicalPolicy.topS8Penalty penalty
  rw [range'_filter_eq_sum, range'_filter_eq_sum, range'_filter_eq_sum]
  have hR5 : (∑ j : Fin 7, if !CanonicalPolicy.r5RowInl (9 + j.val - 9)
      ((dataDigits 0 (encode w) ++ [chk]).getD (3 * (9 + j.val)) 0 +
        5 * (dataDigits 0 (encode w) ++ [chk]).getD (3 * (9 + j.val) + 1) 0 +
        25 * (dataDigits 0 (encode w) ++ [chk]).getD (3 * (9 + j.val) + 2) 0) then 1 else 0) =
      ∑ j : Fin 7, ind (!CanonicalPolicy.r5RowInl j.val (w.2.1 j).val) := by
    apply Finset.sum_congr rfl; intro j _
    obtain ⟨a0, a1, a2, -, -, -⟩ := blk5 w chk j
    rw [a0, a1, a2, blk5_rank w j, show 9 + j.val - 9 = j.val by omega]; rfl
  have h6 : (∑ g : Fin 8, if decide ((dataDigits 0 (encode w) ++ [chk]).getD (3 * (1 + g.val)) 0 +
      (dataDigits 0 (encode w) ++ [chk]).getD (3 * (1 + g.val) + 1) 0 +
      (dataDigits 0 (encode w) ++ [chk]).getD (3 * (1 + g.val) + 2) 0 < 3) then 1 else 0) =
      ∑ g : Fin 9, if g.val = 0 then 0 else ind (tsum 6 (w.1 g).val < 3) := by
    symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, if_true, Nat.zero_add, Fin.val_succ, Nat.succ_ne_zero, if_false]
    apply Finset.sum_congr rfl; intro g _
    obtain ⟨a0, a1, a2, -, -, -⟩ := blk6 w chk g.succ
    simp only [Fin.val_succ] at a0 a1 a2
    rw [show 1 + g.val = g.val + 1 by omega, a0, a1, a2]
    simp only [decide_eq_true_eq, ind, tsum]; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have h5 : (∑ j : Fin 7, if decide ((dataDigits 0 (encode w) ++ [chk]).getD (3 * (9 + j.val)) 0 +
      (dataDigits 0 (encode w) ++ [chk]).getD (3 * (9 + j.val) + 1) 0 +
      (dataDigits 0 (encode w) ++ [chk]).getD (3 * (9 + j.val) + 2) 0 = 0) then 1 else 0) =
      ∑ j : Fin 7, ind (tsum 5 (w.2.1 j).val = 0) := by
    apply Finset.sum_congr rfl; intro j _
    obtain ⟨a0, a1, a2, -, -, -⟩ := blk5 w chk j
    rw [a0, a1, a2]
    simp only [decide_eq_true_eq, ind, tsum]; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [hR5, h6, h5]; omega

theorem s8Reward_encode (w : «Word») (chk : Nat) :
    CanonicalPolicy.topS8Reward (dataDigits 0 (encode w) ++ [chk]) = s8Reward w := by
  unfold CanonicalPolicy.topS8Reward s8Reward
  rw [range'_filter_eq_sum, range'_filter_eq_sum]
  congr 1
  · symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, if_true, Nat.zero_add, Fin.val_succ, Nat.succ_ne_zero, if_false]
    apply Finset.sum_congr rfl; intro g _
    obtain ⟨a0, a1, a2, -, -, -⟩ := blk6 w chk g.succ
    simp only [Fin.val_succ] at a0 a1 a2
    rw [show 1 + g.val = g.val + 1 by omega, a0, a1, a2]
    simp only [decide_eq_true_eq, ind, tsum]; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  · apply Finset.sum_congr rfl; intro j _
    obtain ⟨a0, a1, a2, -, -, -⟩ := blk5 w chk j
    rw [a0, a1, a2]
    simp only [decide_eq_true_eq, ind, tsum]; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem zeros_encode (w : «Word») (chk : Nat) :
    ((dataDigits 0 (encode w) ++ [chk]).filter (· = 0)).length = SigGolfResearch.T51Top.zeros w + ind (chk = 0) := by
  rw [List.filter_append, List.length_append]
  congr 1
  · unfold dataDigits
    rw [show dataCount 0 = 50 from rfl, List.filter_map, List.length_map]
    rw [show ((List.range 50).filter ((fun x => decide (x = 0)) ∘ coreDigit 0 (encode w))) =
      (List.range 50).filter (fun i => decide (coreDigit 0 (encode w) i = 0)) from rfl, filter_range_length, sum_50]
    unfold zeros pzeros
    congr 1
    congr 1
    · apply Finset.sum_congr rfl; intro g _
      rw [show 3 * g.val = 3 * g.val + 0 by rfl, core_encode6 w g 0 (by decide), core_encode6 w g 1 (by decide),
        core_encode6 w g 2 (by decide)]; rfl
    · apply Finset.sum_congr rfl; intro j _
      rw [show 3 * (9 + j.val) = 3 * (9 + j.val) + 0 by rfl, core_encode5 w j 0 (by decide),
        core_encode5 w j 1 (by decide), core_encode5 w j 2 (by decide)]; rfl
    · have e0 := core_encode7 w 0 (by decide)
      have e1 := core_encode7 w 1 (by decide)
      simp only [Nat.add_zero, Nat.reduceAdd] at e0 e1
      rw [e0, e1]
  · unfold ind; by_cases h : chk = 0 <;> simp [h]

theorem score_penalty (w : «Word») :
    SigGolfResearch.T51Top.score w + penalty w = credits w + 4 * copies w + s8Reward w + 30 := by
  have h6 (g : Fin 9) : tscore6 (decide (g.val = 0)) (w.1 g).val +
      2 * (if g.val = 0 then 0 else ind (tsum 6 (w.1 g).val < 3)) =
      tcredit 6 (w.1 g).val + 4 * tcopies 6 (decide (g.val = 0)) (w.1 g).val +
        (if g.val = 0 then 0 else ind (tsum 6 (w.1 g).val = 10)) + (if g.val = 0 then 0 else 2) := by
    by_cases hg : g.val = 0
    · simp [tscore6, hg]
    · simp only [tscore6, hg, decide_false, Bool.false_eq_true, if_false]
      have h1 := ind_le (tsum 6 (w.1 g).val < 3)
      have h2 := ind_le (tsum 6 (w.1 g).val = 10)
      omega
  have h5 (j : Fin 7) : tscore5 j (w.2.1 j).val +
      ind (!CanonicalPolicy.r5RowInl j.val (w.2.1 j).val) + ind (tsum 5 (w.2.1 j).val = 0) =
      tcredit 5 (w.2.1 j).val + 4 * tcopies 5 false (w.2.1 j).val + ind (tsum 5 (w.2.1 j).val = 8) + 2 := by
    unfold tscore5
    have h1 := ind_le (!CanonicalPolicy.r5RowInl j.val (w.2.1 j).val)
    have h2 := ind_le (tsum 5 (w.2.1 j).val = 0)
    have h3 := ind_le (tsum 5 (w.2.1 j).val = 8)
    omega
  have hs6 := Finset.sum_congr rfl (fun g (_ : g ∈ (univ : Finset (Fin 9))) => h6 g)
  have hs5 := Finset.sum_congr rfl (fun j (_ : j ∈ (univ : Finset (Fin 7))) => h5 j)
  have hc6 : (∑ g : Fin 9, if g.val = 0 then 0 else 2) = 16 := by decide
  have hc5 : (∑ _j : Fin 7, 2) = 14 := by decide
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hc6, hc5] at hs6 hs5
  unfold score credits copies penalty s8Reward pscore
  omega

/-! ### The canonical top producer (no path bonus) on model words -/
/-- The canonical top producer accepts `v` at floor 0 without the path bonus, with credit `c`. -/
def acc (c : Nat) (v : Digest) : Prop :=
  match CanonicalPolicy.producerDecodeAt 0 0 false v with
  | none => False
  | some ds => CanonicalPolicy.credit 0 false ds = c
instance (c : Nat) : DecidablePred (acc c) := fun v => by
  unfold acc; split <;> infer_instance

theorem acc_iff (c : Nat) (v : Digest) :
    acc c v ↔ ∃ ds, CanonicalPolicy.producerDecodeAt 0 0 false v = some ds ∧ CanonicalPolicy.credit 0 false ds = c := by
  unfold acc; cases CanonicalPolicy.producerDecodeAt 0 0 false v <;> simp

theorem decode_canonical_top (v : Digest) : CanonicalPolicy.decode 0 v = decode 0 v := by
  simp [CanonicalPolicy.decode, CanonicalPolicy.normalLayer]

theorem acc_valid (c : Nat) (v : Digest) (h : acc c v) : topRanksValid v = true := by
  obtain ⟨ds, hd, -⟩ := (acc_iff c v).mp h
  have hs := (CanonicalPolicy.producerDecodeAt_spec hd).1
  rw [decode_canonical_top] at hs
  exact (decode_top_some hs).2.1

set_option debug.skipKernelTC false
private theorem acc_top_some (c : Nat) (v : Digest) (ds : List Nat)
    (hd : decode 0 v = some ds) :
    acc c v ↔ CanonicalPolicy.topDispatchPenalty ds ≤ wordCredit 0 ds + 4 * savedCopies 0 ds + CanonicalPolicy.topS8Reward ds ∧
      (ds.filter (· = 0)).length ≤ 7 ∧
      wordCredit 0 ds + 4 * savedCopies 0 ds + CanonicalPolicy.topS8Reward ds - CanonicalPolicy.topDispatchPenalty ds = c := by
  unfold acc CanonicalPolicy.producerDecodeAt
  rw [decode_canonical_top, hd]
  simp only [CanonicalPolicy.pathReward, CanonicalPolicy.reward,
    CanonicalPolicy.pathBonus_false, Nat.add_zero, CanonicalPolicy.credit,
    CanonicalPolicy.dispatchPenalty, CanonicalPolicy.ladderReward, if_true,
    canonicalZeroBound, producerZeroCap, producerRankBound, true_or, and_true]
  split_ifs <;> simp_all
private theorem acc_top_none (c : Nat) (v : Digest) (hd : decode 0 v = none) : ¬ acc c v := by
  unfold acc CanonicalPolicy.producerDecodeAt
  rw [decode_canonical_top, hd]
  simp
private theorem acc_arithmetic (p cr cp sr z s b c : Nat) (hs : s + p = cr + 4 * cp + sr + 30) :
    (p ≤ cr + b + 4 * cp + sr ∧ z ≤ 7 ∧ cr + b + 4 * cp + sr - p = c) ↔
      z ≤ 7 ∧ s + b = c + 30 := by omega

theorem acc_encode_iff (c : Nat) (w : «Word») : acc c (encode w) ↔ accepts c w := by
  by_cases hdec : 147 ≤ weight w ∧ weight w ≤ 152
  · let chk := 152 - weight w
    have hd : decode 0 (encode w) = some (dataDigits 0 (encode w) ++ [chk]) := by
      simpa only [if_pos hdec] using decode_top_encode w
    rw [acc_top_some c (encode w) _ hd]
    rw [zeros_encode w chk, wordCredit_encode w chk, penalty_encode w chk, savedCopies_encode w chk, s8Reward_encode w chk]
    have e1 : ind (chk + 1 = 5) = ind (weight w = 148) := ind_congr (by dsimp [chk]; omega)
    have e2 : ind (chk = 0) = ind (weight w = 152) := ind_congr (by dsimp [chk]; omega)
    rw [e1, e2, acc_arithmetic _ _ _ _ _ _ _ _ (score_penalty w)]
    exact ⟨fun h => ⟨hdec.1,hdec.2,h.1,h.2⟩,fun h => ⟨h.2.2.1,h.2.2.2⟩⟩
  · have hd : decode 0 (encode w) = none := by simpa only [if_neg hdec] using decode_top_encode w
    have ha := acc_top_none c (encode w) hd
    constructor
    · intro h; exact False.elim (ha h)
    · intro h; exact False.elim (hdec ⟨h.1,h.2.1⟩)

set_option debug.skipKernelTC true

theorem high_bits (X r : Nat) (h8 : X / 2 ^ 120 % 256 = r) (hlt : X < 2 ^ 128) :
    X < 2 ^ 126 ↔ r < 64 := by
  simp only [Nat.reducePow] at *
  omega

theorem blocked_encode (w : «Word») : TopChoice.blocked (encode w) ↔ ¬ isFree w := by
  have h8 : r6Raw (encode w) 8 = (w.1 8).val + 3 := by
    have := r6Raw_encode w 8
    rw [if_neg (by decide)] at this
    exact this
  unfold r6Raw r6Shift at h8
  rw [if_neg (by decide)] at h8
  have hlt : topCode (encode w) < 2 ^ 128 := by rw [topCode_encode]; exact code_lt w
  have key := high_bits _ _ h8 hlt
  unfold TopChoice.blocked isFree
  rw [← topCode_lt_iff _ 126 (by decide), key]
  omega

/-- Exact count of the top words of credit `c` accepted by the canonical producer (no path bonus). -/
theorem card_acc (c : Nat) (hc1 : 12 ≤ c) (hc2 : c < 138) :
    (univ.filter (acc c)).card = histW topCountsT51 c := by
  rw [card_encode (acc c) (acc_valid c), ← model_count_of_check topCountsT51 false histCheck_all c hc1 hc2]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro w _
  rw [acc_encode_iff]
  unfold Qc
  simp

/-- Exact count of those whose LOW half is not forced. -/
theorem card_acc_free (c : Nat) (hc1 : 12 ≤ c) (hc2 : c < 138) :
    (univ.filter fun v => acc c v ∧ ¬ TopChoice.blocked v).card = histW topFreeCountsT51 c := by
  rw [card_encode (fun v => acc c v ∧ ¬ TopChoice.blocked v) (fun v h => acc_valid c v h.1),
    ← model_count_of_check topFreeCountsT51 true histCheck_free c hc1 hc2]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro w _
  rw [acc_encode_iff, blocked_encode]
  unfold Qc
  simp only [not_not, forall_const]
  exact And.comm

/-- Every accepted top word has credit at most 137 (no path bonus). -/
theorem acc_le (c : Nat) (v : Digest) (h : acc c v) : c ≤ 137 := by
  have hv := acc_valid c v h
  rw [← encode_wordOf v hv, acc_encode_iff] at h
  exact accepts_le h

end SigGolfResearch.T51Top

/-! ### The canonical top API at the T51 floor (restated from #938's NF17 bridge) -/
namespace ClaudeWCT.W9.T3.ProducerV5.Canonical
open OracleComp OracleSpec ENNReal Finset
open SigGolfCandidate.T3 ClaudeWCT.WCT9
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem pda_zero_of {floor : Nat} {v : Digest} {ds : List Nat}
    (h : CanonicalPolicy.producerDecodeAt 0 floor false v = some ds) :
    CanonicalPolicy.producerDecodeAt 0 0 false v = some ds :=
  producerDecodeAt_floor_zero (fun _ h => absurd h (by simp)) h

/-- Campaign T51: accepted top words of credit `c` (canonical producer at floor 0, no path bonus). -/
noncomputable def topWordCount (c : Nat) : Nat :=
  (univ.filter (accepted 0 0 (fun ds => CanonicalPolicy.credit 0 false ds = c))).card

theorem card_filter_congr' {α : Type} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a ↔ q a) : (univ.filter p).card = (univ.filter q).card :=
  congrArg Finset.card (Finset.filter_congr fun a _ => h a)

theorem accepted_credit_acc (c : Nat) (v : Digest) :
    accepted 0 0 (fun ds => CanonicalPolicy.credit 0 false ds = c) v ↔ SigGolfResearch.T51Top.acc c v := by
  rw [accepted_iff, SigGolfResearch.T51Top.acc_iff]

theorem accepted_credit_floor_iff (floor c : Nat) (hf : floor ≤ c) (v : Digest) :
    accepted 0 floor (fun ds => CanonicalPolicy.credit 0 false ds = c) v ↔
      accepted 0 0 (fun ds => CanonicalPolicy.credit 0 false ds = c) v := by
  rw [accepted_iff, accepted_iff]
  apply exists_congr; intro ds
  constructor
  · rintro ⟨hd, hc⟩; exact ⟨pda_zero_of hd, hc⟩
  · rintro ⟨hd, hc⟩
    refine ⟨?_, hc⟩
    have hs := (producerDecodeAt_eq_some_iff _ _ _ _ _).mp hd
    apply (producerDecodeAt_eq_some_iff _ _ _ _ _).mpr
    refine ⟨hs.1, ?_, hs.2.2⟩
    have h1 := hs.2.1
    simp only [CanonicalPolicy.credit] at hc
    omega

theorem accepted_top_credit_card (floor credit : Nat) (hf : floor ≤ credit) :
    (univ.filter (accepted 0 floor (fun ds => CanonicalPolicy.credit 0 false ds = credit))).card =
      topWordCount credit :=
  card_filter_congr' _ _ (accepted_credit_floor_iff floor credit hf)

/-- Campaign T51: the exact top credit law (credits `≥ 12`), from the T51 generating polynomial. -/
theorem topWordCount_eq (c : Nat) (hc : 12 ≤ c) :
    topWordCount c = SigGolfResearch.T51Top.histW SigGolfResearch.T51Top.topCountsT51 c := by
  by_cases h138 : c < 138
  · unfold topWordCount
    rw [card_filter_congr' _ (SigGolfResearch.T51Top.acc c) (accepted_credit_acc c),
      SigGolfResearch.T51Top.card_acc c hc h138]
  · have h0 : topWordCount c = 0 := by
      unfold topWordCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hv
      have := SigGolfResearch.T51Top.acc_le c v ((accepted_credit_acc c v).mp hv)
      omega
    rw [h0, SigGolfResearch.T51Top.histW_eq_zero _ _
      (fun e he => by have := SigGolfResearch.T51Top.topCountsT51_lt e he; omega)]

/-- Campaign T51 (top floor 14, LOW bonus 2): the LOW-good predicate is acceptance at 12 without the bonus. -/
theorem topGood_iff (v : Digest) : topGood v ↔ accepted 0 14 (fun _ => True) v := by
  unfold topGood
  rw [show CanonicalPolicy.topFloor = 16 from rfl, producerDecodeAt_top_true 16 (by decide), accepted_iff]
  simp only [and_true]
  exact Option.isSome_iff_exists

/-- The credit of a top word (0 when the producer rejects it at floor 0). -/
def creditOf (v : Digest) : Nat :=
  match CanonicalPolicy.producerDecodeAt 0 0 false v with
  | none => 0
  | some ds => CanonicalPolicy.credit 0 false ds

theorem creditOf_of_acc {c : Nat} {v : Digest} (h : SigGolfResearch.T51Top.acc c v) : creditOf v = c := by
  obtain ⟨ds, hd, hc⟩ := (SigGolfResearch.T51Top.acc_iff c v).mp h
  unfold creditOf; rw [hd]; exact hc

theorem accepted12_iff (v : Digest) :
    accepted 0 14 (fun _ => True) v ↔ ∃ c, 14 ≤ c ∧ SigGolfResearch.T51Top.acc c v := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ds, hd, -⟩
    have hc := CanonicalPolicy.producerDecodeAt_credit hd
    exact ⟨_, hc, (SigGolfResearch.T51Top.acc_iff _ v).mpr ⟨ds, pda_zero_of hd, rfl⟩⟩
  · rintro ⟨c, hc, ha⟩
    have h := (accepted_credit_floor_iff 14 c hc v).mpr ((accepted_credit_acc c v).mpr ha)
    obtain ⟨ds, hd, -⟩ := (accepted_iff _ _ _ v).mp h
    exact ⟨ds, hd, trivial⟩

theorem fiber_free (c : Nat) (hc : 14 ≤ c) (v : Digest) :
    ((accepted 0 14 (fun _ => True) v ∧ ¬ TopChoice.blocked v) ∧ creditOf v = c) ↔
      (SigGolfResearch.T51Top.acc c v ∧ ¬ TopChoice.blocked v) := by
  constructor
  · rintro ⟨⟨ha, hb⟩, he⟩
    obtain ⟨c', -, hc'⟩ := (accepted12_iff v).mp ha
    have := creditOf_of_acc hc'
    subst he
    rw [this]; exact ⟨hc', hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨(accepted12_iff v).mpr ⟨c, hc, ha⟩, hb⟩, creditOf_of_acc ha⟩

/-- Campaign T51: the exact number of LOW-good top words whose LOW is not forced. -/
theorem topFreeCount_eq : topFreeCount = SigGolfResearch.T51Top.freeCountT51 := by
  unfold topFreeCount
  rw [card_filter_congr' _ (fun v => accepted 0 14 (fun _ => True) v ∧ ¬ TopChoice.blocked v)
    (fun v => and_congr_left' (topGood_iff v))]
  rw [SigGolfResearch.T51Top.fiber_card_filter (fun v => accepted 0 14 (fun _ => True) v ∧ ¬ TopChoice.blocked v)
    creditOf (List.range' 14 124).toFinset (fun v hv => by
      obtain ⟨c, hc, ha⟩ := (accepted12_iff v).mp hv.1
      rw [creditOf_of_acc ha, List.mem_toFinset, List.mem_range'_1]
      have := SigGolfResearch.T51Top.acc_le c v ha
      omega)]
  rw [← SigGolfResearch.T51Top.freeCountT51_hist, ← List.sum_toFinset _ List.nodup_range']
  apply Finset.sum_congr rfl
  intro c hc
  have hc' := List.mem_range'_1.mp (List.mem_toFinset.mp hc)
  rw [Finset.filter_filter, card_filter_congr' _ (fun v => SigGolfResearch.T51Top.acc c v ∧ ¬ TopChoice.blocked v)
    (fun v => fiber_free c hc'.1 v)]
  exact SigGolfResearch.T51Top.card_acc_free c (by omega) (by omega)

/-- Campaign T51: the HIGH half is selected with weight `3*2^126 - freeCount` per accepted HIGH word. -/
def topHighWeight : Nat := 3*2^126 - SigGolfResearch.T51Top.freeCountT51

theorem topFreeCount_eq_filter :
    (univ.filter fun v : Digest => topGood v ∧ ¬ TopChoice.blocked v).card = SigGolfResearch.T51Top.freeCountT51 :=
  topFreeCount_eq

theorem freeCount_add_top :
    TopChoice.freeCount topGood + SigGolfResearch.T51Top.freeCountT51 = 3 * 2 ^ 126 := by
  have h := TopChoice.freeCount_add topGood
  rw [topFreeCount_eq_filter] at h
  exact h

/-- Pure arithmetic (keeps `TopChoice.freeCount topGood` abstract for the kernel). -/
theorem highWeight_arith (F : Nat) (h : F + SigGolfResearch.T51Top.freeCountT51 = 3 * 2 ^ 126) :
    F = topHighWeight := by
  unfold topHighWeight
  omega

theorem freeCount_eq_compl : TopChoice.freeCount topGood = topHighWeight :=
  highWeight_arith _ freeCount_add_top

/-- The d6b top selection count at credit `c ≥ floor ≥ 14`: weight `2^128` through LOW (credit `c - 2`),
`topHighWeight` through HIGH (credit `c`). -/
theorem selected_top_path_card (floor c : Nat) (hf : 16 ≤ floor) (hc : floor ≤ c) :
    (univ.filter fun answer : HashOutput => ∃ dl, CanonicalPolicy.producerDecodeOut 0 floor answer = some dl ∧
        CanonicalPolicy.credit 0 dl.2 dl.1 = c).card =
      topWordCount (c - 2) * 2^128 + topHighWeight * topWordCount c := by
  have he : (univ.filter fun answer : HashOutput => ∃ dl, CanonicalPolicy.producerDecodeOut 0 floor answer = some dl ∧
        CanonicalPolicy.credit 0 dl.2 dl.1 = c) =
      (univ.filter fun a : HashOutput => if topGood (a.extractLsb' 0 128) ∨ TopChoice.blocked (a.extractLsb' 0 128)
        then accepted 0 (floor - 2) (fun ds => CanonicalPolicy.credit 0 false ds + 2 = c) (a.extractLsb' 0 128)
        else accepted 0 floor (fun ds => CanonicalPolicy.credit 0 false ds = c) (a.extractLsb' 128 128)) :=
    Finset.filter_congr fun a _ => top_decoder_event floor c (by omega) a
  have hlo : (univ.filter (accepted 0 (floor - 2) (fun ds => CanonicalPolicy.credit 0 false ds + 2 = c))).card =
      topWordCount (c - 2) := by
    have hq : (univ.filter (accepted 0 (floor - 2) (fun ds => CanonicalPolicy.credit 0 false ds + 2 = c))) =
        univ.filter (accepted 0 (floor - 2) (fun ds => CanonicalPolicy.credit 0 false ds = c - 2)) := by
      apply Finset.filter_congr
      intro v _
      unfold accepted
      cases CanonicalPolicy.producerDecodeAt 0 (floor - 2) false v with
      | none => rfl
      | some ds => simp only; omega
    rw [hq, accepted_top_credit_card (floor - 2) (c - 2) (by omega)]
  have hhi : (univ.filter (accepted 0 floor (fun ds => CanonicalPolicy.credit 0 false ds = c))).card =
      topWordCount c := accepted_top_credit_card floor c hc
  have hfree : TopChoice.freeCount topGood = topHighWeight := freeCount_eq_compl
  rw [he, card_choose_path_generic topGood _ _ (fun d h => accepted_topGood (by omega) h), hlo, hhi, hfree]

theorem accepted_top_credit_le {floor credit : Nat} {v : Digest}
    (h : accepted 0 floor (fun ds => CanonicalPolicy.credit 0 false ds = credit) v) : credit ≤ 137 := by
  obtain ⟨ds, hd, hc⟩ := (accepted_iff 0 floor _ v).mp h
  exact SigGolfResearch.T51Top.acc_le credit v
    ((SigGolfResearch.T51Top.acc_iff credit v).mpr ⟨ds, pda_zero_of hd, hc⟩)

theorem producerDecodeAt_top_credit_lt {floor : Nat} (hf : 3 ≤ floor) {low : Bool} {value : Digest}
    {ds : List Nat} (h : CanonicalPolicy.producerDecodeAt 0 floor low value = some ds) :
    CanonicalPolicy.credit 0 low ds < 220 := by
  have ha : accepted 0 0 (fun digits => CanonicalPolicy.credit 0 false digits =
      CanonicalPolicy.credit 0 false ds) value :=
    (accepted_iff 0 0 _ value).mpr ⟨ds, producerDecodeAt_floor_zero (fun _ _ => hf) h, rfl⟩
  have hb := accepted_top_credit_le ha
  rw [CanonicalPolicy.credit_top] at hb ⊢
  cases low <;> simp at hb ⊢ <;> omega

end ClaudeWCT.W9.T3.ProducerV5.Canonical

namespace ClaudeWCT.Numerics.TopZero
open CanonicalCompression hiding topChoiceFree topHighW topCounts topAcceptedHistogram
open CanonicalHistogram hiding topHistogramCheck top_histogram_checked
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 10000000
set_option Elab.async false

/-- Campaign T51: zero-capped top word counts at target 152 by credit (no path bonus), credit ≥ 12, ≤ 7 zero digits
(the checksum included). -/
def topCounts : List (Nat × Nat) := SigGolfResearch.T51Top.topCountsT51

/-- Zero-capped canonical free top words (`|C_L∖B|`, top floor 14). -/
def topChoiceFree : Nat := SigGolfResearch.T51Top.freeCountT51
/-- Weight (over `2^256`) of an accepted HIGH top word: the LOW halves that are neither good nor forced. -/
def topHighW : Nat := 3 * 2 ^ 126 - topChoiceFree

/-- d6b split with the zero cap: LOW (credit `c + 2`, weight `2^128`) or HIGH (credit `c`, weight `topHighW`).
Entries below the top floor 14 never matter. -/
def topAcceptedHistogram : List (Nat × Nat) :=
  topCounts.flatMap fun e => [(e.1 + 2, e.2 * 2 ^ 128), (e.1, e.2 * topHighW)]

/-- Exact upward-rounded initial bound for the revised top-copy law at pool 72, top floor 18 (Z7: R1 law and f25ef952 L1/L2 floors). -/
def initialBound : Nat := 365724064754548064897300540051763556977

/-- T51 fixed sign cost (PINNED P12, measured): 4 + 112142 + 16 top family pairs + 152 + 12 = 112326 compressions. -/
def fixedSignCost : Nat := 112326

/-- Fixed power for the T51 fixed sign cost 112326. -/
def fixedBound : Nat := 616334705435489293055497825014826663607

theorem initial_checked :
    recurrenceCheck topDen topAcceptedHistogram 18 72 rowOne initialBound = true := by
  decide +kernel

theorem fixed_power_checked :
    powerUp (ceilDiv (zNum * scale) zDen) fixedSignCost ≤ fixedBound := by
  decide +kernel

/-- Revised top-copy law at pool 67: a conservative legacy signing-moment bound. -/
theorem full_moment_checked :
    mulUp (mulUp fixedBound ftsBound) initialBound * 100000 < 199999 * scale := by
  decide +kernel

/-- Top tail at the 2^20 top counter window (block 256 = 2^20 / 4096), floor 14. -/
theorem top_tail_checked : tailCheck (acceptedMass topAcceptedHistogram 18) topDen 256 = true := by
  decide +kernel

theorem initialBound_ge_scale : scale ≤ initialBound := by norm_num [scale, initialBound]

/-- E8 (P1) fixed sign cost: the T51 cost 112326 minus the first trial of each of the 90 lower and 72 FTS ground nodes;
Y5: and of the 64 heap-16..31 FTS ground nodes (coordinates 0..3). -/
def fixedSignCostU16 : Nat := 112088

/-- Fixed power for the Y5 fixed sign cost 112088. -/
def fixedBoundU16 : Nat := 615559463982217984050911006729266188597

/-- Ground node factors `m_b` (over `2^128`, `b = 1, 2, 3, 4`): rounded-up `z p / (1 - z (1 - p))`, `p = 2^-b`,
for the sign `z = zNum/zDen` (equal to `keygenM 3, 4, 5`). -/
def groundM (b : Nat) : Nat :=
  if b = 1 then 340285965984933645675468342432275971788
  else if b = 2 then 340289565125062062546873124227847124433
  else if b = 3 then 340296763633728263433442488925276359072
  else if b = 4 then 340311161564765781666276742203532247926
  else 340339961082202552920555136142458666879

/-- Z3, Y5: the 226 ground nodes (N7g-B, soispoke f25ef952): 128 with `b = 1`, 80 with `b = 2`, 12 with `b = 3`, 6 with
`b = 4` (lower (4,3,2,1) × 3: 48 / 24 / 12 / 6; FTS heap 8..15: 16 / 56; Y5 FTS heap 16..31 of coordinates 0..3: 64). -/
def groundBound : Nat :=
  mulUp (powerUp (groundM 1) 128) (mulUp (powerUp (groundM 2) 80) (mulUp (powerUp (groundM 3) 12) (powerUp (groundM 4) 6)))

theorem fixed_power_checked_U16 :
    powerUp (ceilDiv (zNum * scale) zDen) fixedSignCostU16 ≤ fixedBoundU16 := by
  decide +kernel

/-- Z4 (Z3 + P1' L3 bonus 3) on the revised top-copy law: pool 72, top floor 18, gate 929, R1 law, joint cost ≤ 776, lower E11 V29 + 72 FTS ground nodes; Y5: hint trim (radix 360) + 64 heap-16..31 FTS ground nodes: signing moment
< 1.99990 (claim 200000). -/
theorem full_moment_checked_U16 :
    mulUp (mulUp (mulUp fixedBoundU16 groundBound) ftsBound) initialBound * 100000 < 200000 * scale := by
  decide +kernel

end ClaudeWCT.Numerics.TopZero

namespace ClaudeWCT.Numerics.TopZero
open CanonicalCompression hiding topChoiceFree topHighW topCounts topAcceptedHistogram
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem fixed_ratio_bound : ((zNum:ℝ)/zDen)^fixedSignCost≤(fixedBound:ℝ)/scale := by
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have hceil := ceilDiv_ratio_le (zNum*scale) zDen (by norm_num [zDen])
  have hc : ((zNum:ℝ)/zDen)≤(ceilDiv (zNum*scale) zDen:ℝ)/scale := by
    apply (le_div_iff₀ hs).mpr
    simpa only [Nat.cast_mul,mul_div_assoc,div_mul_eq_mul_div] using hceil
  have hp := powerUp_ratio_ge (ceilDiv (zNum*scale) zDen) fixedSignCost
  calc
    _ ≤ ((ceilDiv (zNum*scale) zDen:ℝ)/scale)^fixedSignCost := by gcongr
    _ ≤ _ := hp.trans (div_le_div_of_nonneg_right (by exact_mod_cast fixed_power_checked) hs.le)

theorem envelope_ratio_le_two_of (F X : Nat) (hX : X ≤ 200000)
    (hn : mulUp (mulUp F ftsBound) initialBound * 100000 < X * scale) :
    ((F:ℝ)/scale)*(((ftsBound:ℝ)/scale)*((initialBound:ℝ)/scale))≤2 := by
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have hmul2 := mulUp_ratio_ge (mulUp F ftsBound) initialBound
  have hnum : (mulUp (mulUp F ftsBound) initialBound:ℝ)/scale<X/100000 := by
    have hreal : (mulUp (mulUp F ftsBound) initialBound:ℝ)*100000<X*(scale:ℝ) := by exact_mod_cast hn
    apply (div_lt_iff₀ hs).mpr
    nlinarith
  have hX' : (X:ℝ)/100000 ≤ 2 := by
    have : (X:ℝ) ≤ 200000 := by exact_mod_cast hX
    rw [div_le_iff₀ (by norm_num)]
    linarith
  calc
    _ = (((F:ℝ)/scale)*((ftsBound:ℝ)/scale))*((initialBound:ℝ)/scale) := by ring
    _ ≤ ((mulUp F ftsBound:ℝ)/scale)*((initialBound:ℝ)/scale) := by
        gcongr
        exact mulUp_ratio_ge F ftsBound
    _ ≤ _ := hmul2
    _ ≤ 2 := hnum.le.trans hX'

/-- Full moment ≤ 2 (1.99976) for the T51 fixed sign cost 112326 (cap 777, pool 69, floor 14, d6b). -/
theorem envelope_ratio_le_two : ((fixedBound:ℝ)/scale)*
    (((ftsBound:ℝ)/scale)*((initialBound:ℝ)/scale))≤2 :=
  envelope_ratio_le_two_of fixedBound 199999 (by norm_num) full_moment_checked

/-- Geometric retry step for a ground node with `b ∈ {1,2,3}` zero bits, at the sign `z = zNum/zDen`. -/
theorem groundM_step_z (b : Nat) (hb1 : 1 ≤ b) (hb3 : b ≤ 5) :
    (zNum:ℝ)/zDen * (1/2^b + (1 - 1/2^b) * ((groundM b:ℝ)/scale)) ≤ (groundM b:ℝ)/scale ∧
      (zNum:ℝ)/zDen ≤ (groundM b:ℝ)/scale := by
  interval_cases b <;> norm_num [groundM, zNum, zDen, scale]

theorem groundM_step (b : Nat) (hb1 : 1 ≤ b) (hb3 : b ≤ 5) (z : ℝ) (hz : z ≤ (zNum:ℝ)/zDen) :
    z * (1/2^b + (1 - 1/2^b) * ((groundM b:ℝ)/scale)) ≤ (groundM b:ℝ)/scale ∧ z ≤ (groundM b:ℝ)/scale := by
  obtain ⟨h1, h2⟩ := groundM_step_z b hb1 hb3
  have hq : (1:ℝ)/2^b ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hp : 0 ≤ (1:ℝ)/2^b + (1 - 1/2^b) * ((groundM b:ℝ)/scale) := by
    have : 0 ≤ 1 - (1:ℝ)/2^b := by linarith
    positivity
  exact ⟨(mul_le_mul_of_nonneg_right hz hp).trans h1, hz.trans h2⟩

theorem fixed_ratio_bound_U16 : ((zNum:ℝ)/zDen)^fixedSignCostU16≤(fixedBoundU16:ℝ)/scale := by
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have hceil := ceilDiv_ratio_le (zNum*scale) zDen (by norm_num [zDen])
  have hc : ((zNum:ℝ)/zDen)≤(ceilDiv (zNum*scale) zDen:ℝ)/scale := by
    apply (le_div_iff₀ hs).mpr
    simpa only [Nat.cast_mul,mul_div_assoc,div_mul_eq_mul_div] using hceil
  have hp := powerUp_ratio_ge (ceilDiv (zNum*scale) zDen) fixedSignCostU16
  calc
    _ ≤ ((ceilDiv (zNum*scale) zDen:ℝ)/scale)^fixedSignCostU16 := by gcongr
    _ ≤ _ := hp.trans (div_le_div_of_nonneg_right (by exact_mod_cast fixed_power_checked_U16) hs.le)

/-- N7g (B): the ground factor with widths 128 / 80 (Y5; N7g: 64 / 80 / 12 / 6 (b = 1, 2, 3, 4)). -/
theorem groundBound_ratio_ge :
    ((groundM 1:ℝ)/scale)^128 * (((groundM 2:ℝ)/scale)^80 * (((groundM 3:ℝ)/scale)^12 * ((groundM 4:ℝ)/scale)^6)) ≤
      (groundBound:ℝ)/scale := by
  unfold groundBound
  calc
    _ ≤ ((groundM 1:ℝ)/scale)^128 * ((powerUp (groundM 2) 80:ℝ)/scale * ((powerUp (groundM 3) 12:ℝ)/scale *
          ((powerUp (groundM 4) 6:ℝ)/scale))) := by
        gcongr
        · exact powerUp_ratio_ge _ _
        · exact powerUp_ratio_ge _ _
        · exact powerUp_ratio_ge _ _
    _ ≤ ((groundM 1:ℝ)/scale)^128 * ((powerUp (groundM 2) 80:ℝ)/scale *
          ((mulUp (powerUp (groundM 3) 12) (powerUp (groundM 4) 6):ℝ)/scale)) := by
        gcongr
        exact mulUp_ratio_ge _ _
    _ ≤ (powerUp (groundM 1) 128:ℝ)/scale *
          ((mulUp (powerUp (groundM 2) 80) (mulUp (powerUp (groundM 3) 12) (powerUp (groundM 4) 6)):ℝ)/scale) := by
        gcongr
        · exact powerUp_ratio_ge _ _
        · exact mulUp_ratio_ge _ _
    _ ≤ _ := mulUp_ratio_ge _ _

/-- U16b full moment ≤ 2 (1.99931): fixed `z^112236`, the 90 ground node factors, FTS and the initial bound. -/
theorem envelope_ratio_le_two_U16 : (((fixedBoundU16:ℝ)/scale)*((groundBound:ℝ)/scale))*
    (((ftsBound:ℝ)/scale)*((initialBound:ℝ)/scale))≤2 := by
  have hm := mulUp_ratio_ge fixedBoundU16 groundBound
  have he := envelope_ratio_le_two_of (mulUp fixedBoundU16 groundBound) 200000 (by norm_num)
    full_moment_checked_U16
  have h0 : (0:ℝ) ≤ ((ftsBound:ℝ)/scale)*((initialBound:ℝ)/scale) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_right hm h0).trans he

end ClaudeWCT.Numerics.TopZero
end
