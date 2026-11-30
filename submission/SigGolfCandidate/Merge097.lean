import SigGolfCandidate.LocalRouteIndexExtra
import SigGolfCandidate.Merge033
import SigGolfCandidate.Merge051
import SigGolfCandidate.Merge052
import SigGolfCandidate.Merge054
import SigGolfCandidate.Merge056
import SigGolfCandidate.Merge057
import SigGolfCandidate.FtsVerify
set_option debug.skipKernelTC false
set_option linter.all false
open SigGolfCandidate.T3 (route height pad64)
open SigGolfCandidate.T3M (toQ)

-- ==== merged from ClaudeWCT_W9_T3M_Final_BridgeAbs ====
section

section
namespace ClaudeWCT.W9.T3M.Final
open SigGolfCandidate.Legacy OracleComp OracleSpec SigGolfCandidate.Bridge
open SigGolfCandidate.T3 (M Spec keygen Cache Digest privateInput realize)
open ClaudeWCT.WCT9 (Signature)
open ClaudeWCT.WCT9.Rev3 (sign)
open SigGolfCandidate.T3M (mrealize countBoth cacheB cacheDec isHash isPublic toQ)
open SigGolfCandidate.T3M.Final (hrealize mrealize_eq_relabel hrealize_map)
open ClaudeWCT.W9.T3M (Images submission)
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits
-- Keep the record generic so its kernel-generated eliminators do not reduce programs.
structure QueryFactsData
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop) : Prop where
  hashOnly_keygen : p0
  hashOnly_sign : p1
  hashOnly_expandB : p2
  hashOnly_verifyP : p3
  public_expandB : p4
  public_verifyP : p5
  good_keygen : p6
  good_sign : p7
  good_expandB : p8
  good_verifyP : p9
abbrev QFacts : Prop :=
  QueryFactsData
    (AllQueriesSatisfy keygen isHash)
    (∀ (c : Cache) (m : SigGolfCandidate.T3.Message), AllQueriesSatisfy (sign c m) isHash)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (σ : Signature),
      AllQueriesSatisfy (expandB m pk σ) isHash)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (w : WBytes),
      AllQueriesSatisfy (verifyP m pk w) isHash)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (σ : Signature),
      AllQueriesSatisfy (expandB m pk σ) isPublic)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (w : WBytes),
      AllQueriesSatisfy (verifyP m pk w) isPublic)
    (AllQueriesSatisfy keygen SigGolfCandidate.T3.Cost.GoodQuery)
    (∀ (c : Cache) (m : SigGolfCandidate.T3.Message),
      AllQueriesSatisfy (sign c m) SigGolfCandidate.T3.Cost.GoodQuery)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (σ : Signature),
      AllQueriesSatisfy (expandB m pk σ) SigGolfCandidate.T3.Cost.GoodQuery)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (w : WBytes),
      AllQueriesSatisfy (verifyP m pk w) SigGolfCandidate.T3.Cost.GoodQuery)

section eqs
variable {I : Images}
set_option maxRecDepth 100000 in
theorem keygen_eq (P : Pending I) (sk : SecretKey) :
    (fun r => (r.value, r.hashCalls)) <$> (submission I).run .keygen sk =
      (fun p => (some ((p.1.1 : PublicKey), cacheB p.1.2), p.2)) <$>
        SigGolfCandidate.Bridge.countCalls (relabel toQ (hrealize sk keygen)) := by
  have h := calls_of_counts (F := fun p : Digest × Cache => some ((p.1 : PublicKey), cacheB p.2))
    (P.keygen_run_counts sk)
  rw [mrealize_eq_relabel] at h
  exact h
set_option maxRecDepth 100000 in
theorem sign_eq (P : Pending I) (sk : SecretKey) (cache : Bytes 131072) (m : Message) :
    (fun r => (r.value, r.hashCalls)) <$> (submission I).run .sign (sk, cache, m) =
      (fun p => (p.1.map sigBC, p.2)) <$>
        SigGolfCandidate.Bridge.countCalls (relabel toQ (hrealize sk (sign (cacheDec cache) m))) := by
  have h := calls_of_counts (F := Option.map sigBC) (P.sign_refines sk cache m)
  rw [mrealize_eq_relabel] at h
  exact h
set_option maxRecDepth 100000 in
theorem expand_eq (P : Pending I) (m : Message) (pk : PublicKey) (s : Bytes 5310) :
    (fun r => (r.value, r.hashCalls)) <$> (submission I).run .expand (m, pk, s) =
      SigGolfCandidate.Bridge.countCalls (relabel toQ (hrealize 0 (expandB m pk (sigDecC s)))) := by
  have h := calls_of_counts
    (F := Option.map (fun x : SigGolfCandidate.T3.HashOutput × ClaudeWCT.WCT9.Witness => witEnc x.1 x.2))
    (P.expand_refines m pk s)
  rw [mrealize_eq_relabel] at h
  refine h.trans ?_
  rw [expandB, hrealize_map, relabel_map]
  unfold SigGolfCandidate.Bridge.countCalls
  rw [countFrom_map]
set_option maxRecDepth 100000 in
theorem verify_eq (P : Pending I) (m : Message) (pk : PublicKey) (w : Bytes 21756) :
    (fun r => (r.value, r.hashCalls)) <$> (submission I).run .verify (m, pk, w) =
      (fun p => (if p.1 then some () else none, p.2)) <$>
        SigGolfCandidate.Bridge.countCalls (relabel toQ (hrealize 0 (verifyP m pk w))) := by
  rw [P.verify_refines m pk w, SigGolfCandidate.T3M.Final.countCalls_eq, mrealize_eq_relabel]
end eqs
end ClaudeWCT.W9.T3M.Final
end
section
open OracleSpec OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Bridge
namespace ClaudeWCT.W9.T3M.Final
open SigGolfCandidate.T3 (keygen Cache Digest)
open ClaudeWCT.WCT9 (Signature)
open ClaudeWCT.WCT9.Rev3 (sign)
open SigGolfCandidate.T3M (cacheB cacheDec toQ ofQ)
open SigGolfCandidate.T3M.Final (AW AHash hrealize allQ_hrealize)
open ClaudeWCT.W9.T3M (Images submission)
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits
section
variable (I : Images) (A : Adversary (submission I).sizes) (sk : SecretKey) (pk : PublicKey)
def orgK (n : ℕ) (s : A.State) (T : Transcript (submission I).sizes) : OracleComp AW AttackResult :=
  relabelW ofQ ((submission I).interact A sk pk n s T)
variable {I A sk pk}
lemma orgK_zero (s : A.State) (T : Transcript (submission I).sizes) :
    orgK I A sk pk 0 s T = pure ⟨false, T.hashCalls⟩ := rfl
lemma orgK_hash {n : ℕ} {s : A.State} {T : Transcript (submission I).sizes} {y : Query}
    {resume : BitVec 256 → A.State} (h : A.step s = .hash y resume) :
    orgK I A sk pk (n + 1) s T =
      (AW.query (Sum.inr (ofQ y)) : OracleComp AW _) >>= fun a =>
        orgK I A sk pk n (resume a) { T with hashCalls := T.hashCalls + 1 } := by
  simp only [orgK, Submission.interact, h]
  rw [relabelW_bind]
  rfl
lemma orgK_sample {n : ℕ} {s : A.State} {T : Transcript (submission I).sizes} {m : ℕ}
    {resume : Fin (m + 1) → A.State} (h : A.step s = .sample m resume) :
    orgK I A sk pk (n + 1) s T =
      (AW.query (Sum.inl m) : OracleComp AW _) >>= fun a =>
        orgK I A sk pk n (resume a) T := by
  simp only [orgK, Submission.interact, h]
  rw [relabelW_bind]
  rfl
lemma orgK_step {n : ℕ} {s s' : A.State} {T : Transcript (submission I).sizes} (h : A.step s = .step s') :
    orgK I A sk pk (n + 1) s T = orgK I A sk pk n s' T := by
  simp only [orgK, Submission.interact, h]
lemma orgK_sign_ge {n : ℕ} {s : A.State} {T : Transcript (submission I).sizes}
    {req : SigningRequest (submission I).sizes}
    {resume : Option (Bytes (submission I).sizes.signature) → A.State} (h : A.step s = .sign req resume)
    (hk : ¬ T.signingRequests < LIFETIME) :
    orgK I A sk pk (n + 1) s T = pure ⟨false, T.hashCalls⟩ := by
  simp only [orgK, Submission.interact, h, hk, if_false]
  rfl
lemma orgK_sign_lt (F : QFacts) (P : Pending I) {n : ℕ} {s : A.State} {T : Transcript (submission I).sizes}
    {req : SigningRequest (submission I).sizes}
    {resume : Option (Bytes (submission I).sizes.signature) → A.State} (h : A.step s = .sign req resume)
    (hk : T.signingRequests < LIFETIME) :
    orgK I A sk pk (n + 1) s T =
      (liftM (SigGolfCandidate.Bridge.countCalls (hrealize sk (sign (cacheDec req.cache) req.message))) :
          OracleComp AW _) >>= fun p =>
        orgK I A sk pk n (resume (p.1.map sigBC))
          (recordVC T req.message (p.1.map sigBC) p.2) := by
  simp only [orgK, Submission.interact, h, hk, if_true, Submission.signingOracle, record_eq_recordVC]
  refine (relabelW_liftM_proj ((submission I).run .sign (sk, req.cache, req.message))
    (fun r => (r.value, r.hashCalls))
    (fun p => (submission I).interact A sk pk n (resume p.1) (recordVC T req.message p.1 p.2))
    _ (fun _ => rfl)).trans ?_
  rw [sign_eq P sk req.cache req.message]
  erw [relabel_map]
  rw [relabel_ofQ_countCalls _ (allQ_hrealize sk (F.good_sign _ _))]
  erw [liftM_map, bind_map_left]
  rfl
lemma relabel_verify (F : QFacts) (P : Pending I) (m : Message) (w : Bytes (submission I).sizes.witness)
    (fresh : Bool) (calls : ℕ) :
    relabel ofQ (((submission I).run .verify (m, pk, w)) >>= fun verify =>
        (pure (⟨verify.value.isSome && fresh, calls + verify.hashCalls⟩ : AttackResult) :
          OracleComp HashSpec AttackResult)) =
      (fun p => (⟨p.1 && fresh, calls + p.2⟩ : AttackResult)) <$>
        SigGolfCandidate.Bridge.countCalls (hrealize 0 (verifyP m pk w)) := by
  have e : (((submission I).run .verify (m, pk, w)) >>= fun verify =>
        (pure (⟨verify.value.isSome && fresh, calls + verify.hashCalls⟩ : AttackResult) :
          OracleComp HashSpec AttackResult)) =
      (fun p => (⟨p.1.isSome && fresh, calls + p.2⟩ : AttackResult)) <$>
        ((fun r => (r.value, r.hashCalls)) <$> (submission I).run .verify (m, pk, w)) := by
    rw [Functor.map_map, map_eq_bind_pure_comp]
    rfl
  rw [e, verify_eq P m pk w]
  erw [Functor.map_map, relabel_map]
  erw [relabel_ofQ_countCalls _ (allQ_hrealize 0 (F.good_verifyP m pk w))]
  refine congrArg (· <$> _) ?_
  funext a
  rcases a with ⟨b, c⟩
  cases b <;> rfl
lemma orgK_submit_witness (F : QFacts) (P : Pending I) {n : ℕ} {s : A.State}
    {T : Transcript (submission I).sizes} {m : Message} {w : Bytes (submission I).sizes.witness}
    (h : A.step s = .submit (.witness m w)) :
    orgK I A sk pk (n + 1) s T =
      (liftM ((fun p => (⟨p.1 && T.freshMessage m, T.hashCalls + p.2⟩ : AttackResult)) <$>
        SigGolfCandidate.Bridge.countCalls (hrealize 0 (verifyP m pk w))) : OracleComp AW _) := by
  simp only [orgK, Submission.interact, h, relabelW_liftM_hash]
  rw [← relabel_verify F P m w]
  rfl
lemma orgK_submit_signature (F : QFacts) (P : Pending I) {n : ℕ} {s : A.State}
    {T : Transcript (submission I).sizes} {m : Message} {σ : Bytes (submission I).sizes.signature}
    (h : A.step s = .submit (.signature m σ)) :
    orgK I A sk pk (n + 1) s T =
      (liftM (SigGolfCandidate.Bridge.countCalls (hrealize 0 (expandB m pk (sigDecC σ)))) : OracleComp AW _) >>=
        fun p =>
        match p.1 with
        | none => pure ⟨false, T.hashCalls + p.2⟩
        | some w =>
          (liftM ((fun q => (⟨q.1 && T.freshSignature m σ, T.hashCalls + p.2 + q.2⟩ :
              AttackResult)) <$> SigGolfCandidate.Bridge.countCalls (hrealize 0 (verifyP m pk w))) :
            OracleComp AW _) := by
  simp only [orgK, Submission.interact, h, relabelW_liftM_hash, Submission.checkForgery]
  have hE : relabel ofQ ((fun r => (r.value, r.hashCalls)) <$>
      (submission I).run .expand (m, pk, σ)) =
        SigGolfCandidate.Bridge.countCalls (hrealize 0 (expandB m pk (sigDecC σ))) := by
    erw [expand_eq P m pk σ]
    exact relabel_ofQ_countCalls _ (allQ_hrealize 0 (F.good_expandB _ _ _))
  refine (congrArg (fun X => (liftM (relabel ofQ X) : OracleComp AW AttackResult))
    (bind_eq_of_proj ((submission I).run .expand (m, pk, σ)) (fun r => (r.value, r.hashCalls))
      (fun (p : Option (Output (submission I).sizes .expand) × ℕ) =>
          (match p.1 with
          | none => pure ⟨false, T.hashCalls + p.2⟩
          | some witness => (do
              let verify ← (submission I).run .verify (m, pk, witness)
              pure ⟨verify.value.isSome && T.freshSignature m σ,
                T.hashCalls + p.2 + verify.hashCalls⟩) : OracleComp HashSpec AttackResult))
      _ (fun r => by rcases r with ⟨v, f, c, h, hc⟩; cases v <;> rfl))).trans ?_
  refine (congrArg liftM (relabel_bind ofQ _ _)).trans ?_
  refine (liftM_bind _ _).trans ?_
  rw [hE]
  refine bind_congr fun p => ?_
  rcases p with ⟨_ | w, c⟩
  · rfl
  · exact congrArg _ (relabel_verify F P m w _ _)
variable (I A)
noncomputable def orgGame (rounds : ℕ) : OracleComp AW AttackResult := do
  let sk ← (liftM sampleSecretKey : OracleComp AW _)
  let p ← (liftM (SigGolfCandidate.Bridge.countCalls (hrealize sk keygen)) : OracleComp AW _)
  orgK I A sk (p.1.1 : PublicKey) rounds (A.initial (p.1.1 : PublicKey) (cacheB p.1.2)) { hashCalls := p.2 }
set_option maxRecDepth 100000 in
theorem securityExperiment_eq (F : QFacts) (P : Pending I) (rounds : ℕ) :
    (submission I).securityExperiment A rounds =
      (simulateQ (roImpl (List UInt8) (BitVec 256)) (orgGame I A rounds)).run' ∅ := by
  unfold Submission.securityExperiment withRandomness
  refine (run'_relabelW (R := BitVec 256) ofQ ofQ_injective _ ∅ ∅ (fun _ => rfl)).trans ?_
  refine congrArg (fun P => (simulateQ (roImpl (List UInt8) (BitVec 256)) P).run' ∅) ?_
  unfold orgGame
  rw [relabelW_bind, relabelW_liftM_unif]
  refine bind_congr fun sk => ?_
  refine (relabelW_liftM_proj ((submission I).run .keygen sk) (fun r => (r.value, r.hashCalls))
    (fun (p : Option (PublicKey × Bytes (submission I).sizes.cache) × ℕ) =>
      (match p.1 with
      | some (pk, cache) => (submission I).interact A sk pk rounds (A.initial pk cache) { hashCalls := p.2 }
      | none => pure ⟨false, p.2⟩ : OracleComp World AttackResult)) _ ?hK).trans ?_
  case hK =>
    intro r
    rcases r with ⟨v, f, c, h, hc⟩
    rcases v with _ | ⟨pk, cache⟩ <;> rfl
  rw [keygen_eq P sk]
  erw [relabel_map]
  rw [relabel_ofQ_countCalls _ (allQ_hrealize sk F.good_keygen)]
  refine (liftM_map_bind _ _ _).trans ?_
  refine bind_congr fun p => ?_
  rfl
end
end ClaudeWCT.W9.T3M.Final
end
section
open OracleSpec OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Bridge
namespace ClaudeWCT.W9.T3M.Final
open SigGolfCandidate.T3 (M Spec keygen Cache Digest realize)
open SigGolfCandidate.T3.Security (Request forwardWorld)
open ClaudeWCT.W9.T3.Security (Requests signingOracle)
open ClaudeWCT.WCT9 (Signature)
open ClaudeWCT.WCT9.Rev3 (sign)
open SphincsSecurity (OracleWorld romImpl sampleMasterSeed)
open SigGolfCandidate.T3M (cacheB cacheDec toQ ofQ)
open SigGolfCandidate.T3M.Final (AW AHash hrealize realize_eq_liftM)
open ClaudeWCT.W9.T3M (Images submission)
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits ClaudeWCT.W9.T3M.submission
  SigGolfCandidate.Legacy.Output SigGolfCandidate.Legacy.Input
attribute [local instance] instDecidableEqSignature_securityP
abbrev SSpec := OracleWorld + Requests
variable (I : Images) (A : Adversary (submission I).sizes)
def advLoop : ℕ → A.State → ℕ → OracleComp SSpec (Option ForgeryP)
  | 0, _, _ => pure none
  | n + 1, s, k =>
    match A.step s with
    | .submit (.witness m w) => pure (some (.witness m w))
    | .submit (.signature m σ) => pure (some (.signature m (sigDecC σ)))
    | .hash y resume => do
        let a ← (liftM (SSpec.query (Sum.inl (Sum.inr (ofQ y)))) : OracleComp SSpec (BitVec 256))
        advLoop n (resume a) k
    | .sign req resume =>
        if k < LIFETIME then do
          let r ← (liftM (SSpec.query (Sum.inr ⟨req.message, cacheDec req.cache⟩)) :
            OracleComp SSpec (Option Signature))
          advLoop n (resume (r.map sigBC)) (k + 1)
        else pure none
    | .sample m resume => do
        let u ← (liftM (SSpec.query (Sum.inl (Sum.inl m))) : OracleComp SSpec (Fin (m + 1)))
        advLoop n (resume u) k
    | .step next => advLoop n next k
def reductionP (rounds : ℕ) : AdversaryP :=
  fun pk cache => advLoop I A rounds (A.initial (pk : PublicKey) (cacheB cache)) 0
noncomputable def srcImpl : QueryImpl SSpec (WriterT (QueryLog Requests) M) :=
  (fun input => liftM (forwardWorld input) : QueryImpl OracleWorld (WriterT (QueryLog Requests) M)) +
    signingOracle
noncomputable def runA {α : Type} (X : OracleComp SSpec α) : M (α × QueryLog Requests) :=
  (simulateQ srcImpl X).run
noncomputable def srcRest (pk : Digest) (X : OracleComp SSpec (Option ForgeryP)) (lg : QueryLog Requests) :
    M Bool := do
  let (forgery, log) ← runA X
  let some forgery := forgery | return false
  let verified ← checkForgeryP pk (lg ++ log) forgery
  pure (decide ((lg ++ log).length ≤ 2^32) && verified)
theorem gameP_eq (adversary : AdversaryP) :
    gameP adversary = keygen >>= fun kp => srcRest kp.1 (adversary kp.1 kp.2) [] := by
  unfold gameP srcRest runA srcImpl
  rfl
noncomputable def absK (secret : SecretKey) (pk : Digest) (n : ℕ) (s : A.State) (k : ℕ)
    (lg : QueryLog Requests) (c : ℕ) : OracleComp AW (Bool × ℕ) :=
  countFrom costW (realize secret (srcRest pk (advLoop I A n s k) lg)) c
theorem runA_pure {α : Type} (x : α) : runA (pure x : OracleComp SSpec α) = pure (x, []) := rfl
theorem runA_inl_bind {α : Type} (t : OracleWorld.Domain) (f : OracleWorld.Range t → OracleComp SSpec α) :
    runA ((liftM (SSpec.query (Sum.inl t)) : OracleComp SSpec _) >>= f) =
      (forwardWorld t : M _) >>= fun a => runA (f a) := by
  simp only [runA, srcImpl, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
  have e : (((fun input => liftM (forwardWorld input) :
      QueryImpl OracleWorld (WriterT (QueryLog Requests) M)) + signingOracle) (Sum.inl t)).run =
      (fun a => (a, [])) <$> (forwardWorld t : M _) := rfl
  rw [e, bind_map_left]
  simp
theorem runA_inr_bind {α : Type} (req : Request) (f : Option Signature → OracleComp SSpec α) :
    runA ((liftM (SSpec.query (Sum.inr req)) : OracleComp SSpec _) >>= f) =
      (sign req.cache req.message : M _) >>= fun u =>
        (fun p => (p.1, [⟨req, u⟩] ++ p.2)) <$> runA (f u) := by
  simp [runA, srcImpl, signingOracle, WriterT.run_bind]
theorem srcRest_inl_bind (pk : Digest) (t : OracleWorld.Domain)
    (f : OracleWorld.Range t → OracleComp SSpec (Option ForgeryP)) (lg : QueryLog Requests) :
    srcRest pk ((liftM (SSpec.query (Sum.inl t)) : OracleComp SSpec _) >>= f) lg =
      (forwardWorld t : M _) >>= fun a => srcRest pk (f a) lg := by
  unfold srcRest
  rw [runA_inl_bind, bind_assoc]
theorem srcRest_inr_bind (pk : Digest) (req : Request)
    (f : Option Signature → OracleComp SSpec (Option ForgeryP)) (lg : QueryLog Requests) :
    srcRest pk ((liftM (SSpec.query (Sum.inr req)) : OracleComp SSpec _) >>= f) lg =
      (sign req.cache req.message : M _) >>= fun u => srcRest pk (f u) (lg ++ [⟨req, u⟩]) := by
  unfold srcRest
  rw [runA_inr_bind, bind_assoc]
  refine bind_congr fun u => ?_
  rw [bind_map_left]
  simp only [List.append_assoc]
theorem srcRest_none (pk : Digest) (lg : QueryLog Requests) :
    srcRest pk (pure none) lg = pure false := rfl
theorem srcRest_some (pk : Digest) (f : ForgeryP) (lg : QueryLog Requests) :
    srcRest pk (pure (some f)) lg =
      checkForgeryP pk lg f >>= fun v => pure (decide (lg.length ≤ 2^32) && v) := by
  unfold srcRest
  rw [runA_pure, pure_bind]
  simp only [List.append_nil]
noncomputable def freshW (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message) : Bool := by
  classical
  exact decide (¬∃ entry ∈ log, entry.1.message = m ∧ entry.2.isSome = true)
noncomputable def freshS (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message) (σ : Signature) : Bool := by
  classical
  exact decide (¬∃ entry ∈ log, entry.1.message = m ∧ entry.2.map ClaudeWCT.WCT9.proj = some (ClaudeWCT.WCT9.proj σ))
theorem freshW_iff (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message) :
    freshW log m = true ↔ ¬∃ entry ∈ log, entry.1.message = m ∧ entry.2.isSome = true := by
  classical
  unfold freshW; exact decide_eq_true_iff
theorem freshS_iff (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message) (σ : Signature) :
    freshS log m σ = true ↔
      ¬∃ entry ∈ log, entry.1.message = m ∧ entry.2.map ClaudeWCT.WCT9.proj = some (ClaudeWCT.WCT9.proj σ) := by
  classical
  unfold freshS; exact decide_eq_true_iff
theorem checkForgeryP_witness (pk : Digest) (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message)
    (wb : WBytes) :
    checkForgeryP pk log (.witness m wb) = verifyP m pk wb >>= fun v => pure (freshW log m && v) := rfl
theorem checkForgeryP_signature (pk : Digest) (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message)
    (σ : Signature) :
    checkForgeryP pk log (.signature m σ) = (do
      let wb ← expandB m pk σ
      let some wb := wb | return false
      let verified ← verifyP m pk wb
      pure (freshS log m σ && verified)) := rfl
variable {I A}
set_option maxRecDepth 100000 in
theorem src_top (F : QFacts) (secret : SecretKey) (rounds : ℕ) :
    countFrom costW (realize secret (gameP (reductionP I A rounds))) 0 =
      (liftM (countFrom (fun _ => 1) (hrealize secret keygen) 0) : OracleComp AW _) >>= fun p =>
        absK I A secret p.1.1 rounds (A.initial (p.1.1 : PublicKey) (cacheB p.1.2)) 0 [] p.2 := by
  rw [gameP_eq, SigGolfCandidate.T3.Cost.realize_bind, realize_eq_liftM secret F.hashOnly_keygen, countFrom_bind,
    countFrom_liftM_hash _ (fun _ => rfl)]
  rfl
theorem absK_zero (secret : SecretKey) (pk : Digest) (s : A.State) (k : ℕ) (lg : QueryLog Requests) (c : ℕ) :
    absK I A secret pk 0 s k lg c = pure (false, c) := rfl
variable {secret : SecretKey} {pk : Digest}
theorem absK_hash {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ} {y : Query}
    {resume : BitVec 256 → A.State} (h : A.step s = .hash y resume) :
    absK I A secret pk (n + 1) s k lg c =
      (AW.query (Sum.inr (ofQ y)) : OracleComp AW _) >>= fun a =>
        absK I A secret pk n (resume a) k lg (c + 1) := by
  unfold absK
  simp only [advLoop, h]
  rw [srcRest_inl_bind, realize_forward_bind, countFrom_query_bind]
  rfl
theorem absK_sample {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ} {m : ℕ}
    {resume : Fin (m + 1) → A.State} (h : A.step s = .sample m resume) :
    absK I A secret pk (n + 1) s k lg c =
      (AW.query (Sum.inl m) : OracleComp AW _) >>= fun a =>
        absK I A secret pk n (resume a) k lg c := by
  unfold absK
  simp only [advLoop, h]
  rw [srcRest_inl_bind, realize_forward_bind, countFrom_query_bind]
  rfl
theorem absK_step {n : ℕ} {s s' : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    (h : A.step s = .step s') :
    absK I A secret pk (n + 1) s k lg c = absK I A secret pk n s' k lg c := by
  unfold absK
  simp only [advLoop, h]
theorem absK_sign_ge {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    {req : SigningRequest (submission I).sizes}
    {resume : Option (Bytes (submission I).sizes.signature) → A.State}
    (h : A.step s = .sign req resume) (hk : ¬ k < LIFETIME) :
    absK I A secret pk (n + 1) s k lg c = pure (false, c) := by
  unfold absK
  simp only [advLoop, h, hk, if_false]
  rfl
theorem absK_sign_lt (F : QFacts) {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    {req : SigningRequest (submission I).sizes}
    {resume : Option (Bytes (submission I).sizes.signature) → A.State}
    (h : A.step s = .sign req resume) (hk : k < LIFETIME) :
    absK I A secret pk (n + 1) s k lg c =
      (liftM (countFrom (fun _ => 1) (hrealize secret (sign (cacheDec req.cache) req.message)) c) :
          OracleComp AW _) >>= fun p =>
        absK I A secret pk n (resume (p.1.map sigBC)) (k + 1)
          (lg ++ [⟨⟨req.message, cacheDec req.cache⟩, p.1⟩]) p.2 := by
  unfold absK
  simp only [advLoop, h, hk, if_true]
  rw [srcRest_inr_bind, SigGolfCandidate.T3.Cost.realize_bind, realize_eq_liftM secret (F.hashOnly_sign _ _),
    countFrom_bind, countFrom_liftM_hash _ (fun _ => rfl)]
theorem absK_submit_witness (F : QFacts) {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    {m : Message} {w : Bytes (submission I).sizes.witness} (h : A.step s = .submit (.witness m w)) :
    absK I A secret pk (n + 1) s k lg c =
      (fun p => (decide (lg.length ≤ 2^32) && (freshW lg m && p.1), p.2)) <$>
        (liftM (countFrom (fun _ => 1) (hrealize secret (verifyP m pk w)) c) : OracleComp AW _) := by
  unfold absK
  simp only [advLoop, h]
  rw [srcRest_some, checkForgeryP_witness, bind_assoc]
  simp only [pure_bind]
  rw [SigGolfCandidate.T3.Cost.realize_bind, realize_eq_liftM secret (F.hashOnly_verifyP _ _ _), countFrom_bind,
    countFrom_liftM_hash _ (fun _ => rfl), map_eq_bind_pure_comp]
  rfl
theorem absK_submit_signature (F : QFacts) {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    {m : Message} {σ : Bytes (submission I).sizes.signature} (h : A.step s = .submit (.signature m σ)) :
    absK I A secret pk (n + 1) s k lg c =
      (liftM (countFrom (fun _ => 1) (hrealize secret (expandB m pk (sigDecC σ))) c) : OracleComp AW _) >>=
        fun p =>
          match p.1 with
          | none => pure (decide (lg.length ≤ 2^32) && false, p.2)
          | some wb => (fun q => (decide (lg.length ≤ 2^32) && (freshS lg m (sigDecC σ) && q.1), q.2)) <$>
              (liftM (countFrom (fun _ => 1) (hrealize secret (verifyP m pk wb)) p.2) : OracleComp AW _) := by
  unfold absK
  simp only [advLoop, h]
  rw [srcRest_some, checkForgeryP_signature, bind_assoc, SigGolfCandidate.T3.Cost.realize_bind,
    realize_eq_liftM secret (F.hashOnly_expandB _ _ _), countFrom_bind, countFrom_liftM_hash _ (fun _ => rfl)]
  refine bind_congr fun p => ?_
  rcases p with ⟨_ | wb, e⟩
  · rfl
  · simp only [bind_assoc, pure_bind]
    rw [SigGolfCandidate.T3.Cost.realize_bind, realize_eq_liftM secret (F.hashOnly_verifyP _ _ _), countFrom_bind,
      countFrom_liftM_hash _ (fun _ => rfl), map_eq_bind_pure_comp]
    rfl
end ClaudeWCT.W9.T3M.Final
end

section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
section
namespace ClaudeWCT.W9.T3M.Final.Paired
open SigGolfCandidate.Legacy OracleComp OracleSpec SigGolfCandidate.Bridge
open SigGolfCandidate.T3 (M Spec keygen Cache Digest privateInput realize)
open SigGolfCandidate.Research.SharedForest (Signature)
open SigGolfCandidate.Research.SharedForest (sign)
open SigGolfCandidate.T3M (mrealize countBoth cacheB cacheDec isHash isPublic toQ)
open SigGolfCandidate.T3M.Final (hrealize mrealize_eq_relabel hrealize_map)
open ClaudeWCT.W9.T3M (Images)
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits
structure QueryFactsData
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop) : Prop where
  hashOnly_keygen : p0
  hashOnly_sign : p1
  hashOnly_expandB : p2
  hashOnly_verifyP : p3
  public_expandB : p4
  public_verifyP : p5
  good_keygen : p6
  good_sign : p7
  good_expandB : p8
  good_verifyP : p9
abbrev QFacts : Prop :=
  QueryFactsData
    (AllQueriesSatisfy keygen isHash)
    (∀ (c : Cache) (m : SigGolfCandidate.T3.Message), AllQueriesSatisfy (sign c m) isHash)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (σ : Signature),
      AllQueriesSatisfy (expandB m pk σ) isHash)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (w : WBytes),
      AllQueriesSatisfy (verifyP m pk w) isHash)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (σ : Signature),
      AllQueriesSatisfy (expandB m pk σ) isPublic)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (w : WBytes),
      AllQueriesSatisfy (verifyP m pk w) isPublic)
    (AllQueriesSatisfy keygen SigGolfCandidate.T3.Cost.GoodQuery)
    (∀ (c : Cache) (m : SigGolfCandidate.T3.Message),
      AllQueriesSatisfy (sign c m) SigGolfCandidate.T3.Cost.GoodQuery)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (σ : Signature),
      AllQueriesSatisfy (expandB m pk σ) SigGolfCandidate.T3.Cost.GoodQuery)
    (∀ (m : SigGolfCandidate.T3.Message) (pk : Digest) (w : WBytes),
      AllQueriesSatisfy (verifyP m pk w) SigGolfCandidate.T3.Cost.GoodQuery)

theorem qFacts (F : SourceQueries) : QFacts := by
  refine ⟨SigGolfCandidate.T3.SourceReplay.hashOnly_keygen, ?_, F.hashOnly_expandB,
    F.hashOnly_verifyP, F.public_expandB, F.public_verifyP,
    SigGolfCandidate.T3M.goodQ_keygen, F.good_sign, ?_, F.good_verifyP⟩
  · intro cache message
    unfold SigGolfCandidate.Research.SharedForest.sign
    apply SigGolfCandidate.T3.SourceReplay.hashOnly_bind
      (SigGolfCandidate.T3.SourceReplay.hashOnly_privateMac _)
    intro tag
    split
    · exact SigGolfCandidate.T3.SourceReplay.hashOnly_pure _
    · exact ClaudeWCT.W9.T3.Security.Wots.PairedReference.Ref.shared_signPayload_hashOnly cache message
  · intro message pk sig
    exact SigGolfCandidate.T3M.allQ_map _ (F.good_expandN message pk sig)

section eqs
variable {I : Images}
set_option maxRecDepth 100000 in
theorem keygen_eq (P : Pending I) (sk : SecretKey) :
    (fun r => (r.value, r.hashCalls)) <$> (submission I).run .keygen sk =
      (fun p => (some ((p.1.1 : PublicKey), cacheB p.1.2), p.2)) <$>
        SigGolfCandidate.Bridge.countCalls (relabel toQ (hrealize sk keygen)) := by
  have h := calls_of_counts (F := fun p : Digest × Cache => some ((p.1 : PublicKey), cacheB p.2))
    (P.keygen_run_counts sk)
  rw [mrealize_eq_relabel] at h
  exact h
set_option maxRecDepth 100000 in
theorem sign_eq (P : Pending I) (sk : SecretKey) (cache : Bytes 131072) (m : Message) :
    (fun r => (r.value, r.hashCalls)) <$> (submission I).run .sign (sk, cache, m) =
      (fun p => (p.1.map sigBC, p.2)) <$>
        SigGolfCandidate.Bridge.countCalls (relabel toQ (hrealize sk (sign (cacheDec cache) m))) := by
  have h := calls_of_counts (F := Option.map sigBC) (P.sign_refines sk cache m)
  rw [mrealize_eq_relabel] at h
  exact h
set_option maxRecDepth 100000 in
theorem expand_eq (P : Pending I) (m : Message) (pk : PublicKey) (s : Bytes 5186) :
    (fun r => (r.value, r.hashCalls)) <$> (submission I).run .expand (m, pk, s) =
      SigGolfCandidate.Bridge.countCalls (relabel toQ (hrealize 0 (expandB m pk (sigDecC s)))) := by
  have h := calls_of_counts
    (F := Option.map (fun x : SigGolfCandidate.T3.HashOutput × SigGolfCandidate.Research.SharedForest.Witness => ClaudeWCT.W9.T3M.Paired.witEncF16 x.1 x.2))
    (P.expand_refines m pk s)
  rw [mrealize_eq_relabel] at h
  refine h.trans ?_
  rw [expandB, ClaudeWCT.W9.T3M.Paired.expandB, hrealize_map, relabel_map]
  unfold SigGolfCandidate.Bridge.countCalls
  rw [countFrom_map]
set_option maxRecDepth 100000 in
theorem verify_eq (P : Pending I) (m : Message) (pk : PublicKey) (w : Bytes 21756) :
    (fun r => (r.value, r.hashCalls)) <$> (submission I).run .verify (m, pk, w) =
      (fun p => (if p.1 then some () else none, p.2)) <$>
        SigGolfCandidate.Bridge.countCalls (relabel toQ (hrealize 0 (verifyP m pk w))) := by
  rw [P.verify_refines m pk w, SigGolfCandidate.T3M.Final.countCalls_eq, mrealize_eq_relabel]
end eqs
end ClaudeWCT.W9.T3M.Final.Paired
end
section
open OracleSpec OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Bridge
namespace ClaudeWCT.W9.T3M.Final.Paired
open SigGolfCandidate.T3 (keygen Cache Digest)
open SigGolfCandidate.Research.SharedForest (Signature)
open SigGolfCandidate.Research.SharedForest (sign)
open SigGolfCandidate.T3M (cacheB cacheDec toQ ofQ)
open SigGolfCandidate.T3M.Final (AW AHash hrealize allQ_hrealize)
open ClaudeWCT.W9.T3M (Images)
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits
section
variable (I : Images) (A : Adversary (submission I).sizes) (sk : SecretKey) (pk : PublicKey)
def orgK (n : ℕ) (s : A.State) (T : Transcript (submission I).sizes) : OracleComp AW AttackResult :=
  relabelW ofQ ((submission I).interact A sk pk n s T)
variable {I A sk pk}
lemma orgK_zero (s : A.State) (T : Transcript (submission I).sizes) :
    orgK I A sk pk 0 s T = pure ⟨false, T.hashCalls⟩ := rfl
lemma orgK_hash {n : ℕ} {s : A.State} {T : Transcript (submission I).sizes} {y : Query}
    {resume : BitVec 256 → A.State} (h : A.step s = .hash y resume) :
    orgK I A sk pk (n + 1) s T =
      (AW.query (Sum.inr (ofQ y)) : OracleComp AW _) >>= fun a =>
        orgK I A sk pk n (resume a) { T with hashCalls := T.hashCalls + 1 } := by
  simp only [orgK, Submission.interact, h]
  rw [relabelW_bind]
  rfl
lemma orgK_sample {n : ℕ} {s : A.State} {T : Transcript (submission I).sizes} {m : ℕ}
    {resume : Fin (m + 1) → A.State} (h : A.step s = .sample m resume) :
    orgK I A sk pk (n + 1) s T =
      (AW.query (Sum.inl m) : OracleComp AW _) >>= fun a =>
        orgK I A sk pk n (resume a) T := by
  simp only [orgK, Submission.interact, h]
  rw [relabelW_bind]
  rfl
lemma orgK_step {n : ℕ} {s s' : A.State} {T : Transcript (submission I).sizes} (h : A.step s = .step s') :
    orgK I A sk pk (n + 1) s T = orgK I A sk pk n s' T := by
  simp only [orgK, Submission.interact, h]
lemma orgK_sign_ge {n : ℕ} {s : A.State} {T : Transcript (submission I).sizes}
    {req : SigningRequest (submission I).sizes}
    {resume : Option (Bytes (submission I).sizes.signature) → A.State} (h : A.step s = .sign req resume)
    (hk : ¬ T.signingRequests < LIFETIME) :
    orgK I A sk pk (n + 1) s T = pure ⟨false, T.hashCalls⟩ := by
  simp only [orgK, Submission.interact, h, hk, if_false]
  rfl
lemma orgK_sign_lt (F : QFacts) (P : Pending I) {n : ℕ} {s : A.State} {T : Transcript (submission I).sizes}
    {req : SigningRequest (submission I).sizes}
    {resume : Option (Bytes (submission I).sizes.signature) → A.State} (h : A.step s = .sign req resume)
    (hk : T.signingRequests < LIFETIME) :
    orgK I A sk pk (n + 1) s T =
      (liftM (SigGolfCandidate.Bridge.countCalls (hrealize sk (sign (cacheDec req.cache) req.message))) :
          OracleComp AW _) >>= fun p =>
        orgK I A sk pk n (resume (p.1.map sigBC))
          (recordVC T req.message (p.1.map sigBC) p.2) := by
  simp only [orgK, Submission.interact, h, hk, if_true, Submission.signingOracle, record_eq_recordVC]
  refine (relabelW_liftM_proj ((submission I).run .sign (sk, req.cache, req.message))
    (fun r => (r.value, r.hashCalls))
    (fun p => (submission I).interact A sk pk n (resume p.1) (recordVC T req.message p.1 p.2))
    _ (fun _ => rfl)).trans ?_
  rw [sign_eq P sk req.cache req.message]
  erw [relabel_map]
  rw [relabel_ofQ_countCalls _ (allQ_hrealize sk (F.good_sign _ _))]
  erw [liftM_map, bind_map_left]
lemma relabel_verify (F : QFacts) (P : Pending I) (m : Message) (w : Bytes (submission I).sizes.witness)
    (fresh : Bool) (calls : ℕ) :
    relabel ofQ (((submission I).run .verify (m, pk, w)) >>= fun verify =>
        (pure (⟨verify.value.isSome && fresh, calls + verify.hashCalls⟩ : AttackResult) :
          OracleComp HashSpec AttackResult)) =
      (fun p => (⟨p.1 && fresh, calls + p.2⟩ : AttackResult)) <$>
        SigGolfCandidate.Bridge.countCalls (hrealize 0 (verifyP m pk w)) := by
  have e : (((submission I).run .verify (m, pk, w)) >>= fun verify =>
        (pure (⟨verify.value.isSome && fresh, calls + verify.hashCalls⟩ : AttackResult) :
          OracleComp HashSpec AttackResult)) =
      (fun p => (⟨p.1.isSome && fresh, calls + p.2⟩ : AttackResult)) <$>
        ((fun r => (r.value, r.hashCalls)) <$> (submission I).run .verify (m, pk, w)) := by
    rw [Functor.map_map, map_eq_bind_pure_comp]
    rfl
  rw [e, verify_eq P m pk w]
  erw [Functor.map_map, relabel_map]
  erw [relabel_ofQ_countCalls _ (allQ_hrealize 0 (F.good_verifyP m pk w))]
  refine congrArg (· <$> _) ?_
  funext a
  rcases a with ⟨b, c⟩
  cases b <;> rfl
lemma orgK_submit_witness (F : QFacts) (P : Pending I) {n : ℕ} {s : A.State}
    {T : Transcript (submission I).sizes} {m : Message} {w : Bytes (submission I).sizes.witness}
    (h : A.step s = .submit (.witness m w)) :
    orgK I A sk pk (n + 1) s T =
      (liftM ((fun p => (⟨p.1 && T.freshMessage m, T.hashCalls + p.2⟩ : AttackResult)) <$>
        SigGolfCandidate.Bridge.countCalls (hrealize 0 (verifyP m pk w))) : OracleComp AW _) := by
  simp only [orgK, Submission.interact, h, relabelW_liftM_hash]
  rw [← relabel_verify F P m w]
  rfl
lemma orgK_submit_signature (F : QFacts) (P : Pending I) {n : ℕ} {s : A.State}
    {T : Transcript (submission I).sizes} {m : Message} {σ : Bytes (submission I).sizes.signature}
    (h : A.step s = .submit (.signature m σ)) :
    orgK I A sk pk (n + 1) s T =
      (liftM (SigGolfCandidate.Bridge.countCalls (hrealize 0 (expandB m pk (sigDecC σ)))) : OracleComp AW _) >>=
        fun p =>
        match p.1 with
        | none => pure ⟨false, T.hashCalls + p.2⟩
        | some w =>
          (liftM ((fun q => (⟨q.1 && T.freshSignature m σ, T.hashCalls + p.2 + q.2⟩ :
              AttackResult)) <$> SigGolfCandidate.Bridge.countCalls (hrealize 0 (verifyP m pk w))) :
            OracleComp AW _) := by
  simp only [orgK, Submission.interact, h, relabelW_liftM_hash, Submission.checkForgery]
  have hE : relabel ofQ ((fun r => (r.value, r.hashCalls)) <$>
      (submission I).run .expand (m, pk, σ)) =
        SigGolfCandidate.Bridge.countCalls (hrealize 0 (expandB m pk (sigDecC σ))) := by
    erw [expand_eq P m pk σ]
    exact relabel_ofQ_countCalls _ (allQ_hrealize 0 (F.good_expandB _ _ _))
  refine (congrArg (fun X => (liftM (relabel ofQ X) : OracleComp AW AttackResult))
    (bind_eq_of_proj ((submission I).run .expand (m, pk, σ)) (fun r => (r.value, r.hashCalls))
      (fun (p : Option (Output (submission I).sizes .expand) × ℕ) =>
          (match p.1 with
          | none => pure ⟨false, T.hashCalls + p.2⟩
          | some witness => (do
              let verify ← (submission I).run .verify (m, pk, witness)
              pure ⟨verify.value.isSome && T.freshSignature m σ,
                T.hashCalls + p.2 + verify.hashCalls⟩) : OracleComp HashSpec AttackResult))
      _ (fun r => by rcases r with ⟨v, f, c, h, hc⟩; cases v <;> rfl))).trans ?_
  refine (congrArg liftM (relabel_bind ofQ _ _)).trans ?_
  refine (liftM_bind _ _).trans ?_
  rw [hE]
  refine bind_congr fun p => ?_
  rcases p with ⟨_ | w, c⟩
  · rfl
  · exact congrArg _ (relabel_verify F P m w _ _)
variable (I A)
noncomputable def orgGame (rounds : ℕ) : OracleComp AW AttackResult := do
  let sk ← (liftM sampleSecretKey : OracleComp AW _)
  let p ← (liftM (SigGolfCandidate.Bridge.countCalls (hrealize sk keygen)) : OracleComp AW _)
  orgK I A sk (p.1.1 : PublicKey) rounds (A.initial (p.1.1 : PublicKey) (cacheB p.1.2)) { hashCalls := p.2 }
set_option maxRecDepth 100000 in
theorem securityExperiment_eq (F : QFacts) (P : Pending I) (rounds : ℕ) :
    (submission I).securityExperiment A rounds =
      (simulateQ (roImpl (List UInt8) (BitVec 256)) (orgGame I A rounds)).run' ∅ := by
  unfold Submission.securityExperiment withRandomness
  refine (run'_relabelW (R := BitVec 256) ofQ ofQ_injective _ ∅ ∅ (fun _ => rfl)).trans ?_
  refine congrArg (fun P => (simulateQ (roImpl (List UInt8) (BitVec 256)) P).run' ∅) ?_
  unfold orgGame
  rw [relabelW_bind, relabelW_liftM_unif]
  refine bind_congr fun sk => ?_
  refine (relabelW_liftM_proj ((submission I).run .keygen sk) (fun r => (r.value, r.hashCalls))
    (fun (p : Option (PublicKey × Bytes (submission I).sizes.cache) × ℕ) =>
      (match p.1 with
      | some (pk, cache) => (submission I).interact A sk pk rounds (A.initial pk cache) { hashCalls := p.2 }
      | none => pure ⟨false, p.2⟩ : OracleComp World AttackResult)) _ ?hK).trans ?_
  case hK =>
    intro r
    rcases r with ⟨v, f, c, h, hc⟩
    rcases v with _ | ⟨pk, cache⟩ <;> rfl
  rw [keygen_eq P sk]
  erw [relabel_map]
  rw [relabel_ofQ_countCalls _ (allQ_hrealize sk F.good_keygen)]
  refine (liftM_map_bind _ _ _).trans ?_
  refine bind_congr fun p => ?_
  rfl
end
end ClaudeWCT.W9.T3M.Final.Paired
end
section
open OracleSpec OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Bridge
namespace ClaudeWCT.W9.T3M.Final.Paired
open SigGolfCandidate.T3 (M Spec keygen Cache Digest realize)
open SigGolfCandidate.T3.Security (Request forwardWorld)

open SigGolfCandidate.Research.SharedForest (Signature)
open SigGolfCandidate.Research.SharedForest (sign)
open SphincsSecurity (OracleWorld romImpl sampleMasterSeed)
open SigGolfCandidate.T3M (cacheB cacheDec toQ ofQ)
open SigGolfCandidate.T3M.Final (AW AHash hrealize realize_eq_liftM)
open ClaudeWCT.W9.T3M (Images)
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits ClaudeWCT.W9.T3M.Paired.submission
  SigGolfCandidate.Legacy.Output SigGolfCandidate.Legacy.Input
attribute [local instance] Classical.propDecidable
attribute [local irreducible] SigGolfCandidate.Research.SharedForest.sign

abbrev SSpec := OracleWorld + Requests
variable (I : Images) (A : Adversary (submission I).sizes)
def advLoop : ℕ → A.State → ℕ → OracleComp SSpec (Option ForgeryP)
  | 0, _, _ => pure none
  | n + 1, s, k =>
    match A.step s with
    | .submit (.witness m w) => pure (some (.witness m w))
    | .submit (.signature m σ) => pure (some (.signature m (sigDecC σ)))
    | .hash y resume => do
        let a ← (liftM (SSpec.query (Sum.inl (Sum.inr (ofQ y)))) : OracleComp SSpec (BitVec 256))
        advLoop n (resume a) k
    | .sign req resume =>
        if k < LIFETIME then do
          let r ← (liftM (SSpec.query (Sum.inr ⟨req.message, cacheDec req.cache⟩)) :
            OracleComp SSpec (Option Signature))
          advLoop n (resume (r.map sigBC)) (k + 1)
        else pure none
    | .sample m resume => do
        let u ← (liftM (SSpec.query (Sum.inl (Sum.inl m))) : OracleComp SSpec (Fin (m + 1)))
        advLoop n (resume u) k
    | .step next => advLoop n next k
def reductionP (rounds : ℕ) : AdversaryP :=
  fun pk cache => advLoop I A rounds (A.initial (pk : PublicKey) (cacheB cache)) 0
noncomputable def srcImpl : QueryImpl SSpec (WriterT (QueryLog Requests) M) :=
  (fun input => liftM (forwardWorld input) : QueryImpl OracleWorld (WriterT (QueryLog Requests) M)) +
    signingOracle
private noncomputable def runAWith (handler : QueryImpl Requests M) {α : Type}
    (X : OracleComp SSpec α) : M (α × QueryLog Requests) :=
  (simulateQ ((fun input => liftM (forwardWorld input) :
    QueryImpl OracleWorld (WriterT (QueryLog Requests) M)) +
    QueryImpl.withLogging handler) X).run
private theorem runAWith_inr (handler : QueryImpl Requests M) {α : Type}
    (req : Request) (f : Option Signature → OracleComp SSpec α) :
    runAWith handler ((SSpec.query (.inr req)) >>= f) =
      handler req >>= fun u => (fun p => (p.1,[⟨req,u⟩] ++ p.2)) <$> runAWith handler (f u) := by
  simp [runAWith, QueryImpl.withLogging, WriterT.run_bind]

noncomputable def runA {α : Type} (X : OracleComp SSpec α) : M (α × QueryLog Requests) :=
  runAWith (fun request => sign request.cache request.message) X
noncomputable def srcRest (pk : Digest) (X : OracleComp SSpec (Option ForgeryP)) (lg : QueryLog Requests) :
    M Bool := do
  let (forgery, log) ← runA X
  let some forgery := forgery | return false
  let verified ← checkForgeryP pk (lg ++ log) forgery
  pure (decide ((lg ++ log).length ≤ 2^32) && verified)
theorem gameP_eq (adversary : AdversaryP) :
    gameP adversary = keygen >>= fun kp => srcRest kp.1 (adversary kp.1 kp.2) [] := by
  unfold gameP srcRest runA runAWith
  rfl
noncomputable def absK (secret : SecretKey) (pk : Digest) (n : ℕ) (s : A.State) (k : ℕ)
    (lg : QueryLog Requests) (c : ℕ) : OracleComp AW (Bool × ℕ) :=
  countFrom costW (realize secret (srcRest pk (advLoop I A n s k) lg)) c
theorem runA_pure {α : Type} (x : α) : runA (pure x : OracleComp SSpec α) = pure (x, []) := rfl
theorem runA_inl_bind {α : Type} (t : OracleWorld.Domain) (f : OracleWorld.Range t → OracleComp SSpec α) :
    runA ((liftM (SSpec.query (Sum.inl t)) : OracleComp SSpec _) >>= f) =
      (forwardWorld t : M _) >>= fun a => runA (f a) := by
  simp only [runA, runAWith, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
  have e : (((fun input => liftM (forwardWorld input) :
      QueryImpl OracleWorld (WriterT (QueryLog Requests) M)) +
      (QueryImpl.withLogging (fun (request : Request) => sign request.cache request.message) :
        QueryImpl Requests (WriterT (QueryLog Requests) M))) (Sum.inl t)).run =
      (fun a => (a, [])) <$> (forwardWorld t : M _) := rfl
  rw [e, bind_map_left]
  simp
theorem runA_inr_bind {α : Type} (req : Request) (f : Option Signature → OracleComp SSpec α) :
    runA ((liftM (SSpec.query (Sum.inr req)) : OracleComp SSpec _) >>= f) =
      (sign req.cache req.message : M _) >>= fun u =>
        (fun p => (p.1, [⟨req, u⟩] ++ p.2)) <$> runA (f u) :=
  runAWith_inr (fun request => sign request.cache request.message) req f
theorem srcRest_inl_bind (pk : Digest) (t : OracleWorld.Domain)
    (f : OracleWorld.Range t → OracleComp SSpec (Option ForgeryP)) (lg : QueryLog Requests) :
    srcRest pk ((liftM (SSpec.query (Sum.inl t)) : OracleComp SSpec _) >>= f) lg =
      (forwardWorld t : M _) >>= fun a => srcRest pk (f a) lg := by
  unfold srcRest
  rw [runA_inl_bind, bind_assoc]
theorem srcRest_inr_bind (pk : Digest) (req : Request)
    (f : Option Signature → OracleComp SSpec (Option ForgeryP)) (lg : QueryLog Requests) :
    srcRest pk ((liftM (SSpec.query (Sum.inr req)) : OracleComp SSpec _) >>= f) lg =
      (sign req.cache req.message : M _) >>= fun u => srcRest pk (f u) (lg ++ [⟨req, u⟩]) := by
  unfold srcRest
  rw [runA_inr_bind, bind_assoc]
  refine bind_congr fun u => ?_
  rw [bind_map_left]
  simp only [List.append_assoc]
theorem srcRest_none (pk : Digest) (lg : QueryLog Requests) :
    srcRest pk (pure none) lg = pure false := rfl
theorem srcRest_some (pk : Digest) (f : ForgeryP) (lg : QueryLog Requests) :
    srcRest pk (pure (some f)) lg =
      checkForgeryP pk lg f >>= fun v => pure (decide (lg.length ≤ 2^32) && v) := by
  unfold srcRest
  rw [runA_pure, pure_bind]
  simp only [List.append_nil]
noncomputable def freshW (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message) : Bool := by
  classical
  exact decide (¬∃ entry ∈ log, entry.1.message = m ∧ entry.2.isSome = true)
noncomputable def freshS (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message) (σ : Signature) : Bool := by
  classical
  exact decide (¬∃ entry ∈ log, entry.1.message = m ∧ entry.2.map sigBC = some (sigBC σ))
theorem freshW_iff (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message) :
    freshW log m = true ↔ ¬∃ entry ∈ log, entry.1.message = m ∧ entry.2.isSome = true := by
  classical
  unfold freshW; exact decide_eq_true_iff
theorem freshS_iff (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message) (σ : Signature) :
    freshS log m σ = true ↔
      ¬∃ entry ∈ log, entry.1.message = m ∧ entry.2.map sigBC = some (sigBC σ) := by
  classical
  unfold freshS; exact decide_eq_true_iff
theorem checkForgeryP_witness (pk : Digest) (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message)
    (wb : WBytes) :
    checkForgeryP pk log (.witness m wb) = verifyP m pk wb >>= fun v => pure (freshW log m && v) := rfl
theorem checkForgeryP_signature (pk : Digest) (log : QueryLog Requests) (m : SigGolfCandidate.T3.Message)
    (σ : Signature) :
    checkForgeryP pk log (.signature m σ) = (do
      let wb ← expandB m pk σ
      let some wb := wb | return false
      let verified ← verifyP m pk wb
      pure (freshS log m σ && verified)) := rfl
variable {I A}
set_option maxRecDepth 100000 in
theorem src_top (F : QFacts) (secret : SecretKey) (rounds : ℕ) :
    countFrom costW (realize secret (gameP (reductionP I A rounds))) 0 =
      (liftM (countFrom (fun _ => 1) (hrealize secret keygen) 0) : OracleComp AW _) >>= fun p =>
        absK I A secret p.1.1 rounds (A.initial (p.1.1 : PublicKey) (cacheB p.1.2)) 0 [] p.2 := by
  rw [gameP_eq, SigGolfCandidate.T3.Cost.realize_bind, realize_eq_liftM secret F.hashOnly_keygen, countFrom_bind,
    countFrom_liftM_hash _ (fun _ => rfl)]
  rfl
theorem absK_zero (secret : SecretKey) (pk : Digest) (s : A.State) (k : ℕ) (lg : QueryLog Requests) (c : ℕ) :
    absK I A secret pk 0 s k lg c = pure (false, c) := rfl
variable {secret : SecretKey} {pk : Digest}
theorem absK_hash {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ} {y : Query}
    {resume : BitVec 256 → A.State} (h : A.step s = .hash y resume) :
    absK I A secret pk (n + 1) s k lg c =
      (AW.query (Sum.inr (ofQ y)) : OracleComp AW _) >>= fun a =>
        absK I A secret pk n (resume a) k lg (c + 1) := by
  unfold absK
  simp only [advLoop, h]
  rw [srcRest_inl_bind, realize_forward_bind, countFrom_query_bind]
  rfl
theorem absK_sample {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ} {m : ℕ}
    {resume : Fin (m + 1) → A.State} (h : A.step s = .sample m resume) :
    absK I A secret pk (n + 1) s k lg c =
      (AW.query (Sum.inl m) : OracleComp AW _) >>= fun a =>
        absK I A secret pk n (resume a) k lg c := by
  unfold absK
  simp only [advLoop, h]
  rw [srcRest_inl_bind, realize_forward_bind, countFrom_query_bind]
  rfl
theorem absK_step {n : ℕ} {s s' : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    (h : A.step s = .step s') :
    absK I A secret pk (n + 1) s k lg c = absK I A secret pk n s' k lg c := by
  unfold absK
  simp only [advLoop, h]
theorem absK_sign_ge {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    {req : SigningRequest (submission I).sizes}
    {resume : Option (Bytes (submission I).sizes.signature) → A.State}
    (h : A.step s = .sign req resume) (hk : ¬ k < LIFETIME) :
    absK I A secret pk (n + 1) s k lg c = pure (false, c) := by
  unfold absK
  simp only [advLoop, h, hk, if_false]
  rfl
theorem absK_sign_lt (F : QFacts) {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    {req : SigningRequest (submission I).sizes}
    {resume : Option (Bytes (submission I).sizes.signature) → A.State}
    (h : A.step s = .sign req resume) (hk : k < LIFETIME) :
    absK I A secret pk (n + 1) s k lg c =
      (liftM (countFrom (fun _ => 1) (hrealize secret (sign (cacheDec req.cache) req.message)) c) :
          OracleComp AW _) >>= fun p =>
        absK I A secret pk n (resume (p.1.map sigBC)) (k + 1)
          (lg ++ [⟨⟨req.message, cacheDec req.cache⟩, p.1⟩]) p.2 := by
  unfold absK
  simp only [advLoop, h, hk, if_true]
  rw [srcRest_inr_bind, SigGolfCandidate.T3.Cost.realize_bind, realize_eq_liftM secret (F.hashOnly_sign _ _),
    countFrom_bind, countFrom_liftM_hash _ (fun _ => rfl)]
theorem absK_submit_witness (F : QFacts) {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    {m : Message} {w : Bytes (submission I).sizes.witness} (h : A.step s = .submit (.witness m w)) :
    absK I A secret pk (n + 1) s k lg c =
      (fun p => (decide (lg.length ≤ 2^32) && (freshW lg m && p.1), p.2)) <$>
        (liftM (countFrom (fun _ => 1) (hrealize secret (verifyP m pk w)) c) : OracleComp AW _) := by
  unfold absK
  simp only [advLoop, h]
  rw [srcRest_some, checkForgeryP_witness, bind_assoc]
  simp only [pure_bind]
  rw [SigGolfCandidate.T3.Cost.realize_bind, realize_eq_liftM secret (F.hashOnly_verifyP _ _ _), countFrom_bind,
    countFrom_liftM_hash _ (fun _ => rfl), map_eq_bind_pure_comp]
  rfl
theorem absK_submit_signature (F : QFacts) {n : ℕ} {s : A.State} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    {m : Message} {σ : Bytes (submission I).sizes.signature} (h : A.step s = .submit (.signature m σ)) :
    absK I A secret pk (n + 1) s k lg c =
      (liftM (countFrom (fun _ => 1) (hrealize secret (expandB m pk (sigDecC σ))) c) : OracleComp AW _) >>=
        fun p =>
          match p.1 with
          | none => pure (decide (lg.length ≤ 2^32) && false, p.2)
          | some wb => (fun q => (decide (lg.length ≤ 2^32) && (freshS lg m (sigDecC σ) && q.1), q.2)) <$>
              (liftM (countFrom (fun _ => 1) (hrealize secret (verifyP m pk wb)) p.2) : OracleComp AW _) := by
  unfold absK
  simp only [advLoop, h]
  rw [srcRest_some, checkForgeryP_signature, bind_assoc, SigGolfCandidate.T3.Cost.realize_bind,
    realize_eq_liftM secret (F.hashOnly_expandB _ _ _), countFrom_bind, countFrom_liftM_hash _ (fun _ => rfl)]
  refine bind_congr fun p => ?_
  rcases p with ⟨_ | wb, e⟩
  · rfl
  · simp only [bind_assoc, pure_bind]
    rw [SigGolfCandidate.T3.Cost.realize_bind, realize_eq_liftM secret (F.hashOnly_verifyP _ _ _), countFrom_bind,
      countFrom_liftM_hash _ (fun _ => rfl), map_eq_bind_pure_comp]
    rfl
end ClaudeWCT.W9.T3M.Final.Paired
end


end
end
-- ==== merged from ClaudeWCT_W9_T3M_Witness_HonestN ====
section

/-! # Honest acceptance of the nonce-carrying expand output (`Paired.witEncN`, r3h HonestN)
img-v6: the scheme verifier reads the top node nonces (`verifyTopN w.topNonces`), so the honest expand output is
`witEncN` (nonce pads filled). Main results: `Paired.layersCanonicalBC_witEncN` (retained layer program on
`witEncN` = the scheme's `verifyLayers`), `W9Drv.SharedCanonical.forest_witEncN`, and the read-backs
`Paired.wrho_witEncN` / `wdc_witEncN` / `wtopHigh_witEncN`. -/

namespace ClaudeWCT.W9.T3M.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.Research.SharedForest
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem expandN_fillTopSignature (message : Message) (pk : Digest)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) (c : Nat) :
    expandN message pk (fillTopSignature sig c)=expandN message pk sig := by
  simp only [expandN,hints_retained,fillTopSignature_fillTopSignature]

theorem expandB_fillTopSignature (message : Message) (pk : Digest)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) (c : Nat) :
    expandB message pk (fillTopSignature sig c)=expandB message pk sig := by
  rw [expandB,expandB,expandN_fillTopSignature]
end ClaudeWCT.W9.T3M.Paired

/-! The read-back lemmas of the top node nonces (`PairedNonce.noncePos_*`, `witEncN_extract_*`, `wmerklePad_witEncN_*`)
live in `Witness/Honest.lean` (needed there by `Paired.expandN_nonce`). -/


/-! ### HonestN 1: bit-level agreement of `witEncN` with `witEnc` away from the nonce words -/
namespace ClaudeWCT.W9.T3M.PairedNonce
open OracleComp OracleSpec SigGolfCandidate.T3
open ClaudeWCT.W9.T3M.Paired ClaudeWCT.W9.T3M.PairedReadout
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem witEncN_getLsbD_free (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (i : Nat)
    (h : ∀ j, j < 11 → i / 8 < noncePos output j ∨ noncePos output j + 8 ≤ i / 8) :
    (witEncN output w).getLsbD i = (Paired.witEnc output w).getLsbD i := by
  by_cases hlt : i < 8 * 21756
  · have e : ∀ x : WBytes, x.getLsbD i = (x.extractLsb' (8 * (i / 8)) (8 * 1)).getLsbD (i % 8) := by
      intro x
      rw [BitVec.getLsbD_extractLsb']
      simp [show i % 8 < 8 * 1 by omega, show 8 * (i / 8) + i % 8 = i by omega]
    rw [e (witEncN output w), e (Paired.witEnc output w), witEncN_extract_free output w (i / 8) 1 (by omega) (by
      intro i' hi1 hi2 j hj
      have := h j hj
      omega)]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

/-- Any window `[off, off + k)` avoiding the 11 nonce words reads the same in `witEncN` and `witEnc`. -/
theorem extract_witEncN_free (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off k m : Nat) (hm : m ≤ 8 * k)
    (h : ∀ j, j < 11 → off + k ≤ noncePos output j ∨ noncePos output j + 8 ≤ off) :
    (witEncN output w).extractLsb' (8 * off) m = (Paired.witEnc output w).extractLsb' (8 * off) m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  apply witEncN_getLsbD_free
  intro j hj
  have := h j hj
  omega

theorem extract_witEncN_out (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off k m : Nat) (hm : m ≤ 8 * k) (h : off + k ≤ 7696 ∨ 8320 ≤ off) :
    (witEncN output w).extractLsb' (8 * off) m = (Paired.witEnc output w).extractLsb' (8 * off) m := by
  apply extract_witEncN_free output w off k m hm
  intro j hj
  have := noncePos_bounds output j hj
  omega

theorem wdig_witEncN_out (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off : Nat) (h : off + 16 ≤ 7696 ∨ 8320 ≤ off) :
    wdig (witEncN output w) off = wdig (Paired.witEnc output w) off :=
  extract_witEncN_out output w off 16 128 (by omega) h

theorem wdig_witEncN_free (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off : Nat) (h : ∀ j, j < 11 → off + 16 ≤ noncePos output j ∨ noncePos output j + 8 ≤ off) :
    wdig (witEncN output w) off = wdig (Paired.witEnc output w) off :=
  extract_witEncN_free output w off 16 128 (by omega) h

theorem wdig_witEnc_legacy (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off : Nat) (ho : 7664 ≤ off) (hc : off + 16 ≤ choiceOff ∨ choiceOff < off) :
    wdig (Paired.witEnc output w) off = wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) off := by
  rw [PairedReadout.wdig_witEnc_base output w off hc]
  exact PairedReadout.wdig_prefixEnc (forestBytes output w) (forestBytes_length output w)
    output (mainWitness w) off ho

theorem wdig_N_legacy_free (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off : Nat) (ho : 7664 ≤ off) (hc : off + 16 ≤ choiceOff ∨ choiceOff < off)
    (h : ∀ j, j < 11 → off + 16 ≤ noncePos output j ∨ noncePos output j + 8 ≤ off) :
    wdig (witEncN output w) off = wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) off := by
  rw [wdig_witEncN_free output w off h, wdig_witEnc_legacy output w off ho hc]

theorem wdig_N_legacy_hi (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off : Nat) (ho : 8320 ≤ off) (hc : off + 16 ≤ choiceOff ∨ choiceOff < off) :
    wdig (witEncN output w) off = wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) off := by
  rw [wdig_witEncN_out output w off (Or.inr ho), wdig_witEnc_legacy output w off (by omega) hc]
end ClaudeWCT.W9.T3M.PairedNonce

/-! ### HonestN 2: read-backs outside the nonce area -/
namespace ClaudeWCT.W9.T3M.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open ClaudeWCT.W9.T3M.PairedNonce
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

@[simp] theorem wtopHigh_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wtopHigh (witEncN output w) = w.topHigh := by
  rw [← PairedReadout.wtopHigh_witEnc output w]
  unfold wtopHigh wchoice
  rw [extract_witEncN_out output w choiceOff 1 8 (by omega) (Or.inr (by unfold choiceOff; omega))]
end ClaudeWCT.W9.T3M.Paired

/-! ### HonestN 3: the top path windows avoid the nonce words
Slots of one leaf's top plan: a level-`j` window occupies slots `s_j .. s_j + 3` (`left | tweak | Z pad | right`);
the nonce of level `j'` is the low half of slot `s_j' + 2`. Only the level-`j` Z pad (`j < 11`) meets a nonce. -/
namespace ClaudeWCT.W9.T3M.PairedNonce
open OracleComp OracleSpec SigGolfCandidate.T3
open ClaudeWCT.W9.T3M.Paired ClaudeWCT.W9.T3M.PairedReadout
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem topPlanA_free0 : ∀ r, r < 64 → ∀ j, j < 6 → ∀ j', j' < 6 →
    (topPlanA.getD r []).getD j 0 ≠ (topPlanA.getD r []).getD j' 0 + 2 := by decide
theorem topPlanA_free1 : ∀ r, r < 64 → ∀ j, j < 6 → ∀ j', j' < 6 →
    (topPlanA.getD r []).getD j 0 + 1 ≠ (topPlanA.getD r []).getD j' 0 + 2 := by decide
theorem topPlanA_free3 : ∀ r, r < 64 → ∀ j, j < 6 → ∀ j', j' < 6 →
    (topPlanA.getD r []).getD j 0 + 3 ≠ (topPlanA.getD r []).getD j' 0 + 2 := by decide
theorem topPlanB_free0 : ∀ r, r < 64 → ∀ k, k < 6 → ∀ k', k' < 5 →
    (topPlanB.getD r []).getD k 0 ≠ (topPlanB.getD r []).getD k' 0 + 2 := by decide
theorem topPlanB_free1 : ∀ r, r < 64 → ∀ k, k < 6 → ∀ k', k' < 5 →
    (topPlanB.getD r []).getD k 0 + 1 ≠ (topPlanB.getD r []).getD k' 0 + 2 := by decide
theorem topPlanB_free3 : ∀ r, r < 64 → ∀ k, k < 6 → ∀ k', k' < 5 →
    (topPlanB.getD r []).getD k 0 + 3 ≠ (topPlanB.getD r []).getD k' 0 + 2 := by decide
theorem topPlanB_inj6 : ∀ r, r < 64 → ∀ k, k < 6 → ∀ k', k' < 5 →
    (topPlanB.getD r []).getD k 0 = (topPlanB.getD r []).getD k' 0 → k = k' := by decide
theorem topPlanA_free (r : Nat) (hr : r < 64) (j : Nat) (hj : j < 6) (j' : Nat) (hj' : j' < 6) (s : Nat) (hs : s < 4)
    (h : (topPlanA.getD r []).getD j 0 + s = (topPlanA.getD r []).getD j' 0 + 2) : j = j' ∧ s = 2 := by
  have h0 := topPlanA_free0 r hr j hj j' hj'
  have h1 := topPlanA_free1 r hr j hj j' hj'
  have h3 := topPlanA_free3 r hr j hj j' hj'
  have hs2 : s = 2 := by omega
  subst hs2
  exact ⟨topPlanA_inj r hr j hj j' hj' (by omega), rfl⟩
theorem topPlanB_free (r : Nat) (hr : r < 64) (k : Nat) (hk : k < 6) (k' : Nat) (hk' : k' < 5) (s : Nat) (hs : s < 4)
    (h : (topPlanB.getD r []).getD k 0 + s = (topPlanB.getD r []).getD k' 0 + 2) : k = k' ∧ s = 2 := by
  have h0 := topPlanB_free0 r hr k hk k' hk'
  have h1 := topPlanB_free1 r hr k hk k' hk'
  have h3 := topPlanB_free3 r hr k hk k' hk'
  have hs2 : s = 2 := by omega
  subst hs2
  exact ⟨topPlanB_inj6 r hr k hk k' hk' (by omega), rfl⟩
theorem topPlanB_bounds6 : ∀ r, r < 64 → ∀ k, k < 6 → (topPlanB.getD r []).getD k 0 ≤ 17 := by decide

theorem slot_free (leaf j j' s : Nat) (hj : j < 12) (hj' : j' < 11) (hs : s < 4)
    (h : topPlanSlot leaf j + s = topPlanSlot leaf j' + 2) : j = j' ∧ s = 2 := by
  have hr1 : leaf % 64 < 64 := Nat.mod_lt _ (by decide)
  have hr2 : leaf / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold topPlanSlot at h
  by_cases h6 : j < 6 <;> by_cases h6' : j' < 6
  · rw [if_pos h6, if_pos h6'] at h
    exact topPlanA_free _ hr1 j h6 j' h6' s hs h
  · rw [if_pos h6, if_neg h6'] at h
    have := (topPlanA_bounds _ hr1 j h6).1
    have := topPlanB_bounds _ hr2 (j' - 6) (by omega)
    omega
  · rw [if_neg h6, if_pos h6'] at h
    have := (topPlanA_bounds _ hr1 j' h6').1
    have := topPlanB_bounds6 _ hr2 (j - 6) (by omega)
    omega
  · rw [if_neg h6, if_neg h6'] at h
    have := topPlanB_free _ hr2 (j - 6) (by omega) (j' - 6) (by omega) s hs h
    omega

theorem merkleBlock_top (leaf j : Nat) : merkleBlock 0 leaf j = 7664 + 16 * topPlanSlot leaf j := by
  unfold merkleBlock
  rw [if_pos (show (0 : Layer).val = 0 from rfl)]
  rfl

/-- Slot `s` (`< 4`) of the level-`j` top window is nonce-free unless it is a nonce-carrying Z pad. -/
theorem top_window_free (output : HashOutput) (j s : Nat) (hj : j < 12) (hs : s < 4) (hne : ¬ (j < 11 ∧ s = 2)) :
    ∀ j', j' < 11 → merkleBlock 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j + 16 * s + 16 ≤ noncePos output j' ∨
      noncePos output j' + 8 ≤ merkleBlock 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j + 16 * s := by
  intro j' hj'
  rw [noncePos_eq, merkleBlock_top]
  by_cases he : topPlanSlot (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j + s =
      topPlanSlot (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j' + 2
  · obtain ⟨h1, h2⟩ := slot_free _ j j' s hj hj' hs he
    exact absurd ⟨by omega, h2⟩ hne
  · omega

theorem topPlanSlot_le (leaf j : Nat) (hj : j < 12) : topPlanSlot leaf j ≤ 38 := by
  have hr1 : leaf % 64 < 64 := Nat.mod_lt _ (by decide)
  have hr2 : leaf / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold topPlanSlot
  split_ifs with h6
  · exact (topPlanA_bounds _ hr1 j h6).2
  · have := topPlanB_bounds6 _ hr2 (j - 6) (by omega); omega

/-- The reads of a top window slot agree with the legacy encoding. -/
theorem top_slot_legacy (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (j s : Nat) (hj : j < 12) (hs : s < 4) (hne : ¬ (j < 11 ∧ s = 2)) :
    wdig (witEncN output w) (merkleBlock 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j + 16 * s) =
      wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) (merkleBlock 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j + 16 * s) := by
  have hb := topPlanSlot_le (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j hj
  have hm := merkleBlock_top (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j
  apply wdig_N_legacy_free output w _ (by omega) (by unfold choiceOff at *; omega)
  have := top_window_free output j s hj hs hne
  intro j' hj'
  have := this j' hj'
  omega

theorem wpath_top_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (j : Nat) (hj : j < 12) :
    wpath (witEncN output w) 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j =
      wpath (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j := by
  unfold wpath SigGolfCandidate.T3M.sibOff
  split_ifs
  · have := top_slot_legacy output w j 0 hj (by decide) (by omega)
    simpa using this
  · have := top_slot_legacy output w j 3 hj (by decide) (by omega)
    simpa using this

theorem wmerkleHigh_top_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (j : Nat)
    (hj : j < 12) :
    wmerkleHigh (witEncN output w) 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j =
      wmerkleHigh (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j := by
  unfold wmerkleHigh
  have := top_slot_legacy output w j 1 hj (by decide) (by omega)
  simp only [Nat.mul_one] at this
  rw [this]

theorem wmerklePad_root_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wmerklePad (witEncN output w) 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 11 =
      wmerklePad (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 11 := by
  unfold wmerklePad
  have := top_slot_legacy output w 11 2 (by decide) (by decide) (by omega)
  simpa using this

/-- The level-`j` (`j < 11`) top Z pad of `witEncN` is the nonce `nonces.getD j 0 mod 2^64`. -/
theorem wmerklePad_top_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (j : Nat)
    (hj : j < 11) :
    wmerklePad (witEncN output w) 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j =
      BitVec.ofNat 128 (w.topNonces.getD j 0 % 2 ^ 64) := by
  have hlo := wmerklePad_witEncN_lo output w j hj
  have hhi := wmerklePad_witEncN_hi output w j hj
  generalize wmerklePad (witEncN output w) 0 (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j = d at hlo hhi ⊢
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat hlo
  have h2 := congrArg BitVec.toNat hhi
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero,
    Nat.div_one, BitVec.toNat_zero] at h1 h2
  have hd := d.isLt
  have hz : (0 : BitVec 64).toNat = 0 := rfl
  rw [BitVec.toNat_ofNat]
  simp only [Nat.reducePow] at h1 h2 hd hz ⊢
  omega

/-! ### HonestN 4: retained layer reads away from the top path windows -/

theorem chainBlock_ge (lay : Layer) (i : Nat) : 8336 ≤ chainBlock lay i := by
  have : 8336 ≤ layerBase lay + 16 * pathSlots lay := by fin_cases lay <;> decide
  unfold chainBlock; omega

theorem chain_fields_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    (∀ i, wchainPads (witEncN output w) lay i = wchainPads (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay i) ∧
    (∀ i, wchainHeaderPad (witEncN output w) lay i = wchainHeaderPad (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay i) ∧
    (∀ i, wvalue (witEncN output w) lay i = wvalue (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay i) ∧
    (∀ i, i < chainCount lay →
      wdig (witEncN output w) (leafBufferSlot lay i) = wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) (leafBufferSlot lay i)) ∧
    (∀ digits i, i < chainCount lay →
      wvalueFor (witEncN output w) lay digits i = wvalueFor (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay digits i) := by
  have hc : ∀ i x, x ≤ 48 → wdig (witEncN output w) (chainBlock lay i + x) =
      wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) (chainBlock lay i + x) := by
    intro i x hx
    have := chainBlock_le lay i
    have := chainBlock_ge lay i
    exact wdig_N_legacy_hi output w _ (by omega) (by unfold choiceOff at *; omega)
  have hb : ∀ i, i < chainCount lay →
      wdig (witEncN output w) (leafBufferSlot lay i) = wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) (leafBufferSlot lay i) := by
    intro i hi
    have hch := leafBufferSlot_choice lay i hi
    have h8 : 8320 ≤ leafBufferSlot lay i := by
      have : 8320 ≤ leafBufferBase lay := by fin_cases lay <;> decide
      unfold leafBufferSlot; split_ifs <;> omega
    exact wdig_N_legacy_hi output w _ h8 hch.1
  have hv : ∀ i, wvalue (witEncN output w) lay i = wvalue (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay i := by
    intro i
    unfold wvalue
    exact hc i _ (by unfold valueOff; split_ifs <;> omega)
  refine ⟨?_, ?_, hv, hb, ?_⟩
  · intro i
    unfold wchainPads
    rw [hc i _ (by unfold pad0Off; split_ifs <;> omega), hc i _ (by unfold pad1Off; split_ifs <;> omega)]
  · intro i
    unfold wchainHeaderPad
    rw [hc i 16 (by omega)]
  · intro digits i hi
    unfold wvalueFor
    split
    · exact hb i hi
    · exact hv i

theorem merkleBlock_lower_ge (lay : Layer) (hl : lay ≠ 0) (leaf j : Nat) : 11016 ≤ merkleBlock lay leaf j := by
  have : 11016 ≤ layerBase lay := by
    fin_cases lay
    · exact absurd rfl hl
    all_goals decide
  unfold merkleBlock; omega

theorem merkle_fields_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer)
    (hl : lay ≠ 0) :
    (∀ leaf j, wpath (witEncN output w) lay leaf j = wpath (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay leaf j) ∧
    (∀ leaf j, wmerklePad (witEncN output w) lay leaf j = wmerklePad (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay leaf j) ∧
    (∀ leaf j, wmerkleHigh (witEncN output w) lay leaf j = wmerkleHigh (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay leaf j) := by
  have hm : ∀ leaf j x, x ≤ 48 → wdig (witEncN output w) (merkleBlock lay leaf j + x) =
      wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) (merkleBlock lay leaf j + x) := by
    intro leaf j x hx
    have := PairedReadout.merkleBlock_le lay leaf j
    have := merkleBlock_lower_ge lay hl leaf j
    exact wdig_N_legacy_hi output w _ (by omega) (by unfold choiceOff at *; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro leaf j
    unfold wpath
    exact hm leaf j _ (by unfold SigGolfCandidate.T3M.sibOff; split_ifs <;> omega)
  · intro leaf j
    unfold wmerklePad
    exact hm leaf j 32 (by omega)
  · intro leaf j
    unfold wmerkleHigh
    rw [hm leaf j 16 (by omega)]

theorem wtopLeafPad_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wtopLeafPad (witEncN output w) = wtopLeafPad (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) := by
  unfold wtopLeafPad
  exact wdig_N_legacy_hi output w _ (by decide) (Or.inl (by decide))

theorem wleafHigh_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    wleafHigh (witEncN output w) lay = wleafHigh (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay := by
  have hl : 8320 ≤ leafBufferBase lay := by fin_cases lay <;> decide
  have hw : leafBufferBase lay + 16 + 8 + 8 ≤ choiceOff ∨ choiceOff < leafBufferBase lay + 16 + 8 := by
    fin_cases lay <;> decide
  unfold wleafHigh
  rw [PairedReadout.wdig_hi_extract, PairedReadout.wdig_hi_extract,
    extract_witEncN_out output w (leafBufferBase lay + 16 + 8) 8 (8 * 8) le_rfl (Or.inr (by omega)),
    PairedReadout.witEnc_extract output w _ _ hw]
  exact PairedReadout.word_prefixEnc (forestBytes output w) (forestBytes_length output w)
    output (mainWitness w) _ (by omega)

theorem layerPairP_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (index : Nat)
    (lay : Layer) (hl : lay ≠ 0) (digits : List Nat) :
    layerPairP (witEncN output w) index lay digits = layerPairP (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) index lay digits := by
  obtain ⟨hcp, hh, -, -, hvf⟩ := chain_fields_N output w lay
  obtain ⟨hp, hm, hmh⟩ := merkle_fields_N output w lay hl
  have hv : ∀ i : Fin (chainCount lay), wvalueFor (witEncN output w) lay digits i.val =
      wvalueFor (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay digits i.val := fun i => hvf digits i.val i.isLt
  simp only [layerPairP, hcp, hh, hv, hp, hm, hmh, wtopLeafPad_N, wleafHigh_N]

theorem layerGuardedPairP_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (index : Nat) (lay : Layer) (hl : lay ≠ 0) (answer : Digest) (digits : List Nat) :
    layerGuardedPairP (witEncN output w) index lay answer digits =
      layerGuardedPairP (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) index lay answer digits := by
  obtain ⟨hcp, hh, -, -, hvf⟩ := chain_fields_N output w lay
  have hpos : 0 < chainCount lay := by fin_cases lay <;> decide
  have hc : layerChainP (witEncN output w) index lay digits = layerChainP (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) index lay digits := by
    funext i
    simp only [layerChainP, hcp, hh, hvf digits (i % chainCount lay) (Nat.mod_lt _ hpos)]
  simp only [layerGuardedPairP, hc, layerPairP_N output w index lay hl]

theorem rowBlock_out (index : Nat) (lay : Layer) : rowBlock index lay = 0 ∨ 11016 ≤ rowBlock index lay := by
  unfold rowBlock
  split
  · exact Or.inl rfl
  · rename_i h3
    right
    apply merkleBlock_lower_ge
    revert h3
    fin_cases lay <;> decide

theorem wbcCtr_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    wbcCtr (witEncN output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay = w.counters lay := by
  rw [← Paired.wbcCtr_witEnc output w lay]
  unfold wbcCtr wle32 bcCounterOff
  exact extract_witEncN_out output w _ 4 32 (by omega) (by
    rcases rowBlock_out (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay with h | h <;> omega)
theorem wbcPad_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    wbcPad (witEncN output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay = 0 := by
  rw [← Paired.wbcPad_witEnc output w lay]
  unfold wbcPad bcCounterOff
  exact extract_witEncN_out output w _ 12 96 (by omega) (by
    rcases rowBlock_out (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay with h | h <;> omega)
theorem wbcHigh_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    wbcHigh (witEncN output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay = 1 := by
  rw [← Paired.wbcHigh_witEnc output w lay]
  unfold wbcHigh
  rw [wdig_witEncN_out output w (rowBlock (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay + 16)
    (by rcases rowBlock_out (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay with h | h <;> omega)]
end ClaudeWCT.W9.T3M.PairedNonce

/-! ### HonestN 5: the top layer on nonce pads is `verifyTopN` -/
namespace ClaudeWCT.W9.T3M
open OracleComp OracleSpec SigGolfCandidate.T3
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Honest pads of a nonce-carrying witness: all zero except the top Z pads of levels `< 11` (the nonces). -/
def noncePads (nonces : List Nat) : Pads :=
  { (0 : Pads) with merkle := fun lay j =>
      if lay.val = 0 ∧ j.val < 11 then BitVec.ofNat 128 (nonces.getD j.val 0 % 2 ^ 64) else 0 }

@[simp] theorem noncePads_chain (n : List Nat) (lay : Layer) (i : Fin (chainCount lay)) :
    (noncePads n).chain lay i = (0, 0) := rfl
@[simp] theorem noncePads_chainHeader (n : List Nat) (lay : Layer) (i : Fin (chainCount lay)) :
    (noncePads n).chainHeader lay i = 0 := rfl
@[simp] theorem noncePads_endpointMask (n : List Nat) (lay : Layer) (i : Fin (chainCount lay)) :
    (noncePads n).endpointMask lay i = 0 := rfl
@[simp] theorem noncePads_merkleHigh (n : List Nat) (lay : Layer) (j : Fin (height lay)) :
    (noncePads n).merkleHigh lay j = 0 := rfl
@[simp] theorem noncePads_topLeaf (n : List Nat) : (noncePads n).topLeaf = 0 := rfl
@[simp] theorem noncePads_leafHigh (n : List Nat) (lay : Layer) : (noncePads n).leafHigh lay = 0 := rfl
theorem noncePads_merkle (n : List Nat) (lay : Layer) (j : Fin (height lay)) :
    (noncePads n).merkle lay j =
      if lay.val = 0 ∧ j.val < 11 then BitVec.ofNat 128 (n.getD j.val 0 % 2 ^ 64) else 0 := rfl

theorem valueP_noncePads (sig : WCT9.Signature) (n : List Nat) (lay : Layer) (digits : List Nat)
    (i : Fin (chainCount lay)) : valueP sig (noncePads n) lay digits i = (sig.layers lay).values i := by
  unfold valueP
  split
  · rw [noncePads_endpointMask]; exact BitVec.xor_zero
  · rfl

/-- A top node hash with the nonce in its Z pad is `T3.topNodeHashN`. -/
theorem lowerNodeHashP_nonce (heap n : Nat) (left right : Digest) :
    WCT9.lowerNodeHashP 0 0 heap left 0 (BitVec.ofNat 128 (n % 2 ^ 64)) right =
      SigGolfCandidate.T3.topNodeHashN heap n left right := by
  unfold WCT9.lowerNodeHashP WCT9.lowerHash WCT9.lowerNodeInputP SigGolfCandidate.T3.topNodeHashN
    SigGolfCandidate.T3.topNodeInput SigGolfCandidate.T3.nonceBytes
  rw [WCT9.lowerHigh_top_eq_nodeHalfHigh, WCT9.halfHash_eq_projHash,
    show ((0 : BitVec 64) ++ WCT9.merkleWord 0 0 heap) = WCT9.merkleTweak 0 0 heap from
      (WCT9.merkleTweak_eq_word 0 0 heap).symm, WCT9.merkleTweak_top]

theorem route_top_tree (index : Nat) (hindex : index < 2 ^ 31) : (route index 0).2 = 0 := by
  simp only [route, height, Matrix.cons_val_zero]
  exact Nat.div_eq_of_lt (lt_of_lt_of_eq hindex (by norm_num))

theorem topFold_noncePads (n : List Nat) (index : Nat) (hindex : index < 2 ^ 31) (j : Fin (height 0))
    (heap : Nat) (left right : Digest) :
    WCT9.lowerNodeHashP (0 : Layer).val (route index 0).2 heap left ((noncePads n).merkleHigh 0 j)
        ((noncePads n).merkle 0 j) right =
      if j.val < 11 then SigGolfCandidate.T3.topNodeHashN heap (n.getD j.val 0) left right
      else SigGolfCandidate.T3.nodeHash 3 (0 : Layer).val (route index 0).2 heap left right := by
  rw [noncePads_merkleHigh, noncePads_merkle]
  by_cases h2 : j.val < 11
  · rw [if_pos ⟨rfl, h2⟩, if_pos h2, route_top_tree index hindex]
    exact lowerNodeHashP_nonce heap _ left right
  · rw [if_neg (fun h => h2 h.2), if_neg h2]
    exact (WCT9.lowerNodeHash_eqP' 0 _ heap left right).symm.trans (WCT9.lowerNodeHash_top _ heap left right)

theorem verifyTopP_noncePads (sig : WCT9.Signature) (n : List Nat) (index : Nat) (answer : Digest)
    (hindex : index < 2 ^ 31) :
    verifyTopP sig (noncePads n) index answer = WCT9.verifyTopN sig n index answer := by
  simp only [verifyTopP, WCT9.verifyTopN, noncePads_chain, noncePads_chainHeader, valueP_noncePads,
    chainPW_zero_top _ _ _ _ hindex, noncePads_topLeaf, noncePads_leafHigh, leafHashW_zero,
    WCT9.lowerLeafHash_top, topFold_noncePads n index hindex]

/-- `verifyTopP` reads only the top layer's signature part and the top pads. -/
theorem verifyTopP_congr (sig sig' : WCT9.Signature) (pads pads' : Pads) (index : Nat) (answer : Digest)
    (hl : sig.layers 0 = sig'.layers 0)
    (hc : ∀ i, pads.chain 0 i = pads'.chain 0 i)
    (hch : ∀ i, pads.chainHeader 0 i = pads'.chainHeader 0 i)
    (hm : ∀ i, pads.endpointMask 0 i = pads'.endpointMask 0 i)
    (ht : pads.topLeaf = pads'.topLeaf)
    (hlh : pads.leafHigh 0 = pads'.leafHigh 0)
    (hmh : ∀ j, pads.merkleHigh 0 j = pads'.merkleHigh 0 j)
    (hmk : ∀ j, pads.merkle 0 j = pads'.merkle 0 j) :
    verifyTopP sig pads index answer = verifyTopP sig' pads' index answer := by
  simp only [verifyTopP, valueP, hl, hc, hch, hm, ht, hlh, hmh, hmk]

/-- Interface for the security side (r3-lean-nonsec, any witness bytes): a top verifier whose pads are zero except the
level-`j < 11` Z pads `BitVec.ofNat 128 (n_j % 2^64)` (= `WCT9.nonceDigest n_j`) is the nonce-reading `verifyTopN`. -/
theorem verifyTopP_eq_verifyTopN (sig : WCT9.Signature) (pads : Pads) (n : List Nat) (index : Nat) (answer : Digest)
    (hindex : index < 2 ^ 31)
    (hc : ∀ i, pads.chain 0 i = (0, 0)) (hch : ∀ i, pads.chainHeader 0 i = 0) (hm : ∀ i, pads.endpointMask 0 i = 0)
    (ht : pads.topLeaf = 0) (hlh : pads.leafHigh 0 = 0) (hmh : ∀ j, pads.merkleHigh 0 j = 0)
    (hmk : ∀ j : Fin (height 0), pads.merkle 0 j =
      if j.val < 11 then BitVec.ofNat 128 (n.getD j.val 0 % 2 ^ 64) else 0) :
    verifyTopP sig pads index answer = WCT9.verifyTopN sig n index answer := by
  rw [← verifyTopP_noncePads sig n index answer hindex]
  apply verifyTopP_congr sig sig pads (noncePads n) index answer rfl hc hch hm ht hlh hmh
  intro j
  rw [hmk j, noncePads_merkle]
  simp only [Fin.val_zero, true_and]

/-- The same on witness bytes: the retained top layer of any witness whose decoded top pads are the nonce pads. -/
theorem topLayerP_eq_verifyTopN (N : HashOutput) (w : WBytes) (n : List Nat) (answer : Digest)
    (hc : ∀ i, (padDecP N w).chain 0 i = (0, 0)) (hch : ∀ i, (padDecP N w).chainHeader 0 i = 0)
    (hm : ∀ i, (padDecP N w).endpointMask 0 i = 0) (ht : (padDecP N w).topLeaf = 0)
    (hlh : (padDecP N w).leafHigh 0 = 0) (hmh : ∀ j, (padDecP N w).merkleHigh 0 j = 0)
    (hmk : ∀ j : Fin (height 0), (padDecP N w).merkle 0 j =
      if j.val < 11 then BitVec.ofNat 128 (n.getD j.val 0 % 2 ^ 64) else 0) :
    topLayerP w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) answer =
      WCT9.verifyTopN (witDecP N w).signature n (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) answer := by
  rw [topLayerP_dec N w]
  exact verifyTopP_eq_verifyTopN _ _ n _ answer (SigGolfCandidate.T3.hyperIndex_lt _) hc hch hm ht hlh hmh hmk
end ClaudeWCT.W9.T3M

namespace ClaudeWCT.W9.T3M.PairedNonce
open OracleComp OracleSpec SigGolfCandidate.T3
open ClaudeWCT.W9.T3M.Paired ClaudeWCT.W9.T3M.PairedReadout
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem layerSig_ext {lay : Layer} (s t : SigGolfCandidate.T3.LayerSignature lay) (h1 : s.values = t.values)
    (h2 : s.path = t.path) : s = t := by
  cases s; cases t; cases h1; cases h2; rfl

/-- The retained top layer on `witEncN` is the scheme's nonce-reading top verifier. -/
theorem topLayerP_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (answer : Digest) :
    topLayerP (witEncN output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) answer =
      WCT9.verifyTopN (mainWitness w).signature w.topNonces (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) answer := by
  have hz := ClaudeWCT.W9.T3M.padDecP_witEnc output (mainWitness w)
  have hd := ClaudeWCT.W9.T3M.witDecP_witEnc output (mainWitness w)
  obtain ⟨hcp, hh, hv, hb, -⟩ := chain_fields_N output w 0
  have hj12 : ∀ j : Fin (height (0 : Layer)), j.val < 12 := fun j => j.isLt
  rw [topLayerP_dec output, ← verifyTopP_noncePads _ w.topNonces _ answer (SigGolfCandidate.T3.hyperIndex_lt _)]
  apply verifyTopP_congr
  · rw [← hd]
    apply layerSig_ext
    · funext i; simp only [witDecP]; exact hv i.val
    · funext j; simp only [witDecP]; exact wpath_top_N output w j.val (hj12 j)
  · intro i
    rw [show (noncePads w.topNonces).chain 0 i = (0 : Pads).chain 0 i from rfl, ← hz]
    simp only [padDecP]
    exact hcp i.val
  · intro i
    rw [show (noncePads w.topNonces).chainHeader 0 i = (0 : Pads).chainHeader 0 i from rfl, ← hz]
    simp only [padDecP]
    exact hh i.val
  · intro i
    rw [show (noncePads w.topNonces).endpointMask 0 i = (0 : Pads).endpointMask 0 i from rfl, ← hz]
    simp only [padDecP]
    rw [hv i.val, hb i.val i.isLt]
  · rw [show (noncePads w.topNonces).topLeaf = (0 : Pads).topLeaf from rfl, ← hz]
    simp only [padDecP]
  · rw [show (noncePads w.topNonces).leafHigh 0 = (0 : Pads).leafHigh 0 from rfl, ← hz]
    simp only [padDecP]
    exact wleafHigh_N output w 0
  · intro j
    rw [show (noncePads w.topNonces).merkleHigh 0 j = (0 : Pads).merkleHigh 0 j from rfl, ← hz]
    simp only [padDecP]
    rw [wmerkleHigh_top_N output w j.val (hj12 j)]
  · intro j
    rw [noncePads_merkle]
    simp only [padDecP]
    by_cases hj : j.val < 11
    · simp only [Fin.val_zero, or_true, true_and, hj, ↓reduceIte]
      exact wmerklePad_top_N output w j.val hj
    · have hj11 : j.val = 11 := by have := hj12 j; omega
      have h0 := congrArg (fun p : Pads => p.merkle 0 j) hz
      simp only [padDecP] at h0
      simp only [Fin.val_zero, or_true, true_and, hj, ↓reduceIte] at h0 ⊢
      rw [hj11, wmerklePad_root_N output w, ← hj11]
      exact h0

end ClaudeWCT.W9.T3M.PairedNonce

/-! ### HonestN 6: the retained layers on `witEncN` are the scheme's `verifyLayers` -/
namespace ClaudeWCT.W9.T3M.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.Research.SharedForest
open ClaudeWCT.W9.T3M.PairedNonce
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! ### U16b HonestG: the retained layers on `witEncG` (the U16b expand output) are the scheme's `verifyLayers`
`witEncG` = `witEncN` with the 9 ground fold nonces written in their Z pads (lower path slot areas). Every other read of
the retained verifier is unchanged; the lower fold Z pads read back `lowerFoldNonce lay (w.lowerNonces lay) j`, so the
guarded lower layer is the spec's nonce-reading `WCT9.recoverLayerPairGuardV` (`recoverLayerPairGuardP_nonce`). -/

/-- U16b: chain blocks lie outside every lower path slot area. -/
theorem chainBlock_area_out (lay lay' : Layer) (hl' : lay' ≠ 0) (i x : Nat) (hx : x ≤ 48) :
    chainBlock lay i + x + 16 ≤ layerBase lay' + 32 ∨ layerBase lay' + 16 * pathSlots lay' ≤ chainBlock lay i + x := by
  unfold chainBlock chainSlot
  fin_cases lay <;> fin_cases lay' <;> simp_all [layerBase, pathSlots] <;> (try split_ifs) <;> omega

/-- U16b: leaf-buffer slots lie outside every lower path slot area. -/
theorem leafBufferSlot_area_out (lay lay' : Layer) (hl' : lay' ≠ 0) (i : Nat) (hi : i < chainCount lay) :
    leafBufferSlot lay i + 16 ≤ layerBase lay' + 32 ∨ layerBase lay' + 16 * pathSlots lay' ≤ leafBufferSlot lay i := by
  unfold leafBufferSlot
  fin_cases lay <;> fin_cases lay' <;> simp_all [leafBufferBase, layerBase, pathSlots, chainCount] <;>
    (try split_ifs) <;> omega

theorem leafHigh_area_out (lay lay' : Layer) (hl' : lay' ≠ 0) :
    leafBufferBase lay + 16 + 16 ≤ layerBase lay' + 32 ∨ layerBase lay' + 16 * pathSlots lay' ≤ leafBufferBase lay + 16 := by
  fin_cases lay <;> fin_cases lay' <;> simp_all [leafBufferBase, layerBase, pathSlots]

theorem wdig_G_legacy (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (off : Nat)
    (ho : 8320 ≤ off) (hc : off + 16 ≤ choiceOff ∨ choiceOff < off)
    (h : ∀ lay : Layer, lay ≠ 0 → off + 16 ≤ layerBase lay + 32 ∨ layerBase lay + 16 * pathSlots lay ≤ off) :
    wdig (witEncG output w) off = wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) off := by
  rw [wdig_witEncG_out output w off h]
  exact wdig_N_legacy_hi output w off ho hc

theorem chain_fields_G (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    (∀ i, wchainPads (witEncG output w) lay i = wchainPads (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay i) ∧
    (∀ i, wchainHeaderPad (witEncG output w) lay i = wchainHeaderPad (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay i) ∧
    (∀ i, wvalue (witEncG output w) lay i = wvalue (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay i) ∧
    (∀ i, i < chainCount lay →
      wdig (witEncG output w) (leafBufferSlot lay i) = wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) (leafBufferSlot lay i)) ∧
    (∀ digits i, i < chainCount lay →
      wvalueFor (witEncG output w) lay digits i = wvalueFor (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay digits i) := by
  have hc : ∀ i x, x ≤ 48 → wdig (witEncG output w) (chainBlock lay i + x) =
      wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) (chainBlock lay i + x) := by
    intro i x hx
    have := PairedReadout.chainBlock_le lay i
    have := chainBlock_ge lay i
    exact wdig_G_legacy output w _ (by omega) (by unfold choiceOff at *; omega)
      (fun lay' hl' => chainBlock_area_out lay lay' hl' i x hx)
  have hb : ∀ i, i < chainCount lay →
      wdig (witEncG output w) (leafBufferSlot lay i) = wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) (leafBufferSlot lay i) := by
    intro i hi
    have hch := PairedReadout.leafBufferSlot_choice lay i hi
    have h8 : 8320 ≤ leafBufferSlot lay i := by
      have : 8320 ≤ leafBufferBase lay := by fin_cases lay <;> decide
      unfold leafBufferSlot; split_ifs <;> omega
    exact wdig_G_legacy output w _ h8 hch.1 (fun lay' hl' => leafBufferSlot_area_out lay lay' hl' i hi)
  have hv : ∀ i, wvalue (witEncG output w) lay i = wvalue (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay i := by
    intro i
    unfold wvalue
    exact hc i _ (by unfold valueOff; split_ifs <;> omega)
  refine ⟨?_, ?_, hv, hb, ?_⟩
  · intro i
    unfold wchainPads
    rw [hc i _ (by unfold pad0Off; split_ifs <;> omega), hc i _ (by unfold pad1Off; split_ifs <;> omega)]
  · intro i
    unfold wchainHeaderPad
    rw [hc i 16 (by omega)]
  · intro digits i hi
    unfold wvalueFor
    split
    · exact hb i hi
    · exact hv i

theorem wleafHigh_G (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    wleafHigh (witEncG output w) lay = wleafHigh (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay := by
  rw [← wleafHigh_N output w lay]
  unfold wleafHigh
  rw [wdig_witEncG_out output w _ (fun lay' hl' => leafHigh_area_out lay lay' hl')]

/-- Slot `s` of a lower window on the routed leaf reads the legacy encoding unless it is a ground Z pad. -/
theorem lower_window_G_legacy (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (lay : Layer) (hl : lay ≠ 0) (j s : Nat) (hj : j < height lay) (hs : s < 4) (hne : ¬ (IsGround lay j ∧ s = 2)) :
    wdig (witEncG output w) (merkleBlock lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j + 16 * s) =
      wdig (ClaudeWCT.W9.T3M.witEnc output (mainWitness w))
        (merkleBlock lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j + 16 * s) := by
  rw [wdig_lower_window_G output w lay hl j s hj hs hne]
  have := PairedReadout.merkleBlock_le lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j
  have := merkleBlock_lower_ge lay hl (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j
  exact wdig_N_legacy_hi output w _ (by omega) (by unfold choiceOff at *; omega)

theorem wpath_G (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer)
    (hl : lay ≠ 0) (j : Nat) (hj : j < height lay) :
    wpath (witEncG output w) lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j =
      wpath (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j := by
  unfold wpath SigGolfCandidate.T3M.sibOff
  split_ifs
  · have := lower_window_G_legacy output w lay hl j 0 hj (by decide) (fun h => by omega)
    simpa using this
  · have := lower_window_G_legacy output w lay hl j 3 hj (by decide) (fun h => by omega)
    simpa using this

theorem wmerkleHigh_G (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer)
    (hl : lay ≠ 0) (j : Nat) (hj : j < height lay) :
    wmerkleHigh (witEncG output w) lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j =
      wmerkleHigh (ClaudeWCT.W9.T3M.witEnc output (mainWitness w)) lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j := by
  unfold wmerkleHigh
  have := lower_window_G_legacy output w lay hl j 1 hj (by decide) (fun h => by omega)
  simp only [Nat.mul_one] at this
  rw [this]

/-- The encoding-row window `[rowBlock + 16, rowBlock + 48)` (high tweak word, counter, pad) avoids the ground words. -/
theorem bc_window_free (output : HashOutput) (lay : Layer) :
    ∀ e ∈ groundFolds, rowBlock (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay + 48 ≤ lowerNoncePos output e.1 e.2 ∨
      lowerNoncePos output e.1 e.2 + 8 ≤ rowBlock (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay + 16 := by
  intro e he
  unfold rowBlock
  split
  · have h := lowerNoncePos_area output e he
    have := lower_area_ge e.1 h.1
    omega
  · rename_i h3
    have hu : upLayer lay ≠ 0 := by revert h3; fin_cases lay <;> decide
    have hH : 6 ≤ height (upLayer lay) := by unfold upLayer; fin_cases lay <;> decide
    have h1 := lower_window_free output (upLayer lay) hu (height (upLayer lay) - 1) 1 (by omega) (by decide) (fun h => by omega) e he
    have h2 := lower_window_free output (upLayer lay) hu (height (upLayer lay) - 1) 2 (by omega) (by decide)
      (fun h => by have := h.1.2.2; omega) e he
    omega

theorem wbcCtr_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    wbcCtr (witEncG output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay = w.counters lay := by
  rw [← wbcCtr_witEncN output w lay]
  unfold wbcCtr wle32 bcCounterOff
  exact extract_witEncG_free output w _ 4 32 (by omega) (fun e he => by have := bc_window_free output lay e he; omega)
theorem wbcPad_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    wbcPad (witEncG output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay = 0 := by
  rw [← wbcPad_witEncN output w lay]
  unfold wbcPad bcCounterOff
  exact extract_witEncG_free output w _ 12 96 (by omega) (fun e he => by have := bc_window_free output lay e he; omega)
theorem wbcHigh_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (lay : Layer) :
    wbcHigh (witEncG output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay = 1 := by
  rw [← wbcHigh_witEncN output w lay]
  unfold wbcHigh
  rw [wdig_witEncG_free output w (rowBlock (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay + 16)
    (fun e he => by have := bc_window_free output lay e he; omega)]

@[simp] theorem wtopHigh_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wtopHigh (witEncG output w) = w.topHigh := by
  rw [← wtopHigh_witEncN output w]
  unfold wtopHigh wchoice
  rw [extract_witEncG_low output w choiceOff 1 8 (by omega) (by unfold choiceOff; omega)]

/-! E8: `witEncF` reads the same as `witEncG` outside the FTS forest region. -/
@[simp] theorem wtopHigh_witEncF (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wtopHigh (witEncF output w) = w.topHigh := by
  rw [← wtopHigh_witEncG output w]
  unfold wtopHigh wchoice
  rw [PairedNonce.extract_witEncF_high output w choiceOff 8 (by unfold choiceOff; omega)]
@[simp] theorem wrho_witEncF (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wrho (witEncF output w) = w.signature.rho := by
  rw [← wrho_witEncG output w]
  unfold wrho wdig
  rw [PairedNonce.extract_witEncF_high output w rhoOff 128 (by unfold rhoOff; omega)]
@[simp] theorem wdc_witEncF (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wdc (witEncF output w) = w.digestCounter := by
  rw [← wdc_witEncG output w]
  unfold wdc wle32
  rw [PairedNonce.extract_witEncF_high output w dcOff 32 (by unfold dcOff; omega)]

/-! Top layer: every read lies below the first lower path slot area. -/
theorem wdig_G_low (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (off : Nat)
    (h : off + 16 ≤ 11880) : wdig (witEncG output w) off = wdig (witEncN output w) off :=
  extract_witEncG_low output w off 16 128 (by omega) h

theorem chainBlock_top_lt (i : Nat) : chainBlock 0 i + 64 ≤ 11016 := by
  unfold chainBlock chainSlot
  simp only [layerBase, pathSlots, Fin.isValue, Matrix.cons_val_zero, Fin.val_zero, ↓reduceIte]
  split_ifs <;> omega

theorem topLayerP_G_N (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (index : Nat)
    (answer : Digest) : topLayerP (witEncG output w) index answer = topLayerP (witEncN output w) index answer := by
  have hc : ∀ i x, x ≤ 48 → wdig (witEncG output w) (chainBlock 0 i + x) = wdig (witEncN output w) (chainBlock 0 i + x) :=
    fun i x hx => wdig_G_low output w _ (by have := chainBlock_top_lt i; omega)
  have hcp : ∀ i, wchainPads (witEncG output w) 0 i = wchainPads (witEncN output w) 0 i := by
    intro i; unfold wchainPads
    rw [hc i _ (by unfold pad0Off; split_ifs <;> omega), hc i _ (by unfold pad1Off; split_ifs <;> omega)]
  have hch : ∀ i, wchainHeaderPad (witEncG output w) 0 i = wchainHeaderPad (witEncN output w) 0 i := by
    intro i; unfold wchainHeaderPad; rw [hc i 16 (by omega)]
  have hv : ∀ digits (i : Fin (chainCount 0)), wvalueFor (witEncG output w) 0 digits i.val =
      wvalueFor (witEncN output w) 0 digits i.val := by
    intro digits i
    have hi := i.isLt
    unfold wvalueFor
    split
    · exact wdig_G_low output w _ (by
        have hc0 : chainCount (0 : Layer) ≤ 51 := by decide
        unfold leafBufferSlot
        simp only [leafBufferBase, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte]
        split_ifs <;> omega)
    · unfold wvalue; exact hc i.val _ (by unfold valueOff; split_ifs <;> omega)
  have hb : ∀ leaf j, merkleBlock 0 leaf j + 64 ≤ 8480 := by
    intro leaf j
    have := PairedReadout.topPlanSlot_le leaf j
    unfold merkleBlock; simp only [Fin.val_zero, ↓reduceIte, layerBase, Fin.isValue, Matrix.cons_val_zero]; omega
  have hp : ∀ leaf j, wpath (witEncG output w) 0 leaf j = wpath (witEncN output w) 0 leaf j := by
    intro leaf j; unfold wpath
    exact wdig_G_low output w _ (by have := hb leaf j; unfold SigGolfCandidate.T3M.sibOff; split_ifs <;> omega)
  have hmh : ∀ leaf j, wmerkleHigh (witEncG output w) 0 leaf j = wmerkleHigh (witEncN output w) 0 leaf j := by
    intro leaf j; unfold wmerkleHigh; rw [wdig_G_low output w _ (by have := hb leaf j; omega)]
  have hm : ∀ leaf j, wmerklePad (witEncG output w) 0 leaf j = wmerklePad (witEncN output w) 0 leaf j := by
    intro leaf j; unfold wmerklePad; exact wdig_G_low output w _ (by have := hb leaf j; omega)
  have ht : wtopLeafPad (witEncG output w) = wtopLeafPad (witEncN output w) := by
    unfold wtopLeafPad; exact wdig_G_low output w _ (by simp [leafBufferBase])
  have hlh : wleafHigh (witEncG output w) 0 = wleafHigh (witEncN output w) 0 := by
    unfold wleafHigh; rw [wdig_G_low output w _ (by simp [leafBufferBase])]
  have e1 : topChainP (witEncG output w) = topChainP (witEncN output w) := by
    funext tree leaf digits i digit
    simp only [topChainP, hcp, hch, hv]
  have e2 : topFinishP (witEncG output w) = topFinishP (witEncN output w) := by
    funext tree leaf ends
    simp only [topFinishP, hp, hmh, hm, ht, hlh]
  unfold topLayerP
  rw [e1, e2]

theorem topLayerP_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (answer : Digest) :
    topLayerP (witEncG output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) answer =
      WCT9.verifyTopN (mainWitness w).signature w.topNonces (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) answer := by
  rw [topLayerP_G_N, topLayerP_witEncN]

/-- Honest pads of a lower layer of a ground-nonce witness: all zero except the fold Z pads of `lay` below the root
window, which carry `lowerFoldNonce lay nonces j`. -/
def lowerPads (lay : Layer) (nonces : List Nat) : Pads :=
  { (0 : Pads) with merkle := fun lay' j =>
      if lay' = lay ∧ j.val + 1 < height lay then BitVec.ofNat 128 (WCT9.lowerFoldNonce lay nonces j.val % 2 ^ 64)
      else 0 }

/-- `recoverLayerPairGuardP` reads only layer `lay`'s signature part and pads (fold pads below the root window). -/
theorem recoverLayerPairGuardP_congr (sig sig' : WCT9.Signature) (pads pads' : Pads) (index : Nat) (lay : Layer)
    (answer : Digest) (digits : List Nat)
    (hl : sig.layers lay = sig'.layers lay)
    (hc : ∀ i, pads.chain lay i = pads'.chain lay i)
    (hch : ∀ i, pads.chainHeader lay i = pads'.chainHeader lay i)
    (hm : ∀ i, pads.endpointMask lay i = pads'.endpointMask lay i)
    (ht : pads.topLeaf = pads'.topLeaf) (hlh : pads.leafHigh lay = pads'.leafHigh lay)
    (hmh : ∀ j : Fin (height lay), j.val + 1 < height lay → pads.merkleHigh lay j = pads'.merkleHigh lay j)
    (hmk : ∀ j : Fin (height lay), j.val + 1 < height lay → pads.merkle lay j = pads'.merkle lay j) :
    recoverLayerPairGuardP sig pads index lay answer digits = recoverLayerPairGuardP sig' pads' index lay answer digits := by
  have hmh' : ∀ j : Fin (height lay - 1), pads.merkleHigh lay (Fin.castLE (Nat.sub_le _ _) j) =
      pads'.merkleHigh lay (Fin.castLE (Nat.sub_le _ _) j) := fun j => hmh _ (by simp only [Fin.val_castLE]; omega)
  have hmk' : ∀ j : Fin (height lay - 1), pads.merkle lay (Fin.castLE (Nat.sub_le _ _) j) =
      pads'.merkle lay (Fin.castLE (Nat.sub_le _ _) j) := fun j => hmk _ (by simp only [Fin.val_castLE]; omega)
  simp only [recoverLayerPairGuardP, recoverLayerPairP, valueP, hl, hc, hch, hm, ht, hlh, hmh', hmk']

/-- The guarded lower layer on `witEncG` is the spec's nonce-reading `recoverLayerPairGuardV`. -/
theorem layerGuardedPairP_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (lay : Layer) (hl : lay ≠ 0) (answer : Digest) (digits : List Nat) :
    layerGuardedPairP (witEncG output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay answer digits =
      WCT9.recoverLayerPairGuardV (mainWitness w).signature (w.lowerNonces lay) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay
        answer digits := by
  have hz := ClaudeWCT.W9.T3M.padDecP_witEnc output (mainWitness w)
  have hd := ClaudeWCT.W9.T3M.witDecP_witEnc output (mainWitness w)
  obtain ⟨hcp, hh, hv, hb, -⟩ := chain_fields_G output w lay
  rw [layerGuardedPairP_dec output, ← recoverLayerPairGuardP_nonce (mainWitness w).signature
    (lowerPads lay (w.lowerNonces lay)) (w.lowerNonces lay) _ lay answer digits (SigGolfCandidate.T3.hyperIndex_lt _) hl rfl
    (fun j hj => by
      show (if lay = lay ∧ j.val + 1 < height lay then _ else _) = _
      rw [if_pos ⟨rfl, hj⟩])]
  apply recoverLayerPairGuardP_congr
  · rw [← hd]
    apply layerSig_ext
    · funext i; simp only [witDecP]; exact hv i.val
    · funext j; simp only [witDecP]; exact wpath_G output w lay hl j.val j.isLt
  · intro i
    rw [show (lowerPads lay (w.lowerNonces lay)).chain lay i = (0 : Pads).chain lay i from rfl, ← hz]
    simp only [padDecP]
    exact hcp i.val
  · intro i
    rw [show (lowerPads lay (w.lowerNonces lay)).chainHeader lay i = (0 : Pads).chainHeader lay i from rfl, ← hz]
    simp only [padDecP]
    exact hh i.val
  · intro i
    rw [show (lowerPads lay (w.lowerNonces lay)).endpointMask lay i = (0 : Pads).endpointMask lay i from rfl, ← hz]
    simp only [padDecP]
    rw [hv i.val, hb i.val i.isLt]
  · rfl
  · rw [show (lowerPads lay (w.lowerNonces lay)).leafHigh lay = (0 : Pads).leafHigh lay from rfl, ← hz]
    simp only [padDecP]
    exact wleafHigh_G output w lay
  · intro j hj
    rw [show (lowerPads lay (w.lowerNonces lay)).merkleHigh lay j = (0 : Pads).merkleHigh lay j from rfl, ← hz]
    simp only [padDecP]
    rw [if_pos (Or.inl hj), if_pos (Or.inl hj)]
    exact wmerkleHigh_G output w lay hl j.val j.isLt
  · intro j hj
    show _ = (if lay = lay ∧ j.val + 1 < height lay then _ else _)
    rw [if_pos ⟨rfl, hj⟩]
    simp only [padDecP]
    rw [if_pos (Or.inl hj)]
    exact wmerklePad_witEncG_lower output w lay hl j.val hj

theorem layersCanonicalBCH_witEncG (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness) : ∀ n, n ≤ 4 → ∀ left right,
    layersCanonicalBCH w.topHigh (witEncG output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) n (.pair left right) =
      SigGolfCandidate.Research.SharedForest.verifyLayers w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) n (.pair left right) := by
  intro n
  induction n with
  | zero => intro _ left right; rfl
  | succ n ih =>
    intro hn left right
    have hguard : n ≠ 0 → ∀ answer digits,
        layerGuardedPairP (witEncG output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) (Fin.ofNat 4 n) answer digits =
        WCT9.recoverLayerPairGuardV (mainWitness w).signature (w.lowerNonces (Fin.ofNat 4 n)) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output))
          (Fin.ofNat 4 n) answer digits := by
      intro h0 answer digits
      have hlay : (Fin.ofNat 4 n : Layer) ≠ 0 := by
        intro e; have := congrArg Fin.val e; simp [Fin.val_ofNat] at this; omega
      exact layerGuardedPairP_witEncG output w _ hlay answer digits
    by_cases h0 : n = 0
    · simp only [layersCanonicalBCH, SigGolfCandidate.Research.SharedForest.verifyLayers,
        wbcCtr_witEncG, wbcPad_witEncG, wbcHigh_witEncG, topLayerP_witEncG,
        layerEncodingInputP, WCT9.layerEncodingInput, WCT9.pairEncodingInputH_one, h0, ↓reduceIte]
      rfl
    · simp only [layersCanonicalBCH, SigGolfCandidate.Research.SharedForest.verifyLayers,
        wbcCtr_witEncG, wbcPad_witEncG, wbcHigh_witEncG, hguard h0,
        ih (by omega), layerEncodingInputP, WCT9.layerEncodingInput, WCT9.pairEncodingInputH_one, h0, ↓reduceIte]
      rfl

/-- Honest acceptance on the U16b expand output: the retained layer program on `witEncG` is the scheme's. -/
theorem layersCanonicalBC_witEncG (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness) (n : Nat) (left right : Digest) (hn : n ≤ 4) :
    layersCanonicalBC (witEncG output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) n (.pair left right) =
      SigGolfCandidate.Research.SharedForest.verifyLayers w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) n (.pair left right) := by
  rw [layersCanonicalBC_eq_H, wtopHigh_witEncG]
  exact layersCanonicalBCH_witEncG output w n hn left right

/-! E8: the layers read nothing of the FTS forest region, so `witEncF` (the 9 FTS nonces) reads as `witEncG`. -/
theorem wdig_witEncF_eq (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (off : Nat)
    (h : off + 16 ≤ 112 ∨ 7664 ≤ off) : wdig (witEncF output w) off = wdig (witEncG output w) off := by
  unfold wdig
  rcases h with h | h
  · exact PairedNonce.extract_witEncF_free output w off 16 128 (by omega)
      (fun c hc => Or.inl (by have := PairedNonce.ftsNoncePos_ge output c hc; omega))
  · exact PairedNonce.extract_witEncF_high output w off 128 h

theorem layersCanonicalBC_witEncF (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness) (n : Nat) (left right : Digest) (hn : n ≤ 4) :
    layersCanonicalBC (witEncF output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) n (.pair left right) =
      SigGolfCandidate.Research.SharedForest.verifyLayers w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) n (.pair left right) := by
  have hrow (lay : Layer) := rowBlock_out (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay
  have hfree (off k m : Nat) (hm : m ≤ 8 * k) (h : off + k ≤ 112 ∨ 7664 ≤ off) :
      (witEncF output w).extractLsb' (8 * off) m = (witEncG output w).extractLsb' (8 * off) m := by
    rcases h with h | h
    · exact PairedNonce.extract_witEncF_free output w off k m hm
        (fun c hc => Or.inl (by have := PairedNonce.ftsNoncePos_ge output c hc; omega))
    · exact PairedNonce.extract_witEncF_high output w off m h
  rw [layersCanonicalBC_eq_H, wtopHigh_witEncF,
    layersCanonicalBCH_tail _ (witEncF output w) (witEncG output w) _
      (fun off h1 _ => wdig_witEncF_eq output w off (Or.inr h1))
      (fun lay => by
        unfold wleafHigh
        rw [wdig_witEncF_eq output w _ (Or.inr (by have := leafBufferBase_bounds lay; omega))])
      (fun lay => by
        unfold wbcCtr wle32 bcCounterOff
        exact hfree _ 4 32 (by omega) (by rcases hrow lay with h | h <;> omega))
      (fun lay => by
        unfold wbcPad bcCounterOff
        exact hfree _ 12 96 (by omega) (by rcases hrow lay with h | h <;> omega))
      (fun lay => by
        unfold wbcHigh
        rw [wdig_witEncF_eq output w _ (by rcases hrow lay with h | h <;> omega)])]
  rw [← wtopHigh_witEncG output w, ← layersCanonicalBC_eq_H]
  exact layersCanonicalBC_witEncG output w n left right hn

/-! Y5 #1: `witEncF16` (the 4 heap-16..31 nonces at level-2 pads of coordinates 0..3) reads as `witEncF` outside the
FTS forest region. -/
theorem extract_witEncF16_far (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off k m : Nat) (hm : m ≤ 8 * k) (h : off + k ≤ 112 ∨ 7664 ≤ off) :
    (witEncF16 output w).extractLsb' (8 * off) m = (witEncF output w).extractLsb' (8 * off) m := by
  rcases h with h | h
  · exact PairedNonce16.extract_witEncF16_free output w off k m hm
      (fun c hc => Or.inl (by unfold ftsNonce16Pos W9Machine.V3.regionOffset; omega))
  · exact PairedNonce16.extract_witEncF16_high output w off m h

theorem wdig_witEncF16_eq (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (off : Nat)
    (h : off + 16 ≤ 112 ∨ 7664 ≤ off) : wdig (witEncF16 output w) off = wdig (witEncF output w) off := by
  unfold wdig; exact extract_witEncF16_far output w off 16 128 (by omega) h

@[simp] theorem wtopHigh_witEncF16 (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wtopHigh (witEncF16 output w) = w.topHigh := by
  rw [← wtopHigh_witEncF output w]
  unfold wtopHigh wchoice
  rw [PairedNonce16.extract_witEncF16_high output w choiceOff 8 (by unfold choiceOff; omega)]
@[simp] theorem wrho_witEncF16 (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wrho (witEncF16 output w) = w.signature.rho := by
  rw [← wrho_witEncF output w]
  unfold wrho wdig
  rw [PairedNonce16.extract_witEncF16_high output w rhoOff 128 (by unfold rhoOff; omega)]
@[simp] theorem wdc_witEncF16 (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    wdc (witEncF16 output w) = w.digestCounter := by
  rw [← wdc_witEncF output w]
  unfold wdc wle32
  rw [PairedNonce16.extract_witEncF16_high output w dcOff 32 (by unfold dcOff; omega)]

theorem layersCanonicalBC_witEncF16 (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness) (n : Nat) (left right : Digest) (hn : n ≤ 4) :
    layersCanonicalBC (witEncF16 output w) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) n (.pair left right) =
      SigGolfCandidate.Research.SharedForest.verifyLayers w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) n (.pair left right) := by
  have hrow (lay : Layer) := rowBlock_out (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay
  rw [layersCanonicalBC_eq_H, wtopHigh_witEncF16,
    layersCanonicalBCH_tail _ (witEncF16 output w) (witEncF output w) _
      (fun off h1 _ => wdig_witEncF16_eq output w off (Or.inr h1))
      (fun lay => by
        unfold wleafHigh
        rw [wdig_witEncF16_eq output w _ (Or.inr (by have := leafBufferBase_bounds lay; omega))])
      (fun lay => by
        unfold wbcCtr wle32 bcCounterOff
        exact extract_witEncF16_far output w _ 4 32 (by omega) (by rcases hrow lay with h | h <;> omega))
      (fun lay => by
        unfold wbcPad bcCounterOff
        exact extract_witEncF16_far output w _ 12 96 (by omega) (by rcases hrow lay with h | h <;> omega))
      (fun lay => by
        unfold wbcHigh
        rw [wdig_witEncF16_eq output w _ (by rcases hrow lay with h | h <;> omega)])]
  rw [← wtopHigh_witEncF output w, ← layersCanonicalBC_eq_H]
  exact layersCanonicalBC_witEncF output w n left right hn

end ClaudeWCT.W9.T3M.Paired

/-! ### HonestN 7: the FTS forest reads only bytes below 7696 -/
namespace W9Drv.SharedCanonical
open W9Machine SigGolfCandidate.T3 ClaudeWCT.WCT9
open SigGolfCandidate.Research.SharedForest
open ClaudeWCT.W9.T3M
open ClaudeWCT.W9.T3M.PairedNonce
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem wdigM_witEncN_low (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off : Nat) (h : off + 16 ≤ 7696) :
    W9Machine.wdig (Paired.witEncN output w) off = W9Machine.wdig (Paired.witEnc output w) off :=
  wdig_witEncN_out output w off (Or.inl h)

theorem regionOffset_le (k : Fin 9) : V3.regionOffset k.val ≤ 6864 := by
  have := k.isLt; unfold V3.regionOffset; omega

theorem chainReadout_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (word : Rank) (values : Fin 6 → Digest)
    (h : ChainReadout (Paired.witEnc output w) k word values) :
    ChainReadout (Paired.witEncN output w) k word values := by
  have hr := regionOffset_le k
  refine ⟨fun i hi => Eq.trans ?_ (h.padA i hi), fun i => Eq.trans ?_ (h.padB i), fun i hi => Eq.trans ?_ (h.padC i hi),
    fun i => Eq.trans ?_ (h.reveal i)⟩
  · have hb := PairedReadout.chain_field_bound i hi
    unfold V3.chainPadA V3.chainOffset
    exact wdigM_witEncN_low output w _ (by omega)
  · -- C52: chain 0's header high word (`+640+24`, the leaf header-high pad) too
    have hb : ClaudeWCT.W9.T3M.wctChainOff i.val ≤ 640 := by
      unfold ClaudeWCT.W9.T3M.wctChainOff; split_ifs <;> omega
    unfold V3.chainPadB V3.chainOffset
    exact extract_witEncN_out output w _ 8 64 le_rfl (Or.inl (by omega))
  · have hb := PairedReadout.chain_field_bound i hi
    unfold V3.chainPadC V3.chainOffset
    exact wdigM_witEncN_low output w _ (by omega)
  · have hb : ClaudeWCT.W9.T3M.wctChainOff i.val ≤ 640 := by
      unfold ClaudeWCT.W9.T3M.wctChainOff; split_ifs <;> omega
    have hi := i.isLt
    unfold V3.reveal V3.chainOffset
    split_ifs
    · exact wdigM_witEncN_low output w _ (by unfold V3.leafSlot; split_ifs <;> omega)
    · exact wdigM_witEncN_low output w _ (by
        have : ClaudeWCT.W9.T3M.wctValueOff i.val ≤ 48 := by
          unfold ClaudeWCT.W9.T3M.wctValueOff; split_ifs <;> omega
        omega)

theorem blkOff_bound (k : Fin 9) (c : Nat) (hc : c < 128) (l : Nat) (hl : l ≤ SharedV3.lastLevel k.val) :
    V3.regionOffset k.val + SharedV3.blkOff c l + 64 ≤ 7696 := by
  have hr := regionOffset_le k
  unfold SharedV3.blkOff
  split_ifs with h5
  · have : SigGolfCandidate.Research.SharedPathPacking.block c l + 64 ≤ 640 := PairedReadout.block_bound ⟨c, hc⟩ l h5
    omega
  · have hl5 : l = 5 := by unfold SharedV3.lastLevel at hl; split_ifs at hl <;> omega
    have hk : k.val ≠ 0 := by
      intro hk; rw [hk] at hl; unfold SharedV3.lastLevel SharedV3.first at hl; simp at hl; omega
    have := k.isLt
    unfold V3.regionOffset at hr ⊢
    omega

theorem pathReadout_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (raw : Child) (path : Nat → Digest) (p3 p2 : Digest)
    (h : PathReadout (Paired.witEnc output w) k raw path p3 p2) :
    PathReadout (Paired.witEncN output w) k raw path p3 p2 := by
  have hc := SharedV3.physical_lt k.val raw.val raw.isLt
  have hr := regionOffset_le k
  have hl3 : 3 ≤ SharedV3.lastLevel k.val := by unfold SharedV3.lastLevel; split_ifs <;> omega
  refine ⟨fun l hl => Eq.trans ?_ (h.headerPads l hl), fun l hl hne hne3 hne2 => Eq.trans ?_ (h.nodePads l hl hne hne3 hne2),
    Eq.trans ?_ h.nodePad3, Eq.trans ?_ h.nodePad2, fun l hl => Eq.trans ?_ (h.siblings l hl), Eq.trans ?_ h.topOther⟩
  · unfold SharedV3.nodeHPad SharedV3.nodeTw
    have := blkOff_bound k _ hc l hl
    split_ifs
    all_goals first
      | exact congrArg (fun d : Digest => d.extractLsb' 64 64) (wdigM_witEncN_low output w _ (by omega))
      | rfl
  · unfold SharedV3.nodePad
    have := blkOff_bound k _ hc l hl
    exact wdigM_witEncN_low output w _ (by omega)
  · unfold SharedV3.nodePad
    have := blkOff_bound k _ hc 3 hl3
    exact wdigM_witEncN_low output w _ (by omega)
  · unfold SharedV3.nodePad
    have := blkOff_bound k _ hc 2 (by omega)
    exact wdigM_witEncN_low output w _ (by omega)
  · unfold SharedV3.sibling SharedV3.sibOff
    have := blkOff_bound k _ hc l hl
    exact wdigM_witEncN_low output w _ (by
      have : 48 * (1 - SharedV3.physical k.val raw.val / 2 ^ l % 2) ≤ 48 := by omega
      omega)
  · unfold SharedV3.topOther SharedV3.topOtherOff SharedV3.handR SharedV3.handL
    exact wdigM_witEncN_low output w _ (by split_ifs <;> omega)

theorem initialPair_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    SharedV3.initialPair (Paired.witEncN output w) = SharedV3.initialPair (Paired.witEnc output w) := by
  unfold SharedV3.initialPair SharedV3.leafPad V3.leafPad
  rw [wdigM_witEncN_low output w (V3.regionOffset 0 + 672) (by unfold V3.regionOffset; omega),
    wdigM_witEncN_low output w (V3.regionOffset 0 + 160) (by unfold V3.regionOffset; omega)]



/-! U16b: the FTS forest reads only bytes below 7696, so it reads the same on `witEncG`. -/
theorem wdigM_witEncG_low (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (off : Nat) (h : off + 16 ≤ 7696) :
    W9Machine.wdig (Paired.witEncG output w) off = W9Machine.wdig (Paired.witEnc output w) off :=
  (extract_witEncG_low output w off 16 128 (by omega) (by omega)).trans (wdigM_witEncN_low output w off h)

theorem chainReadout_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (word : Rank) (values : Fin 6 → Digest)
    (h : ChainReadout (Paired.witEnc output w) k word values) :
    ChainReadout (Paired.witEncG output w) k word values := by
  have hr := regionOffset_le k
  refine ⟨fun i hi => Eq.trans ?_ (h.padA i hi), fun i => Eq.trans ?_ (h.padB i), fun i hi => Eq.trans ?_ (h.padC i hi),
    fun i => Eq.trans ?_ (h.reveal i)⟩
  · have hb := PairedReadout.chain_field_bound i hi
    unfold V3.chainPadA V3.chainOffset
    exact wdigM_witEncG_low output w _ (by omega)
  · -- C52: chain 0's header high word (`+640+24`, the leaf header-high pad) too
    have hb : ClaudeWCT.W9.T3M.wctChainOff i.val ≤ 640 := by
      unfold ClaudeWCT.W9.T3M.wctChainOff; split_ifs <;> omega
    unfold V3.chainPadB V3.chainOffset
    exact (extract_witEncG_low output w _ 8 64 le_rfl (by omega)).trans
      (extract_witEncN_out output w _ 8 64 le_rfl (Or.inl (by omega)))
  · have hb := PairedReadout.chain_field_bound i hi
    unfold V3.chainPadC V3.chainOffset
    exact wdigM_witEncG_low output w _ (by omega)
  · have hb : ClaudeWCT.W9.T3M.wctChainOff i.val ≤ 640 := by
      unfold ClaudeWCT.W9.T3M.wctChainOff; split_ifs <;> omega
    have hi := i.isLt
    unfold V3.reveal V3.chainOffset
    split_ifs
    · exact wdigM_witEncG_low output w _ (by unfold V3.leafSlot; split_ifs <;> omega)
    · exact wdigM_witEncG_low output w _ (by
        have : ClaudeWCT.W9.T3M.wctValueOff i.val ≤ 48 := by
          unfold ClaudeWCT.W9.T3M.wctValueOff; split_ifs <;> omega
        omega)

theorem pathReadout_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (raw : Child) (path : Nat → Digest) (p3 p2 : Digest)
    (h : PathReadout (Paired.witEnc output w) k raw path p3 p2) :
    PathReadout (Paired.witEncG output w) k raw path p3 p2 := by
  have hc := SharedV3.physical_lt k.val raw.val raw.isLt
  have hr := regionOffset_le k
  have hl3 : 3 ≤ SharedV3.lastLevel k.val := by unfold SharedV3.lastLevel; split_ifs <;> omega
  refine ⟨fun l hl => Eq.trans ?_ (h.headerPads l hl), fun l hl hne hne3 hne2 => Eq.trans ?_ (h.nodePads l hl hne hne3 hne2),
    Eq.trans ?_ h.nodePad3, Eq.trans ?_ h.nodePad2, fun l hl => Eq.trans ?_ (h.siblings l hl), Eq.trans ?_ h.topOther⟩
  · unfold SharedV3.nodeHPad SharedV3.nodeTw
    have := blkOff_bound k _ hc l hl
    split_ifs
    all_goals first
      | exact congrArg (fun d : Digest => d.extractLsb' 64 64) (wdigM_witEncG_low output w _ (by omega))
      | rfl
  · unfold SharedV3.nodePad
    have := blkOff_bound k _ hc l hl
    exact wdigM_witEncG_low output w _ (by omega)
  · unfold SharedV3.nodePad
    have := blkOff_bound k _ hc 3 hl3
    exact wdigM_witEncG_low output w _ (by omega)
  · unfold SharedV3.nodePad
    have := blkOff_bound k _ hc 2 (by omega)
    exact wdigM_witEncG_low output w _ (by omega)
  · unfold SharedV3.sibling SharedV3.sibOff
    have := blkOff_bound k _ hc l hl
    exact wdigM_witEncG_low output w _ (by
      have : 48 * (1 - SharedV3.physical k.val raw.val / 2 ^ l % 2) ≤ 48 := by omega
      omega)
  · unfold SharedV3.topOther SharedV3.topOtherOff SharedV3.handR SharedV3.handL
    exact wdigM_witEncG_low output w _ (by split_ifs <;> omega)

theorem initialPair_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    SharedV3.initialPair (Paired.witEncG output w) = SharedV3.initialPair (Paired.witEnc output w) := by
  unfold SharedV3.initialPair SharedV3.leafPad V3.leafPad
  rw [wdigM_witEncG_low output w (V3.regionOffset 0 + 672) (by unfold V3.regionOffset; omega),
    wdigM_witEncG_low output w (V3.regionOffset 0 + 160) (by unfold V3.regionOffset; omega)]



/-! ### E8: the verifier's forest on `witEncF` (the 9 FTS nonces in the level-3 pads) -/

/-- A region-relative read window `[o, o + len)` of child `j`'s readouts avoids its level-3 nonce word. -/
def winFree (j o len : Nat) : Prop :=
  (o + len ≤ SharedV3.blkOff j 3 + 32 ∨ SharedV3.blkOff j 3 + 40 ≤ o) ∧ o + len ≤ 848
instance (j o len : Nat) : Decidable (winFree j o len) := by unfold winFree; infer_instance

set_option maxRecDepth 100000 in
theorem win_path : ∀ j : Fin 128, ∀ l : Fin 6,
    winFree j.val (SharedV3.sibOff j.val l.val) 16 ∧
    (l.val ≠ 3 → winFree j.val (SharedV3.blkOff j.val l.val + 32) 16) ∧
    (l.val < 4 → winFree j.val (SharedV3.blkOff j.val l.val + 16) 16) := by decide +kernel
set_option maxRecDepth 100000 in
theorem win_chain : ∀ j : Fin 128, ∀ i : Fin 6,
    winFree j.val (ClaudeWCT.W9.T3M.wctChainOff i.val + ClaudeWCT.W9.T3M.wctPad0Off i.val) 16 ∧
    winFree j.val (ClaudeWCT.W9.T3M.wctChainOff i.val + 24) 8 ∧
    winFree j.val (ClaudeWCT.W9.T3M.wctChainOff i.val + ClaudeWCT.W9.T3M.wctPad1Off i.val) 16 ∧
    winFree j.val (V3.leafSlot i.val) 16 ∧
    winFree j.val (ClaudeWCT.W9.T3M.wctChainOff i.val + ClaudeWCT.W9.T3M.wctValueOff i.val) 16 := by decide +kernel
set_option maxRecDepth 100000 in
theorem win_hand : ∀ j : Fin 128, winFree j.val 160 16 ∧ winFree j.val 672 16 := by decide +kernel

theorem rawChild_mod (output : HashOutput) (k : Fin 9) :
    rawChildFromOutput output ⟨k.val % 9, Nat.mod_lt _ (by decide)⟩ = rawChildFromOutput output k := by
  congr 1; exact Fin.ext (Nat.mod_eq_of_lt k.isLt)

/-- A read window of coordinate `k`'s region avoiding its own nonce word avoids all nine. -/
theorem region_free (output : HashOutput) (k : Fin 9) (o len : Nat)
    (h : winFree (SharedV3.physical k.val (rawChildFromOutput output k).val) o len) :
    ∀ c < 9, V3.regionOffset k.val + o + len ≤ Paired.ftsNoncePos output c ∨
      Paired.ftsNoncePos output c + 8 ≤ V3.regionOffset k.val + o := by
  intro c hc
  have hb := PairedReadout.block_bound ⟨SharedV3.physical c
    (rawChildFromOutput output ⟨c % 9, Nat.mod_lt _ (by decide)⟩).val,
    SharedV3.physical_lt _ _ (Fin.isLt _)⟩ 3 (by decide)
  dsimp only at hb
  have hk := k.isLt
  unfold winFree at h
  by_cases he : c = k.val
  · subst he
    have hr := rawChild_mod output k
    unfold Paired.ftsNoncePos
    rw [hr]
    omega
  · unfold Paired.ftsNoncePos SharedV3.blkOff at *
    simp only [show (3:Nat) < 5 by decide, ↓reduceIte] at *
    unfold V3.regionOffset
    rcases Nat.lt_or_gt_of_ne he with h' | h'
    · left; omega
    · right; omega

theorem wdigF_region (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (k : Fin 9) (o : Nat)
    (h : winFree (SharedV3.physical k.val (rawChildFromOutput output k).val) o 16) :
    W9Machine.wdig (Paired.witEncF output w) (V3.regionOffset k.val + o) =
      W9Machine.wdig (Paired.witEncG output w) (V3.regionOffset k.val + o) := by
  have := region_free output k o 16 h
  have hr := regionOffset_le k
  exact PairedNonce.extract_witEncF_free output w _ 16 128 (by omega) (fun c hc => by have := this c hc; omega)

theorem chainReadout_witEncF (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (word : Rank) (values : Fin 6 → Digest)
    (h : ChainReadout (Paired.witEncG output w) k word values) :
    ChainReadout (Paired.witEncF output w) k word values := by
  have hj := SharedV3.physical_lt k.val (rawChildFromOutput output k).val (Fin.isLt _)
  refine ⟨fun i hi => Eq.trans ?_ (h.padA i hi), fun i => Eq.trans ?_ (h.padB i), fun i hi => Eq.trans ?_ (h.padC i hi),
    fun i => Eq.trans ?_ (h.reveal i)⟩
  · unfold V3.chainPadA V3.chainOffset
    rw [Nat.add_assoc]
    exact wdigF_region output w k _ (win_chain ⟨_, hj⟩ i).1
  · unfold V3.chainPadB V3.chainOffset
    have := region_free output k _ 8 (win_chain ⟨_, hj⟩ i).2.1
    have hr := regionOffset_le k
    rw [Nat.add_assoc]
    exact PairedNonce.extract_witEncF_free output w _ 8 64 le_rfl (fun c hc => by have := this c hc; omega)
  · unfold V3.chainPadC V3.chainOffset
    rw [Nat.add_assoc]
    exact wdigF_region output w k _ (win_chain ⟨_, hj⟩ i).2.2.1
  · unfold V3.reveal V3.chainOffset
    split_ifs
    · exact wdigF_region output w k _ (win_chain ⟨_, hj⟩ i).2.2.2.1
    · rw [Nat.add_assoc]
      exact wdigF_region output w k _ (win_chain ⟨_, hj⟩ i).2.2.2.2

theorem nodePad3_witEncF (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (k : Fin 9)
    (hG : SharedV3.nodePad (Paired.witEncG output w) k.val (SharedV3.physical k.val (rawChildFromOutput output k).val) 3 = 0) :
    SharedV3.nodePad (Paired.witEncF output w) k.val (SharedV3.physical k.val (rawChildFromOutput output k).val) 3 =
      nDig (w.ftsNonces.getD k.val 0) := by
  have hpos : V3.regionOffset k.val + SharedV3.blkOff (SharedV3.physical k.val (rawChildFromOutput output k).val) 3 + 32 =
      Paired.ftsNoncePos output k.val := by
    unfold Paired.ftsNoncePos; rw [rawChild_mod]
  have hlo := PairedNonce.witEncF_nonce_lo output w k.val k.isLt
  have hhi := PairedNonce.witEncF_nonce_hi output w k.val k.isLt
  have elo : (SharedV3.nodePad (Paired.witEncF output w) k.val
      (SharedV3.physical k.val (rawChildFromOutput output k).val) 3).extractLsb' 0 64 =
      BitVec.ofNat 64 (w.ftsNonces.getD k.val 0) := by
    unfold SharedV3.nodePad; rw [hpos, W9Machine.wdig_lo]; exact hlo
  have ehi : (SharedV3.nodePad (Paired.witEncF output w) k.val
      (SharedV3.physical k.val (rawChildFromOutput output k).val) 3).extractLsb' 64 64 = 0 := by
    unfold SharedV3.nodePad; rw [hpos, PairedReadout.wdig_hi_extract, hhi, ← PairedReadout.wdig_hi_extract, ← hpos]
    have := congrArg (fun d : Digest => d.extractLsb' 64 64) hG
    simp only [SharedV3.nodePad] at this
    rw [show (BitVec.extractLsb' 64 64 (0 : Digest)) = 0 from rfl] at this
    exact this
  generalize SharedV3.nodePad (Paired.witEncF output w) k.val
    (SharedV3.physical k.val (rawChildFromOutput output k).val) 3 = d at elo ehi ⊢
  unfold nDig
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat elo
  have h2 := congrArg BitVec.toNat ehi
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero,
    Nat.div_one] at h1 h2
  have hd := d.isLt
  have hz : (0 : BitVec 64).toNat = 0 := rfl
  rw [hz] at h2
  rw [BitVec.toNat_ofNat]
  simp only [Nat.reducePow] at h1 h2 hd ⊢
  omega

theorem pathReadout_witEncF (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (k : Fin 9) :
    PathReadout (Paired.witEncF output w) k (rawChildFromOutput output k) (coordinatePath w.signature.forest k)
      (nDig (w.ftsNonces.getD k.val 0)) := by
  have hG := pathReadout_witEncG output w k _ _ _ _ (pathReadout_witEnc output w k)
  have hj := SharedV3.physical_lt k.val (rawChildFromOutput output k).val (Fin.isLt _)
  have hW : SharedV3.nodePad (Paired.witEnc output w) k.val
      (SharedV3.physical k.val (rawChildFromOutput output k).val) 3 = 0 :=
    PairedReadout.nodePad_witEnc output w k 3 (by unfold SharedV3.lastLevel; split <;> omega) (by decide)
  refine ⟨fun l hl => ?_, fun l hl hne hne3 hne2 => ?_, ?_, ?_, fun l hl => ?_, ?_⟩
  · have := hG.headerPads l hl
    have hl6 : l < 6 := by unfold SharedV3.lastLevel at hl; split at hl <;> omega
    unfold SharedV3.nodeHPad SharedV3.nodeTw at this ⊢
    split_ifs at this ⊢ with h4
    · rw [Nat.add_assoc, wdigF_region output w k _ ((win_path ⟨_, hj⟩ ⟨l, hl6⟩).2.2 h4), ← Nat.add_assoc]
      exact this
    · exact this
  · have := hG.nodePads l hl hne hne3 hne2
    have hl6 : l < 6 := by unfold SharedV3.lastLevel at hl; split at hl <;> omega
    unfold SharedV3.nodePad at this ⊢
    rw [Nat.add_assoc, wdigF_region output w k _ ((win_path ⟨_, hj⟩ ⟨l, hl6⟩).2.1 hne3), ← Nat.add_assoc]
    exact this
  · exact nodePad3_witEncF output w k (hG.nodePad3.trans hW)
  · have := hG.nodePad2
    unfold SharedV3.nodePad at this ⊢
    rw [Nat.add_assoc, wdigF_region output w k _ ((win_path ⟨_, hj⟩ ⟨2, by decide⟩).2.1 (by decide)),
      ← Nat.add_assoc]
    exact this
  · have := hG.siblings l hl
    have hl6 : l < 6 := by unfold SharedV3.lastLevel at hl; split at hl <;> omega
    unfold SharedV3.sibling at this ⊢
    rw [wdigF_region output w k _ (win_path ⟨_, hj⟩ ⟨l, hl6⟩).1]
    exact this
  · have := hG.topOther
    refine Eq.trans ?_ this
    unfold SharedV3.topOther SharedV3.topOtherOff SharedV3.handR SharedV3.handL
    have hk := k.isLt
    by_cases h8 : k.val = 8
    · have hr : V3.regionOffset k.val = 80 := by unfold V3.regionOffset; omega
      rw [if_pos (show k.val + 1 = 9 by omega), if_pos (show k.val + 1 = 9 by omega), hr]
      unfold W9Machine.wdig
      split_ifs
      · exact PairedNonce.extract_witEncF_free output w _ 16 128 (by omega) (fun c hc => Or.inl (by
          have := PairedNonce.ftsNoncePos_ge output c hc; omega))
      · exact PairedNonce.extract_witEncF_free output w _ 16 128 (by omega) (fun c hc => Or.inl (by
          have := PairedNonce.ftsNoncePos_ge output c hc; omega))
    · let k1 : Fin 9 := ⟨k.val + 1, by omega⟩
      have hj1 := SharedV3.physical_lt k1.val (rawChildFromOutput output k1).val (Fin.isLt _)
      have hr1 : V3.regionOffset k.val = V3.regionOffset k1.val + 848 := by
        unfold V3.regionOffset; dsimp only [k1]; omega
      have hh := win_hand ⟨_, hj1⟩
      rw [if_neg (show ¬ k.val + 1 = 9 by omega), if_neg (show ¬ k.val + 1 = 9 by omega)]
      split_ifs with hd
      · have e : V3.regionOffset k.val + 160 - 848 = V3.regionOffset k1.val + 160 := by omega
        rw [e]; exact wdigF_region output w k1 160 hh.1
      · have e : V3.regionOffset k.val + 672 - 848 = V3.regionOffset k1.val + 672 := by omega
        rw [e]; exact wdigF_region output w k1 672 hh.2

theorem initialPair_witEncF (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    SharedV3.initialPair (Paired.witEncF output w) = SharedV3.initialPair (Paired.witEncG output w) := by
  have hj := SharedV3.physical_lt 0 (rawChildFromOutput output 0).val (Fin.isLt _)
  have hh := win_hand ⟨_, hj⟩
  unfold SharedV3.initialPair SharedV3.leafPad V3.leafPad
  have h1 := wdigF_region output w 0 672 hh.2
  have h2 := wdigF_region output w 0 160 hh.1
  simp only [Fin.val_zero] at h1 h2
  rw [h1, h2]

/-- E8: the verifier's FTS forest on the expander's output `witEncF` is the scheme's `recoverForestN` with the
witness's nonces. -/
theorem forest_witEncF (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (index : Nat) (hi : index < 2 ^ 31) :
    SharedV3.forest (Paired.witEncF output witness) index (rawChildFromOutput output)
      (fun k => ClaudeWCT.WCT9.embed (forestRank output k.val)) =
      recoverForestN index (forestSelectionFromOutput output) (forestWordsFromOutput output)
        witness.signature.forest witness.ftsNonces [] := by
  have hp : ∀ k, PathReadout (Paired.witEncF output witness) k
      (coordinateRaw (forestSelectionFromOutput output) k) (coordinatePath witness.signature.forest k)
      (nDig (witness.ftsNonces.getD k.val 0)) (pad16 k.val (([] : List Nat).getD k.val 0)) := by
    intro k; rw [coordinateRaw_output]
    have e : pad16 k.val (([] : List Nat).getD k.val 0) = 0 := by
      unfold pad16 nDig; split_ifs <;> rfl
    rw [e]
    exact pathReadout_witEncF output witness k
  have h := forest_canonicalN (Paired.witEncF output witness) index hi
    (forestSelectionFromOutput output) (forestWordsFromOutput output) witness.signature.forest witness.ftsNonces []
    ((initialPair_witEncF output witness).trans ((initialPair_witEncG output witness).trans
      (PairedReadout.initialPair_witEnc output witness)))
    (fun k => chainReadout_witEncF output witness k _ _
      (chainReadout_witEncG output witness k _ _ (chainReadout_witEnc output witness k _))) hp
  simpa only [coordinateRaw_output, coordinateWord_output] using h

/-! ### Y5 #1: the verifier's forest on `witEncF16` (the 4 heap-16..31 nonces in the level-2 pads of coordinates 0..3) -/

/-- A region-relative read window `[o, o + len)` of child `j`'s readouts avoids its level-2 nonce word. -/
def winFree16 (j o len : Nat) : Prop :=
  (o + len ≤ SharedV3.blkOff j 2 + 32 ∨ SharedV3.blkOff j 2 + 40 ≤ o) ∧ o + len ≤ 848
instance (j o len : Nat) : Decidable (winFree16 j o len) := by unfold winFree16; infer_instance

set_option maxRecDepth 100000 in
theorem win_path16 : ∀ j : Fin 128, ∀ l : Fin 6,
    winFree16 j.val (SharedV3.sibOff j.val l.val) 16 ∧
    (l.val ≠ 2 → winFree16 j.val (SharedV3.blkOff j.val l.val + 32) 16) ∧
    (l.val < 4 → winFree16 j.val (SharedV3.blkOff j.val l.val + 16) 16) := by decide +kernel
set_option maxRecDepth 100000 in
theorem win_chain16 : ∀ j : Fin 128, ∀ i : Fin 6,
    winFree16 j.val (ClaudeWCT.W9.T3M.wctChainOff i.val + ClaudeWCT.W9.T3M.wctPad0Off i.val) 16 ∧
    winFree16 j.val (ClaudeWCT.W9.T3M.wctChainOff i.val + 24) 8 ∧
    winFree16 j.val (ClaudeWCT.W9.T3M.wctChainOff i.val + ClaudeWCT.W9.T3M.wctPad1Off i.val) 16 ∧
    winFree16 j.val (V3.leafSlot i.val) 16 ∧
    winFree16 j.val (ClaudeWCT.W9.T3M.wctChainOff i.val + ClaudeWCT.W9.T3M.wctValueOff i.val) 16 := by decide +kernel
set_option maxRecDepth 100000 in
theorem win_hand16 : ∀ j : Fin 128, winFree16 j.val 160 16 ∧ winFree16 j.val 672 16 := by decide +kernel

/-- A read window of coordinate `k`'s region avoiding its own level-2 nonce word avoids all four. -/
theorem region_free16 (output : HashOutput) (k : Fin 9) (o len : Nat)
    (h : winFree16 (SharedV3.physical k.val (rawChildFromOutput output k).val) o len) :
    ∀ c < 4, V3.regionOffset k.val + o + len ≤ Paired.ftsNonce16Pos output c ∨
      Paired.ftsNonce16Pos output c + 8 ≤ V3.regionOffset k.val + o := by
  intro c hc
  have hb := PairedReadout.block_bound ⟨SharedV3.physical c
    (rawChildFromOutput output ⟨c % 9, Nat.mod_lt _ (by decide)⟩).val,
    SharedV3.physical_lt _ _ (Fin.isLt _)⟩ 2 (by decide)
  dsimp only at hb
  have hk := k.isLt
  unfold winFree16 at h
  by_cases he : c = k.val
  · subst he
    have hr := rawChild_mod output k
    unfold Paired.ftsNonce16Pos
    rw [hr]
    omega
  · unfold Paired.ftsNonce16Pos SharedV3.blkOff at *
    simp only [show (2:Nat) < 5 by decide, ↓reduceIte] at *
    unfold V3.regionOffset
    rcases Nat.lt_or_gt_of_ne he with h' | h'
    · left; omega
    · right; omega

/-- Coordinates `4..8` hold no heap-16..31 nonce: every window of their region avoids all four. -/
theorem region_free16_off (output : HashOutput) (k : Fin 9) (hk4 : 4 ≤ k.val) (o len : Nat) (hl : o + len ≤ 848) :
    ∀ c < 4, V3.regionOffset k.val + o + len ≤ Paired.ftsNonce16Pos output c ∨
      Paired.ftsNonce16Pos output c + 8 ≤ V3.regionOffset k.val + o := by
  intro c hc
  have hb := PairedReadout.block_bound ⟨SharedV3.physical c
    (rawChildFromOutput output ⟨c % 9, Nat.mod_lt _ (by decide)⟩).val,
    SharedV3.physical_lt _ _ (Fin.isLt _)⟩ 2 (by decide)
  dsimp only at hb
  have hk := k.isLt
  unfold Paired.ftsNonce16Pos SharedV3.blkOff V3.regionOffset
  simp only [show (2:Nat) < 5 by decide, ↓reduceIte]
  left; omega

theorem wdigF16_window (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (A : Nat)
    (hA : A + 16 ≤ 21756)
    (h : ∀ c < 4, A + 16 ≤ Paired.ftsNonce16Pos output c ∨ Paired.ftsNonce16Pos output c + 8 ≤ A) :
    W9Machine.wdig (Paired.witEncF16 output w) A = W9Machine.wdig (Paired.witEncF output w) A :=
  PairedNonce16.extract_witEncF16_free output w _ 16 128 (by omega) h

theorem wdigF16_region (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (k : Fin 9) (o : Nat)
    (h : winFree16 (SharedV3.physical k.val (rawChildFromOutput output k).val) o 16) :
    W9Machine.wdig (Paired.witEncF16 output w) (V3.regionOffset k.val + o) =
      W9Machine.wdig (Paired.witEncF output w) (V3.regionOffset k.val + o) := by
  have := region_free16 output k o 16 h
  have hr := regionOffset_le k
  exact PairedNonce16.extract_witEncF16_free output w _ 16 128 (by omega) (fun c hc => by have := this c hc; omega)

theorem chainReadout_witEncF16 (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (word : Rank) (values : Fin 6 → Digest)
    (h : ChainReadout (Paired.witEncF output w) k word values) :
    ChainReadout (Paired.witEncF16 output w) k word values := by
  have hj := SharedV3.physical_lt k.val (rawChildFromOutput output k).val (Fin.isLt _)
  refine ⟨fun i hi => Eq.trans ?_ (h.padA i hi), fun i => Eq.trans ?_ (h.padB i), fun i hi => Eq.trans ?_ (h.padC i hi),
    fun i => Eq.trans ?_ (h.reveal i)⟩
  · unfold V3.chainPadA V3.chainOffset
    rw [Nat.add_assoc]
    exact wdigF16_region output w k _ (win_chain16 ⟨_, hj⟩ i).1
  · unfold V3.chainPadB V3.chainOffset
    have := region_free16 output k _ 8 (win_chain16 ⟨_, hj⟩ i).2.1
    have hr := regionOffset_le k
    rw [Nat.add_assoc]
    exact PairedNonce16.extract_witEncF16_free output w _ 8 64 le_rfl (fun c hc => by have := this c hc; omega)
  · unfold V3.chainPadC V3.chainOffset
    rw [Nat.add_assoc]
    exact wdigF16_region output w k _ (win_chain16 ⟨_, hj⟩ i).2.2.1
  · unfold V3.reveal V3.chainOffset
    split_ifs
    · exact wdigF16_region output w k _ (win_chain16 ⟨_, hj⟩ i).2.2.2.1
    · rw [Nat.add_assoc]
      exact wdigF16_region output w k _ (win_chain16 ⟨_, hj⟩ i).2.2.2.2

theorem nodePad2_witEncF16 (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (k : Fin 9)
    (hk : k.val < 4)
    (hF : SharedV3.nodePad (Paired.witEncF output w) k.val (SharedV3.physical k.val (rawChildFromOutput output k).val) 2 = 0) :
    SharedV3.nodePad (Paired.witEncF16 output w) k.val (SharedV3.physical k.val (rawChildFromOutput output k).val) 2 =
      nDig (w.ftsNonces16.getD k.val 0) := by
  have hpos : V3.regionOffset k.val + SharedV3.blkOff (SharedV3.physical k.val (rawChildFromOutput output k).val) 2 + 32 =
      Paired.ftsNonce16Pos output k.val := by
    unfold Paired.ftsNonce16Pos; rw [rawChild_mod]
  have hb := PairedNonce16.ftsNonce16Pos_lt output k.val k.isLt
  have hlo := PairedNonce16.witEncF16_nonce_lo output w k.val hk
  have hhi : (Paired.witEncF16 output w).extractLsb' (8 * (Paired.ftsNonce16Pos output k.val + 8)) (8 * 8) =
      (Paired.witEncF output w).extractLsb' (8 * (Paired.ftsNonce16Pos output k.val + 8)) (8 * 8) := by
    apply PairedNonce16.witEncF16_extract_free output w _ 8 (by omega)
    intro c' hc'
    by_cases hne : c' = k.val
    · subst hne; omega
    · have := PairedNonce16.ftsNonce16Pos_self_disjoint output k.val c' k.isLt (by omega) (Ne.symm hne)
      omega
  have elo : (SharedV3.nodePad (Paired.witEncF16 output w) k.val
      (SharedV3.physical k.val (rawChildFromOutput output k).val) 2).extractLsb' 0 64 =
      BitVec.ofNat 64 (w.ftsNonces16.getD k.val 0) := by
    unfold SharedV3.nodePad; rw [hpos, W9Machine.wdig_lo]; exact hlo
  have ehi : (SharedV3.nodePad (Paired.witEncF16 output w) k.val
      (SharedV3.physical k.val (rawChildFromOutput output k).val) 2).extractLsb' 64 64 = 0 := by
    unfold SharedV3.nodePad; rw [hpos, PairedReadout.wdig_hi_extract, hhi, ← PairedReadout.wdig_hi_extract, ← hpos]
    have := congrArg (fun d : Digest => d.extractLsb' 64 64) hF
    simp only [SharedV3.nodePad] at this
    rw [show (BitVec.extractLsb' 64 64 (0 : Digest)) = 0 from rfl] at this
    exact this
  generalize SharedV3.nodePad (Paired.witEncF16 output w) k.val
    (SharedV3.physical k.val (rawChildFromOutput output k).val) 2 = d at elo ehi ⊢
  unfold nDig
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat elo
  have h2 := congrArg BitVec.toNat ehi
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero,
    Nat.div_one] at h1 h2
  have hd := d.isLt
  have hz : (0 : BitVec 64).toNat = 0 := rfl
  rw [hz] at h2
  rw [BitVec.toNat_ofNat]
  simp only [Nat.reducePow] at h1 h2 hd ⊢
  omega

theorem pathReadout_witEncF16 (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) (k : Fin 9) :
    PathReadout (Paired.witEncF16 output w) k (rawChildFromOutput output k) (coordinatePath w.signature.forest k)
      (nDig (w.ftsNonces.getD k.val 0)) (pad16 k.val (w.ftsNonces16.getD k.val 0)) := by
  have hF := pathReadout_witEncF output w k
  have hj := SharedV3.physical_lt k.val (rawChildFromOutput output k).val (Fin.isLt _)
  have hr := regionOffset_le k
  -- every 16-byte window of coordinate `k`'s region other than its own level-2 pad reads as in `witEncF`
  have hwin : ∀ o, winFree16 (SharedV3.physical k.val (rawChildFromOutput output k).val) o 16 →
      W9Machine.wdig (Paired.witEncF16 output w) (V3.regionOffset k.val + o) =
        W9Machine.wdig (Paired.witEncF output w) (V3.regionOffset k.val + o) :=
    fun o h => wdigF16_region output w k o h
  refine ⟨fun l hl => ?_, fun l hl hne hne3 hne2 => ?_, ?_, ?_, fun l hl => ?_, ?_⟩
  · have := hF.headerPads l hl
    have hl6 : l < 6 := by unfold SharedV3.lastLevel at hl; split at hl <;> omega
    unfold SharedV3.nodeHPad SharedV3.nodeTw at this ⊢
    split_ifs at this ⊢ with h4
    · rw [Nat.add_assoc, hwin _ ((win_path16 ⟨_, hj⟩ ⟨l, hl6⟩).2.2 h4), ← Nat.add_assoc]
      exact this
    · exact this
  · have := hF.nodePads l hl hne hne3 hne2
    have hl6 : l < 6 := by unfold SharedV3.lastLevel at hl; split at hl <;> omega
    unfold SharedV3.nodePad at this ⊢
    rw [Nat.add_assoc, hwin _ ((win_path16 ⟨_, hj⟩ ⟨l, hl6⟩).2.1 hne2), ← Nat.add_assoc]
    exact this
  · have := hF.nodePad3
    unfold SharedV3.nodePad at this ⊢
    rw [Nat.add_assoc, hwin _ ((win_path16 ⟨_, hj⟩ ⟨3, by decide⟩).2.1 (by decide)), ← Nat.add_assoc]
    exact this
  · by_cases hk : k.val < 4
    · unfold pad16; rw [if_pos hk]
      exact nodePad2_witEncF16 output w k hk hF.nodePad2
    · unfold pad16; rw [if_neg hk]
      have := hF.nodePad2
      unfold SharedV3.nodePad at this ⊢
      have hb := PairedReadout.block_bound ⟨_, hj⟩ 2 (by decide)
      dsimp only at hb
      have hbo : ∀ j, SharedV3.blkOff j 2 = SigGolfCandidate.Research.SharedPathPacking.block j 2 := fun j => by
        unfold SharedV3.blkOff; simp only [show (2:Nat) < 5 by decide, ↓reduceIte]
      have hro : V3.regionOffset k.val ≤ 6864 := by unfold V3.regionOffset; omega
      rw [wdigF16_window output w _ (by rw [hbo]; omega) (fun c hc => by
        have := region_free16_off output k (by omega)
          (SharedV3.blkOff (SharedV3.physical k.val (rawChildFromOutput output k).val) 2 + 32) 16
          (by rw [hbo]; omega) c hc
        omega)]
      exact this
  · have := hF.siblings l hl
    have hl6 : l < 6 := by unfold SharedV3.lastLevel at hl; split at hl <;> omega
    unfold SharedV3.sibling at this ⊢
    rw [hwin _ (win_path16 ⟨_, hj⟩ ⟨l, hl6⟩).1]
    exact this
  · have := hF.topOther
    refine Eq.trans ?_ this
    unfold SharedV3.topOther SharedV3.topOtherOff SharedV3.handR SharedV3.handL
    have hk := k.isLt
    by_cases h8 : k.val = 8
    · have hr8 : V3.regionOffset k.val = 80 := by unfold V3.regionOffset; omega
      rw [if_pos (show k.val + 1 = 9 by omega), if_pos (show k.val + 1 = 9 by omega), hr8]
      unfold W9Machine.wdig
      split_ifs
      · exact PairedNonce16.extract_witEncF16_free output w _ 16 128 (by omega) (fun c hc => Or.inl (by
          unfold Paired.ftsNonce16Pos V3.regionOffset; omega))
      · exact PairedNonce16.extract_witEncF16_free output w _ 16 128 (by omega) (fun c hc => Or.inl (by
          unfold Paired.ftsNonce16Pos V3.regionOffset; omega))
    · let k1 : Fin 9 := ⟨k.val + 1, by omega⟩
      have hj1 := SharedV3.physical_lt k1.val (rawChildFromOutput output k1).val (Fin.isLt _)
      have hr1 : V3.regionOffset k.val = V3.regionOffset k1.val + 848 := by
        unfold V3.regionOffset; dsimp only [k1]; omega
      have hh := win_hand16 ⟨_, hj1⟩
      rw [if_neg (show ¬ k.val + 1 = 9 by omega), if_neg (show ¬ k.val + 1 = 9 by omega)]
      split_ifs with hd
      · have e : V3.regionOffset k.val + 160 - 848 = V3.regionOffset k1.val + 160 := by omega
        rw [e]; exact wdigF16_region output w k1 160 hh.1
      · have e : V3.regionOffset k.val + 672 - 848 = V3.regionOffset k1.val + 672 := by omega
        rw [e]; exact wdigF16_region output w k1 672 hh.2

theorem initialPair_witEncF16 (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness) :
    SharedV3.initialPair (Paired.witEncF16 output w) = SharedV3.initialPair (Paired.witEncF output w) := by
  have hj := SharedV3.physical_lt 0 (rawChildFromOutput output 0).val (Fin.isLt _)
  have hh := win_hand16 ⟨_, hj⟩
  unfold SharedV3.initialPair SharedV3.leafPad V3.leafPad
  have h1 := wdigF16_region output w 0 672 hh.2
  have h2 := wdigF16_region output w 0 160 hh.1
  simp only [Fin.val_zero] at h1 h2
  rw [h1, h2]

/-- Y5 #1: the verifier's FTS forest on the expander's output `witEncF16` is the scheme's `recoverForestN` with the
witness's nonces of both ground levels. -/
theorem forest_witEncF16 (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (index : Nat) (hi : index < 2 ^ 31) :
    SharedV3.forest (Paired.witEncF16 output witness) index (rawChildFromOutput output)
      (fun k => ClaudeWCT.WCT9.embed (forestRank output k.val)) =
      recoverForestN index (forestSelectionFromOutput output) (forestWordsFromOutput output)
        witness.signature.forest witness.ftsNonces witness.ftsNonces16 := by
  have hp : ∀ k, PathReadout (Paired.witEncF16 output witness) k
      (coordinateRaw (forestSelectionFromOutput output) k) (coordinatePath witness.signature.forest k)
      (nDig (witness.ftsNonces.getD k.val 0)) (pad16 k.val (witness.ftsNonces16.getD k.val 0)) := by
    intro k; rw [coordinateRaw_output]
    exact pathReadout_witEncF16 output witness k
  have h := forest_canonicalN (Paired.witEncF16 output witness) index hi
    (forestSelectionFromOutput output) (forestWordsFromOutput output) witness.signature.forest witness.ftsNonces
    witness.ftsNonces16
    ((initialPair_witEncF16 output witness).trans ((initialPair_witEncF output witness).trans
      ((initialPair_witEncG output witness).trans (PairedReadout.initialPair_witEnc output witness))))
    (fun k => chainReadout_witEncF16 output witness k _ _ (chainReadout_witEncF output witness k _ _
      (chainReadout_witEncG output witness k _ _ (chainReadout_witEnc output witness k _)))) hp
  simpa only [coordinateRaw_output, coordinateWord_output] using h
end W9Drv.SharedCanonical

/-! ### HonestN 8: the expander's re-derived top nonces are the keygen nonces (interface with r3-lean-nonsec)
`topHonestNonce answers index k` is r3n's `WCT9.honestNonce answers 0 (route index 0).2 k ((route index 0).1 / 2^(k+1))`
unfolded at `lay = 0, k < 11` (`unfold honestNonce; rw [if_pos ⟨rfl, hk⟩]`). -/
namespace ClaudeWCT.WCT9
open OracleComp OracleSpec SigGolfCandidate.T3 SigGolfCandidate.T3.Correctness
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- The keygen (nonce-searched) nonce of the level-`k + 1` top node on the path of `index`'s top leaf. -/
noncomputable def topHonestNonce (answers : Answers) (index k : Nat) : Nat :=
  (evalWithAnswerFn answers (topNodeAt (k + 1) (2 ^ (height (0 : Layer) - k - 1) + (route index 0).1 / 2 ^ (k + 1))
    (treeValue (wotsTree answers 0 (route index 0).2) k (2 * ((route index 0).1 / 2 ^ (k + 1))))
    (treeValue (wotsTree answers 0 (route index 0).2) k (2 * ((route index 0).1 / 2 ^ (k + 1)) + 1)))).1

/-- Fold invariant: value on the honest path, and the honest nonces of the levels passed so far. -/
theorem eval_topFoldN_nonces_steps (answers : Answers) (sig : Signature) (index : Nat)
    (levels : List (List Digest)) (leaves : List Digest) (htree : TopTreeLevels answers leaves 12 levels)
    (hleaf : (route index 0).1 < 2 ^ 12)
    (hpath : ∀ j : Fin (height 0), j.val < 11 → (sig.layers 0).path j =
      treeValue levels j.val ((route index 0).1 / 2 ^ j.val ^^^ 1)) :
    let R := evalWithAnswerFn answers (((List.finRange (height 0)).take 11).foldlM (topStepN sig index)
      (treeValue levels 0 (route index 0).1, []))
    R.2.length = 11 ∧ ∀ k, k < 11 → R.2.getD k 0 =
      (evalWithAnswerFn answers (topNodeAt (k + 1) (2 ^ (12 - (k + 1)) + (route index 0).1 / 2 ^ (k + 1))
        (treeValue levels k (2 * ((route index 0).1 / 2 ^ (k + 1))))
        (treeValue levels k (2 * ((route index 0).1 / 2 ^ (k + 1)) + 1)))).1 := by
  intro R
  have hi := eval_foldlM_list_inv answers ((List.finRange (height 0)).take 11) (topStepN sig index)
    (fun i (st : Digest × List Nat) => st.1 = treeValue levels i ((route index 0).1 / 2 ^ i) ∧ st.2.length = i ∧
      ∀ k, k < i → st.2.getD k 0 =
        (evalWithAnswerFn answers (topNodeAt (k + 1) (2 ^ (12 - (k + 1)) + (route index 0).1 / 2 ^ (k + 1))
          (treeValue levels k (2 * ((route index 0).1 / 2 ^ (k + 1))))
          (treeValue levels k (2 * ((route index 0).1 / 2 ^ (k + 1)) + 1)))).1)
    (treeValue levels 0 (route index 0).1, []) ⟨by simp, rfl, fun k hk => absurd hk (by omega)⟩
    (fun i hi st hv => ?_)
  · have hl : ((List.finRange (height 0)).take 11).length = 11 := by decide
    rw [hl] at hi
    exact ⟨hi.2.1, hi.2.2⟩
  · have hi' : i < 11 := by
      have h' := hi
      simp only [List.length_take, List.length_finRange] at h'
      change i < min 11 12 at h'
      omega
    generalize hj : ((List.finRange (height 0)).take 11)[i]'hi = j
    have hjv : j.val = i := by
      subst hj
      simp [List.getElem_take]
    obtain ⟨hv1, hv2, hv3⟩ := hv
    have hp := hpath j (by omega)
    simp only [topStepN, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [hp, hv1, hjv, sibling_pair (fun k => treeValue levels i k), div_pow_succ]
    have hh : height (0 : Layer) - i - 1 = 12 - (i + 1) := by
      change 12 - i - 1 = 12 - (i + 1); omega
    rw [hh]
    refine ⟨?_, ?_, ?_⟩
    · have hn := htree.2.2 i (by omega) ((route index 0).1 / 2 ^ (i + 1))
        (by simpa only [Nat.zero_add] using
          div_pow_bound (height := 12) (start := 0) (level := i + 1) (by omega) (by simpa using hleaf))
      rw [topLevelNode_lt answers (level := i + 1) (by omega)] at hn
      simpa only [treeValue] using hn.symm
    · simp [hv2]
    · intro k hk
      by_cases hki : k < i
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact hv3 k hki
      · have hk' : k = i := by omega
        subst hk'
        rw [List.getD_append_right _ _ _ _ (by omega), hv2, Nat.sub_self]
        rfl

/-- Honest top layer (honest chain values for `digits`, honest path below the root): the expander's re-derived
nonces are the keygen nonces, `topHonestNonce`. -/
theorem topFoldN_nonces_honest (answers : Answers) (sig : Signature) (index : Nat) (hindex : index < 2 ^ 31)
    (digits : List Nat) (hvalid : Cost.ValidDigits 0 digits)
    (hvalues : ∀ i : Fin (chainCount 0), (sig.layers 0).values i =
      wotsValue answers 0 (route index 0).2 (route index 0).1 digits i.val)
    (hpath : ∀ j : Fin (height 0), j.val < 11 → (sig.layers 0).path j =
      treeValue (wotsTree answers 0 (route index 0).2) j.val ((route index 0).1 / 2 ^ j.val ^^^ 1)) :
    (evalWithAnswerFn answers (topFoldN sig index digits)).2.length = 11 ∧
      ∀ k, k < 11 → (evalWithAnswerFn answers (topFoldN sig index digits)).2.getD k 0 = topHonestNonce answers index k := by
  have ht : (route index 0).2 = 0 := route_top_tree index hindex
  have hleaf : (route index 0).1 < 2 ^ 12 := route_leaf_bound index 0
  have htree := builtTopTree_correct answers 0
  have hvalues' : ∀ i : Fin (chainCount 0), (sig.layers 0).values i =
      leafValue answers 0 0 (route index 0).1 digits i.val := by
    intro i; rw [hvalues i, ht, wotsValue_top]
  have hpath' : ∀ j : Fin (height 0), j.val < 11 → (sig.layers 0).path j =
      treeValue (builtTree answers 0 0) j.val ((route index 0).1 / 2 ^ j.val ^^^ 1) := by
    intro j hj; rw [hpath j hj, ht, wotsTree_top]
  have hends : evalWithAnswerFn answers (topEnds sig index digits) =
      (List.range (chainCount 0)).map (leafEnd answers 0 0 (route index 0).1) := by
    unfold topEnds
    rw [ht]
    exact eval_chains_honest answers 0 0 _ digits hvalid _ hvalues'
  have hroot : evalWithAnswerFn answers (SigGolfCandidate.T3.leafHash 0 (route index 0).2 (route index 0).1
      (evalWithAnswerFn answers (topEnds sig index digits))) =
      treeValue (builtTree answers 0 0) 0 (route index 0).1 := by
    rw [hends, ht, builtTree_leaf answers 0 0 _ hleaf]
    rfl
  have hs := eval_topFoldN_nonces_steps answers sig index _ _ htree hleaf hpath'
  have hf : evalWithAnswerFn answers (topFoldN sig index digits) =
      evalWithAnswerFn answers (((List.finRange (height 0)).take 11).foldlM (topStepN sig index)
        (treeValue (builtTree answers 0 0) 0 (route index 0).1, [])) := by
    unfold topFoldN
    simp only [evalWithAnswerFn_bind]
    rw [hroot]
  rw [hf]
  refine ⟨hs.1, fun k hk => ?_⟩
  rw [hs.2 k hk]
  unfold topHonestNonce
  rw [ht, wotsTree_top]
  have hh : height (0 : Layer) - k - 1 = 12 - (k + 1) := by change 12 - k - 1 = 12 - (k + 1); omega
  rw [hh]
end ClaudeWCT.WCT9

namespace SigGolfCandidate.Research.SharedForest
open OracleComp OracleSpec SigGolfCandidate.T3 ClaudeWCT.WCT9
open SigGolfCandidate.T3.Correctness (Answers)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- The recovered top nonces are the nonce fold of the recovered top digits. -/
theorem recoverHintedLayers_nonces (answers : Answers) (sig : Signature) (index : Nat) (other : Digest) :
    ∀ n, ∀ msg result,
      evalWithAnswerFn answers (recoverHintedLayers sig index other n msg) = some result →
      result.digits ≠ [] ∧
      result.nonces = (evalWithAnswerFn answers (topFoldN (mainSignature sig) index (result.digits.getD 0 []))).2 := by
  intro n
  induction n with
  | zero => intro msg result he; simp [recoverHintedLayers] at he
  | succ n ih =>
      intro msg result he
      simp only [recoverHintedLayers, evalWithAnswerFn_bind] at he
      split at he
      · rename_i counter digits low _
        by_cases hn0 : n = 0
        · subst n
          simp only [if_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at he
          subst result
          exact ⟨List.cons_ne_nil _ _, rfl⟩
        · simp only [hn0, if_false, evalWithAnswerFn_bind] at he
          split at he
          · rename_i previous hr
            simp only [evalWithAnswerFn_pure, Option.some.injEq] at he
            subst result
            obtain ⟨hne, hn⟩ := ih _ _ hr
            have hlen : 0 < previous.digits.length := List.length_pos_of_ne_nil hne
            refine ⟨List.append_ne_nil_of_left_ne_nil hne _, ?_⟩
            show previous.nonces = _
            rw [List.getD_append _ _ _ _ hlen]
            exact hn
          · simp only [evalWithAnswerFn_pure, reduceCtorEq] at he
      · simp only [evalWithAnswerFn_pure, reduceCtorEq] at he
end SigGolfCandidate.Research.SharedForest

/-! ### HonestN 9: the `Paired.witEnc` read lemmas used by the security side, for `witEncN` -/
namespace ClaudeWCT.W9.T3M.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.Research.SharedForest
open ClaudeWCT.W9.T3M.PairedNonce
open W9Drv.SharedCanonical (wdigM_witEncN_low regionOffset_le blkOff_bound)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem wvalueFor_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (lay : Layer) (digits : List Nat) (i : Fin (chainCount lay)) :
    wvalueFor (witEncN output w) lay digits i.val = (w.signature.layers lay).values i := by
  rw [← wvalueFor_witEnc output w lay digits i]
  unfold wvalueFor
  split
  · have h8 : 8320 ≤ leafBufferSlot lay i.val := by
      have : 8320 ≤ leafBufferBase lay := by fin_cases lay <;> decide
      unfold leafBufferSlot; split_ifs <;> omega
    exact wdig_witEncN_out output w _ (Or.inr h8)
  · unfold wvalue
    have := chainBlock_ge lay i.val
    exact wdig_witEncN_out output w _ (Or.inr (by omega))

theorem wpath_witEncN (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (lay : Layer) (j : Fin (height lay)) :
    wpath (witEncN output w) lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j.val = (w.signature.layers lay).path j := by
  rw [← wpath_witEnc output w lay j]
  by_cases hl : lay = 0
  · subst hl
    have hj : j.val < 12 := j.isLt
    unfold wpath SigGolfCandidate.T3M.sibOff
    split_ifs
    · have := top_window_free output j.val 0 hj (by decide) (by omega)
      exact wdig_witEncN_free output w _ (fun j' hj' => by have := this j' hj'; omega)
    · have := top_window_free output j.val 3 hj (by decide) (by omega)
      exact wdig_witEncN_free output w _ (fun j' hj' => by have := this j' hj'; omega)
  · unfold wpath
    have := merkleBlock_lower_ge lay hl (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j.val
    exact wdig_witEncN_out output w _ (Or.inr (by omega))

theorem wleafValue_witEncN (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (i : Fin 6) :
    wdig (witEncN output witness) (W9Machine.V3.regionOffset k.val + W9Machine.V3.leafSlot i.val) =
      coordinateValues witness.signature.forest k i := by
  have hr := regionOffset_le k
  have hi := i.isLt
  refine Eq.trans ?_ (wleafValue_witEnc output witness k i)
  exact wdigM_witEncN_low output witness _ (by unfold W9Machine.V3.leafSlot; split_ifs <;> omega)

theorem wchainValue_witEncN (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (i : Fin 6) :
    wdig (witEncN output witness) (W9Machine.V3.chainOffset k.val i.val + ClaudeWCT.W9.T3M.wctValueOff i.val) =
      coordinateValues witness.signature.forest k i := by
  have hr := regionOffset_le k
  -- C52: chain 0's block is at 640 (all chain blocks start at most there)
  have hb : ClaudeWCT.W9.T3M.wctChainOff i.val ≤ 640 := by
    unfold ClaudeWCT.W9.T3M.wctChainOff; split_ifs <;> omega
  have hv : ClaudeWCT.W9.T3M.wctValueOff i.val ≤ 48 := by
    unfold ClaudeWCT.W9.T3M.wctValueOff; split_ifs <;> omega
  refine Eq.trans ?_ (wchainValue_witEnc output witness k i)
  exact wdigM_witEncN_low output witness _ (by unfold W9Machine.V3.chainOffset; omega)

theorem wsibling_witEncN (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (level : Nat) (hl : level < W9Machine.SharedV3.lastLevel k.val + 1) :
    W9Machine.SharedV3.sibling (witEncN output witness) k.val
      (W9Machine.SharedV3.physical k.val (rawChildFromOutput output k).val) level =
      coordinatePath witness.signature.forest k level := by
  have hc := W9Machine.SharedV3.physical_lt k.val (rawChildFromOutput output k).val
    (rawChildFromOutput output k).isLt
  have hb := blkOff_bound k _ hc level (by omega)
  refine Eq.trans ?_ (wsibling_witEnc output witness k level hl)
  unfold W9Machine.SharedV3.sibling W9Machine.SharedV3.sibOff
  exact wdigM_witEncN_low output witness _ (by
    have : 48 * (1 - W9Machine.SharedV3.physical k.val (rawChildFromOutput output k).val / 2 ^ level % 2) ≤ 48 := by
      omega
    omega)

theorem wtopOther_witEncN (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) :
    W9Machine.SharedV3.topOther (witEncN output witness) k.val
      (W9Machine.SharedV3.physical k.val (rawChildFromOutput output k).val) =
      coordinatePath witness.signature.forest k (W9Machine.SharedV3.lastLevel k.val + 1) := by
  have hr := regionOffset_le k
  refine Eq.trans ?_ (wtopOther_witEnc output witness k)
  unfold W9Machine.SharedV3.topOther W9Machine.SharedV3.topOtherOff W9Machine.SharedV3.handR
    W9Machine.SharedV3.handL
  exact wdigM_witEncN_low output witness _ (by split_ifs <;> omega)

/-! U16b: the same read lemmas for the expand output `witEncG` (`witEncG = witEncN` away from the 9 ground words). -/
theorem wvalueFor_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (lay : Layer) (digits : List Nat) (i : Fin (chainCount lay)) :
    wvalueFor (witEncG output w) lay digits i.val = (w.signature.layers lay).values i := by
  rw [← wvalueFor_witEncN output w lay digits i]
  unfold wvalueFor
  split
  · exact wdig_witEncG_out output w _ (fun lay' hl' => leafBufferSlot_area_out lay lay' hl' i.val i.isLt)
  · unfold wvalue
    exact wdig_witEncG_out output w _ (fun lay' hl' => chainBlock_area_out lay lay' hl' i.val _
      (by unfold valueOff; split_ifs <;> omega))

theorem wpath_witEncG (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (lay : Layer) (j : Fin (height lay)) :
    wpath (witEncG output w) lay (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) lay).1 j.val = (w.signature.layers lay).path j := by
  rw [← wpath_witEncN output w lay j]
  by_cases hl : lay = 0
  · subst hl
    unfold wpath
    have := PairedReadout.topPlanSlot_le (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j.val
    have hm := merkleBlock_top (route (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 0).1 j.val
    exact wdig_G_low output w _ (by unfold SigGolfCandidate.T3M.sibOff; split_ifs <;> omega)
  · unfold wpath SigGolfCandidate.T3M.sibOff
    split_ifs
    · have := wdig_lower_window_G output w lay hl j.val 0 j.isLt (by decide) (fun h => by omega)
      simpa using this
    · have := wdig_lower_window_G output w lay hl j.val 3 j.isLt (by decide) (fun h => by omega)
      simpa using this

theorem wleafValue_witEncG (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (i : Fin 6) :
    wdig (witEncG output witness) (W9Machine.V3.regionOffset k.val + W9Machine.V3.leafSlot i.val) =
      coordinateValues witness.signature.forest k i := by
  have hr := regionOffset_le k
  have hi := i.isLt
  rw [wdig_G_low output witness _ (by unfold W9Machine.V3.leafSlot; split_ifs <;> omega)]
  exact wleafValue_witEncN output witness k i

theorem wchainValue_witEncG (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (i : Fin 6) :
    wdig (witEncG output witness) (W9Machine.V3.chainOffset k.val i.val + ClaudeWCT.W9.T3M.wctValueOff i.val) =
      coordinateValues witness.signature.forest k i := by
  have hr := regionOffset_le k
  -- C52: chain 0's block is at 640 (all chain blocks start at most there)
  have hb : ClaudeWCT.W9.T3M.wctChainOff i.val ≤ 640 := by
    unfold ClaudeWCT.W9.T3M.wctChainOff; split_ifs <;> omega
  have hv : ClaudeWCT.W9.T3M.wctValueOff i.val ≤ 48 := by
    unfold ClaudeWCT.W9.T3M.wctValueOff; split_ifs <;> omega
  rw [wdig_G_low output witness _ (by unfold W9Machine.V3.chainOffset; omega)]
  exact wchainValue_witEncN output witness k i

theorem wsibling_witEncG (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) (level : Nat) (hl : level < W9Machine.SharedV3.lastLevel k.val + 1) :
    W9Machine.SharedV3.sibling (witEncG output witness) k.val
      (W9Machine.SharedV3.physical k.val (rawChildFromOutput output k).val) level =
      coordinatePath witness.signature.forest k level := by
  have hc := W9Machine.SharedV3.physical_lt k.val (rawChildFromOutput output k).val
    (rawChildFromOutput output k).isLt
  have hb := blkOff_bound k _ hc level (by omega)
  rw [← wsibling_witEncN output witness k level hl]
  unfold W9Machine.SharedV3.sibling W9Machine.SharedV3.sibOff
  exact wdig_G_low output witness _ (by
    have : 48 * (1 - W9Machine.SharedV3.physical k.val (rawChildFromOutput output k).val / 2 ^ level % 2) ≤ 48 := by
      omega
    omega)

theorem wtopOther_witEncG (output : HashOutput) (witness : SigGolfCandidate.Research.SharedForest.Witness)
    (k : Fin 9) :
    W9Machine.SharedV3.topOther (witEncG output witness) k.val
      (W9Machine.SharedV3.physical k.val (rawChildFromOutput output k).val) =
      coordinatePath witness.signature.forest k (W9Machine.SharedV3.lastLevel k.val + 1) := by
  have hr := regionOffset_le k
  rw [← wtopOther_witEncN output witness k]
  unfold W9Machine.SharedV3.topOther W9Machine.SharedV3.topOtherOff W9Machine.SharedV3.handR
    W9Machine.SharedV3.handL
  exact wdig_G_low output witness _ (by split_ifs <;> omega)
end ClaudeWCT.W9.T3M.Paired

/-! ### HonestN 10: the witness nonces are the nonce fold of the expander's top digits -/
namespace ClaudeWCT.W9.T3M.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.T3.Correctness (Answers)
open SigGolfCandidate.Research.SharedForest
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem expandN_nonces_raw (answers : Answers) (message : Message) (pk : Digest)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness)
    (he : evalWithAnswerFn answers (expandN message pk sig) = some (output,w)) :
    ∃ result c,
      evalWithAnswerFn answers (recoverHintedLayers (fillTopSignature sig 0) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output))
        (((fillTopSignature sig 0).layers 0).path WCT9.topJ) 4
        (.pair (evalWithAnswerFn answers (recoverForest (WCT9.digestIndex output)
          (forestSelectionFromOutput output) (forestWordsFromOutput output) sig.forest)).1.1
          (evalWithAnswerFn answers (recoverForest (WCT9.digestIndex output)
          (forestSelectionFromOutput output) (forestWordsFromOutput output) sig.forest)).1.2)) = some result ∧
      w.signature = fillTopSignature sig c ∧ w.topNonces = result.nonces ∧
        (∀ lay, w.lowerNonces lay = result.lowerNonces.getD lay.val []) ∧
        w.ftsNonces = (evalWithAnswerFn answers (recoverForest (WCT9.digestIndex output)
          (forestSelectionFromOutput output) (forestWordsFromOutput output) sig.forest)).2.1 ∧
        w.ftsNonces16 = (evalWithAnswerFn answers (recoverForest (WCT9.digestIndex output)
          (forestSelectionFromOutput output) (forestWordsFromOutput output) sig.forest)).2.2 := by
  unfold expandN at he
  simp only [show (fillTopSignature sig 0).rho = sig.rho from rfl,
    show (fillTopSignature sig 0).forest = sig.forest from rfl,
    show (fillTopSignature sig 0).policyHints = sig.policyHints from rfl] at he
  by_cases hh : sig.policyHints.toNat ≥ 12288
  · simp only [hh, if_true, evalWithAnswerFn_pure, reduceCtorEq] at he
  · simp only [hh, if_false, evalWithAnswerFn_bind] at he
    cases hd : evalWithAnswerFn answers (sharedDigestSearch sig.rho message 0 WCT9.digestAttemptLimit) with
    | none => simp only [hd, evalWithAnswerFn_pure, reduceCtorEq] at he
    | some found =>
        obtain ⟨counter, N⟩ := found
        simp only [hd, evalWithAnswerFn_bind] at he
        let forest := evalWithAnswerFn answers (recoverForest (WCT9.digestIndex N)
          (forestSelectionFromOutput N) (forestWordsFromOutput N) sig.forest)
        cases hr : evalWithAnswerFn answers (recoverHintedLayers (fillTopSignature sig 0)
          (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) (((fillTopSignature sig 0).layers 0).path WCT9.topJ) 4
          (.pair forest.1.1 forest.1.2)) with
        | none =>
            dsimp only [forest] at hr
            simp only [hr, evalWithAnswerFn_pure, reduceCtorEq] at he
        | some result =>
            dsimp only [forest] at hr
            simp only [hr] at he
            by_cases hp : policyHintsValid (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) sig.policyHints result.digits result.lows = true
            · simp only [hp, Bool.not_true, Bool.false_eq_true, if_false] at he
              by_cases hk : result.root = pk
              · simp only [hk, if_true, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                exact ⟨result, 0, (by first | exact hr | rfl), rfl, rfl, fun _ => rfl, rfl, rfl⟩
              · simp only [hk, if_false, evalWithAnswerFn_bind] at he
                cases hc : evalWithAnswerFn answers (WCT9.searchTop (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex N)) result.foldedTop
                  (((fillTopSignature sig 0).layers 0).path WCT9.topJ) pk WCT9.searchFuel 1) with
                | none => simp only [hc, evalWithAnswerFn_pure, reduceCtorEq] at he
                | some c =>
                    simp only [hc, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at he
                    obtain ⟨rfl, rfl⟩ := he
                    exact ⟨result, c, (by first | exact hr | rfl), fillTopSignature_fillTopSignature sig 0 c, rfl,
                      fun _ => rfl, rfl, rfl⟩
            · have hp0 := Bool.eq_false_of_not_eq_true hp
              simp only [hp0, Bool.not_false, if_true, evalWithAnswerFn_pure, reduceCtorEq] at he

/-- img-v6: the expanded witness's top nonces are the expander's nonce fold (`topFoldN`) of its top digits, on the
witness's own signature. With `ClaudeWCT.WCT9.topFoldN_nonces_honest` they are the keygen nonces on an honest top. -/
theorem expandN_topNonces (answers : Answers) (message : Message) (pk : Digest)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness)
    (he : evalWithAnswerFn answers (expandN message pk sig) = some (output,w)) :
    ∃ result,
      evalWithAnswerFn answers (recoverHintedLayers (fillTopSignature sig 0) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output))
        (((fillTopSignature sig 0).layers 0).path WCT9.topJ) 4
        (.pair (evalWithAnswerFn answers (recoverForest (WCT9.digestIndex output)
          (forestSelectionFromOutput output) (forestWordsFromOutput output) sig.forest)).1.1
          (evalWithAnswerFn answers (recoverForest (WCT9.digestIndex output)
          (forestSelectionFromOutput output) (forestWordsFromOutput output) sig.forest)).1.2)) = some result ∧
      w.topNonces = (evalWithAnswerFn answers
        (ClaudeWCT.WCT9.topFoldN (mainSignature w.signature) (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) (result.digits.getD 0 []))).2 := by
  obtain ⟨result, c, hr, hsig, hn, -, -, -⟩ := expandN_nonces_raw answers message pk sig output w he
  refine ⟨result, hr, ?_⟩
  rw [hn, (recoverHintedLayers_nonces answers _ _ _ 4 _ result hr).2, hsig, topFoldN_fill_signature,
    topFoldN_fill_signature]
end ClaudeWCT.W9.T3M.Paired
end
-- ==== merged from ClaudeWCT_W9_T3M_Final_Budgets ====
section

/-! r3h HonestN: the legacy (WCT9, 5310-byte) pipeline section of this file was removed: its codec round trip
(`sigDecC (sigBC s) = WCT9.proj s`) no longer holds with the v6 19-bit top split, and `Packaging.Ready` only uses the
`Final.Paired` route. Removed block saved in research/agents/r3-lean-honestn/orig/Budgets_legacy_removed.lean. -/

namespace ClaudeWCT.W9.T3M.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.Research.SharedForest
open W9Machine
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem ftsP_accepted (w : WBytes) (output : HashOutput)
    (hg : output.toNat/2^242%16384<929)
    (hr : ∀ k : Fin 9,rawForestRank output k.val<563) :
    ftsP w output = (do
      let p ← SharedV3.forest w (WCT9.digestIndex output) (rawChildFromOutput output)
        (fun k=>WCT9.embed (forestRank output k.val))
      pure (some p)) := by
  have hs : ftsStep w output = W9Drv.SharedAcceptedFold.step (SharedV3.initialPair w)
      (fun prev k=>SharedV3.coordinate w (WCT9.digestIndex output) k (rawChildFromOutput output k)
        (WCT9.embed (forestRank output k.val)) (SharedV3.entryHigh w (rawChildFromOutput output) k) prev)
      (fun k=>decide (rawForestRank output k.val<563)) := by
    funext state k
    cases state <;> simp [ftsStep,W9Drv.SharedAcceptedFold.step,hr k]
  have h := W9Drv.SharedAcceptedFold.accepted (m:=M) (SharedV3.initialPair w)
    (fun prev k=>SharedV3.coordinate w (WCT9.digestIndex output) k (rawChildFromOutput output k)
      (WCT9.embed (forestRank output k.val)) (SharedV3.entryHigh w (rawChildFromOutput output) k) prev)
    (fun k=>decide (rawForestRank output k.val<563)) (List.finRange 9)
    (fun k _=>by simp[hr k]) []
  have he : ftsP w output =
      ((List.finRange 9).foldlM (ftsStep w output) (some []) >>=
        W9Drv.SharedAcceptedFold.finish (SharedV3.initialPair w)) := by
    have hgG : output.toNat / 2^192 % 2^64 < SigGolfCandidate.T3.GateG.gateG :=
      SigGolfCandidate.T3.GateG.new_of_old _ hg (hr ⟨8, by decide⟩)
    unfold ftsP
    simp only [hgG,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    congr 1
    funext state
    cases state <;> rfl
  rw [he,hs]
  simpa only [List.getLastD_nil,SharedV3.forest] using h

theorem verifyP_source_of (answers : SigGolfCandidate.T3.Correctness.Answers)
    (message : Message) (pk : Digest) (wb : WBytes)
    (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (hrho : wrho wb=w.signature.rho) (hdc : wdc wb=w.digestCounter)
    (hd : evalWithAnswerFn answers (digest w.signature.rho message w.digestCounter)=output)
    (hbound : w.digestCounter.toNat<WCT9.digestVerifyWindow)
    (hg : output.toNat/2^242%16384<929)
    (hr : ∀ k : Fin 9,rawForestRank output k.val<563)
    (hf : SharedV3.forest wb (WCT9.digestIndex output) (rawChildFromOutput output)
      (fun k=>WCT9.embed (forestRank output k.val)) =
      recoverForestN (WCT9.digestIndex output) (forestSelectionFromOutput output)
        (forestWordsFromOutput output) w.signature.forest w.ftsNonces w.ftsNonces16)
    (hl : ∀left right,layersCanonicalBC wb (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 4 (.pair left right)=
      SigGolfCandidate.Research.SharedForest.verifyLayers w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 4 (.pair left right)) :
    evalWithAnswerFn answers (verifyP message pk wb)=
      evalWithAnswerFn answers (SigGolfCandidate.Research.SharedForest.verify message pk w) := by
  have hd' : evalWithAnswerFn answers (digestP message wb)=some output := by
    simp only [digestP,hdc,hrho,show ¬w.digestCounter.toNat≥WCT9.digestVerifyWindow by omega,
      ↓reduceIte,evalWithAnswerFn_map,hd]
  have ha : verifyDigestAccepted output=true := by
    simp only [verifyDigestAccepted,hg,decide_true,Bool.true_and]
    exact (ranksAccepted_iff output).mpr hr
  rw [verifyP,evalWithAnswerFn_bind,hd']
  simp only [ftsP_accepted wb output hg hr,hf,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
    eval_layersCanonicalBCW answers wb _ 4 le_rfl,hl]
  simp only [SigGolfCandidate.Research.SharedForest.verify,
    show ¬w.digestCounter.toNat≥WCT9.digestVerifyWindow by omega,↓reduceIte,
    evalWithAnswerFn_bind,hd,ha,Bool.not_true,Bool.false_eq_true,hl]
  rfl

end ClaudeWCT.W9.T3M.Paired

namespace ClaudeWCT.W9.T3M.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.Research.SharedForest
open W9Machine
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem verifyP_witEncF_eval (answers : SigGolfCandidate.T3.Correctness.Answers)
    (message : Message) (pk : Digest) (sig : SigGolfCandidate.Research.SharedForest.Signature)
    (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (he : evalWithAnswerFn answers (expandN message pk sig)=some (output,w)) :
    evalWithAnswerFn answers (verifyP message pk (witEncF16 output w))=
      evalWithAnswerFn answers (SigGolfCandidate.Research.SharedForest.verify message pk w) := by
  obtain ⟨_,counter,result,c,hs,_,_,hw,hc,_⟩ := expandN_selections answers message pk sig output w he
  have hsearch := sharedDigestSearch_some answers sig.rho message WCT9.digestAttemptLimit 0
    counter output (by decide) hs
  obtain ⟨hg,hr,_⟩ := accepted_conditions output hsearch.2.2.1
  have hd : evalWithAnswerFn answers (digest w.signature.rho message w.digestCounter)=output := by
    rw [hw,hc,nonce_retained]
    exact hsearch.2.2.2
  have hb : w.digestCounter.toNat<WCT9.digestVerifyWindow := by
    rw [hc]
    have hlt := hsearch.2.1
    unfold WCT9.digestAttemptLimit WCT9.digestVerifyWindow at *
    omega
  exact verifyP_source_of answers message pk _ output w
    (ClaudeWCT.W9.T3M.Paired.wrho_witEncF16 output w)
    (ClaudeWCT.W9.T3M.Paired.wdc_witEncF16 output w) hd hb hg hr
    (W9Drv.SharedCanonical.forest_witEncF16 output w _ (WCT9.digestIndex_lt output))
    (fun left right=>layersCanonicalBC_witEncF16 output w 4 left right (by decide))


end ClaudeWCT.W9.T3M.Paired

namespace ClaudeWCT.W9.T3M.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.Research.SharedForest (Signature Witness)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def honestProgramCore (message : Message) : M Bool := do
  let keys ← keygen
  let sig ← SigGolfCandidate.Research.SharedForest.sign keys.2 message
  match sig with
  | none=>pure false
  | some sig=>
    let witness ← SigGolfCandidate.Research.SharedForest.expand message keys.1 sig
    match witness with
    | none=>pure false
    | some witness=>SigGolfCandidate.Research.SharedForest.verify message keys.1 witness

def honestProgramB (message : Message) : M Bool := do
  let keys ← keygen
  let sig ← SigGolfCandidate.Research.SharedForest.sign keys.2 message
  match sig with
  | none=>pure false
  | some sig=>
    let witness ← expandB message keys.1
      (ClaudeWCT.W9.T3M.SharedCodec.sigDecC (ClaudeWCT.W9.T3M.SharedCodec.sigBC sig))
    match witness with
    | none=>pure false
    | some witness=>verifyP message keys.1 witness

/-- img-v6: `expand = expandFill ∘ normTop`, and `expandN` mirrors `expandFill` (r3w: `expandN_snd` is stated for
`SharedForest.expandFill`). -/
theorem expand_eq_expandN (m : Message) (pk : Digest) (sig : SigGolfCandidate.Research.SharedForest.Signature) :
    SigGolfCandidate.Research.SharedForest.expand m pk sig=Option.map Prod.snd <$> expandN m pk (SigGolfCandidate.Research.SharedForest.normTop sig) :=
  (expandN_snd m pk (SigGolfCandidate.Research.SharedForest.normTop sig)).symm

theorem eval_expandB (answers : Correctness.Answers) (m : Message) (pk : Digest)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) :
    evalWithAnswerFn answers (expandB m pk sig)=
      (evalWithAnswerFn answers (expandN m pk sig)).map (fun p=>witEncF16 p.1 p.2) := by
  rw [expandB,evalWithAnswerFn_map]

/-- U16b: on oracles whose lower trees pass every zero test, the honest signature has clear ground bits. -/
theorem sign_lowerPathOK (answers : Correctness.Answers)
    (hlower : SigGolfCandidate.Research.SharedForest.LowerTreesOK answers)
    (message : Message) (sig : SigGolfCandidate.Research.SharedForest.Signature)
    (he : evalWithAnswerFn answers
      (SigGolfCandidate.Research.SharedForest.sign (evalWithAnswerFn answers keygen).2 message) = some sig) :
    SigGolfCandidate.Research.SharedForest.LowerPathOK sig := by
  have hcache := (SigGolfCandidate.T3.Correctness.keygen_correct answers).2.1
  unfold SigGolfCandidate.Research.SharedForest.sign at he
  simp only [evalWithAnswerFn_bind] at he
  split_ifs at he with htag
  · simp only [evalWithAnswerFn_pure, reduceCtorEq] at he
  · unfold SigGolfCandidate.Research.SharedForest.signPayload at he
    simp only [evalWithAnswerFn_bind] at he
    cases hd : evalWithAnswerFn answers (SigGolfCandidate.Research.SharedForest.sharedDigestSearch
        (evalWithAnswerFn answers (privateNonce message)) message 0 ClaudeWCT.WCT9.digestAttemptLimit) with
    | none => simp only [hd, evalWithAnswerFn_pure, reduceCtorEq] at he
    | some found =>
        obtain ⟨counter, output⟩ := found
        simp only [hd, evalWithAnswerFn_bind] at he
        cases hs : evalWithAnswerFn answers (SigGolfCandidate.Research.SharedForest.signFromOutput
            (evalWithAnswerFn answers keygen).2 (evalWithAnswerFn answers (privateNonce message)) counter output) with
        | none => simp only [hs, evalWithAnswerFn_pure, reduceCtorEq] at he
        | some original =>
            simp only [hs, evalWithAnswerFn_pure, Option.some.injEq] at he
            subst sig
            exact SigGolfCandidate.Research.SharedForest.signFromOutput_lowerPathOK answers _ hcache hlower _ _ _
              original hs

/-- U16b: the machine-faithful honest program (codec round trip `sigDecC ∘ sigBC`) is the scheme's on oracles whose
lower trees pass every zero test (then the signature's ground bits are clear and the round trip is `normTop`). -/
theorem honestB_eval (answers : Correctness.Answers) (m : Message)
    (hlower : SigGolfCandidate.Research.SharedForest.LowerTreesOK answers) :
    evalWithAnswerFn answers (honestProgramB m)=evalWithAnswerFn answers (honestProgramCore m) := by
  unfold honestProgramB honestProgramCore
  simp only [evalWithAnswerFn_bind]
  cases hs : evalWithAnswerFn answers
      (SigGolfCandidate.Research.SharedForest.sign (evalWithAnswerFn answers keygen).2 m) with
  | none=>rfl
  | some sig=>
    simp only []
    rw [ClaudeWCT.W9.T3M.SharedCodec.sigDecC_sigBC_normTop sig
      (ClaudeWCT.W9.T3M.SharedCodec.groundClear_of_lowerPathOK sig (sign_lowerPathOK answers hlower m sig hs)
        (ClaudeWCT.W9.T3M.SharedCodec.ftsSlotsClear_of_ftsPathOK sig
          (SigGolfCandidate.Research.SharedExpansionClosure.sign_ftsPathOK_U16 answers hlower m sig hs)))
      (ClaudeWCT.W9.T3M.SharedCodec.rhoHintOK_sign answers _ m sig hs)]
    rw [expand_eq_expandN,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_map,eval_expandB]
    cases hx : evalWithAnswerFn answers (expandN m (evalWithAnswerFn answers keygen).1 (SigGolfCandidate.Research.SharedForest.normTop sig)) with
    | none=>rfl
    | some x=>
      obtain ⟨output,w⟩:=x
      simp only [Option.map_some]
      exact verifyP_witEncF_eval answers m _ (SigGolfCandidate.Research.SharedForest.normTop sig) output w hx

end ClaudeWCT.W9.T3M.Paired

namespace ClaudeWCT.W9.T3M.Final.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.Research.SharedForest (Signature Witness fillTopSignature)

structure EncodingFactsData (p0 p1 p2 : Prop) : Prop where
  sig_roundtrip : p0
  expandN_fill : p1
  honest_eval : p2

abbrev EncodingFacts : Prop := EncodingFactsData
  (∀sig : SigGolfCandidate.Research.SharedForest.Signature,ClaudeWCT.W9.T3M.SharedCodec.GroundClear sig →
    ClaudeWCT.W9.T3M.SharedCodec.RhoHintOK sig →
    sigDecC (sigBC sig)=SigGolfCandidate.Research.SharedForest.normTop sig)
  (∀(m : Message)(pk : Digest)(sig : SigGolfCandidate.Research.SharedForest.Signature)(c : Nat),
    expandN m pk (fillTopSignature sig c)=expandN m pk sig)
  (∀(answers : Correctness.Answers)(m : Message),SigGolfCandidate.Research.SharedForest.LowerTreesOK answers →
    evalWithAnswerFn answers (ClaudeWCT.W9.T3M.Paired.honestProgramB m)=
      evalWithAnswerFn answers (ClaudeWCT.W9.T3M.Paired.honestProgramCore m))

theorem EncodingFacts.expandB_fill (E : EncodingFacts) (m : Message) (pk : Digest)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) (c : Nat) :
    expandB m pk (fillTopSignature sig c)=expandB m pk sig := by
  simp only [expandB,ClaudeWCT.W9.T3M.Paired.expandB,E.expandN_fill]
end ClaudeWCT.W9.T3M.Final.Paired


section
open OracleComp OracleSpec SigGolfCandidate.Legacy SigGolfCandidate.Bridge
namespace ClaudeWCT.W9.T3M.Final.Paired
open SigGolfCandidate.T3 (M Spec keygen Cache Digest realize)
open SigGolfCandidate.Research.SharedForest (Signature Witness sign expand verify)
open SigGolfCandidate.T3M (mrealize mrealize_bind mrealize_map cacheB cacheDec cacheDec_cacheB isHash toQ toQ_injOn
  Aligned)
open SigGolfCandidate.T3M.Final (successPipe success_honest_eq foldAll foldAll_cons evalWithAnswerFn_foldAll
  randomOracle_congr probOutput_congr_evalSPMF mrealize_public mrealize_eq_relabel run'_relabel_on allQ_hrealize
  realize_eq_liftM)
open ClaudeWCT.W9.T3M (Images)
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits ClaudeWCT.W9.T3M.Paired.submission
  SigGolfCandidate.Legacy.Output SigGolfCandidate.Legacy.Input
variable {I : Images}
set_option maxRecDepth 100000 in
theorem keygen_value (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) :
    (fun r => r.value) <$> (submission I).run .keygen sk =
      (fun p : Digest × Cache => some ((p.1 : PublicKey), cacheB p.2)) <$> mrealize sk keygen :=
  value_of_counts (F := fun p : Digest × Cache => some ((p.1 : PublicKey), cacheB p.2)) (P.keygen_run_counts sk)
set_option maxRecDepth 100000 in
theorem sign_value (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (cache : Bytes 131072) (m : Message) :
    (fun r => r.value) <$> (submission I).run .sign (sk, cache, m) =
      Option.map sigBC <$> mrealize sk (sign (cacheDec cache) m) :=
  value_of_counts (F := Option.map sigBC) (P.sign_refines sk cache m)
set_option maxRecDepth 100000 in
theorem expand_value (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (m : Message) (pk : PublicKey) (s : Bytes 5186) :
    (fun r => r.value) <$> (submission I).run .expand (m, pk, s) = mrealize 0 (expandB m pk (sigDecC s)) := by
  rw [value_of_counts (F := Option.map (fun x : SigGolfCandidate.T3.HashOutput × Witness => ClaudeWCT.W9.T3M.Paired.witEncF16 x.1 x.2))
    (P.expand_refines m pk s), expandB, ClaudeWCT.W9.T3M.Paired.expandB, mrealize_map]
set_option maxRecDepth 100000 in
theorem verify_value (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (m : Message) (pk : PublicKey) (w : Bytes 21756) :
    (fun r => r.value.isSome) <$> (submission I).run .verify (m, pk, w) = mrealize 0 (verifyP m pk w) := by
  have h := congrArg (fun x => (fun p : Option Unit × Nat => p.1.isSome) <$> x) (P.verify_refines m pk w)
  simp only [Functor.map_map] at h
  refine h.trans ?_
  have e : (fun p : Bool × Nat => ((if p.1 then some () else none : Option Unit)).isSome) = Prod.fst := by
    funext p; rcases p with ⟨_ | _, n⟩ <;> rfl
  rw [e, SigGolfCandidate.T3M.fst_countCalls]
set_option maxRecDepth 100000 in
theorem successPipe_eq (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (m : Message) :
    successPipe (submission I) sk m = mrealize sk (ClaudeWCT.W9.T3M.Paired.honestProgramB m) := by
  unfold successPipe ClaudeWCT.W9.T3M.Paired.honestProgramB
  rw [keygen_value E F P, bind_map_left, mrealize_bind]
  refine bind_congr fun kp => ?_
  simp only
  rw [sign_value E F P, bind_map_left, cacheDec_cacheB, mrealize_bind]
  refine bind_congr fun s => ?_
  rcases s with _ | σ
  · rfl
  · simp only [Option.map_some]
    rw [expand_value E F P, mrealize_bind,
      mrealize_public 0 sk (F.public_expandB m kp.1 (sigDecC (sigBC σ)))]
    refine bind_congr fun e => ?_
    rcases e with _ | w
    · rfl
    · exact (verify_value E F P m _ w).trans (mrealize_public 0 sk (F.public_verifyP m kp.1 w))
noncomputable def foldB : M Bool := foldAll msgs ClaudeWCT.W9.T3M.Paired.honestProgramB true
noncomputable def foldC : M Bool := foldAll msgs ClaudeWCT.W9.T3M.Paired.honestProgramCore true
theorem allSucceed_eq (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) :
    HonestSummary.allSucceed <$> (submission I).allMessages sk = mrealize sk foldB := by
  rw [allSucceed_allMessages, foldB, mrealize_foldAll]
  exact congrArg (fun F => foldAll msgs F true) (funext fun m => by rw [success_honest_eq, successPipe_eq E F P])
/-- U16b: on oracles whose lower trees pass every zero test the machine-faithful fold is the scheme's. -/
theorem eval_foldB_of_lower (E : EncodingFacts) (F : SourceQueries) (answers : SigGolfCandidate.T3.Correctness.Answers)
    (hl : SigGolfCandidate.Research.SharedForest.LowerTreesOK answers) :
    evalWithAnswerFn answers foldB = evalWithAnswerFn answers foldC := by
  unfold foldB foldC
  rw [evalWithAnswerFn_foldAll, evalWithAnswerFn_foldAll]
  simp only [fun m => E.honest_eval answers m hl]
theorem everyMessageProgram_eq (E : EncodingFacts) (F : SourceQueries) : ClaudeWCT.W9.T3.Completeness.Paired.everyMessageProgram = foldC := by
  unfold ClaudeWCT.W9.T3.Completeness.Paired.everyMessageProgram foldC foldAll msgs
  refine congrArg (fun f => List.foldlM f true (Finset.univ : Finset SigGolfCandidate.T3.Message).toList) ?_
  funext b m
  rw [map_eq_bind_pure_comp]
  rfl
set_option maxRecDepth 100000 in
theorem allQ_honestProgramB (E : EncodingFacts) (F : SourceQueries) {Q : Spec.Domain → Prop} (hk : AllQueriesSatisfy keygen Q)
    (hs : ∀ c m, AllQueriesSatisfy (sign c m) Q) (he : ∀ m pk σ, AllQueriesSatisfy (expandB m pk σ) Q)
    (hv : ∀ m pk w, AllQueriesSatisfy (verifyP m pk w) Q) (m : SigGolfCandidate.T3.Message) :
    AllQueriesSatisfy (ClaudeWCT.W9.T3M.Paired.honestProgramB m) Q := by
  unfold ClaudeWCT.W9.T3M.Paired.honestProgramB
  refine SigGolfCandidate.T3M.allQ_bind hk fun keys => SigGolfCandidate.T3M.allQ_bind (hs _ _) fun sig => ?_
  rcases sig with _ | sig
  · exact SigGolfCandidate.T3M.allQ_pure _
  refine SigGolfCandidate.T3M.allQ_bind (he _ _ _) fun w => ?_
  rcases w with _ | w
  · exact SigGolfCandidate.T3M.allQ_pure _
  exact hv _ _ _
set_option maxRecDepth 100000 in
theorem withRandomOracle_core (E : EncodingFacts) (F : SourceQueries) (S : SourceFacts) (sk : SecretKey) :
    withRandomOracle (mrealize sk foldB) =
      (simulateQ SphincsSecurity.romImpl (realize sk foldB)).run' ∅ := by
  have hgood : AllQueriesSatisfy foldB SigGolfCandidate.T3.Cost.GoodQuery := by
    unfold foldB
    exact allQ_foldAll' msgs ClaudeWCT.W9.T3M.Paired.honestProgramB (allQ_honestProgramB E F
      (Q := SigGolfCandidate.T3.Cost.GoodQuery) SigGolfCandidate.T3M.goodQ_keygen F.good_sign
      (fun m pk σ => SigGolfCandidate.T3M.allQ_map _ (F.good_expandN m pk σ)) F.good_verifyP) true
  have hhash : AllQueriesSatisfy foldB isHash := by
    unfold foldB
    exact allQ_foldAll' msgs ClaudeWCT.W9.T3M.Paired.honestProgramB (allQ_honestProgramB E F (Q := isHash)
      S.hashOnly_keygen S.hashOnly_sign F.hashOnly_expandB F.hashOnly_verifyP) true
  unfold withRandomOracle
  rw [mrealize_eq_relabel, ← run'_relabel_on toQ {l | Aligned l} toQ_injOn _ (allQ_hrealize sk hgood) ∅ ∅
    (fun _ _ => rfl), realize_eq_liftM sk hhash, SphincsSecurity.romImpl,
    QueryImpl.simulateQ_add_liftM_right]
/-- U16b: completeness from the completeness of the machine-faithful fold `foldB` (proved after the source
completeness section: `submission_complete`). -/
theorem submission_complete_of (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (S : SourceFacts)
    (hB : ∀ sk : SecretKey, 1 - 1/(2:ENNReal)^128 ≤
      Pr[= true | (simulateQ SphincsSecurity.romImpl (realize sk foldB)).run' ∅]) : (submission I).Complete := by
  intro sk
  have hP : Pr[fun summary => summary.allSucceed = true | withRandomOracle ((submission I).allMessages sk)] =
      Pr[= true | withRandomOracle (mrealize sk foldB)] := by
    rw [← allSucceed_eq E F P sk, withRandomOracle_map', ← probEvent_eq_eq_probOutput, probEvent_map]
    rfl
  rw [hP, withRandomOracle_core E F S sk]
  exact hB sk
end ClaudeWCT.W9.T3M.Final.Paired
end
section
set_option Elab.async false
open OracleComp OracleSpec SigGolfCandidate.Legacy SigGolfCandidate.Bridge ENNReal OracleComp.EvalDist
namespace ClaudeWCT.W9.T3M.Final.Paired
open SigGolfCandidate.T3 (M Spec keygen Cache Digest realize privateInput)
open SigGolfCandidate.Research.SharedForest (Signature Witness sign expand verify)
open SigGolfCandidate.T3M (mrealize cacheB cacheDec cacheDec_cacheB isHash isPublic)
open SigGolfCandidate.T3M.Final (mrealize_public randomOracle_congr expectedValue_congr_evalSPMF)
open ClaudeWCT.W9.T3M (Images)
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits ClaudeWCT.W9.T3M.Paired.submission
  SigGolfCandidate.Legacy.Output SigGolfCandidate.Legacy.Input
attribute [local irreducible] SigGolfCandidate.T3.keygen SigGolfCandidate.T3.keygenPayload
  SigGolfCandidate.T3.privateMac SigGolfCandidate.Research.SharedForest.sign cacheB cacheDec SigGolfCandidate.T3.cacheBytes
set_option maxRecDepth 100000 in
theorem allQ_honestSignCount (E : EncodingFacts) (F : SourceQueries) {Q : Spec.Domain → Prop} (hk : AllQueriesSatisfy keygen Q)
    (hs : ∀ c m, AllQueriesSatisfy (sign c m) Q) (m : SigGolfCandidate.T3.Message) :
    AllQueriesSatisfy (SigGolfCandidate.Research.SharedSigningBudget.honestSignCount m) Q :=
  SigGolfCandidate.T3M.allQ_bind hk fun _ => allQ_countWith _ (hs _ _)
set_option maxRecDepth 100000 in
theorem allQ_foldB_isHash (E : EncodingFacts) (F : SourceQueries) (S : SourceFacts) :
    AllQueriesSatisfy foldB isHash := by
  unfold foldB
  exact allQ_foldAll' msgs ClaudeWCT.W9.T3M.Paired.honestProgramB (allQ_honestProgramB E F (Q := isHash)
    S.hashOnly_keygen S.hashOnly_sign F.hashOnly_expandB F.hashOnly_verifyP) true
/-- U16b: the machine-faithful joint count (expand of the decoded encoded signature). -/
theorem allQ_honestJointCountsB (E : EncodingFacts) (F : SourceQueries) {Q : Spec.Domain → Prop}
    (hk : AllQueriesSatisfy keygen Q) (hs : ∀ c m, AllQueriesSatisfy (sign c m) Q)
    (he : ∀ m pk σ, AllQueriesSatisfy (expandN m pk σ) Q) (m : SigGolfCandidate.T3.Message) :
    AllQueriesSatisfy (SigGolfCandidate.Research.SharedExpansionClosure.honestJointCountsB m) Q := by
  unfold SigGolfCandidate.Research.SharedExpansionClosure.honestJointCountsB SigGolfCandidate.T3.ExpansionClosure.jointCounts
  refine SigGolfCandidate.T3M.allQ_bind hk fun keys =>
    SigGolfCandidate.T3M.allQ_bind (allQ_countWith _ (hs _ _)) fun signed => ?_
  rcases signed with ⟨_ | sig, n⟩
  · exact SigGolfCandidate.T3M.allQ_pure _
  · exact SigGolfCandidate.T3M.allQ_bind (allQ_countWith _ (he _ _ _)) fun _ => SigGolfCandidate.T3M.allQ_pure _
variable {I : Images}
theorem abstract_sign_raw (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (cache : Bytes 131072)
    (m : Message) (hash : Hash) :
    (evalWithAnswerFn hash ((submission I).run .sign (sk,cache,m))).hashCompressions =
      (evalWithAnswerFn hash (mrealize sk (SigGolfCandidate.T3.Cost.countBlocks (sign (cacheDec cache) m)))).2 := by
  exact abstract_count_refinement sk hash (sign (cacheDec cache) m)
    ((submission I).run .sign (sk,cache,m)) (Option.map sigBC)
    (P.sign_refines sk cache m) (F.good_sign _ _)
theorem abstract_sign_encoded (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (cache : Cache)
    (m : Message) (hash : Hash) :
    (evalWithAnswerFn hash ((submission I).run .sign (sk,cacheB cache,m))).hashCompressions =
      (evalWithAnswerFn hash (mrealize sk (SigGolfCandidate.T3.Cost.countBlocks (sign cache m)))).2 := by
  have h := abstract_sign_raw E F P sk (cacheB cache) m hash
  rw [cacheDec_cacheB] at h
  exact h
theorem abstract_sign_raw_value (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (cache : Bytes 131072)
    (m : Message) (hash : Hash) :
    (evalWithAnswerFn hash ((submission I).run .sign (sk,cache,m))).value =
      Option.map sigBC (evalWithAnswerFn hash (mrealize sk (sign (cacheDec cache) m))) := by
  exact (eval_of_counts (F := Option.map sigBC) (P.sign_refines sk cache m) hash).1
theorem abstract_sign_encoded_value (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (cache : Cache)
    (m : Message) (hash : Hash) :
    (evalWithAnswerFn hash ((submission I).run .sign (sk,cacheB cache,m))).value =
      Option.map sigBC (evalWithAnswerFn hash (mrealize sk (sign cache m))) := by
  have h := abstract_sign_raw_value E F P sk (cacheB cache) m hash
  rw [cacheDec_cacheB] at h
  exact h
theorem abstract_expand_raw_cost (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (m : Message) (pk : PublicKey)
    (sig : Bytes 5186) (hash : Hash) :
    (evalWithAnswerFn hash ((submission I).run .expand (m,pk,sig))).hashCompressions =
      (evalWithAnswerFn hash (mrealize 0 (SigGolfCandidate.T3.Cost.countBlocks (expandN m pk (sigDecC sig))))).2 := by
  exact abstract_count_refinement 0 hash (expandN m pk (sigDecC sig))
    ((submission I).run .expand (m,pk,sig))
    (Option.map (fun x : SigGolfCandidate.T3.HashOutput × Witness => ClaudeWCT.W9.T3M.Paired.witEncF16 x.1 x.2))
    (P.expand_refines m pk sig) (F.good_expandN _ _ _)
theorem abstract_expand_encoded_cost (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (m : Message) (pk : PublicKey)
    (sig : Signature) (hg : ClaudeWCT.W9.T3M.SharedCodec.GroundClear sig)
    (hr : ClaudeWCT.W9.T3M.SharedCodec.RhoHintOK sig) (hash : Hash) :
    (evalWithAnswerFn hash ((submission I).run .expand (m,pk,sigBC sig))).hashCompressions =
      (evalWithAnswerFn hash (mrealize 0 (SigGolfCandidate.T3.Cost.countBlocks (expandN m pk (SigGolfCandidate.Research.SharedForest.normTop sig))))).2 := by
  have h := abstract_expand_raw_cost E F P m pk (sigBC sig) hash
  rw [E.sig_roundtrip sig hg hr] at h
  exact h
theorem eval_expand_blocks (E : EncodingFacts) (F : SourceQueries) (answers : SigGolfCandidate.T3.Correctness.Answers) (m : SigGolfCandidate.T3.Message)
    (pk : Digest) (σ : Signature) :
    (evalWithAnswerFn answers (SigGolfCandidate.T3.Cost.countBlocks (expand m pk σ))).2 =
      (evalWithAnswerFn answers (SigGolfCandidate.T3.Cost.countBlocks (expandN m pk (SigGolfCandidate.Research.SharedForest.normTop σ)))).2 := by
  unfold SigGolfCandidate.T3.Cost.countBlocks
  rw [ClaudeWCT.W9.T3M.Paired.expand_eq_expandN, countWith_map', evalWithAnswerFn_map]
set_option maxRecDepth 100000 in
theorem sign_count_value (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (cache : Cache)
    (m : Message) (hash : Hash) :
    ((submission I).runWith hash .sign (sk,cacheB cache,m)).value =
      Option.map sigBC (evalWithAnswerFn hash
        (mrealize sk (SigGolfCandidate.T3.Cost.countBlocks (sign cache m)))).1 := by
  have h := abstract_sign_encoded_value E F P sk cache m hash
  rw [eval_mrealize hash sk (SigGolfCandidate.T3.Cost.countBlocks (sign cache m)), SigGolfCandidate.T3.Cost.countBlocks,
    eval_cost_fst, ← eval_mrealize hash sk (sign cache m)]
  exact h
set_option maxRecDepth 100000 in
/-- U16b: the machine expand cost on an encoded honest signature is the spec count of `expandN` on the decoded
signature (no codec round trip needed). -/
theorem expand_count_cost (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (m : Message)
    (pk : PublicKey) (sig : Signature) (hash : Hash) :
    ((submission I).runWith hash .expand (m,pk,sigBC sig)).hashCompressions =
      evalWithAnswerFn hash (Prod.snd <$> mrealize sk
        (SigGolfCandidate.T3.Cost.countBlocks (expandN m pk (sigDecC (sigBC sig))))) := by
  have h := abstract_expand_raw_cost E F P m pk (sigBC sig) hash
  have hp : AllQueriesSatisfy (SigGolfCandidate.T3.Cost.countBlocks (expandN m pk (sigDecC (sigBC sig)))) isPublic :=
    allQ_countWith SigGolfCandidate.T3.Cost.weight (F.public_expandN m pk (sigDecC (sigBC sig)))
  rw [mrealize_public 0 sk hp, eval_mrealize] at h
  rw [evalWithAnswerFn_map, eval_mrealize]
  exact h
/-- The keygen cost of the honest pipeline is the keygen run's compression count (stated for an arbitrary submission so
the kernel never unfolds the concrete images; r3h). -/
theorem costs_keygen_generic (S : SigGolfCandidate.Legacy.Submission) (hash : Hash) (sk : SecretKey) (m : Message)
    (X : Nat) (h : (S.runWith hash .keygen sk).hashCompressions = X) :
    evalWithAnswerFn hash ((fun r => r.costs .keygen) <$> S.honest sk m) = X := by
  rw [evalWithAnswerFn_map, SigGolfCandidate.T3M.Final.eval_costs_keygen, h]
/-- Generic in the program (instantiating it at `keygen` keeps the kernel from evaluating keygen; r3h). -/
theorem countBoth_tail {α : Type} (sk : SecretKey) (hash : Hash) (p : M α)
    (hp : AllQueriesSatisfy p SigGolfCandidate.T3.Cost.GoodQuery) :
    (evalWithAnswerFn hash (SigGolfCandidate.T3M.countBoth (mrealize sk p))).2.2 =
      evalWithAnswerFn hash ((fun r => r.2) <$> mrealize sk (SigGolfCandidate.T3.Cost.countBlocks p)) := by
  rw [evalWithAnswerFn_map, ← mrealize_countBlocks sk hp,
    ← SigGolfCandidate.T3M.countBoth_blocks, evalWithAnswerFn_map]
set_option maxRecDepth 100000 in
/-- img-v6: keygen's honest cost is the spec count `countBlocks keygen` (data dependent). -/
theorem costs_keygen_eval (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (m : Message) (hash : Hash) :
    evalWithAnswerFn hash ((fun r => r.costs .keygen) <$> (submission I).honest sk m) =
      evalWithAnswerFn hash ((fun r => r.2) <$> mrealize sk (SigGolfCandidate.T3.Cost.countBlocks keygen)) :=
  (costs_keygen_generic (submission I) hash sk m _ (P.keygen_runWith hash sk).2.2.2.2).trans
    (countBoth_tail sk hash keygen SigGolfCandidate.T3M.goodQ_keygen)
set_option maxRecDepth 100000 in
theorem costs_sign_eval (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (m : Message) (hash : Hash) :
    evalWithAnswerFn hash ((fun r => r.costs .sign) <$> (submission I).honest sk m) =
      evalWithAnswerFn hash ((fun r => r.2) <$> mrealize sk (SigGolfCandidate.Research.SharedSigningBudget.honestSignCount m)) := by
  have hk : ((submission I).runWith hash .keygen sk).value =
      some ((evalWithAnswerFn hash (mrealize sk keygen)).1,
        cacheB (evalWithAnswerFn hash (mrealize sk keygen)).2) :=
    (P.keygen_runWith hash sk).1
  have h := generic_outer_sign_cost (submission I) hash sk m (mrealize sk keygen)
    (fun key => (key.1, cacheB key.2))
    (fun key => Prod.snd <$> mrealize sk (SigGolfCandidate.T3.Cost.countBlocks (sign key.2 m))) hk
    (fun key => (abstract_sign_encoded E F P sk key.2 m hash).trans
      (evalWithAnswerFn_map hash Prod.snd _).symm)
  exact h.trans (congrArg (evalWithAnswerFn hash)
    (generic_count_pipeline sk keygen (fun key => SigGolfCandidate.T3.Cost.countBlocks (sign key.2 m)) Prod.snd))
set_option maxRecDepth 100000 in
theorem costs_expand_eval (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (sk : SecretKey) (m : Message) (hash : Hash) :
    evalWithAnswerFn hash ((fun r => r.costs .expand) <$> (submission I).honest sk m) =
      evalWithAnswerFn hash ((fun r => r.2) <$>
        mrealize sk (SigGolfCandidate.Research.SharedExpansionClosure.honestJointCountsB m)) := by
  have hk : ((submission I).runWith hash .keygen sk).value =
      some ((evalWithAnswerFn hash (mrealize sk keygen)).1,
        cacheB (evalWithAnswerFn hash (mrealize sk keygen)).2) :=
    (P.keygen_runWith hash sk).1
  have h := generic_outer_expand_cost (submission I) hash sk m (mrealize sk keygen)
    (fun key => (key.1, cacheB key.2))
    (fun key => mrealize sk (SigGolfCandidate.T3.Cost.countBlocks (sign key.2 m))) Prod.fst sigBC
    (fun key sig => Prod.snd <$> mrealize sk
      (SigGolfCandidate.T3.Cost.countBlocks (expandN m key.1 (sigDecC (sigBC sig)))))
    hk (fun key => sign_count_value E F P sk key.2 m hash)
    (fun key sig => expand_count_cost E F P sk m key.1 sig hash)
  exact h.trans (congrArg (evalWithAnswerFn hash)
    (generic_joint_count_pipeline sk keygen (fun key => sign key.2 m)
      (fun key sig => expandN m key.1 (sigDecC (sigBC sig)))))
theorem keygen_bound (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (S : SourceFacts) (sk : SecretKey) (m : Message) :
    expectedValue (withRandomOracle ((submission I).honest sk m)) (fun result => ENNReal.ofReal
      (Real.rpow 2 ((result.costs .keygen : ℝ) / (Phase.keygen.budget : ℝ)))) ≤ 2 := by
  have hgood : AllQueriesSatisfy (SigGolfCandidate.T3.Cost.countBlocks keygen) SigGolfCandidate.T3.Cost.GoodQuery :=
    allQ_countWith SigGolfCandidate.T3.Cost.weight SigGolfCandidate.T3M.goodQ_keygen
  have hhash : AllQueriesSatisfy (SigGolfCandidate.T3.Cost.countBlocks keygen) isHash :=
    allQ_countWith SigGolfCandidate.T3.Cost.weight S.hashOnly_keygen
  have h := randomOracle_congr _ _ (costs_keygen_eval E F P sk m)
  calc expectedValue (withRandomOracle ((submission I).honest sk m)) (fun result => ENNReal.ofReal
        (Real.rpow 2 ((result.costs .keygen : ℝ) / (Phase.keygen.budget : ℝ))))
      = expectedValue (withRandomOracle ((fun r => r.costs .keygen) <$> (submission I).honest sk m))
          (fun n : ℕ => ENNReal.ofReal (Real.rpow 2 ((n : ℝ) / (Phase.keygen.budget : ℝ)))) := by
        rw [withRandomOracle_map', expectedValue_map]
    _ = expectedValue (withRandomOracle ((fun r => r.2) <$>
          mrealize sk (SigGolfCandidate.T3.Cost.countBlocks keygen)))
          (fun n : ℕ => ENNReal.ofReal (Real.rpow 2 ((n : ℝ) / (Phase.keygen.budget : ℝ)))) :=
        expectedValue_congr_evalSPMF h _
    _ = expectedValue (SigGolfCandidate.T3.Sampling.roRun sk (SigGolfCandidate.T3.Cost.countBlocks keygen) ∅)
          (fun result => (2 : ENNReal) ^ ((result.1.2 : ℝ) / 1048576)) := by
        rw [withRandomOracle_map', withRandomOracle_mrealize sk hgood hhash, Functor.map_map, expectedValue_map]
        refine congrArg _ (funext fun r => ?_)
        rw [two_rpow_eq', show Phase.keygen.budget = 2 ^ 20 from rfl]
        norm_num
    _ ≤ 2 := S.honest_keygen_exponential_budget sk
set_option maxRecDepth 100000 in
theorem sign_bound (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (S : SourceFacts) (sk : SecretKey) (m : Message) :
    expectedValue (withRandomOracle ((submission I).honest sk m)) (fun result => ENNReal.ofReal
      (Real.rpow 2 ((result.costs .sign : ℝ) / (Phase.sign.budget : ℝ)))) ≤ 2 := by
  have hgood : AllQueriesSatisfy (SigGolfCandidate.Research.SharedSigningBudget.honestSignCount m)
      SigGolfCandidate.T3.Cost.GoodQuery :=
    allQ_honestSignCount E F SigGolfCandidate.T3M.goodQ_keygen F.good_sign m
  have hhash : AllQueriesSatisfy (SigGolfCandidate.Research.SharedSigningBudget.honestSignCount m) isHash :=
    allQ_honestSignCount E F S.hashOnly_keygen S.hashOnly_sign m
  have h := randomOracle_congr _ _ (costs_sign_eval E F P sk m)
  calc expectedValue (withRandomOracle ((submission I).honest sk m)) (fun result => ENNReal.ofReal
        (Real.rpow 2 ((result.costs .sign : ℝ) / (Phase.sign.budget : ℝ))))
      = expectedValue (withRandomOracle ((fun r => r.costs .sign) <$> (submission I).honest sk m))
          (fun n : ℕ => ENNReal.ofReal (Real.rpow 2 ((n : ℝ) / (Phase.sign.budget : ℝ)))) := by
        rw [withRandomOracle_map', expectedValue_map]
    _ = expectedValue (withRandomOracle ((fun r => r.2) <$>
          mrealize sk (SigGolfCandidate.Research.SharedSigningBudget.honestSignCount m)))
          (fun n : ℕ => ENNReal.ofReal (Real.rpow 2 ((n : ℝ) / (Phase.sign.budget : ℝ)))) :=
        expectedValue_congr_evalSPMF h _
    _ = expectedValue (SigGolfCandidate.T3.Sampling.roRun sk (SigGolfCandidate.Research.SharedSigningBudget.honestSignCount m) ∅)
          (fun result => (2 : ℝ≥0∞) ^ ((result.1.2 : ℝ) / 131072)) := by
        rw [withRandomOracle_map', withRandomOracle_mrealize sk hgood hhash, Functor.map_map, expectedValue_map]
        refine congrArg _ (funext fun r => ?_)
        rw [two_rpow_eq', show Phase.sign.budget = 2 ^ 17 from rfl]
        norm_num
    _ ≤ 2 := S.honest_sign_exponential_budget sk m
set_option maxRecDepth 100000 in
theorem expand_bound (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (S : SourceFacts) (sk : SecretKey) (m : Message) :
    expectedValue (withRandomOracle ((submission I).honest sk m)) (fun result => ENNReal.ofReal
      (Real.rpow 2 ((result.costs .expand : ℝ) / (Phase.expand.budget : ℝ)))) ≤ 2 := by
  have hgood : AllQueriesSatisfy (SigGolfCandidate.Research.SharedExpansionClosure.honestJointCountsB m)
      SigGolfCandidate.T3.Cost.GoodQuery :=
    allQ_honestJointCountsB E F SigGolfCandidate.T3M.goodQ_keygen F.good_sign F.good_expandN m
  have hhash : AllQueriesSatisfy (SigGolfCandidate.Research.SharedExpansionClosure.honestJointCountsB m) isHash :=
    allQ_honestJointCountsB E F S.hashOnly_keygen S.hashOnly_sign (fun m pk σ =>
      SigGolfCandidate.T3M.allQ_mono (F.public_expandN m pk σ) (fun q hq => by
        rcases q with ((q | q) | q) <;> simp_all [isPublic, isHash])) m
  have h := randomOracle_congr _ _ (costs_expand_eval E F P sk m)
  calc expectedValue (withRandomOracle ((submission I).honest sk m)) (fun result => ENNReal.ofReal
        (Real.rpow 2 ((result.costs .expand : ℝ) / (Phase.expand.budget : ℝ))))
      = expectedValue (withRandomOracle ((fun r => r.costs .expand) <$> (submission I).honest sk m))
          (fun n : ℕ => ENNReal.ofReal (Real.rpow 2 ((n : ℝ) / (Phase.expand.budget : ℝ)))) := by
        rw [withRandomOracle_map', expectedValue_map]
    _ = expectedValue (withRandomOracle ((fun r => r.2) <$>
          mrealize sk (SigGolfCandidate.Research.SharedExpansionClosure.honestJointCountsB m)))
          (fun n : ℕ => ENNReal.ofReal (Real.rpow 2 ((n : ℝ) / (Phase.expand.budget : ℝ)))) :=
        expectedValue_congr_evalSPMF h _
    _ = expectedValue (SigGolfCandidate.T3.Sampling.roRun sk
          (SigGolfCandidate.Research.SharedExpansionClosure.honestJointCountsB m) ∅)
          (fun result => (2 : ℝ≥0∞) ^ ((result.1.2 : ℝ) / 1048576)) := by
        rw [withRandomOracle_map', withRandomOracle_mrealize sk hgood hhash, Functor.map_map, expectedValue_map]
        refine congrArg _ (funext fun r => ?_)
        rw [two_rpow_eq', show Phase.expand.budget = 2 ^ 20 from rfl]
        norm_num
    _ ≤ 2 := SigGolfCandidate.Research.SharedExpansionClosure.honest_expandB_exponential_budget sk m
theorem submission_compressionBounds (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (S : SourceFacts) : (submission I).CompressionBounds := by
  intro sk phase hphase
  unfold Submission.honestWorkload
  refine expectedValue_bind_le_of_le fun m => ?_
  simp only [Phase.budgeted, List.mem_cons, List.not_mem_nil, or_false] at hphase
  rcases hphase with rfl | rfl | rfl
  · exact keygen_bound E F P S sk m
  · exact sign_bound E F P S sk m
  · exact expand_bound E F P S sk m
end ClaudeWCT.W9.T3M.Final.Paired
end

namespace ClaudeWCT.W9.T3M.Final.Paired

theorem encodingFacts : EncodingFacts where
  sig_roundtrip := ClaudeWCT.W9.T3M.SharedCodec.sigDecC_sigBC_normTop
  expandN_fill := ClaudeWCT.W9.T3M.Paired.expandN_fillTopSignature
  honest_eval := ClaudeWCT.W9.T3M.Paired.honestB_eval
end ClaudeWCT.W9.T3M.Final.Paired

namespace ClaudeWCT.W9.T3M.Paired
open OracleComp OracleSpec SigGolfCandidate.T3
open SigGolfCandidate.Research.SharedForest
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def recoveredWitness (w : SigGolfCandidate.Research.SharedForest.Witness) (output : HashOutput) :
    M (Option RecoveredLayers) := do
  let forest ← recoverForest (WCT9.digestIndex output) (forestSelectionFromOutput output)
    (forestWordsFromOutput output) w.signature.forest
  recoverHintedLayers w.signature (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) ((w.signature.layers 0).path WCT9.topJ)
    4 (.pair forest.1.1 forest.1.2)

theorem expandN_recovered (answers : Correctness.Answers) (message : Message) (pk : Digest)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness)
    (he : evalWithAnswerFn answers (expandN message pk sig)=some (output,w)) :
    ∃ result,evalWithAnswerFn answers (recoveredWitness w output)=some result ∧
      policyHintsValid (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) w.signature.policyHints result.digits result.lows=true ∧
      (∀lay,w.counters lay=result.counters.getD lay.val 0) ∧
      evalWithAnswerFn answers (digest w.signature.rho message w.digestCounter)=output ∧
      digestAccepted output=true ∧ w.topHigh = !(result.lows.getD 0 true) ∧
      (∀ lay, w.lowerNonces lay = result.lowerNonces.getD lay.val []) ∧
      w.ftsNonces = (evalWithAnswerFn answers (recoverForest (WCT9.digestIndex output)
        (forestSelectionFromOutput output) (forestWordsFromOutput output) w.signature.forest)).2.1 ∧
      w.ftsNonces16 = (evalWithAnswerFn answers (recoverForest (WCT9.digestIndex output)
        (forestSelectionFromOutput output) (forestWordsFromOutput output) w.signature.forest)).2.2 := by
  obtain ⟨_,counter,result,c,hs,hr,hh,hw,hc,hcs,htop⟩ := expandN_selections answers message pk sig output w he
  obtain ⟨result0, -, hr0', -, -, hlow, hfts, hfts16⟩ := expandN_nonces_raw answers message pk sig output w he
  have hres : result0 = result := Option.some.inj (hr0'.symm.trans hr)
  let index := WCT9.digestIndex output
  let forest := evalWithAnswerFn answers (recoverForest index (forestSelectionFromOutput output)
    (forestWordsFromOutput output) sig.forest)
  let other := ((fillTopSignature sig 0).layers 0).path WCT9.topJ
  let other' := ((fillTopSignature sig c).layers 0).path WCT9.topJ
  let result' : RecoveredLayers := {result with root:=evalWithAnswerFn answers (WCT9.topNode (SigGolfCandidate.T3.hyperIndex index) result.foldedTop other')}
  have hr0 : evalWithAnswerFn answers (recoverHintedLayers sig (SigGolfCandidate.T3.hyperIndex index) other 4 (.pair forest.1.1 forest.1.2))=some result := by
    rw [recoverHintedLayers_fill _ _ _ _ _ (by decide)] at hr
    exact hr
  have hr1 := eval_recoverHintedLayers_other answers sig (SigGolfCandidate.T3.hyperIndex index) other other' 4 (.pair forest.1.1 forest.1.2)
  rw [hr0] at hr1
  have hr2 : evalWithAnswerFn answers (recoverHintedLayers (fillTopSignature sig c) (SigGolfCandidate.T3.hyperIndex index) other'
      4 (.pair forest.1.1 forest.1.2))=some result' := by
    rw [recoverHintedLayers_fill _ _ _ _ _ (by decide)]
    exact hr1
  have hs' := sharedDigestSearch_some answers sig.rho message WCT9.digestAttemptLimit 0
    counter output (by decide) hs
  refine ⟨result',?_,?_,?_,?_,hs'.2.2.1,htop,?_,?_,?_⟩
  · rw [recoveredWitness,evalWithAnswerFn_bind,hw]
    exact hr2
  · rw [hw,hints_retained]
    exact hh
  · exact hcs
  · rw [hw,hc,nonce_retained]
    exact hs'.2.2.2
  · intro lay
    rw [hlow lay, hres]
  · rw [hfts, hw]
    try rfl
  · rw [hfts16, hw]
    try rfl
end ClaudeWCT.W9.T3M.Paired
end
-- ==== merged from ClaudeWCT_W9_T3M_Final_BridgeMain ====
section

open OracleSpec OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Bridge ENNReal
-- r3h HonestN: legacy (5310) bridge removed with the legacy Budgets pipeline (uses the deleted legacy codec).

section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open OracleSpec OracleComp SigGolfCandidate.Legacy SigGolfCandidate.Bridge ENNReal
namespace ClaudeWCT.W9.T3M.Final.Paired
open SigGolfCandidate.T3 (M Spec keygen Cache Digest realize)
open SigGolfCandidate.T3.Security (Request)

open SigGolfCandidate.Research.SharedForest (Signature)
open SphincsSecurity (OracleWorld romImpl sampleMasterSeed)
open SigGolfCandidate.T3M (cacheB cacheDec toQ ofQ)
open SigGolfCandidate.T3M.Final (AW AHash hrealize hrealize_public)
open ClaudeWCT.W9.T3M (Images)
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits ClaudeWCT.W9.T3M.Paired.submission
  SigGolfCandidate.Legacy.Output SigGolfCandidate.Legacy.Input
attribute [local instance] Classical.propDecidable
variable {I : Images}
def Inv (T : Transcript (submission I).sizes) (k : ℕ) (lg : QueryLog Requests) (c : ℕ) : Prop :=
  T.hashCalls = c ∧ T.signingRequests = k ∧ lg.length = k ∧ k ≤ LIFETIME ∧
    ∀ e ∈ lg, ∀ σ : Signature, e.2 = some σ → (e.1.message, sigBC σ) ∈ T.signed
lemma length_of_inv {T : Transcript (submission I).sizes} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    (hI : Inv T k lg c) : decide (lg.length ≤ 2 ^ 32) = true := by
  obtain ⟨-, -, hlen, hk, -⟩ := hI
  exact decide_eq_true (hlen ▸ hk)
lemma freshW_of_inv {T : Transcript (submission I).sizes} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    (hI : Inv T k lg c) {m : Message} (hfresh : T.freshMessage m = true) : freshW lg m = true := by
  rw [freshW_iff]
  rintro ⟨e, he, h1, h2⟩
  rcases hs : e.2 with _ | σ
  · rw [hs] at h2; cases h2
  · have hmem := hI.2.2.2.2 e he σ hs
    rw [h1] at hmem
    unfold Transcript.freshMessage at hfresh
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hfresh
    exact hfresh _ hmem rfl
lemma freshS_of_inv {T : Transcript (submission I).sizes} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    (hI : Inv T k lg c) {m : Message} {s : Bytes (submission I).sizes.signature}
    (hfresh : T.freshSignature m s = true) : freshS lg m (sigDecC s) = true := by
  rw [freshS_iff]
  rintro ⟨e, he, h1, h2⟩
  obtain ⟨σ', hσ', hp⟩ := ClaudeWCT.WCT9.map_some_inv h2
  have hmem := hI.2.2.2.2 e he σ' hσ'
  have hs : sigBC σ' = s := hp.trans (ClaudeWCT.W9.T3M.SharedCodec.sigBC_sigDecC s)
  rw [h1, hs] at hmem
  unfold Transcript.freshSignature at hfresh
  simp only [Bool.not_eq_true'] at hfresh
  have : T.signed.contains (m, s) = true := List.contains_iff_mem.mpr hmem
  rw [this] at hfresh
  cases hfresh
lemma inv_record {T : Transcript (submission I).sizes} {k : ℕ} {lg : QueryLog Requests} {c : ℕ}
    (hI : Inv T k lg c) (hk : k < LIFETIME) (m : Message) (cache : Cache)
    (r : Option Signature) (calls : ℕ) :
    Inv (recordVC T m (r.map sigBC) calls) (k + 1)
      (lg ++ [⟨⟨m, cache⟩, r⟩]) (c + calls) := by
  obtain ⟨hc, hs, hlen, -, hent⟩ := hI
  refine ⟨by simp [recordVC, hc], by simp [recordVC, hs], by simp [hlen], hk, ?_⟩
  intro e he σ hσ
  rw [List.mem_append] at he
  rcases he with he | he
  · have hmem := hent e he σ hσ
    cases r <;> simp [recordVC, hmem]
  · rw [List.mem_singleton] at he
    subst he
    change r = some σ at hσ
    subst hσ
    simp [recordVC]
variable (I) (A : Adversary (submission I).sizes)
theorem rel_main (F : QFacts) (P : Pending I) (sk : SecretKey) (pk : Digest) :
    ∀ (n : ℕ) (s : A.State) (T : Transcript (submission I).sizes) (k : ℕ) (lg : QueryLog Requests) (c : ℕ),
      Inv T k lg c → Rel (orgK I A sk (pk : PublicKey) n s T) (absK I A sk pk n s k lg c) RFin := by
  intro n
  induction n with
  | zero =>
    intro s T k lg c _
    rw [orgK_zero]
    exact Rel.pure_left _ _ (rfin_false _)
  | succ n ih =>
    intro s T k lg c hI
    cases hstep : A.step s with
    | submit f =>
      cases f with
      | witness m w =>
        rw [orgK_submit_witness F P hstep, absK_submit_witness F hstep, liftM_countFrom_shift,
          hrealize_public 0 sk (F.public_verifyP _ _ _), Functor.map_map, liftM_map]
        refine Rel.of_map _ _ _ fun z => ?_
        intro hwon
        simp only [Bool.and_eq_true] at hwon
        refine ⟨?_, ?_⟩
        · simp only [length_of_inv hI, freshW_of_inv hI hwon.2, hwon.1, Bool.true_and]
        · simp [hI.1]
      | signature m σ =>
        rw [orgK_submit_signature F P hstep, absK_submit_signature F hstep, liftM_countFrom_shift,
          hrealize_public 0 sk (F.public_expandB _ _ _), bind_map_left]
        refine Rel.bind_eq _ fun p => ?_
        rcases p with ⟨_ | w, e⟩
        · exact Rel.pure_left _ _ (rfin_false _)
        · simp only
          rw [liftM_countFrom_shift, hrealize_public 0 sk (F.public_verifyP _ _ _), Functor.map_map,
            liftM_map]
          refine Rel.of_map _ _ _ fun z => ?_
          intro hwon
          simp only [Bool.and_eq_true] at hwon
          refine ⟨?_, ?_⟩
          · simp only [length_of_inv hI, freshS_of_inv hI hwon.2, hwon.1, Bool.true_and]
          · simp [hI.1, Nat.add_assoc]
    | hash y resume =>
      rw [orgK_hash hstep, absK_hash hstep]
      refine Rel.bind_eq _ fun a => ih _ _ _ _ _ ?_
      obtain ⟨hc, hs, hlen, hk, hent⟩ := hI
      exact ⟨by simp [hc], hs, hlen, hk, hent⟩
    | sample m resume =>
      rw [orgK_sample hstep, absK_sample hstep]
      exact Rel.bind_eq _ fun a => ih _ _ _ _ _ hI
    | step next =>
      rw [orgK_step hstep, absK_step hstep]
      exact ih _ _ _ _ _ hI
    | sign req resume =>
      by_cases hk : T.signingRequests < LIFETIME
      · have hk' : k < LIFETIME := hI.2.1 ▸ hk
        rw [orgK_sign_lt F P hstep hk, absK_sign_lt F hstep hk', liftM_countFrom_shift, bind_map_left]
        refine Rel.bind_eq _ fun p => ih _ _ _ _ _ ?_
        exact inv_record hI hk' req.message _ p.1 p.2
      · rw [orgK_sign_ge hstep hk]
        exact Rel.pure_left _ _ (rfin_false _)
theorem realExperimentP_eq (F : QFacts) (rounds : ℕ) :
    realExperimentP (reductionP I A rounds) =
      SphincsSecurity.sampleMasterSeed >>= fun secret =>
        (simulateQ (roImpl (List UInt8) (BitVec 256))
          ((liftM (countFrom (fun _ => 1) (hrealize secret keygen) 0) : OracleComp AW _) >>= fun p =>
            absK I A secret p.1.1 rounds (A.initial (p.1.1 : PublicKey) (cacheB p.1.2)) 0 [] p.2)).run' ∅ := by
  unfold realExperimentP
  refine bind_congr fun secret => ?_
  rw [derivation_realize, countHashQueries_eq, src_top F secret rounds]
  rfl
theorem probEvent_le (F : QFacts) (P : Pending I) (rounds Q : ℕ) :
    Pr[fun r => r.won = true ∧ r.hashCalls ≤ Q | (submission I).securityExperiment A rounds] ≤
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | realExperimentP (reductionP I A rounds)] := by
  rw [securityExperiment_eq I A F P rounds, realExperimentP_eq I A F rounds]
  unfold orgGame
  rw [simulateQ_bind, roSim.run'_liftM_bind, ← sampleSecretKey_eq]
  refine probEvent_bind_le' _ fun sk => ?_
  refine Rel.probEvent_le (R := RFin) (roImpl (List UInt8) (BitVec 256)) ?_ _ _ ?_ ∅
  · refine Rel.bind_eq _ fun a => ?_
    exact rel_main I A F P sk a.1.1 rounds _ _ 0 [] a.2 ⟨rfl, rfl, rfl, Nat.zero_le _, by simp⟩
  · intro r b hR hE
    obtain ⟨h1, h2⟩ := hR hE.1
    exact ⟨h1, h2 ▸ hE.2⟩
variable {I}
theorem submission_secure (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (hS : SecurityP) : (submission I).Secure := by
  intro A rounds Q hQ
  calc _ ≤ _ := probEvent_le I A (qFacts F) P rounds Q
    _ ≤ (Q : ℝ≥0∞) / 2 ^ 127 := hS _ Q hQ
    _ = (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := rfl
end ClaudeWCT.W9.T3M.Final.Paired

end
end
-- ==== merged from ClaudeWCT_W9_T3M_Final_CompletenessV6 ====
section

/-! # img-v6 source completeness with the 5,239-byte codec (r3-lean-topbytes)

`expand` normalizes the top path, so an honest signature expands only if every keygen top node passed its zero test
(`TopTreeOK`). The check `topCheck` runs first (it does not change the distribution of `everyMessageProgram`,
`evalDist_presample_computation`); then

`Pr[everyMessageProgram = false] ≤ Pr[checkedOK = false] + Pr[topCheck = false] ≤ 2^-138 + 2^-135 ≤ 2^-128`,

where `checkedOK = (!topCheck || everyMessageProgram)` is handled by the presampled-table argument (as before) and
`topCheck` by the cap-exhaustion bound `TopMoment.Ev_buildTopTree_bad`.
U16b: the honest expander also needs every lower-tree ground node to pass its zero test (`LowerTreesOK`); the
key-level check is `fullCheck = topCheck && GroundFresh.lowerCheck` (lower trees on the cache left by the top tree),
so the bound is `2^-138 + (2^-135 + 2^-150) ≤ 2^-128`. -/

namespace ClaudeWCT.W9.T3.Completeness.Paired
open OracleComp OracleSpec OracleComp.EvalDist ENNReal
open SigGolfCandidate.T3 hiding Signature Witness sign expand verify signPayload
open SigGolfCandidate.T3.Correctness
open SigGolfCandidate.T3.SourceReplay
open SigGolfCandidate.Research.SharedForest
open ClaudeWCT.W9.T3.QuerySpace
open SphincsSecurity.Completeness
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable local instance : SampleableType (SearchKey → HashOutput) := Presampling.tableSampler
noncomputable local instance : SampleableType NonceSampling.NonceOutputs := NonceSampling.nonceSampler

open Classical in
/-- Did every keygen top node pass its zero test? -/
noncomputable def topCheck : M Bool := do
  let levels ← buildTopTree
  pure (decide (ClaudeWCT.W9.T3.TopMoment.TopLevelsOK levels))

/-- U16b: the key-level checks: every keygen top node and every lower-tree ground node (lane num,
`GroundFresh.lowerCheck`, run on the cache left by the top tree) passed its zero test. -/
noncomputable def fullCheck : M Bool := do
  let g ← topCheck
  let l ← ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck
  pure (g && l)

/-- U16b: the key-level checks, then an honest program `P` (`everyMessageProgram`, or the machine-faithful
`Final.Paired.foldB`). -/
noncomputable def checkedProgram (P : M Bool) : M (Bool × Bool) := do
  let g ← fullCheck
  let b ← P
  pure (g, b)

noncomputable def checkedOK (P : M Bool) : M Bool := (fun p : Bool × Bool => !p.1 || p.2) <$> checkedProgram P

theorem hashOnly_topCheck : HashOnly topCheck :=
  hashOnly_bind hashOnly_buildTopTree fun _ => hashOnly_pure _

theorem hashOnly_fullCheck : HashOnly fullCheck :=
  hashOnly_bind hashOnly_topCheck fun _ =>
    hashOnly_bind ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.hashOnly_lowerCheck fun _ => hashOnly_pure _

theorem hashOnly_checkedOK {P : M Bool} (hP : HashOnly P) : HashOnly (checkedOK P) :=
  hashOnly_map _ (hashOnly_bind hashOnly_fullCheck fun _ =>
    hashOnly_bind hP fun _ => hashOnly_pure _)

open Classical in
theorem eval_topCheck (answers : Answers) :
    evalWithAnswerFn answers topCheck = decide (TopTreeOK answers) := by
  unfold topCheck
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_buildTopTree]
  rfl

theorem checkedOK_true_of_good (P : M Bool) (answers : Answers)
    (hP : TopTreeOK answers → LowerTreesOK answers → evalWithAnswerFn answers P = true) :
    evalWithAnswerFn answers (checkedOK P) = true := by
  classical
  unfold checkedOK checkedProgram fullCheck
  simp only [evalWithAnswerFn_map, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_topCheck]
  by_cases htree : TopTreeOK answers
  · cases hl : evalWithAnswerFn answers ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck with
    | false => simp [htree]
    | true =>
        simp [htree, hP htree (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.eval_lowerCheck_true answers hl)]
  · simp [htree]

theorem checked_prepared_failure_zero (P : M Bool) (hPh : HashOnly P)
    (hP : ∀ answers : Answers, SigningComplete answers (evalWithAnswerFn answers keygen).2 → TopTreeOK answers →
      LowerTreesOK answers → evalWithAnswerFn answers P = true) (secret : BitVec 256)
    (nonces : NonceSampling.NonceOutputs) (outputs : NonceSampling.SearchOutputs)
    (hgood : TableGoodForNonces (fun message => BitVec.ofNat 128 (SigGolfCandidate.T3.rhoMod (nonces message))) outputs) :
    Pr[fun value => value=false |
      (simulateQ SphincsSecurity.romImpl (realize secret (checkedOK P))).run'
        (NonceSampling.preparedCache secret nonces outputs)]=0 := by
  refine SigGolfCandidate.T3.Completeness.failure_zero_of_fixed_replay secret (checkedOK P) _ ?_
  intro hash hagree
  have hsearch : Budgets.SearchAgreement outputs (fixedAnswers secret hash) := by
    intro key
    change hash (searchQuery key)=outputs key
    exact hagree (NonceSampling.preparedCache_search secret nonces outputs key)
  have hnonce : ∀ message, evalWithAnswerFn (fixedAnswers secret hash) (privateNonce message)=
      BitVec.ofNat 128 (SigGolfCandidate.T3.rhoMod (nonces message)) := by
    intro message
    have h := hagree (NonceSampling.preparedCache_nonce secret nonces outputs message)
    exact congrArg (fun output : HashOutput => BitVec.ofNat 128 (SigGolfCandidate.T3.rhoMod output)) h
  have hcomplete := tableGoodForNonces_signing outputs (fixedAnswers secret hash)
    (fun message => BitVec.ofNat 128 (SigGolfCandidate.T3.rhoMod (nonces message))) hgood hsearch hnonce
  exact (fixed_replay secret hash _ (hashOnly_checkedOK hPh)).trans
    (congrArg (pure : Bool → ProbComp Bool) (checkedOK_true_of_good P _ (hP _ hcomplete)))

theorem checked_failure_small (P : M Bool) (hPh : HashOnly P)
    (hP : ∀ answers : Answers, SigningComplete answers (evalWithAnswerFn answers keygen).2 → TopTreeOK answers →
      LowerTreesOK answers → evalWithAnswerFn answers P = true) (secret : BitVec 256) :
    Pr[fun value => value=false |
      (simulateQ SphincsSecurity.romImpl (realize secret (checkedOK P))).run' ∅]≤
        1/(2:ENNReal)^138 := by
  have hp := congrArg (fun law => probEvent law (fun value : Bool => value=false))
    (NonceSampling.presample_source secret (checkedOK P))
  simp only [probEvent_evalSPMF] at hp
  rw [hp]
  apply probEvent_bind_le_of_forall_le
  intro nonces _
  refine (probEvent_bind_le_probEvent
    (p:=fun outputs => ¬TableGoodForNonces (fun message => BitVec.ofNat 128 (SigGolfCandidate.T3.rhoMod (nonces message))) outputs)
    (fun outputs _ hgood => checked_prepared_failure_zero P hPh hP secret nonces outputs (not_not.mp hgood))).trans ?_
  exact tableGoodForNonces_failure _

/-- The top check fails with probability at most `2^-135` (cap exhaustion). -/
theorem topCheck_failure_small (secret : BitVec 256) :
    Pr[fun value => value=false |
      (simulateQ SphincsSecurity.romImpl (realize secret topCheck)).run' ∅] ≤ ENNReal.ofReal (1 / 2 ^ 135) := by
  classical
  refine le_trans (le_of_eq ?_) (ClaudeWCT.W9.T3.TopMoment.Ev_buildTopTree_bad secret)
  rw [StateT.run'_eq]
  change Pr[fun value => value = false | Prod.fst <$> Sampling.roRun secret topCheck ∅] = _
  unfold topCheck
  rw [Sampling.roRun_bind, map_bind, probEvent_bind_eq_tsum]
  unfold ClaudeWCT.W9.T3.TopMoment.Ev
  rw [expectedValue_def]
  refine tsum_congr fun r => ?_
  rw [Sampling.roRun_pure, map_pure, probEvent_pure]
  congr 1
  by_cases h : ClaudeWCT.W9.T3.TopMoment.TopLevelsOK r.1 <;> simp [h]

theorem probEvent_bind_le_split {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (p : α → Prop)
    (q : β → Prop) (ε : ENNReal) (h : ∀ x ∈ support mx, ¬ p x → Pr[q | f x] ≤ ε) :
    Pr[q | mx >>= f] ≤ Pr[p | mx] + ε := by
  classical
  rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
  calc
    _ ≤ ∑' x, ((if p x then Pr[=x | mx] else 0) + Pr[=x | mx] * ε) := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ support mx
      · by_cases hp : p x
        · rw [if_pos hp]
          exact le_add_right (mul_le_of_le_one_right' probEvent_le_one)
        · rw [if_neg hp, zero_add]
          exact mul_le_mul' le_rfl (h x hx hp)
      · rw [probOutput_eq_zero_of_not_mem_support hx]
        simp
    _ = (∑' x, if p x then Pr[=x | mx] else 0) + (∑' x, Pr[=x | mx]) * ε := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left zero_le tsum_probOutput_le_one)

/-- U16b: the cache left by the top check has every ground entry fresh (lane num, `buildTopTree_allGFresh`). -/
theorem topCheck_allGFresh (secret : BitVec 256) (r : Bool × Sampling.RCache)
    (hr : r ∈ support (Sampling.roRun secret topCheck ∅)) : ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.AllGFresh r.2 := by
  unfold topCheck at hr
  rw [Sampling.roRun_bind] at hr
  simp only [Sampling.roRun_pure, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  exact ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.buildTopTree_allGFresh secret ∅ ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.allGFresh_empty r0 hr0

/-- E8 stage 2: the cache left by the top check has every FTS ground entry fresh (`FtsComplete.buildTopTree_allFFresh`). -/
theorem topCheck_allFFresh (secret : BitVec 256) (r : Bool × Sampling.RCache)
    (hr : r ∈ support (Sampling.roRun secret topCheck ∅)) : ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.AllFFresh r.2 := by
  unfold topCheck at hr
  rw [Sampling.roRun_bind] at hr
  simp only [Sampling.roRun_pure, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  exact ClaudeWCT.W9.T3.Freshness.Paired.FtsComplete.buildTopTree_allFFresh secret ∅
    ClaudeWCT.W9.T3.Freshness.Paired.FtsFresh.allFFresh_empty r0 hr0

/-- U16b: the key-level checks fail with probability at most `2^-135 + 2^-150` (top caps, then lower caps on the
fresh cache left by the top tree). -/
theorem fullCheck_failure_small (secret : BitVec 256) :
    Pr[fun value => value=false |
      (simulateQ SphincsSecurity.romImpl (realize secret fullCheck)).run' ∅] ≤
        ENNReal.ofReal (1 / 2 ^ 135) + ENNReal.ofReal (1 / 2 ^ 150) := by
  classical
  rw [StateT.run'_eq]
  change Pr[fun value => value = false | Prod.fst <$> Sampling.roRun secret fullCheck ∅] ≤ _
  unfold fullCheck
  rw [Sampling.roRun_bind, map_bind]
  refine (probEvent_bind_le_split _ _ (fun r : Bool × Sampling.RCache => r.1 = false) _ _
    (fun r hr hne => ?_)).trans (add_le_add ?_ le_rfl)
  · have h1 : r.1 = true := by simpa using hne
    rw [Sampling.roRun_bind, map_bind]
    simp only [Sampling.roRun_pure, map_pure, h1, Bool.true_and]
    refine le_trans (le_of_eq ?_) (ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck_failure_small secret r.2
      (topCheck_allGFresh secret r hr) (topCheck_allFFresh secret r hr))
    rw [StateT.run'_eq]
    change _ = Pr[fun value => value = false | Prod.fst <$> Sampling.roRun secret
      ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck r.2]
    rw [probEvent_map, show (Sampling.roRun secret ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck r.2 >>=
        fun a => pure a.1) = Prod.fst <$> Sampling.roRun secret
          ClaudeWCT.W9.T3.Freshness.Paired.GroundFresh.lowerCheck r.2 from by rw [map_eq_bind_pure_comp]; rfl,
      probEvent_map]
  · have h := topCheck_failure_small secret
    rw [StateT.run'_eq] at h
    change Pr[fun value => value = false | Prod.fst <$> Sampling.roRun secret topCheck ∅] ≤ _ at h
    rwa [probEvent_map] at h

/-- Running the key-level checks first does not change the law of `P`; on the joint run a failure of `P` is a
failure of `checkedOK P` or of `fullCheck`. -/
theorem failure_le (P : M Bool) (secret : BitVec 256) :
    Pr[fun value => value=false |
      (simulateQ SphincsSecurity.romImpl (realize secret P)).run' ∅] ≤
    Pr[fun value => value=false |
      (simulateQ SphincsSecurity.romImpl (realize secret (checkedOK P))).run' ∅] +
    Pr[fun value => value=false |
      (simulateQ SphincsSecurity.romImpl (realize secret fullCheck)).run' ∅] := by
  classical
  -- the joint law
  set A := Sampling.roRun secret fullCheck ∅ with hA
  set J : ProbComp (Bool × Bool) := A >>= fun r =>
    (fun b => (r.1, b)) <$> (Prod.fst <$> Sampling.roRun secret P r.2) with hJ
  have hev : 𝒮[(simulateQ SphincsSecurity.romImpl (realize secret P)).run' ∅] =
      𝒮[Prod.snd <$> J] := by
    rw [SphincsSecurity.Seeded.evalDist_presample_computation (realize secret P)
      (realize secret fullCheck) ∅]
    rw [hJ, map_bind]
    simp only [Functor.map_map]
    rfl
  have hck : (simulateQ SphincsSecurity.romImpl (realize secret (checkedOK P))).run' ∅ =
      (fun p : Bool × Bool => !p.1 || p.2) <$> J := by
    rw [StateT.run'_eq]
    change Prod.fst <$> Sampling.roRun secret (checkedOK P) ∅ = _
    unfold checkedOK checkedProgram
    rw [Sampling.roRun_map, Sampling.roRun_bind, hJ]
    simp only [Sampling.roRun_pure, Sampling.roRun_map, map_bind, Functor.map_map,
      bind_pure_comp]
    rfl
  have htc : (simulateQ SphincsSecurity.romImpl (realize secret fullCheck)).run' ∅ = Prod.fst <$> A := by
    rw [StateT.run'_eq]; rfl
  have hp := congrArg (fun law => probEvent law (fun value : Bool => value=false)) hev
  simp only [probEvent_evalSPMF] at hp
  rw [hp, hck, htc, probEvent_map, probEvent_map, probEvent_map]
  refine le_trans (probEvent_mono'' (q := fun x : Bool × Bool => (!x.1 || x.2) = false ∨ x.1 = false)
    (fun x hx => by cases x.1 <;> simp_all)) ?_
  refine le_trans (probEvent_or_le _ _ _) (add_le_add le_rfl ?_)
  rw [hJ]
  refine probEvent_bind_le_probEvent (p := fun r : Bool × Sampling.RCache => r.1 = false) (fun r _ hr => ?_)
  rw [probEvent_map]
  have : r.1 = true := by simpa using hr
  simp [Function.comp_def, this]

theorem failure_small (P : M Bool) (hPh : HashOnly P)
    (hP : ∀ answers : Answers, SigningComplete answers (evalWithAnswerFn answers keygen).2 → TopTreeOK answers →
      LowerTreesOK answers → evalWithAnswerFn answers P = true) (secret : BitVec 256) :
    Pr[fun value => value=false |
      (simulateQ SphincsSecurity.romImpl (realize secret P)).run' ∅] ≤
        1/(2:ENNReal)^128 := by
  refine (failure_le P secret).trans ?_
  refine le_trans (add_le_add (checked_failure_small P hPh hP secret) (fullCheck_failure_small secret)) ?_
  have hk : ∀ k : Nat, ENNReal.ofReal (1 / 2 ^ k) = 1 / (2 : ENNReal) ^ k := fun k => by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [← hk 138, ← hk 128, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem everyMessage_failure_small (secret : BitVec 256) :
    Pr[fun value => value=false |
      (simulateQ SphincsSecurity.romImpl (realize secret everyMessageProgram)).run' ∅] ≤
        1/(2:ENNReal)^128 :=
  failure_small everyMessageProgram hashOnly_everyMessageProgram
    (fun answers hc ht hl => everyMessageProgram_true_of_complete answers hc ht hl) secret

theorem source_completeness (secret : BitVec 256) :
    1-1/(2:ENNReal)^128≤
      Pr[=true | (simulateQ SphincsSecurity.romImpl (realize secret everyMessageProgram)).run' ∅] := by
  have hf := everyMessage_failure_small secret
  rw [probEvent_eq_eq_probOutput] at hf
  rw [probOutput_true_eq_sub]
  simp only [probFailure_eq_zero,tsub_zero]
  exact tsub_le_tsub_left hf 1

/-- U16b: the machine-faithful honest fold `Final.Paired.foldB` succeeds on complete oracles whose top and lower
trees pass every zero test. -/
theorem foldB_true (E : ClaudeWCT.W9.T3M.Final.Paired.EncodingFacts)
    (F : ClaudeWCT.W9.T3M.Final.Paired.SourceQueries) (answers : Answers)
    (hc : SigningComplete answers (evalWithAnswerFn answers keygen).2) (ht : TopTreeOK answers)
    (hl : LowerTreesOK answers) : evalWithAnswerFn answers ClaudeWCT.W9.T3M.Final.Paired.foldB = true := by
  rw [ClaudeWCT.W9.T3M.Final.Paired.eval_foldB_of_lower E F answers hl,
    ← ClaudeWCT.W9.T3M.Final.Paired.everyMessageProgram_eq E F]
  exact everyMessageProgram_true_of_complete answers hc ht hl

theorem hashOnly_foldB (E : ClaudeWCT.W9.T3M.Final.Paired.EncodingFacts)
    (F : ClaudeWCT.W9.T3M.Final.Paired.SourceQueries) (S : ClaudeWCT.W9.T3M.Final.Paired.SourceFacts) :
    HashOnly ClaudeWCT.W9.T3M.Final.Paired.foldB :=
  SigGolfCandidate.T3M.allQ_mono (ClaudeWCT.W9.T3M.Final.Paired.allQ_foldB_isHash E F S) (fun q hq => by
    rcases q with ((q | q) | q) <;> simp_all [SigGolfCandidate.T3M.isHash, SigGolfCandidate.T3.SourceReplay.isHash])

/-- U16b source completeness of the machine-faithful honest fold. -/
theorem foldB_completeness (E : ClaudeWCT.W9.T3M.Final.Paired.EncodingFacts)
    (F : ClaudeWCT.W9.T3M.Final.Paired.SourceQueries) (S : ClaudeWCT.W9.T3M.Final.Paired.SourceFacts)
    (secret : BitVec 256) :
    1-1/(2:ENNReal)^128≤
      Pr[=true | (simulateQ SphincsSecurity.romImpl (realize secret ClaudeWCT.W9.T3M.Final.Paired.foldB)).run' ∅] := by
  have hf := failure_small _ (hashOnly_foldB E F S) (fun answers hc ht hl => foldB_true E F answers hc ht hl) secret
  rw [probEvent_eq_eq_probOutput] at hf
  rw [probOutput_true_eq_sub]
  simp only [probFailure_eq_zero,tsub_zero]
  exact tsub_le_tsub_left hf 1
end ClaudeWCT.W9.T3.Completeness.Paired
end

namespace ClaudeWCT.W9.T3M.Final.Paired
open SigGolfCandidate.Legacy
open ClaudeWCT.W9.T3M (Images)
variable {I : Images}
/-- Completeness of the submission (U16b: through the machine-faithful honest fold `foldB`). -/
theorem submission_complete (E : EncodingFacts) (F : SourceQueries) (P : Pending I) (S : SourceFacts) :
    (submission I).Complete :=
  submission_complete_of E F P S (fun sk => ClaudeWCT.W9.T3.Completeness.Paired.foldB_completeness E F S sk)
end ClaudeWCT.W9.T3M.Final.Paired
-- ==== merged from T3M_Verify_HashAgree ====
section

namespace SigGolfCandidate.T3M.Verify
open OracleComp OracleSpec SigGolfCandidate.Legacy
def Agree (f g : Hash) {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  OracleComp.recOn oa (fun _ => True) (fun t _ ih => f t = g t ∧ ih (f t))
variable {f g : Hash}
theorem agree_pure {α : Type} (a : α) : Agree f g (pure a : OracleComp HashSpec α) := trivial
theorem agree_query_bind {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    Agree f g ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) ↔ f q = g q ∧ Agree f g (k (f q)) :=
  Iff.rfl
theorem eval_liftQ (h : Hash) (q : Query) :
    evalWithAnswerFn h (liftM (OracleSpec.query q) : OracleComp HashSpec _) = h q := by
  simp [evalWithAnswerFn]
theorem agree_eval {α : Type} {oa : OracleComp HashSpec α} (h : Agree f g oa) :
    evalWithAnswerFn f oa = evalWithAnswerFn g oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ : f q = g q ∧ Agree f g (k (f q)) := h
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_liftQ, eval_liftQ, ← hq]
    exact ih _ hk
theorem agree_bind_iff {α β : Type} (oa : OracleComp HashSpec α) (ob : α → OracleComp HashSpec β) :
    Agree f g (oa >>= ob) ↔ Agree f g oa ∧ Agree f g (ob (evalWithAnswerFn f oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind, evalWithAnswerFn_pure]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | query_bind q k ih =>
    rw [bind_assoc]
    show (f q = g q ∧ Agree f g (k (f q) >>= ob)) ↔ (f q = g q ∧ Agree f g (k (f q))) ∧ _
    rw [ih, evalWithAnswerFn_bind, eval_liftQ]
    tauto
theorem agree_bind {α β : Type} {oa : OracleComp HashSpec α} {ob : α → OracleComp HashSpec β}
    (h1 : Agree f g oa) (h2 : Agree f g (ob (evalWithAnswerFn f oa))) : Agree f g (oa >>= ob) :=
  (agree_bind_iff oa ob).mpr ⟨h1, h2⟩
theorem agree_map_iff {α β : Type} (h : α → β) (oa : OracleComp HashSpec α) :
    Agree f g (h <$> oa) ↔ Agree f g oa := by
  rw [map_eq_bind_pure_comp, agree_bind_iff]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', trivial⟩⟩
theorem agree_of_allQ {α : Type} {oa : OracleComp HashSpec α} (h : AllQueriesSatisfy oa (fun q => f q = g q)) :
    Agree f g oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    exact ⟨h.1, ih _ (h.2 _)⟩
def BadAns (lay : T3.Layer) (a : BitVec 256) : Prop :=
  (∃ ds, T3.decode lay (ClaudeWCT.WCT9.encodingAnswer lay a) = some ds ∧
    ClaudeWCT.WCT9.wordCredit lay ds + 4 * ClaudeWCT.WCT9.savedCopies lay ds <
      ClaudeWCT.WCT9.producerFloor lay + ClaudeWCT.WCT9.dispatchPenalty lay ds)
open Classical in
noncomputable def okHash (hash : Hash) : Hash :=
  fun q => if ∃ lay : T3.Layer, EncQ lay.val q ∧ BadAns lay (hash q) then BitVec.allOnes 256 else hash q
theorem okHash_eq (hash : Hash) {q : Query} (h : ¬ ∃ lay : T3.Layer, EncQ lay.val q ∧ BadAns lay (hash q)) :
    okHash hash q = hash q := by
  unfold okHash
  rw [if_neg h]
theorem okHash_eq_of_not_enc (hash : Hash) {q : Query} (h : ∀ lay : T3.Layer, ¬ EncQ lay.val q) :
    okHash hash q = hash q :=
  okHash_eq hash (fun ⟨lay, h', _⟩ => h lay h')
theorem decode_allOnes (lay : T3.Layer) : T3.decode lay (ClaudeWCT.WCT9.encodingAnswer lay (BitVec.allOnes 256)) = none := by
  revert lay
  decide +kernel
theorem hashOk_okHash (hash : Hash) : HashOk (okHash hash) := by
  intro lay q hq ds hds
  by_cases hb : ∃ lay' : T3.Layer, EncQ lay'.val q ∧ BadAns lay' (hash q)
  · unfold okHash at hds
    rw [if_pos hb, decode_allOnes] at hds
    cases hds
  · rw [okHash_eq hash hb] at hds
    by_contra hc
    exact hb ⟨lay, hq, ds, hds, by omega⟩
end SigGolfCandidate.T3M.Verify

namespace SigGolfCandidate.T3M.Verify
open OracleComp OracleSpec SigGolfCandidate.Legacy
def BadAnsBy (floors : T3.Layer → Nat) (high : Bool) (lay : T3.Layer) (q : Query) (a : BitVec 256) : Prop :=
  (∃ ds, ClaudeWCT.WCT9.CanonicalPolicy.decode lay (ClaudeWCT.WCT9.verificationAnswer lay high a) = some ds ∧
    ClaudeWCT.WCT9.CanonicalPolicy.pathReward lay (ClaudeWCT.WCT9.verificationLow lay high a) ds + queryPathSave lay q <
      floors lay + ClaudeWCT.WCT9.dispatchPenalty lay ds)
open Classical in
/-- Replace every encoding answer whose verifier-read word (for the hint `high`) is below its floor. -/
noncomputable def okHashBy (floors : T3.Layer → Nat) (high : Bool) (hash : Hash) : Hash :=
  fun q => if ∃ lay : T3.Layer, EncQ lay.val q ∧ BadAnsBy floors high lay q (hash q) then BitVec.allOnes 256 else hash q
theorem okHashBy_eq (floors : T3.Layer → Nat) (high : Bool) (hash : Hash) {q : Query}
    (h : ¬ ∃ lay : T3.Layer, EncQ lay.val q ∧ BadAnsBy floors high lay q (hash q)) :
    okHashBy floors high hash q = hash q := by
  unfold okHashBy
  rw [if_neg h]
theorem okHashBy_eq_of_not_enc (floors : T3.Layer → Nat) (high : Bool) (hash : Hash) {q : Query}
    (h : ∀ lay : T3.Layer, ¬ EncQ lay.val q) :
    okHashBy floors high hash q = hash q :=
  okHashBy_eq floors high hash (fun ⟨lay, h', _⟩ => h lay h')
theorem canonical_decode_allOnes (lay : T3.Layer) (high : Bool) :
    ClaudeWCT.WCT9.CanonicalPolicy.decode lay (ClaudeWCT.WCT9.verificationAnswer lay high (BitVec.allOnes 256)) = none := by
  revert lay high
  decide +kernel
theorem hashOkBy_okHashBy (floors : T3.Layer → Nat) (high : Bool) (hash : Hash) :
    HashOkBy floors high (okHashBy floors high hash) := by
  intro lay q hq ds hds
  by_cases hb : ∃ lay' : T3.Layer, EncQ lay'.val q ∧ BadAnsBy floors high lay' q (hash q)
  · unfold okHashBy at hds
    rw [if_pos hb, canonical_decode_allOnes] at hds
    cases hds
  · rw [okHashBy_eq floors high hash hb] at hds ⊢
    by_contra hc
    exact hb ⟨lay, hq, ds, hds, by omega⟩
end SigGolfCandidate.T3M.Verify
end
-- ==== merged from ClaudeWCT_W9_T3M_Final_CreditBridge ====
section

section
open OracleComp OracleSpec
namespace ClaudeWCT.W9.T3M.Final.Credit
open SigGolfCandidate.Legacy
open SigGolfCandidate.T3 (M Spec Layer Digest HashOutput HashInput route counterLimit decode shortHash
  publicHash pad64 header chainCount height maxDigit rowTweak nodeTweak digestHeader)
open SigGolfCandidate.T3M (mrealize mrealize_bind mrealize_map mrealize_shortHash toQ toQ_injOn Aligned PubGood
  isPublic allQ_pure allQ_bind allQ_map allQ_ite allQ_foldlM allQ_mapM)
open SigGolfCandidate.T3M.Verify (queryPathSave EncQ HashOk Agree agree_bind agree_bind_iff agree_map_iff agree_eval okHash
  okHash_eq okHash_eq_of_not_enc hashOk_okHash BadAns eval_liftQ)
open SigGolfCandidate.T3.Security.Wots.Enc (NonEnc nonEnc_prefixed nonEnc_chainInput nonEnc_of_hdr
  nodeTweak_ne_row rowTweak_layer hyperH_layer NotHyper notHyper_of_marker nonEnc_pad64_long leafInput_long
  chainCount_ge4)
open SphincsSecurity (bytesLE bytesLE_length bytesLE_injective)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
def NotEncS : Spec.Domain → Prop
  | .inl (.inr input) => ∀ lay : Layer, ¬ EncQ lay.val (toQ input)
  | _ => False
/-- C2/C3 (FULL): an encoding query has any row-tweak high word (EncQ), so a non-encoding query is told apart by its
length or a non-hyper 16-byte header (`NonEnc`, S23b). Adapted from b3cc11b. -/
theorem notEncS_of {input : HashInput} (hal : Aligned input) (hn : NonEnc (.inl (.inr input))) :
    NotEncS (.inl (.inr input)) := by
  rintro lay ⟨i, hi, hq, routed, hp, hb⟩
  have hi' : Aligned i := ⟨by omega, by omega⟩
  have e : input = i := toQ_injOn hal hi' hq
  refine hn ⟨by rw [e]; exact hi, lay, routed / 2 ^ height lay, routed % 2 ^ height lay, hp, ?_⟩
  rw [e, Nat.div_add_mod']
  exact hb
theorem pad64_aligned' (y : HashInput) (hy : 0 < y.length) : Aligned (pad64 y) :=
  ⟨SigGolfCandidate.T3.Cost.pad64_positive y hy, SigGolfCandidate.T3.Cost.pad64_aligned y⟩
theorem notEnc_publicHash (y : HashInput) (hy : 0 < y.length) (hn : NonEnc (.inl (.inr (pad64 y)))) :
    AllQueriesSatisfy (publicHash y) NotEncS :=
  (allQueriesSatisfy_query_iff _ _).mpr (notEncS_of (pad64_aligned' y hy) hn)
theorem notEnc_shortHash (y : HashInput) (hy : 0 < y.length) (hn : NonEnc (.inl (.inr (pad64 y)))) :
    AllQueriesSatisfy (shortHash y) NotEncS := by
  unfold shortHash
  exact allQ_bind (notEnc_publicHash y hy hn) fun _ => allQ_pure _
theorem notEnc_halfHash (high : Bool) (y : HashInput) (hy : 0 < y.length) (hn : NonEnc (.inl (.inr (pad64 y)))) :
    AllQueriesSatisfy (ClaudeWCT.WCT9.halfHash high y) NotEncS := by
  rw [ClaudeWCT.WCT9.halfHash_eq]
  exact allQ_bind (notEnc_publicHash y hy hn) fun _ => allQ_pure _
theorem allQ_bind_support {α β : Type} {P : Spec.Domain → Prop} {p : M α} {f : α → M β}
    (hp : AllQueriesSatisfy p P) (hf : ∀ a ∈ support p, AllQueriesSatisfy (f a) P) :
    AllQueriesSatisfy (p >>= f) P := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind]
    exact hf a (by simp)
  | query_bind t mx ih =>
    rw [bind_assoc]
    rw [allQueriesSatisfy_query_bind_iff] at hp ⊢
    refine ⟨hp.1, fun u => ih u (hp.2 u) fun a ha => hf a ?_⟩
    rw [mem_support_bind_iff]
    exact ⟨u, by simp, ha⟩
theorem allQ_and {α : Type} {P P' : Spec.Domain → Prop} {p : M α} (h : AllQueriesSatisfy p P)
    (h' : AllQueriesSatisfy p P') : AllQueriesSatisfy p (fun q => P q ∧ P' q) := by
  induction p using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind q k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h h' ⊢
    exact ⟨⟨h.1, h'.1⟩, fun u => ih u (h.2 u) (h'.2 u)⟩
theorem allQ_mono' {α : Type} {P P' : Spec.Domain → Prop} {p : M α} (h : AllQueriesSatisfy p P)
    (hP : ∀ q, P q → P' q) : AllQueriesSatisfy p P' := by
  induction p using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind q k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h ⊢
    exact ⟨hP _ h.1, fun u => ih u (h.2 u)⟩
theorem notEnc_digest (rho : Digest) (m : SigGolfCandidate.T3.Message) (c : BitVec 32) :
    AllQueriesSatisfy (SigGolfCandidate.T3.digest rho m c) NotEncS := by
  unfold SigGolfCandidate.T3.digest
  apply notEnc_publicHash _ (by simp [SigGolfCandidate.T3.digestInput, bytesLE_length])
  apply nonEnc_of_hdr _ (digestHeader c) _
    (notHyper_of_marker (by rw [SigGolfCandidate.T3.digestHeader_marker]; decide))
  unfold SigGolfCandidate.T3.digestInput
  rw [SigGolfCandidate.T3M.Extract.hdrBlock_pad64 _ (by simp only [List.length_append, bytesLE_length]; omega),
    SigGolfCandidate.T3M.Extract.hdrBlock_prefix]
theorem notEnc_recoverFts (sig : ClaudeWCT.WCT9.Signature) (index : Nat) (output : HashOutput) :
    AllQueriesSatisfy (ClaudeWCT.WCT9.recoverFts sig index output) NotEncS := by
  have h1 : AllQueriesSatisfy (ClaudeWCT.WCT9.recoverFts sig index output) (ClaudeWCT.WCT9.FtsQuery index) :=
    ClaudeWCT.WCT9.allQueriesSatisfy_of_bound (ClaudeWCT.WCT9.ftsBound_recoverFts index sig output)
  have h2 := ClaudeWCT.W9.T3M.pubGood_recoverFts sig index output
  refine allQ_mono' (allQ_and h1 h2) ?_
  rintro ((n | input) | c) ⟨hf, hg⟩
  · exact hg.1.elim
  · exact notEncS_of ⟨hg.2.1, hg.2.2⟩ (ClaudeWCT.WCT9.Wots.ftsQuery_nonEnc hf)
  · exact hg.1.elim
theorem notEnc_chain (lay : Layer) (tree leaf i start count : Nat) (v : Digest) :
    AllQueriesSatisfy (SigGolfCandidate.T3.chain lay tree leaf i start count v) NotEncS :=
  allQ_foldlM _ _ (fun _ _ => notEnc_shortHash _
    (by simp [SigGolfCandidate.T3.chainInput, bytesLE_length, SigGolfCandidate.T3.zero16])
    (nonEnc_chainInput _ _ _ _ _ _)) _
/-- C3: a leaf block carries its leaf's hyper label; its length (at least 4 chain ends) keeps it apart. -/
theorem notEnc_leafHash (lay : Layer) (tree leaf : Nat) (ends : List Digest) (hlen : 4 ≤ ends.length) :
    AllQueriesSatisfy (SigGolfCandidate.T3.leafHash lay tree leaf ends) NotEncS := by
  unfold SigGolfCandidate.T3.leafHash
  have hl := leafInput_long lay tree leaf ends hlen
  exact notEnc_shortHash _ (by omega) (nonEnc_pad64_long _ hl)
/-- Pairing stage 1: a chain row of the current scheme (F or G format) is no encoding row (header marker). -/
theorem nonEnc_chainInputW (lay : Layer) (tree leaf i s : Nat) (v : Digest) :
    NonEnc (.inl (.inr (pad64 (ClaudeWCT.WCT9.chainInputW lay tree leaf i s v)))) := by
  apply nonEnc_of_hdr _ (SigGolfCandidate.T3.chainHeader lay tree leaf i s) _
    (notHyper_of_marker (by
      unfold SigGolfCandidate.T3.tweakMarker
      have := SigGolfCandidate.T3.chainHeader_firstByte lay tree leaf i s; omega))
  rw [ClaudeWCT.WCT9.chainInputW_padded]
  exact ClaudeWCT.WCT9.chainInputW_header _ _ _ _ _ _
theorem notEnc_chainW (lay : Layer) (tree leaf i start count : Nat) (v : Digest) :
    AllQueriesSatisfy (ClaudeWCT.WCT9.chainW lay tree leaf i start count v) NotEncS :=
  allQ_foldlM _ _ (fun _ _ => notEnc_halfHash _ _
    (by rw [ClaudeWCT.WCT9.chainInputW_length]; omega)
    (nonEnc_chainInputW _ _ _ _ _ _)) _
/-- Witness stack: the WOTS chain of the T3 text (`topChain = chainW 0 0` on the top, `chain` below). -/
theorem notEnc_layChain (lay : Layer) (tree leaf i start count : Nat) (v : Digest) :
    AllQueriesSatisfy (SigGolfCandidate.T3.layChain lay tree leaf i start count v) NotEncS := by
  unfold SigGolfCandidate.T3.layChain
  split
  · rw [← ClaudeWCT.WCT9.chainW_top_eq]; exact notEnc_chainW _ _ _ _ _ _ _
  · exact notEnc_chain _ _ _ _ _ _ _
theorem notEnc_lowerLeafHash (lay : Layer) (tree leaf : Nat) (ends : List Digest) (hlen : 4 ≤ ends.length) :
    AllQueriesSatisfy (ClaudeWCT.WCT9.lowerLeafHash lay tree leaf ends) NotEncS := by
  have hl := leafInput_long lay tree leaf ends hlen
  have e := ClaudeWCT.W9.T3M.leafInputW_length lay tree leaf 0 0 ends
  unfold ClaudeWCT.WCT9.lowerLeafHash ClaudeWCT.WCT9.leafHashW ClaudeWCT.WCT9.lowerHash
  exact notEnc_halfHash _ _ (by rw [e]; omega) (nonEnc_pad64_long _ (by rw [e]; exact hl))
/-- C2: a packed lower node word has marker `128 + heap`, so it is no hyper word. C41: a layer-1 pair label is below
`2 ^ 18`, a hyper word `≥ 2 ^ 28`. -/
theorem lowerTweak_notHyper (lay tree heap : Nat) (hh : heap < 128) :
    NotHyper (ClaudeWCT.WCT9.lowerTweak lay tree heap) :=
  SigGolfCandidate.T3.Security.Wots.Enc.notHyper_lowerTweak hh lay tree
theorem notEnc_lowerNodeHash (lay tree heap : Nat) (left right : Digest) (hh : lay ≠ 0 → heap < 128) :
    AllQueriesSatisfy (ClaudeWCT.WCT9.lowerNodeHash lay tree heap left right) NotEncS := by
  unfold ClaudeWCT.WCT9.lowerNodeHash ClaudeWCT.WCT9.lowerHash ClaudeWCT.WCT9.merkleNodeInput
  rw [List.append_assoc (bytesLE 16 left ++ bytesLE 16 (ClaudeWCT.WCT9.merkleTweak lay tree heap))]
  refine notEnc_halfHash _ _ (by simp [bytesLE_length])
    (nonEnc_of_hdr _ (ClaudeWCT.WCT9.merkleTweak lay tree heap) ?_ ?_)
  · rw [SigGolfCandidate.T3M.Extract.hdrBlock_pad64 _ (by simp only [List.length_append, bytesLE_length]; omega),
      SigGolfCandidate.T3M.Extract.hdrBlock_prefix]
  · by_cases h0 : lay = 0
    · subst h0; rw [ClaudeWCT.WCT9.merkleTweak_top]; exact nodeTweak_ne_row 3 0 tree heap (by decide) (fun _ _ => rfl)
    · rw [ClaudeWCT.WCT9.merkleTweak_lower h0]; exact lowerTweak_notHyper _ _ _ (hh h0)
/-- U16b: a lower node hash with a nonce in its pad block (`lowerNodeHashN`) is no encoding query either. -/
theorem notEnc_lowerNodeHashN (lay tree heap n : Nat) (left right : Digest) (hh : lay ≠ 0 → heap < 128) :
    AllQueriesSatisfy (ClaudeWCT.WCT9.lowerNodeHashN lay tree heap n left right) NotEncS := by
  unfold ClaudeWCT.WCT9.lowerNodeHashN ClaudeWCT.WCT9.lowerHash ClaudeWCT.WCT9.lowerNodeInputN
  rw [List.append_assoc (bytesLE 16 left ++ bytesLE 16 (ClaudeWCT.WCT9.merkleTweak lay tree heap))]
  refine notEnc_halfHash _ _ (by simp [bytesLE_length])
    (nonEnc_of_hdr _ (ClaudeWCT.WCT9.merkleTweak lay tree heap) ?_ ?_)
  · rw [SigGolfCandidate.T3M.Extract.hdrBlock_pad64 _ (by
      simp only [List.length_append, bytesLE_length, SigGolfCandidate.T3.nonceBytes]; omega),
      SigGolfCandidate.T3M.Extract.hdrBlock_prefix]
  · by_cases h0 : lay = 0
    · subst h0; rw [ClaudeWCT.WCT9.merkleTweak_top]; exact nodeTweak_ne_row 3 0 tree heap (by decide) (fun _ _ => rfl)
    · rw [ClaudeWCT.WCT9.merkleTweak_lower h0]; exact lowerTweak_notHyper _ _ _ (hh h0)
theorem mapM_support_length {α β : Type} (f : α → M β) :
    ∀ (xs : List α) (ys : List β), ys ∈ support (xs.mapM f) → ys.length = xs.length
  | [], ys, h => by simpa using h
  | x :: xs, ys, h => by
    rw [List.mapM_cons, mem_support_bind_iff] at h
    obtain ⟨y, -, h⟩ := h
    rw [mem_support_bind_iff] at h
    obtain ⟨zs, hzs, h⟩ := h
    simp only [support_pure, Set.mem_singleton_iff] at h
    subst h
    simp [mapM_support_length f xs zs hzs]
/-- Legacy node hash, top tree only (C2/C3: a legacy lower node tweak is a hyper word with high word `heap`, which
`EncQ` no longer tells apart by its header). -/
theorem notEnc_nodeHash (lay tree heap : Nat) (left right : Digest)
    (hroot : lay < 4 → lay = 0) :
    AllQueriesSatisfy (SigGolfCandidate.T3.nodeHash 3 lay tree heap left right) NotEncS := by
  unfold SigGolfCandidate.T3.nodeHash
  rw [List.append_assoc (bytesLE 16 left ++ bytesLE 16 (nodeTweak 3 lay tree heap))]
  refine notEnc_shortHash _ (by simp [bytesLE_length]) (nonEnc_of_hdr _ _ ?_
    (nodeTweak_ne_row 3 lay tree heap (by decide) (fun _ => hroot)))
  rw [SigGolfCandidate.T3M.Extract.hdrBlock_pad64 _ (by simp only [List.length_append, bytesLE_length]; omega),
    SigGolfCandidate.T3M.Extract.hdrBlock_prefix]
theorem notEnc_recoverLayer (sig : SigGolfCandidate.T3.Signature) (index : Nat) (lay : Layer) (digits : List Nat)
    (hlay : lay.val = 0) :
    AllQueriesSatisfy (SigGolfCandidate.T3.recoverLayer sig index lay digits) NotEncS := by
  unfold SigGolfCandidate.T3.recoverLayer
  exact allQ_bind_support (allQ_mapM _ _ fun _ => notEnc_layChain _ _ _ _ _ _ _) fun _ hends =>
    allQ_bind (notEnc_leafHash _ _ _ _ (by
      rw [mapM_support_length _ _ _ hends, List.length_finRange]; exact chainCount_ge4 _)) fun _ =>
      allQ_foldlM _ _ (fun _ _ => notEnc_nodeHash _ _ _ _ _ (fun _ => hlay)) _
/-- img-v6: a top node hash with a nonce pad is a node row (node tweak header), never an encoding row. -/
theorem notEnc_topNodeHashN (heap n : Nat) (left right : Digest) :
    AllQueriesSatisfy (SigGolfCandidate.T3.topNodeHashN heap n left right) NotEncS := by
  unfold SigGolfCandidate.T3.topNodeHashN SigGolfCandidate.T3.topNodeInput SigGolfCandidate.T3.nonceBytes
  rw [← ClaudeWCT.WCT9.halfHash_eq_projHash,
    List.append_assoc (bytesLE 16 left ++ bytesLE 16 (nodeTweak 3 0 0 heap))]
  refine notEnc_halfHash _ _ (by simp [bytesLE_length]) (nonEnc_of_hdr _ _ ?_
    (nodeTweak_ne_row 3 0 0 heap (by decide) (fun _ _ => rfl)))
  rw [SigGolfCandidate.T3M.Extract.hdrBlock_pad64 _ (by simp only [List.length_append, bytesLE_length]; omega),
    SigGolfCandidate.T3M.Extract.hdrBlock_prefix]
/-- img-v6: the nonce-reading top verifier makes no encoding query once its answer decodes. -/
theorem notEnc_verifyTopN (sig : ClaudeWCT.WCT9.Signature) (nonces : List Nat) (index : Nat) {answer : Digest}
    {digits : List Nat} (h : decode 0 answer = some digits) :
    AllQueriesSatisfy (ClaudeWCT.WCT9.verifyTopN sig nonces index answer) NotEncS := by
  unfold ClaudeWCT.WCT9.verifyTopN
  rw [ClaudeWCT.WCT9.topDecodeRun_of_decode h]
  refine allQ_map _ (allQ_bind_support (allQ_mapM _ _ fun _ => notEnc_layChain _ _ _ _ _ _ _) fun _ hends =>
    allQ_bind (notEnc_leafHash _ _ _ _ (by
      rw [mapM_support_length _ _ _ hends, List.length_finRange]; exact chainCount_ge4 _)) fun _ =>
      allQ_foldlM _ _ (fun _ _ => ?_) _)
  dsimp only
  split
  · exact notEnc_topNodeHashN _ _ _ _
  · exact notEnc_nodeHash _ _ _ _ _ (fun _ => rfl)
theorem heap_ne_one {h j x : Nat} (hj : j + 1 < h) (hh : h ≤ 12) (hx : x < 2 ^ h) :
    (2 ^ (h - j - 1) + x / 2 ^ (j + 1)) % 2 ^ 64 ≠ 1 := by
  have h2 : 2 ≤ 2 ^ (h - j - 1) :=
    (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h3 : 2 ^ (h - j - 1) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 2 ^ h ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hh
  have h5 : x / 2 ^ (j + 1) ≤ x := Nat.div_le_self _ _
  have h6 : 2 ≤ 2 ^ (h - j - 1) + x / 2 ^ (j + 1) := le_trans h2 (Nat.le_add_right _ _)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega
theorem heap_lt128 {h j x : Nat} (hj : j + 1 < h) (hh : h ≤ 7) (hx : x < 2 ^ h) :
    2 ^ (h - j - 1) + x / 2 ^ (j + 1) < 128 := by
  have h5 : x / 2 ^ (j + 1) < 2 ^ (h - j - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show h - j - 1 + (j + 1) = h by omega]
    exact hx
  have h3 : 2 ^ (h - j - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
  have h64 : (2 : Nat) ^ 6 = 64 := by norm_num
  omega
/-- U16b: the legacy verifier's (non-searching) lower recovery makes no encoding query. -/
theorem notEnc_recoverLayerPair (sig : ClaudeWCT.WCT9.Signature) (index : Nat) (lay : Layer) (digits : List Nat) :
    AllQueriesSatisfy (ClaudeWCT.WCT9.recoverLayerPair0 sig index lay digits) NotEncS := by
  have hh : lay.val ≠ 0 → height lay ≤ 7 := by fin_cases lay <;> decide
  unfold ClaudeWCT.WCT9.recoverLayerPair0
  exact allQ_bind_support (allQ_mapM _ _ fun _ => notEnc_chainW _ _ _ _ _ _ _) fun _ hends =>
    allQ_bind (notEnc_lowerLeafHash _ _ _ _ (by
      rw [mapM_support_length _ _ _ hends, List.length_finRange]; exact chainCount_ge4 _)) fun _ =>
      allQ_bind (allQ_foldlM _ _ (fun _ j => notEnc_lowerNodeHash _ _ _ _ _ (fun h0 =>
        heap_lt128 (by have := j.isLt; omega) (hh h0) (Nat.mod_lt _ (Nat.two_pow_pos _)))) _) fun _ => allQ_pure _
/-- U16b: the spec verifier's nonce-reading lower recovery makes no encoding query. -/
theorem notEnc_recoverLayerPairV (sig : ClaudeWCT.WCT9.Signature) (nonces : List Nat) (index : Nat) (lay : Layer)
    (digits : List Nat) :
    AllQueriesSatisfy (ClaudeWCT.WCT9.recoverLayerPairV sig nonces index lay digits) NotEncS := by
  have hh : lay.val ≠ 0 → height lay ≤ 7 := by fin_cases lay <;> decide
  unfold ClaudeWCT.WCT9.recoverLayerPairV
  exact allQ_bind_support (allQ_mapM _ _ fun _ => notEnc_chainW _ _ _ _ _ _ _) fun _ hends =>
    allQ_bind (notEnc_lowerLeafHash _ _ _ _ (by
      rw [mapM_support_length _ _ _ hends, List.length_finRange]; exact chainCount_ge4 _)) fun _ =>
      allQ_bind (allQ_foldlM _ _ (fun _ j => notEnc_lowerNodeHashN _ _ _ _ _ _ (fun h0 =>
        heap_lt128 (by have := j.isLt; omega) (hh h0) (Nat.mod_lt _ (Nat.two_pow_pos _)))) _) fun _ => allQ_pure _
theorem encInput_hdr (lay : Layer) (tree leaf : Nat) (msg : ClaudeWCT.WCT9.LayerMsg) (c : BitVec 32) :
    ((pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c)).drop 16).take 16 =
      bytesLE 16 (rowTweak lay tree leaf) := by
  cases msg with
  | forest root =>
    change SigGolfCandidate.T3M.Extract.hdrBlock (pad64 (bytesLE 16 root ++ bytesLE 16 (rowTweak lay tree leaf) ++
      bytesLE 4 c)) = _
    rw [SigGolfCandidate.T3M.Extract.hdrBlock_pad64 _ (by simp [bytesLE_length]),
      SigGolfCandidate.T3M.Extract.hdrBlock_prefix]
  | pair left right =>
    change SigGolfCandidate.T3M.Extract.hdrBlock (pad64 (bytesLE 16 left ++ bytesLE 16 (rowTweak lay tree leaf) ++
      bytesLE 4 c ++ bytesLE 12 (0 : BitVec 96) ++ bytesLE 16 right)) = _
    simp only [List.append_assoc]
    rw [← List.append_assoc (bytesLE 16 left)]
    rw [SigGolfCandidate.T3M.Extract.hdrBlock_pad64 _ (by simp [bytesLE_length]),
      SigGolfCandidate.T3M.Extract.hdrBlock_prefix]
theorem encInput_pos (lay : Layer) (tree leaf : Nat) (msg : ClaudeWCT.WCT9.LayerMsg) (c : BitVec 32) :
    0 < (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c).length := by
  cases msg <;> simp [ClaudeWCT.WCT9.layerEncodingInput, SigGolfCandidate.T3.encodingInput,
    ClaudeWCT.WCT9.pairEncodingInputP, bytesLE_length]
theorem encQ_layer (lay lay' : Layer) (tree leaf : Nat) (msg : ClaudeWCT.WCT9.LayerMsg) (c : BitVec 32)
    (h : EncQ lay'.val (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c)))) : lay' = lay := by
  obtain ⟨i, hi, hq, routed, hp, hb⟩ := h
  have hi' : Aligned i := ⟨by omega, by omega⟩
  have e := toQ_injOn (pad64_aligned' _ (encInput_pos lay tree leaf msg c)) hi' hq
  rw [← e, encInput_hdr] at hb
  have hb' := bytesLE_injective hb
  unfold rowTweak at hb'
  exact (hyperH_layer hb').symm
variable {f g : Hash}
theorem agree_mrealize {α : Type} {p : M α} (hp : AllQueriesSatisfy p NotEncS)
    (hfg : ∀ q, (∀ lay : Layer, ¬ EncQ lay.val q) → f q = g q) : Agree f g (mrealize 0 p) := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hp
    rw [mrealize_bind]
    rcases q with (n | input) | c
    · exact hp.1.elim
    · have e : mrealize 0 (liftM (Spec.query (.inl (.inr input))) : M _) =
          (liftM (OracleSpec.query (spec := HashSpec) (toQ input)) : OracleComp HashSpec _) := by
        simp [mrealize, SigGolfCandidate.T3M.machineHandler]; exact id_map _
      rw [e]
      exact agree_bind ⟨hfg _ hp.1, trivial⟩ (ih _ (hp.2 _))
    · exact hp.1.elim
theorem agree_mrealize_bind {α β : Type} (p : M α) (k : α → M β) :
    Agree f g (mrealize 0 (p >>= k)) ↔
      Agree f g (mrealize 0 p) ∧
        Agree f g (mrealize 0 (k (evalWithAnswerFn (machineAnswers f 0) p))) := by
  rw [mrealize_bind, agree_bind_iff, eval_mrealize]
theorem eval_shortHash (hash : Hash) (y : HashInput) :
    evalWithAnswerFn (machineAnswers hash 0) (shortHash y) =
      (hash (toQ (pad64 y))).extractLsb' 0 128 := by
  rw [← eval_mrealize, mrealize_shortHash, evalWithAnswerFn_map, eval_liftQ]
theorem mrealize_encodingHash (lay : Layer) (y : HashInput) :
    mrealize 0 (ClaudeWCT.WCT9.encodingHash lay y) =
      ClaudeWCT.WCT9.encodingAnswer lay <$> (liftM (HashSpec.query (toQ (pad64 y))) : OracleComp HashSpec _) := by
  rw [ClaudeWCT.WCT9.encodingHash, mrealize_map, SigGolfCandidate.T3M.mrealize_publicHash]
theorem eval_encodingHash (hash : Hash) (lay : Layer) (y : HashInput) :
    evalWithAnswerFn (machineAnswers hash 0) (ClaudeWCT.WCT9.encodingHash lay y) =
      ClaudeWCT.WCT9.encodingAnswer lay (hash (toQ (pad64 y))) := by
  rw [← eval_mrealize, mrealize_encodingHash, evalWithAnswerFn_map, eval_liftQ]
theorem hfg_ok (hash : Hash) : ∀ q, (∀ lay : Layer, ¬ EncQ lay.val q) → hash q = okHash hash q :=
  fun _ h => (okHash_eq_of_not_enc hash h).symm
theorem okHash_producer (hash : Hash) (lay : Layer) (tree leaf : Nat) (msg : ClaudeWCT.WCT9.LayerMsg)
    (c : BitVec 32) {digits : List Nat}
    (hp : ClaudeWCT.WCT9.producerDecode lay
      (ClaudeWCT.WCT9.encodingAnswer lay (hash (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c))))) =
        some digits) :
    hash (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c))) =
      okHash hash (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c))) := by
  refine (okHash_eq hash ?_).symm
  rintro ⟨lay', hq, ds, hds, hlow⟩
  obtain rfl := encQ_layer lay lay' tree leaf msg c hq
  rw [ClaudeWCT.WCT9.producerDecode_decode hp] at hds
  cases hds
  have := ClaudeWCT.WCT9.producerDecode_credit hp
  omega
/- U16b: the legacy (WCT9) `agree_layers` / `agree_verifyP` were removed: the legacy expander's lower folds search
(`recoverLayerPair`, `lowerNodeG`) while the legacy verifier's do not (`recoverLayerPair0`); they had no consumers
(the certificate uses `Credit.Paired.agree_verifyP`). -/
theorem expandN_layers (A : SigGolfCandidate.T3.Correctness.Answers) (m : SigGolfCandidate.T3.Message) (pk : Digest)
    (σ : ClaudeWCT.WCT9.Signature) (N : HashOutput) (wt : ClaudeWCT.WCT9.Witness)
    (he : evalWithAnswerFn A (ClaudeWCT.W9.T3M.expandN0 m pk σ) = some (N, wt)) :
    ∃ root counters, evalWithAnswerFn A (ClaudeWCT.WCT9.expandLayersBC σ (SigGolfCandidate.T3.hyperIndex (ClaudeWCT.WCT9.digestIndex N)) 4
        (.pair (evalWithAnswerFn A (ClaudeWCT.WCT9.recoverFts σ (ClaudeWCT.WCT9.digestIndex N) N)).1
          (evalWithAnswerFn A (ClaudeWCT.WCT9.recoverFts σ (ClaudeWCT.WCT9.digestIndex N) N)).2)) = some (root, counters) ∧
      ∀ lay : Layer, wt.counters lay = counters.getD lay.val 0 := by
  simp only [ClaudeWCT.W9.T3M.expandN0, evalWithAnswerFn_bind] at he
  cases hd : evalWithAnswerFn A (ClaudeWCT.WCT9.digestSearch σ.rho m 0 ClaudeWCT.WCT9.digestAttemptLimit) with
  | none => simp only [hd, evalWithAnswerFn_pure, reduceCtorEq] at he
  | some found =>
      obtain ⟨counter, output⟩ := found
      simp only [hd, evalWithAnswerFn_bind] at he
      cases hl : evalWithAnswerFn A (ClaudeWCT.WCT9.expandLayersBC σ (SigGolfCandidate.T3.hyperIndex (ClaudeWCT.WCT9.digestIndex output)) 4
          (.pair (evalWithAnswerFn A (ClaudeWCT.WCT9.recoverFts σ (ClaudeWCT.WCT9.digestIndex output) output)).1
            (evalWithAnswerFn A (ClaudeWCT.WCT9.recoverFts σ (ClaudeWCT.WCT9.digestIndex output) output)).2)) with
      | none => simp only [hl, evalWithAnswerFn_pure, reduceCtorEq] at he
      | some layers =>
          obtain ⟨root, counters⟩ := layers
          simp only [hl] at he
          split at he
          · simp only [evalWithAnswerFn_pure, reduceCtorEq] at he
          · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨root, counters, hl, fun _ => rfl⟩
theorem digestCap_okHash (hash : Hash) (m : SigGolfCandidate.T3.Message) (pk : Digest)
    (σ : ClaudeWCT.WCT9.Signature) (N : HashOutput) (wt : ClaudeWCT.WCT9.Witness)
    (hx : evalWithAnswerFn (machineAnswers hash 0) (ClaudeWCT.W9.T3M.expandN0 m pk σ) = some (N, wt)) :
    DigestCapOk (okHash hash) m (ClaudeWCT.W9.T3M.witEnc N wt) := by
  have F := ClaudeWCT.W9.T3M.expandN0_facts _ m pk σ N wt hx
  have hd : ClaudeWCT.W9.T3M.digestP m (ClaudeWCT.W9.T3M.witEnc N wt) =
      some <$> SigGolfCandidate.T3.digest wt.signature.rho m wt.digestCounter := by
    unfold ClaudeWCT.W9.T3M.digestP
    rw [ClaudeWCT.W9.T3M.wdc_witEnc, ClaudeWCT.W9.T3M.wrho_witEnc,
      if_neg (by have := wt.digestCounter.isLt; unfold ClaudeWCT.WCT9.digestVerifyWindow; omega)]
  have hag : Agree hash (okHash hash) (mrealize 0 (ClaudeWCT.W9.T3M.digestP m (ClaudeWCT.W9.T3M.witEnc N wt))) := by
    rw [hd, mrealize_map, agree_map_iff]
    exact agree_mrealize (notEnc_digest _ _ _) (hfg_ok hash)
  intro N' hN'
  rw [← agree_eval hag, eval_mrealize, hd, evalWithAnswerFn_map, F.sig, F.digest] at hN'
  cases hN'
  exact F.cap
variable {I : ClaudeWCT.W9.T3M.Images}
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits ClaudeWCT.W9.T3M.submission
  SigGolfCandidate.Legacy.Output SigGolfCandidate.Legacy.Input
set_option maxRecDepth 100000 in
-- r3h HonestN: legacy (5310) expand_witness / verify_run_ok removed (legacy Budgets pipeline removed).
theorem honest_success_verify_cf (sub : Submission) (hash : Hash) (sk : SecretKey) (m : Message)
    (h : (evalWithAnswerFn hash (sub.honest sk m)).success = true) :
    ∃ pk σ w, (sub.runWith hash .expand (m, pk, σ)).value = some w ∧
      (sub.runWith hash .verify (m, pk, w)).value.isSome = true ∧
      (evalWithAnswerFn hash (sub.honest sk m)).verificationCycles =
        (sub.runWith hash .verify (m, pk, w)).cycles + witnessCycles sub.sizes.witness := by
  unfold Submission.honest at h ⊢
  simp only [evalWithAnswerFn_bind] at h ⊢
  generalize evalWithAnswerFn hash (sub.run .keygen sk) = k at h ⊢
  rcases hk : k.value with _ | ⟨pk, cache⟩
  · simp [hk] at h
  simp only [hk, evalWithAnswerFn_bind] at h ⊢
  generalize evalWithAnswerFn hash (sub.run .sign (sk, cache, m)) = s at h ⊢
  rcases hs : s.value with _ | σ
  · simp [hs] at h
  simp only [hs, evalWithAnswerFn_bind] at h ⊢
  generalize he : evalWithAnswerFn hash (sub.run .expand (m, pk, σ)) = e at h ⊢
  rcases he' : e.value with _ | w
  · simp [he'] at h
  simp only [he', evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h ⊢
  refine ⟨pk, σ, w, ?_, h, rfl⟩
  unfold Submission.runWith
  rw [he, he']
end ClaudeWCT.W9.T3M.Final.Credit
end

namespace ClaudeWCT.W9.T3M.Final.Credit
open OracleComp OracleSpec
open SigGolfCandidate.Legacy
open SigGolfCandidate.T3 (Layer Digest HashInput pad64)
open SigGolfCandidate.T3M (toQ mrealize mrealize_map)
open SigGolfCandidate.T3M.Verify

theorem hfg_okBy (floors : Layer → Nat) (high : Bool) (hash : Hash) :
    ∀ q, (∀ lay : Layer, ¬ EncQ lay.val q) → hash q = okHashBy floors high hash q :=
  fun _ h => (okHashBy_eq_of_not_enc floors high hash h).symm

theorem mrealize_verificationHash (lay : Layer) (high : Bool) (y : HashInput) :
    mrealize 0 (ClaudeWCT.WCT9.verificationHash lay high y) =
      ClaudeWCT.WCT9.verificationAnswer lay high <$>
        (liftM (HashSpec.query (toQ (pad64 y))) : OracleComp HashSpec _) := by
  rw [ClaudeWCT.WCT9.verificationHash, mrealize_map, SigGolfCandidate.T3M.mrealize_publicHash]

/-- An encoding answer accepted by the canonical producer (with the honest hint on the top) is not replaced by
`okHashBy` once its path-aware credit reaches the floor. -/
theorem queryPathSave_source (index : Nat) (hi : index<2^31) (lay : Layer)
    (msg : ClaudeWCT.WCT9.LayerMsg) (c : BitVec 32) :
    queryPathSave lay (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay (route index lay).2
      (route index lay).1 msg c))) =
      if lay=0 then ClaudeWCT.WCT9.CanonicalPolicy.topPathSave (route index 0).1 else SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave index lay.val := by
  by_cases hl : lay=0
  · subst lay
    simp only [queryPathSave,if_pos rfl,if_true]
    congr 1
    apply TopRouteQueryLeaf.qLeaf_of_header _ (pad64_aligned' _ (encInput_pos 0 _ _ msg c))
      (route index 0).1 (by change index/2^19%4096<4096;exact Nat.mod_lt _ (by decide)) 1
    rw [encInput_hdr]
    have hr : (route index 0).2=0 := by
      change index/2^31=0
      exact Nat.div_eq_of_lt hi
    simp only [SigGolfCandidate.T3.rowTweak,hr,Nat.zero_mul,Nat.zero_add]
    rfl
  · simp only [queryPathSave,if_neg hl]
    rw [SigGolfCandidate.Research.SharedForest.LocalRoute.ownSave_layer]
    apply ClaudeWCT.WCT9.CanonicalPolicy.lowerPathSave_congr
    · have hh := TopRouteQueryLeaf.qLeaf_mod8_of_header
        (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay (route index lay).2 (route index lay).1 msg c))
        (pad64_aligned' _ (encInput_pos lay _ _ msg c)) lay
        ((route index lay).2*2^height lay+(route index lay).1)
        (by fin_cases lay <;> simp [SigGolfCandidate.T3.route, SigGolfCandidate.T3.height, SigGolfCandidate.T3.hyperW] <;> omega) 1 (by rw [encInput_hdr];rfl)
      rw [hh]
      fin_cases lay <;> norm_num [height] <;> omega
    · intro hl1
      have hlay : lay = 1 := Fin.ext hl1
      subst hlay
      have hh := TopRouteQueryLeaf.qLeaf_mod128_of_header
        (pad64 (ClaudeWCT.WCT9.layerEncodingInput 1 (route index 1).2 (route index 1).1 msg c))
        (pad64_aligned' _ (encInput_pos 1 _ _ msg c)) 1
        ((route index 1).2*2^height (1 : Layer)+(route index 1).1)
        (by simp [SigGolfCandidate.T3.route, SigGolfCandidate.T3.height, SigGolfCandidate.T3.hyperW]; omega) 1 (by rw [encInput_hdr];rfl)
      rw [hh, show height (1 : Layer) = 7 from rfl]
      omega

theorem okHashBy_accepted_credit (floors : Layer → Nat) (high : Bool) (hash : Hash) (lay : Layer)
    (floor tree leaf : Nat) (msg : ClaudeWCT.WCT9.LayerMsg) (c : BitVec 32)
    {digits : List Nat} {low : Bool}
    (hhigh : lay = 0 → high = ClaudeWCT.WCT9.encodingHigh 0
      (hash (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c)))))
    (hf : floors lay ≤ ClaudeWCT.WCT9.CanonicalPolicy.credit lay low digits +
      queryPathSave lay (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c))))
    (hp : ClaudeWCT.WCT9.CanonicalPolicy.producerDecodeOut lay floor
        (hash (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c)))) = some (digits, low)) :
    hash (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c))) =
      okHashBy floors high hash (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c))) := by
  refine (okHashBy_eq floors high hash ?_).symm
  rintro ⟨lay', hq, ds, hds, hlow⟩
  have hll := encQ_layer lay lay' tree leaf msg c hq
  subst lay'
  obtain ⟨hl, hpd⟩ := ClaudeWCT.WCT9.CanonicalPolicy.producerDecodeOut_spec hp
  have hs := ClaudeWCT.WCT9.CanonicalPolicy.producerDecodeAt_spec hpd
  set a := hash (toQ (pad64 (ClaudeWCT.WCT9.layerEncodingInput lay tree leaf msg c)))
  have hva : ClaudeWCT.WCT9.verificationAnswer lay high a = ClaudeWCT.WCT9.encodingAnswer lay a ∧
      ClaudeWCT.WCT9.verificationLow lay high a = low := by
    by_cases h0 : lay = 0
    · subst h0
      rw [hhigh rfl, ClaudeWCT.WCT9.verificationAnswer_honest, ClaudeWCT.WCT9.verificationLow_honest, hl]
      exact ⟨rfl, rfl⟩
    · rw [ClaudeWCT.WCT9.verificationAnswer_lower lay h0, ClaudeWCT.WCT9.verificationLow_lower lay h0, hl]
      exact ⟨rfl, rfl⟩
  rw [hva.1, hs.1] at hds
  cases hds
  rw [hva.2] at hlow
  have hc := hs.2.1
  unfold ClaudeWCT.WCT9.CanonicalPolicy.credit at hf
  omega
end ClaudeWCT.W9.T3M.Final.Credit

namespace ClaudeWCT.W9.T3M.Final.Credit.Paired
open OracleComp OracleSpec
open SigGolfCandidate.Legacy
open SigGolfCandidate.T3 (Layer Digest route counterLimit)
open SigGolfCandidate.T3M (mrealize)
open SigGolfCandidate.T3M.Verify
open SigGolfCandidate.Research.SharedForest
open ClaudeWCT.WCT9
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem agree_layers (floors : Layer → Nat) (hash : Hash) (sig : SigGolfCandidate.Research.SharedForest.Signature) (index : Nat) (hi : index<2^31) :
    ∀ n, n ≤ 4 → ∀ msg result,
      evalWithAnswerFn (machineAnswers hash 0)
        (recoverHintedLayers sig index ((sig.layers 0).path topJ) n msg) = some result →
      (∀ lay : Layer, lay.val < n →
        floors lay ≤ CanonicalPolicy.credit lay (result.lows.getD lay.val true) (result.digits.getD lay.val []) +
          (if lay=0 then CanonicalPolicy.topPathSave (route index 0).1 else LocalRoute.ownSave index lay.val)) →
      ∀ w : SigGolfCandidate.Research.SharedForest.Witness, w.signature = sig →
        (∀ lay : Layer, lay.val < n → w.counters lay = result.counters.getD lay.val 0) →
        w.topHigh = !(result.lows.getD 0 true) →
        (∀ lay : Layer, lay.val < n → w.lowerNonces lay = result.lowerNonces.getD lay.val []) →
        Agree hash (okHashBy floors w.topHigh hash) (mrealize 0 (verifyLayers w index n msg)) := by
  intro n
  induction n with
  | zero =>
      intro _ msg result he
      simp [recoverHintedLayers] at he
  | succ n ih =>
      intro hn msg result he hf w hw hc hh hln
      simp only [recoverHintedLayers, evalWithAnswerFn_bind] at he
      split at he
      next counter digits low hs =>
          have hlim := searchLimit_le (Fin.ofNat 4 n)
          obtain ⟨_, hbound, hproducer⟩ := canonical_search_some (machineAnswers hash 0) _
            _ _ _ _
            _ 0 counter digits low (by unfold counterLimit at hlim; omega) hs
          have hpd := (CanonicalPolicy.producerDecodeOut_spec hproducer)
          have hdecode := (CanonicalPolicy.producerDecodeAt_spec hpd.2).1
          have hnot : ¬counter.toNat ≥ verifyWindow := ctr_not_ge_verifyWindow counter
          have hlay := ofNat_layer_val n (by omega)
          have hevp : evalWithAnswerFn (machineAnswers hash 0)
              (SigGolfCandidate.T3.publicHash (layerEncodingInput (Fin.ofNat 4 n) (route index (Fin.ofNat 4 n)).2
                (route index (Fin.ofNat 4 n)).1 msg counter)) =
              hash (SigGolfCandidate.T3M.toQ (SigGolfCandidate.T3.pad64 (layerEncodingInput (Fin.ofNat 4 n)
                (route index (Fin.ofNat 4 n)).2 (route index (Fin.ofNat 4 n)).1 msg counter))) := by
            rw [← eval_mrealize, SigGolfCandidate.T3M.mrealize_publicHash, eval_liftQ]
          rw [hevp] at hproducer
          by_cases hn0 : n = 0
          · subst n
            simp only [if_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at he
            subst result
            have hfloor : floors (Fin.ofNat 4 0) ≤ CanonicalPolicy.credit (Fin.ofNat 4 0) low digits +
                queryPathSave (Fin.ofNat 4 0) (toQ (pad64 (layerEncodingInput (Fin.ofNat 4 0)
                  (route index (Fin.ofNat 4 0)).2 (route index (Fin.ofNat 4 0)).1 msg counter))) := by
              rw [queryPathSave_source index hi]
              exact hf _ (by decide)
            have hhigh : w.topHigh = encodingHigh 0 (hash (SigGolfCandidate.T3M.toQ (SigGolfCandidate.T3.pad64
                (layerEncodingInput (Fin.ofNat 4 0) (route index (Fin.ofNat 4 0)).2
                  (route index (Fin.ofNat 4 0)).1 msg counter)))) := by
              rw [hh, encodingHigh_top]
              simp only [List.getD_cons_zero]
              rw [hpd.1, hevp]
              rfl
            have hq := okHashBy_accepted_credit floors w.topHigh hash _ _ _ _ msg counter
              (fun _ => hhigh) hfloor hproducer
            have hcounter : w.counters (Fin.ofNat 4 0) = counter := by
              rw [hc _ (by rw [hlay]; omega), hlay]; rfl
            simp only [verifyLayers, hcounter, hnot, ite_false]
            refine (agree_mrealize_bind _ _).mpr ⟨?_, ?_⟩
            · rw [mrealize_verificationHash, agree_map_iff]
              exact ⟨hq, trivial⟩
            · simp only [if_true, ↓reduceIte]
              have hva : evalWithAnswerFn (machineAnswers hash 0) (verificationHash (Fin.ofNat 4 0) w.topHigh
                  (layerEncodingInput (Fin.ofNat 4 0) (route index (Fin.ofNat 4 0)).2 (route index (Fin.ofNat 4 0)).1
                    msg counter)) =
                  evalWithAnswerFn (machineAnswers hash 0) (encodingHash (Fin.ofNat 4 0)
                    (layerEncodingInput (Fin.ofNat 4 0) (route index (Fin.ofNat 4 0)).2 (route index (Fin.ofNat 4 0)).1
                      msg counter)) := by
                rw [← eval_mrealize, ← eval_mrealize, mrealize_verificationHash, mrealize_encodingHash,
                  evalWithAnswerFn_map, evalWithAnswerFn_map, eval_liftQ, hhigh]
                exact verificationAnswer_honest 0 _
              have hdec' : CanonicalPolicy.decode (Fin.ofNat 4 0) (evalWithAnswerFn (machineAnswers hash 0)
                  (encodingHash (Fin.ofNat 4 0) (layerEncodingInput (Fin.ofNat 4 0) (route index (Fin.ofNat 4 0)).2
                    (route index (Fin.ofNat 4 0)).1 msg counter))) = some digits := hdecode
              rw [hva]
              exact agree_mrealize (notEnc_verifyTopN _ _ _ hdec') (hfg_okBy floors w.topHigh hash)
          · simp only [hn0, if_false, evalWithAnswerFn_bind] at he
            split at he
            next previous hr =>
                simp only [evalWithAnswerFn_pure, Option.some.injEq] at he
                subst result
                obtain ⟨hlen, hdlen, hllen, hnlen, _⟩ :=
                  recoverHintedLayers_verified (machineAnswers hash 0) sig index n (by omega) _ _ hr
                have hfloor : floors (Fin.ofNat 4 n) ≤ CanonicalPolicy.credit (Fin.ofNat 4 n) low digits +
                    queryPathSave (Fin.ofNat 4 n) (toQ (pad64 (layerEncodingInput (Fin.ofNat 4 n)
                      (route index (Fin.ofNat 4 n)).2 (route index (Fin.ofNat 4 n)).1 msg counter))) := by
                  rw [queryPathSave_source index hi]
                  have h := hf (Fin.ofNat 4 n) (by rw [hlay]; omega)
                  simpa only [hlay, List.getD_append_right previous.digits [digits] [] n (by omega),
                    List.getD_append_right previous.lows [low] true n (by omega),
                    hdlen, hllen, Nat.sub_self, List.getD_cons_zero] using h
                have hnonzero : (Fin.ofNat 4 n : Layer) ≠ 0 := by
                  intro h; have := congrArg Fin.val h; rw [hlay] at this; exact hn0 this
                have hq := okHashBy_accepted_credit floors w.topHigh hash _ _ _ _ msg counter
                  (fun h0 => absurd h0 hnonzero) hfloor hproducer
                have hcounter : w.counters (Fin.ofNat 4 n) = counter := by
                  rw [hc _ (by rw [hlay]; omega), hlay,
                    List.getD_append_right previous.counters [counter] 0 n (by omega), hlen]
                  simp
                simp only [verifyLayers, hcounter, hnot, ite_false,
                  verificationHash_lower (Fin.ofNat 4 n) hnonzero]
                refine (agree_mrealize_bind _ _).mpr ⟨?_, ?_⟩
                · rw [mrealize_encodingHash, agree_map_iff]
                  exact ⟨hq, trivial⟩
                · have hgood := (CanonicalPolicy.producerDecodeAt_spec hpd.2).2.2.2.resolve_left hnonzero
                  have hdecode' : CanonicalPolicy.decode (Fin.ofNat 4 n) (evalWithAnswerFn (machineAnswers hash 0)
                      (encodingHash (Fin.ofNat 4 n) (layerEncodingInput (Fin.ofNat 4 n) (route index (Fin.ofNat 4 n)).2
                        (route index (Fin.ofNat 4 n)).1 msg counter))) = some digits := by
                    rw [eval_encodingHash]; rw [hevp] at hdecode; exact hdecode
                  have hgood' : lowerRankGood (evalWithAnswerFn (machineAnswers hash 0)
                      (encodingHash (Fin.ofNat 4 n) (layerEncodingInput (Fin.ofNat 4 n) (route index (Fin.ofNat 4 n)).2
                        (route index (Fin.ofNat 4 n)).1 msg counter))) := by
                    rw [eval_encodingHash]; rw [hevp] at hgood; exact hgood
                  simp only [hn0, if_false, hdecode',
                    recoverLayerPairGuardV_of_good _ _ _ _ _ _ hgood', bind_map_left]
                  refine (agree_mrealize_bind _ _).mpr
                    ⟨agree_mrealize (notEnc_recoverLayerPairV _ _ _ _ _) (hfg_okBy floors w.topHigh hash), ?_⟩
                  have hns : w.lowerNonces (Fin.ofNat 4 n) = (evalWithAnswerFn (machineAnswers hash 0)
                      (recoverLayerPairW (mainSignature sig) index (Fin.ofNat 4 n) digits)).2 := by
                    rw [hln _ (by rw [hlay]; omega), hlay,
                      List.getD_append_right previous.lowerNonces _ [] n (by omega), hnlen]
                    simp
                  rw [hw, hns, ClaudeWCT.WCT9.eval_recoverLayerPairV_W]
                  refine ih (by omega) _ _ hr (fun lay hsmall => ?_) w hw (fun lay hsmall => ?_) ?_
                    (fun lay hsmall => ?_)
                  · have h := hf lay (by omega)
                    simpa only [List.getD_append previous.digits [digits] [] lay.val (by omega),
                      List.getD_append previous.lows [low] true lay.val (by omega)] using h
                  · rw [hc lay (by omega), List.getD_append previous.counters [counter] 0 lay.val (by omega)]
                  · rw [hh, List.getD_append previous.lows [low] true 0 (by omega)]
                  · rw [hln lay (by omega), List.getD_append previous.lowerNonces _ [] lay.val (by omega)]
            next => simp only [evalWithAnswerFn_pure, reduceCtorEq] at he
      next => simp only [evalWithAnswerFn_pure, reduceCtorEq] at he
end ClaudeWCT.W9.T3M.Final.Credit.Paired

namespace ClaudeWCT.W9.T3M.Final.Credit.Paired
open OracleComp OracleSpec
open SigGolfCandidate.Legacy
open SigGolfCandidate.T3 (Layer Digest HashOutput HashInput pad64 shortHash)
open SigGolfCandidate.T3M (mrealize allQ_bind allQ_mapM allQ_foldlM allQ_pure)
open SigGolfCandidate.T3M.Verify
open SigGolfCandidate.Research.SharedForest
open ClaudeWCT.WCT9
open SigGolfCandidate.T3.Security.Wots.Enc (nonEnc_of_hdr notHyper_of_marker notHyper_of_tag)
open SphincsSecurity (bytesLE bytesLE_length)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem notEnc_ftsChain (index coord selected i start count : Nat) (value : Digest) (hi : i < 6) :
    AllQueriesSatisfy (WCT9.chain index coord selected i start count value) NotEncS := by
  unfold WCT9.chain
  refine allQ_foldlM _ _ (fun v step => ?_) _
  rw [← WCT9.halfHash_eq_projHash]
  refine notEnc_halfHash _ _ (by rw [WCT9.ftsChainInputW_length]; omega) ?_
  -- witness stack: G chains 1, 3 (`value | header | 0 | 0`) carry the same header block
  unfold WCT9.ftsChainInputW
  split
  · rw [List.append_assoc (bytesLE 16 v ++ _)]
    exact nonEnc_of_hdr _ _ (hdrBlock_pad64_prefix _ _ _ (bytesLE_length _ _))
      (notHyper_of_tag (by
        unfold SigGolfCandidate.T3.tweakTag WCT9.ftsChainHeader
        change 3 ≤ _ / 2^8 % 256
        rcases ftsChainHeaderP_tag_cases index coord selected i step 0 with h | h <;> rw [h] <;>
          split_ifs <;> omega))
  · unfold WCT9.chainInput
    rw [List.append_assoc (SigGolfCandidate.T3.zero16 ++ _)]
    -- C2/C3 (#866): `NonEnc` excludes every hyper tweak whatever its high word (`NotHyper`).
    exact nonEnc_of_hdr _ _ (hdrBlock_pad64_prefix _ _ _ (by simp [SigGolfCandidate.T3.zero16]))
      (notHyper_of_tag (by
        unfold SigGolfCandidate.T3.tweakTag WCT9.ftsChainHeader
        change 3 ≤ _ / 2^8 % 256
        rcases ftsChainHeaderP_tag_cases index coord selected i step 0 with h | h <;> rw [h] <;>
          split_ifs <;> omega))

/-- C52: the current scheme's chain (chain 0 value-first with its pads) carries the chain header in bytes 16..32. -/
theorem notEnc_ftsChainC (index coord selected i start count : Nat) (pd : Digest × Digest) (value : Digest)
    (hi : i < 6) :
    AllQueriesSatisfy (WCT9.chainC index coord selected i start count pd value) NotEncS := by
  unfold WCT9.chainC
  refine allQ_foldlM _ _ (fun v step => ?_) _
  rw [← WCT9.halfHash_eq_projHash]
  refine notEnc_halfHash _ _ (by rw [WCT9.ftsChainInputC_length]; omega) ?_
  unfold WCT9.ftsChainInputC
  split
  · rw [List.append_assoc (bytesLE 16 v ++ _)]
    exact nonEnc_of_hdr _ _ (hdrBlock_pad64_prefix _ _ _ (bytesLE_length _ _))
      (notHyper_of_tag (by
        unfold SigGolfCandidate.T3.tweakTag WCT9.ftsChainHeader
        change 3 ≤ _ / 2^8 % 256
        rcases ftsChainHeaderP_tag_cases index coord selected i step 0 with h | h <;> rw [h] <;>
          split_ifs <;> omega))
  · unfold WCT9.ftsChainInputW
    split
    · rw [List.append_assoc (bytesLE 16 v ++ _)]
      exact nonEnc_of_hdr _ _ (hdrBlock_pad64_prefix _ _ _ (bytesLE_length _ _))
        (notHyper_of_tag (by
          unfold SigGolfCandidate.T3.tweakTag WCT9.ftsChainHeader
          change 3 ≤ _ / 2^8 % 256
          rcases ftsChainHeaderP_tag_cases index coord selected i step 0 with h | h <;> rw [h] <;>
            split_ifs <;> omega))
    · unfold WCT9.chainInput
      rw [List.append_assoc (SigGolfCandidate.T3.zero16 ++ _)]
      exact nonEnc_of_hdr _ _ (hdrBlock_pad64_prefix _ _ _ (by simp [SigGolfCandidate.T3.zero16]))
        (notHyper_of_tag (by
          unfold SigGolfCandidate.T3.tweakTag WCT9.ftsChainHeader
          change 3 ≤ _ / 2^8 % 256
          rcases ftsChainHeaderP_tag_cases index coord selected i step 0 with h | h <;> rw [h] <;>
            split_ifs <;> omega))

/-- C52: the recovered chain ends (chains 1..5, then chain 0 with its pads). -/
theorem notEnc_recoverEndsH (index coord selected : Nat) (word : Rank) (values : Fin 6 → Digest) (pad : Digest) :
    AllQueriesSatisfy (recoverEndsH index coord selected word values pad) NotEncS := by
  unfold recoverEndsH
  -- C54 (C53): chains 1..5 in the routine's order (`chainOrder`, entries in `1..5`).
  exact allQ_bind (ClaudeWCT.W9.T3.Security.Signer.mapM_allowed_mem _ _ fun t ht =>
      notEnc_ftsChain _ _ _ _ _ _ _ (W9Machine.V3.chainOrd_lt _ ht)) fun _ =>
    allQ_bind (notEnc_ftsChainC _ _ _ _ _ _ _ _ (by decide)) fun _ => allQ_pure _

theorem notEnc_ftsLeaf (index coord selected : Nat) (pad : Digest) (ends : List Digest) :
    AllQueriesSatisfy (leafHashP index coord selected pad ends) NotEncS := by
  unfold leafHashP
  apply notEnc_shortHash _ (by simp [leafInputP, bytesLE_length])
  unfold leafInputP
  rw [List.append_assoc (bytesLE 16 _ ++ _)]
  exact nonEnc_of_hdr _ _ (hdrBlock_pad64_prefix _ _ _ (bytesLE_length _ _))
    (notHyper_of_tag (by rw [ftsLeafHeader_tweakTag]; split_ifs <;> omega))

/-- C1: the paired leaf of heap `heap` (either half) makes the same non-encoding query. -/
theorem notEnc_ftsLeafH (heap index coord selected : Nat) (pad : Digest) (ends : List Digest) :
    AllQueriesSatisfy (leafHashH heap index coord selected pad ends) NotEncS :=
  allQ_ftsHash_of_shortHash _ _ (notEnc_ftsLeaf index coord selected pad ends)

theorem notEnc_topLow (coord index heap : Nat) (hcoord : coord < 9) (left pad right : Digest) :
    AllQueriesSatisfy (shortHash (wctTopInput coord index heap left pad right)) NotEncS := by
  apply notEnc_shortHash _ (by simp [wctTopInput, bytesLE_length])
  apply nonEnc_of_hdr _ (wctNodeHeader coord index heap) ?_
    (SigGolfCandidate.T3.Security.Wots.Enc.notHyper_wctNodeHeader hcoord index heap)
  unfold wctTopInput
  rw [List.append_assoc (bytesLE 16 left ++ bytesLE 16 _)]
  exact hdrBlock_pad64_prefix _ _ _ (bytesLE_length _ _)

theorem notEnc_outer (coord index heap : Nat) (hcoord : coord < 9) (left right : Digest) :
    AllQueriesSatisfy (sharedOuterHash coord index heap left right) NotEncS := by
  unfold sharedOuterHash
  split
  · exact notEnc_topLow _ _ _ hcoord _ _ _
  · exact allQ_highHash_of_shortHash _ (notEnc_topLow _ _ _ hcoord _ _ _)

theorem notEnc_ftsN (coord index heap n : Nat) (hcoord : coord < 9) (left right : Digest) :
    AllQueriesSatisfy (shortHash (WCT9.ftsNodeInputN coord index heap n left right)) NotEncS := by
  rw [WCT9.ftsNodeInputN_eq_top]; exact notEnc_topLow _ _ _ hcoord _ _ _

theorem notEnc_ftsNH (coord index heap n : Nat) (hcoord : coord < 9) (left right : Digest) :
    AllQueriesSatisfy (WCT9.ftsNodeHashN coord index heap n left right) NotEncS := by
  unfold WCT9.ftsNodeHashN; exact allQ_ftsHash_of_shortHash _ _ (notEnc_ftsN _ _ _ n hcoord _ _)

theorem notEnc_plainH (coord index heap : Nat) (hcoord : coord < 9) (left right : Digest) :
    AllQueriesSatisfy (WCT9.wctNodeHashH coord index heap left right) NotEncS := by
  change AllQueriesSatisfy (ftsHash heap (wctTopInput coord index heap left 0 right)) NotEncS
  exact allQ_ftsHash_of_shortHash _ _ (notEnc_topLow _ _ _ hcoord _ _ _)

theorem notEnc_node (first : Bool) (coord index heap : Nat) (hcoord : coord < 9)
    (pads : Nat → PairRoot) (left right : Digest) :
    AllQueriesSatisfy (sharedNode first coord index heap pads left right) NotEncS := by
  unfold sharedNode
  split
  · exact notEnc_outer _ _ _ hcoord _ _
  · split
    · split
      · exact allQ_highHash_of_shortHash _ (notEnc_topLow _ _ _ hcoord _ _ _)
      · exact notEnc_topLow _ _ _ hcoord _ _ _
    · exact WCT9.allQ_ftsNodeG _ _ _ _ _ (notEnc_plainH _ _ _ hcoord _ _)
        (fun n _ => notEnc_ftsN _ _ _ n hcoord _ _)

theorem notEnc_nodeAt (first : Bool) (coord index heap : Nat) (hcoord : coord < 9)
    (pads : Nat → PairRoot) (left right : Digest) :
    AllQueriesSatisfy (sharedNodeAt first coord index heap pads left right) NotEncS := by
  unfold sharedNodeAt
  split
  · exact SigGolfCandidate.T3M.allQ_map _ (notEnc_node _ _ _ _ hcoord _ _ _)
  · exact allQ_ftsNodeAt _ _ _ _ _ (notEnc_plainH _ _ _ hcoord _ _)
      (fun n _ => notEnc_ftsN _ _ _ n hcoord _ _)

theorem notEnc_inner (first : Bool) (index coord : Nat) (hcoord : coord < 9) (selected : Child)
    (word : Rank) (values : Fin 6 → Digest) (path : Nat → Digest) (prev : PairRoot) :
    AllQueriesSatisfy (recoverSharedInner first index coord selected word values path prev) NotEncS := by
  unfold recoverSharedInner
  exact allQ_bind (notEnc_recoverEndsH _ _ _ _ _ _) fun _ =>
    allQ_bind (notEnc_ftsLeafH _ _ _ _ _ _) fun _ =>
      allQ_foldlM _ _ (fun _ _ => allQ_bind (notEnc_nodeAt _ _ _ _ hcoord _ _ _) fun _ => allQ_pure _) _

theorem notEnc_sharedOuter (index coord : Nat) (hcoord : coord < 9) (selected : Child) (word : Rank)
    (values : Fin 6 → Digest) (path : Nat → Digest) (prev : PairRoot) :
    AllQueriesSatisfy (recoverSharedOuter index coord selected word values path prev) NotEncS := by
  unfold recoverSharedOuter
  exact allQ_bind (notEnc_inner _ _ _ hcoord _ _ _ _ _) fun _ =>
    allQ_bind (notEnc_outer _ _ _ hcoord _ _) fun _ => allQ_pure _

theorem notEnc_pair (index : Nat) (pair : Fin 4) (selected : Selection) (aWord bWord : Rank)
    (opened : PairOpening) (prev : PairRoot) :
    AllQueriesSatisfy (recoverPair index pair.val selected aWord bWord opened prev) NotEncS := by
  unfold recoverPair
  have hpair := pair.isLt
  exact allQ_bind (notEnc_inner _ _ _ (by omega) _ _ _ _ _) fun _ =>
    allQ_bind (notEnc_sharedOuter _ _ (by omega) _ _ _ _ _) fun _ => allQ_pure _

theorem notEnc_singleton (index : Nat) (selected : Child) (word : Rank) (opened : SingletonOpening)
    (prev : PairRoot) : AllQueriesSatisfy (recoverSingleton index selected word opened prev) NotEncS := by
  unfold recoverSingleton
  exact allQ_bind (notEnc_inner _ _ _ (by decide) _ _ _ _ _) fun _ =>
    allQ_bind (notEnc_outer _ _ _ (by decide) _ _) fun _ => allQ_pure _

theorem notEnc_forest (index : Nat) (selected : ForestSelection) (words : ForestWords) (opened : ForestOpening) :
    AllQueriesSatisfy (recoverForest index selected words opened) NotEncS := by
  unfold recoverForest
  exact allQ_bind (allQ_foldlM _ _ (fun _ _ => allQ_bind (notEnc_pair _ _ _ _ _ _ _) fun _ => allQ_pure _) _) fun _ =>
    allQ_bind (notEnc_singleton _ _ _ _ _) fun _ => allQ_pure _

theorem notEnc_nodeN (first : Bool) (coord index heap : Nat) (hcoord : coord < 9)
    (pads : Nat → PairRoot) (n n16 : Nat) (left right : Digest) :
    AllQueriesSatisfy (sharedNodeN first coord index heap pads n n16 left right) NotEncS := by
  unfold sharedNodeN
  split
  · exact notEnc_ftsNH _ _ _ n hcoord _ _
  · split
    · exact notEnc_ftsNH _ _ _ n16 hcoord _ _
    · exact notEnc_node _ _ _ _ hcoord _ _ _

theorem notEnc_innerN (first : Bool) (index coord : Nat) (hcoord : coord < 9) (selected : Child)
    (word : Rank) (values : Fin 6 → Digest) (path : Nat → Digest) (n n16 : Nat) (prev : PairRoot) :
    AllQueriesSatisfy (recoverSharedInnerN first index coord selected word values path n n16 prev) NotEncS := by
  unfold recoverSharedInnerN
  exact allQ_bind (notEnc_recoverEndsH _ _ _ _ _ _) fun _ =>
    allQ_bind (notEnc_ftsLeafH _ _ _ _ _ _) fun _ =>
      allQ_foldlM _ _ (fun _ _ => notEnc_nodeN _ _ _ _ hcoord _ _ _ _ _) _

theorem notEnc_forestN (index : Nat) (selected : ForestSelection) (words : ForestWords) (opened : ForestOpening)
    (nonces nonces16 : List Nat) :
    AllQueriesSatisfy (recoverForestN index selected words opened nonces nonces16) NotEncS := by
  unfold recoverForestN
  refine allQ_bind (allQ_foldlM _ _ (fun _ pair => ?_) _) fun _ => ?_
  · have hpair := pair.isLt
    unfold recoverPairN
    refine allQ_bind (notEnc_innerN _ _ _ (by omega) _ _ _ _ _ _ _) fun _ => ?_
    unfold recoverSharedOuterN
    exact allQ_bind (notEnc_innerN _ _ _ (by omega) _ _ _ _ _ _ _) fun _ =>
      allQ_bind (notEnc_outer _ _ _ (by omega) _ _) fun _ => allQ_pure _
  · unfold recoverSingletonN
    exact allQ_bind (notEnc_innerN _ _ _ (by decide) _ _ _ _ _ _ _) fun _ =>
      allQ_bind (notEnc_outer _ _ _ (by decide) _ _) fun _ => allQ_pure _

theorem recovered_credit_floors (answers : SigGolfCandidate.T3.Correctness.Answers)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) (index : Nat) (other : Digest)
    (msg : LayerMsg) (result : RecoveredLayers)
    (he : evalWithAnswerFn answers (recoverHintedLayers sig index other 4 msg) = some result)
    (hh : policyHintsValid index sig.policyHints result.digits result.lows = true) :
    CreditFloors (fun lay => min 73
      (CanonicalPolicy.credit lay (result.lows.getD lay.val true) (result.digits.getD lay.val []) +
        if lay=0 then CanonicalPolicy.topPathSave (route index 0).1 else LocalRoute.ownSave index lay.val)) := by
  let credits : Layer → Nat := fun lay =>
    CanonicalPolicy.credit lay (result.lows.getD lay.val true) (result.digits.getD lay.val [])
  let saved := CanonicalPolicy.topPathSave (route index 0).1
  have ht := policyHints_credit_sum_required _ _ _ hh (fun lay =>
    (recoverHintedLayers_credit answers sig index other 4 le_rfl msg result he).2.2 lay lay.isLt)
  change requiredCredit index ≤ ((List.finRange 4).map credits).sum+
    LocalRoute.ownSave index 1+LocalRoute.ownSave index 2+LocalRoute.ownSave index 3 at ht
  have hp : 73≤requiredCredit index+saved := by
    unfold requiredCredit saved LocalRoute.pool
    omega
  apply creditFloors_clip
  change 73≤(credits 0+saved)+((credits 1+LocalRoute.ownSave index 1)+
    ((credits 2+LocalRoute.ownSave index 2)+((credits 3+LocalRoute.ownSave index 3)+0)))
  change requiredCredit index ≤ credits 0+(credits 1+(credits 2+(credits 3+0)))+
    LocalRoute.ownSave index 1+LocalRoute.ownSave index 2+LocalRoute.ownSave index 3 at ht
  omega

theorem agree_verify (hash : Hash) (message : SigGolfCandidate.T3.Message) (pk : Digest)
    (w : SigGolfCandidate.Research.SharedForest.Witness) (output : HashOutput) (result : RecoveredLayers)
    (hd : evalWithAnswerFn (machineAnswers hash 0) (SigGolfCandidate.T3.digest w.signature.rho message w.digestCounter) = output)
    (hr : evalWithAnswerFn (machineAnswers hash 0)
      (recoverHintedLayers w.signature (SigGolfCandidate.T3.hyperIndex (digestIndex output)) ((w.signature.layers 0).path topJ) 4
        (.pair (evalWithAnswerFn (machineAnswers hash 0) (recoverForest (digestIndex output)
          (forestSelectionFromOutput output) (forestWordsFromOutput output) w.signature.forest)).1.1
          (evalWithAnswerFn (machineAnswers hash 0) (recoverForest (digestIndex output)
          (forestSelectionFromOutput output) (forestWordsFromOutput output) w.signature.forest)).1.2)) = some result)
    (hh : policyHintsValid (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) w.signature.policyHints result.digits result.lows = true)
    (hc : ∀ lay, w.counters lay = result.counters.getD lay.val 0)
    (htop : w.topHigh = !(result.lows.getD 0 true))
    (hln : ∀ lay, w.lowerNonces lay = result.lowerNonces.getD lay.val [])
    (hfn : w.ftsNonces = (evalWithAnswerFn (machineAnswers hash 0) (recoverForest (digestIndex output)
      (forestSelectionFromOutput output) (forestWordsFromOutput output) w.signature.forest)).2.1)
    (hfn16 : w.ftsNonces16 = (evalWithAnswerFn (machineAnswers hash 0) (recoverForest (digestIndex output)
      (forestSelectionFromOutput output) (forestWordsFromOutput output) w.signature.forest)).2.2) :
    ∃ floors : Layer → Nat, CreditFloors floors ∧
      Agree hash (okHashBy floors w.topHigh hash)
        (mrealize 0 (SigGolfCandidate.Research.SharedForest.verify message pk w)) := by
  let floors : Layer → Nat := fun lay =>
    min 73 (CanonicalPolicy.credit lay (result.lows.getD lay.val true) (result.digits.getD lay.val []) +
      if lay=0 then CanonicalPolicy.topPathSave (route (SigGolfCandidate.T3.hyperIndex (digestIndex output)) 0).1 else LocalRoute.ownSave (SigGolfCandidate.T3.hyperIndex (digestIndex output)) lay.val)
  refine ⟨floors, recovered_credit_floors _ _ _ _ _ result hr hh, ?_⟩
  unfold SigGolfCandidate.Research.SharedForest.verify
  split
  · trivial
  · refine (agree_mrealize_bind _ _).mpr ⟨agree_mrealize (notEnc_digest _ _ _) (hfg_okBy floors w.topHigh hash), ?_⟩
    rw [hd]
    split
    · trivial
    · refine (agree_mrealize_bind _ _).mpr
        ⟨agree_mrealize (notEnc_forestN _ _ _ _ _ _) (hfg_okBy floors w.topHigh hash), ?_⟩
      rw [hfn, hfn16, SigGolfCandidate.Research.SharedForest.eval_recoverForestN]
      refine (agree_mrealize_bind _ _).mpr ⟨?_, ?_⟩
      · exact agree_layers floors hash w.signature (SigGolfCandidate.T3.hyperIndex (digestIndex output)) (SigGolfCandidate.T3.hyperIndex_lt _) 4 le_rfl _ result hr
          (fun lay _ => Nat.min_le_right _ _) w rfl (fun lay _ => hc lay) htop (fun lay _ => hln lay)
      · split <;> trivial
end ClaudeWCT.W9.T3M.Final.Credit.Paired

namespace ClaudeWCT.W9.T3M.Final.Credit.Paired
open OracleComp OracleSpec SigGolfCandidate.Legacy
open SigGolfCandidate.T3 (Digest HashOutput)
open SigGolfCandidate.T3M (mrealize)
open SigGolfCandidate.T3M.Verify
open ClaudeWCT.W9.T3M.Final.Paired
variable {I : ClaudeWCT.W9.T3M.Images}
set_option allowUnsafeReducibility true in
attribute [local reducible] SphincsSecurity.hashOutputBits ClaudeWCT.W9.T3M.Paired.submission
  SigGolfCandidate.Legacy.Output SigGolfCandidate.Legacy.Input
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem expand_witness (E : EncodingFacts) (F : SourceQueries) (P : Final.Paired.Pending I)
    (hash : Hash) (m : Message) (pk : PublicKey) (s : Bytes 5186) (w : Bytes 21756)
    (he : ((Final.Paired.submission I).runWith hash .expand (m,pk,s)).value=some w) :
    ∃sig output wt,evalWithAnswerFn (machineAnswers hash 0)
      (ClaudeWCT.W9.T3M.Paired.expandN m pk sig)=some (output,wt) ∧
      w=ClaudeWCT.W9.T3M.Paired.witEncF16 output wt := by
  have h := congrArg (evalWithAnswerFn hash) (Final.Paired.expand_value E F P m pk s)
  rw [evalWithAnswerFn_map,eval_mrealize hash 0 (ClaudeWCT.W9.T3M.Paired.expandB m pk (Final.Paired.sigDecC s)),
    ClaudeWCT.W9.T3M.Paired.eval_expandB] at h
  unfold Submission.runWith at he
  rw [h] at he
  cases hx : evalWithAnswerFn (machineAnswers hash 0) (ClaudeWCT.W9.T3M.Paired.expandN m pk (Final.Paired.sigDecC s)) with
  | none => rw [hx] at he; cases he
  | some x =>
    rw [hx] at he
    obtain ⟨output,wt⟩ := x
    exact ⟨_,output,wt,hx,(Option.some.inj he).symm⟩

theorem verify_run_agree (E : EncodingFacts) (F : SourceQueries) (P : Final.Paired.Pending I)
    (f g : Hash) (m : Message) (pk : PublicKey) (w : Bytes 21756)
    (hagree : Agree f g (mrealize 0 (ClaudeWCT.W9.T3M.Paired.verifyP m pk w))) :
    (Final.Paired.submission I).runWith f .verify (m,pk,w)=
      (Final.Paired.submission I).runWith g .verify (m,pk,w) := by
  have ha : Agree f g ((Final.Paired.submission I).run .verify (m,pk,w)) := by
    rw [←agree_map_iff (fun r=>r.value.isSome),Final.Paired.verify_value E F P m pk w]
    exact hagree
  exact agree_eval ha
end ClaudeWCT.W9.T3M.Final.Credit.Paired

-- ==== m0 (A0, P2c): agreement of the M0 lower spec with the record spec ====
namespace ClaudeWCT.W9.T3M.Final.Credit
open OracleComp OracleSpec
open SigGolfCandidate.Legacy
open SigGolfCandidate.T3 (M Spec Layer Digest HashOutput HashInput pad64)
open SigGolfCandidate.T3M (mrealize allQ_pure allQ_bind allQ_foldlM allQ_mapM)
open SigGolfCandidate.T3M.Verify (EncQ Agree agree_bind_iff)
open SigGolfCandidate.T3.Security.Wots.Enc (NonEnc nonEnc_of_hdr notHyper_of_marker)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
variable {f g : Hash}
/-- A padded chain step row is never an encoding row (its header word carries the chain marker byte). -/
theorem nonEnc_chainInputPW (lay : Layer) (tree leaf i s : Nat) (p0 p1 : Digest) (hp : BitVec 64) (v : Digest) :
    NonEnc (.inl (.inr (pad64 (ClaudeWCT.W9.T3M.chainInputPW lay tree leaf i s p0 p1 hp v)))) := by
  have hpad : pad64 (ClaudeWCT.W9.T3M.chainInputPW lay tree leaf i s p0 p1 hp v) =
      ClaudeWCT.W9.T3M.chainInputPW lay tree leaf i s p0 p1 hp v := by
    simp [pad64, ClaudeWCT.W9.T3M.chainInputPW_length]
  rw [hpad]
  apply nonEnc_of_hdr _ (SigGolfCandidate.T3M.chainHeaderP lay tree leaf i s hp)
    (ClaudeWCT.W9.T3M.chainInputPW_header _ _ _ _ _ _ _ _ _)
  apply notHyper_of_marker
  unfold SigGolfCandidate.T3M.chainHeaderP
  rw [SigGolfCandidate.T3.append64_marker, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2 ^ 64)]
  have := SigGolfCandidate.T3.chainHeader_firstByte lay tree leaf i s
  omega
theorem notEnc_chainPW (lay : Layer) (tree leaf i start count : Nat) (p0 p1 : Digest) (hp : BitVec 64)
    (v : Digest) : AllQueriesSatisfy (ClaudeWCT.W9.T3M.chainPW lay tree leaf i start count p0 p1 hp v) NotEncS :=
  allQ_foldlM _ _ (fun _ _ => notEnc_halfHash _ _
    (by rw [ClaudeWCT.W9.T3M.chainInputPW_length]; omega)
    (nonEnc_chainInputPW _ _ _ _ _ _ _ _ _)) _
theorem notEnc_layerChainP (wb : ClaudeWCT.W9.T3M.WBytes) (index : Nat) (lay : Layer) (digits : List Nat)
    (i : Nat) : AllQueriesSatisfy (ClaudeWCT.W9.T3M.layerChainP wb index lay digits i) NotEncS := by
  unfold ClaudeWCT.W9.T3M.layerChainP
  exact notEnc_chainPW _ _ _ _ _ _ _ _ _ _
theorem agree_bind_mono {α β : Type} {p : M α} {k k' : α → M β}
    (h : ∀ x, Agree f g (mrealize 0 (k x)) → Agree f g (mrealize 0 (k' x)))
    (hp : Agree f g (mrealize 0 (p >>= k))) : Agree f g (mrealize 0 (p >>= k')) := by
  rw [agree_mrealize_bind] at hp ⊢
  exact ⟨hp.1, h _ hp.2⟩
/-- M0: a rejected lower word's extra chain queries are no encoding queries, so agreement transfers from the
record spec to the M0 spec. -/
theorem agree_layersCanonicalBCW (hfg : ∀ q, (∀ lay : Layer, ¬ EncQ lay.val q) → f q = g q)
    (wb : ClaudeWCT.W9.T3M.WBytes) (index : Nat) :
    ∀ n, n ≤ 4 → ∀ msg, Agree f g (mrealize 0 (ClaudeWCT.W9.T3M.layersCanonicalBC wb index n msg)) →
      Agree f g (mrealize 0 (ClaudeWCT.W9.T3M.layersCanonicalBCW wb index n msg)) := by
  intro n
  induction n with
  | zero => intro _ msg h; exact h
  | succ n ih =>
    intro hn msg h
    by_cases h0 : n = 0
    · subst h0
      have e : ClaudeWCT.W9.T3M.layersCanonicalBCW wb index 1 msg =
          ClaudeWCT.W9.T3M.layersCanonicalBC wb index 1 msg := by
        simp only [ClaudeWCT.W9.T3M.layersCanonicalBCW, ClaudeWCT.W9.T3M.layersCanonicalBC, ↓reduceIte]
      rw [e]; exact h
    · have hl : (Fin.ofNat 4 n : Layer) ≠ 0 := ClaudeWCT.W9.T3M.layer_ne_zero_of n h0 (by omega)
      simp only [ClaudeWCT.W9.T3M.layersCanonicalBCW, ClaudeWCT.W9.T3M.layersCanonicalBC, if_neg h0] at h ⊢
      by_cases hc : (ClaudeWCT.W9.T3M.wbcCtr wb index (Fin.ofNat 4 n)).toNat ≥ ClaudeWCT.WCT9.verifyWindow
      · simp only [hc, if_true] at h ⊢; exact h
      · simp only [hc, if_false] at h ⊢
        refine agree_bind_mono (fun answer h2 => ?_) h
        rw [ClaudeWCT.W9.T3M.canonicalDecode_window hl] at h2
        by_cases hw : ClaudeWCT.W9.T3M.lowerWindowOk answer = true
        · rw [if_pos hw] at h2
          revert h2
          cases ClaudeWCT.W9.T3M.lowerDataDecode answer with
          | none =>
            intro _
            dsimp only
            unfold ClaudeWCT.W9.T3M.lowerSpareFail
            exact agree_mrealize (allQ_bind (allQ_mapM _ _ (notEnc_layerChainP wb index (Fin.ofNat 4 n) _))
              fun _ => allQ_pure _) hfg
          | some digits =>
            intro h2
            simp only [ClaudeWCT.W9.T3M.layerGuardedPairW, if_pos hw]
            refine agree_bind_mono (fun x hx => ?_) h2
            cases x with
            | none => exact hx
            | some pair => exact ih (by omega) _ hx
        · cases ClaudeWCT.W9.T3M.lowerDataDecode answer with
          | none =>
            dsimp only
            unfold ClaudeWCT.W9.T3M.lowerSpareFail
            exact agree_mrealize (allQ_bind (allQ_mapM _ _ (notEnc_layerChainP wb index (Fin.ofNat 4 n) _))
              fun _ => allQ_pure _) hfg
          | some digits =>
            simp only [ClaudeWCT.W9.T3M.layerGuardedPairW, if_neg hw, bind_assoc, pure_bind]
            exact agree_mrealize (allQ_bind (allQ_mapM _ _ (notEnc_layerChainP wb index (Fin.ofNat 4 n) digits))
              fun _ => allQ_pure _) hfg
end ClaudeWCT.W9.T3M.Final.Credit

namespace ClaudeWCT.W9.T3M.Paired
open OracleComp SigGolfCandidate.T3
/-- The record's verify spec (lower window checked in the head), kept for the agreement transfer. -/
def verifyPOld (message : Message) (pk : Digest) (w : WBytes) : M Bool := do
  let some output ← digestP message w | pure false
  let some top ← ftsP w output | pure false
  let some root ← layersCanonicalBC w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 4 (.pair top.1 top.2) | pure false
  pure (root == pk)
end ClaudeWCT.W9.T3M.Paired

namespace ClaudeWCT.W9.T3M.Final.Credit
open OracleComp OracleSpec SigGolfCandidate.Legacy
open SigGolfCandidate.T3 (M Layer Digest)
open SigGolfCandidate.T3M (mrealize)
open SigGolfCandidate.T3M.Verify (EncQ Agree)
set_option maxHeartbeats 1000000
variable {f g : Hash}
theorem agree_verifyP_of_old (hfg : ∀ q, (∀ lay : Layer, ¬ EncQ lay.val q) → f q = g q)
    (message : SigGolfCandidate.T3.Message) (pk : Digest) (wb : ClaudeWCT.W9.T3M.WBytes)
    (h : Agree f g (mrealize 0 (ClaudeWCT.W9.T3M.Paired.verifyPOld message pk wb))) :
    Agree f g (mrealize 0 (ClaudeWCT.W9.T3M.Paired.verifyP message pk wb)) := by
  unfold ClaudeWCT.W9.T3M.Paired.verifyPOld at h
  unfold ClaudeWCT.W9.T3M.Paired.verifyP
  refine agree_bind_mono (fun o ho => ?_) h
  cases o with
  | none => exact ho
  | some output =>
    refine agree_bind_mono (fun t ht => ?_) ho
    cases t with
    | none => exact ht
    | some top =>
      rw [agree_mrealize_bind] at ht ⊢
      refine ⟨agree_layersCanonicalBCW hfg wb _ 4 le_rfl _ ht.1, ?_⟩
      rw [ClaudeWCT.W9.T3M.eval_layersCanonicalBCW _ wb _ 4 le_rfl]
      exact ht.2
end ClaudeWCT.W9.T3M.Final.Credit

namespace ClaudeWCT.W9.T3M.Final.Credit.Paired
open OracleComp OracleSpec SigGolfCandidate.Legacy
open SigGolfCandidate.T3 (Digest HashOutput)
open SigGolfCandidate.T3M (mrealize)
open SigGolfCandidate.T3M.Verify
open SigGolfCandidate.Research.SharedForest
open ClaudeWCT.W9.T3M.Paired (ftsP_accepted)
open W9Machine
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem agree_verifyP_source_of (f g : Hash) (message : SigGolfCandidate.T3.Message) (pk : Digest)
    (wb : WBytes) (output : HashOutput) (w : SigGolfCandidate.Research.SharedForest.Witness)
    (hrho : wrho wb=w.signature.rho) (hdc : wdc wb=w.digestCounter)
    (hd : evalWithAnswerFn (machineAnswers f 0)
      (SigGolfCandidate.T3.digest w.signature.rho message w.digestCounter)=output)
    (hg : output.toNat/2^242%16384<929)
    (hr : ∀ k : Fin 9,rawForestRank output k.val<563)
    (hf : SharedV3.forest wb (WCT9.digestIndex output) (rawChildFromOutput output)
      (fun k=>WCT9.embed (forestRank output k.val)) =
      recoverForestN (WCT9.digestIndex output) (forestSelectionFromOutput output)
        (forestWordsFromOutput output) w.signature.forest w.ftsNonces w.ftsNonces16)
    (hl : ∀left right,layersCanonicalBC wb (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 4 (.pair left right)=
      SigGolfCandidate.Research.SharedForest.verifyLayers w (SigGolfCandidate.T3.hyperIndex (WCT9.digestIndex output)) 4 (.pair left right))
    (hagree : Agree f g (mrealize 0 (SigGolfCandidate.Research.SharedForest.verify message pk w))) :
    Agree f g (mrealize 0 (ClaudeWCT.W9.T3M.Paired.verifyPOld message pk wb)) := by
  have hb : ¬w.digestCounter.toNat≥WCT9.digestVerifyWindow := by
    exact Nat.not_le.mpr w.digestCounter.isLt
  have ha : verifyDigestAccepted output=true := by
    simp only [verifyDigestAccepted,hg,decide_true,Bool.true_and]
    exact (ranksAccepted_iff output).mpr hr
  simp only [SigGolfCandidate.Research.SharedForest.verify,hb,↓reduceIte] at hagree
  rw [agree_mrealize_bind] at hagree
  obtain ⟨hDigest,hNext⟩ := hagree
  rw [hd] at hNext
  simp only [ha,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hNext
  unfold ClaudeWCT.W9.T3M.Paired.verifyPOld digestP
  rw [hdc,hrho,if_neg hb,bind_map_left,agree_mrealize_bind]
  refine ⟨hDigest,?_⟩
  rw [hd]
  dsimp only
  rw [ftsP_accepted wb output hg hr,hf]
  simp only [bind_map_left,bind_assoc,pure_bind,hl]
  convert hNext using 1
  rfl
end ClaudeWCT.W9.T3M.Final.Credit.Paired

namespace ClaudeWCT.W9.T3M.Final.Credit.Paired
open OracleComp OracleSpec SigGolfCandidate.Legacy
open SigGolfCandidate.T3 (Digest HashOutput Layer)
open SigGolfCandidate.T3M (mrealize mrealize_publicHash)
open SigGolfCandidate.T3M.Verify
open SigGolfCandidate.Research.SharedForest
open W9Machine
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem agree_verifyP (hash : Hash) (message : SigGolfCandidate.T3.Message) (pk : Digest)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness)
    (he : evalWithAnswerFn (machineAnswers hash 0) (ClaudeWCT.W9.T3M.Paired.expandN message pk sig)=some (output,w)) :
    ∃ floors : Layer → Nat,CreditFloors floors ∧
      Agree hash (okHashBy floors w.topHigh hash)
        (mrealize 0 (ClaudeWCT.W9.T3M.Paired.verifyP message pk (ClaudeWCT.W9.T3M.Paired.witEncF16 output w))) := by
  obtain ⟨result,hr,hh,hc,hd,ha,htop,hln,hfn,hfn16⟩ := ClaudeWCT.W9.T3M.Paired.expandN_recovered _ message pk sig output w he
  simp only [ClaudeWCT.W9.T3M.Paired.recoveredWitness,evalWithAnswerFn_bind] at hr
  obtain ⟨floors,hfloors,hagree⟩ := agree_verify hash message pk w output result hd hr hh hc htop hln hfn hfn16
  obtain ⟨hg,hrank,_⟩ := accepted_conditions output ha
  refine ⟨floors,hfloors,agree_verifyP_of_old (fun _ hq => (okHashBy_eq_of_not_enc floors w.topHigh hash hq).symm)
    message pk _ (agree_verifyP_source_of hash (okHashBy floors w.topHigh hash) message pk _ output w
    (ClaudeWCT.W9.T3M.Paired.wrho_witEncF16 output w)
    (ClaudeWCT.W9.T3M.Paired.wdc_witEncF16 output w) hd hg hrank
    (W9Drv.SharedCanonical.forest_witEncF16 output w _ (WCT9.digestIndex_lt output))
    (fun left right=>ClaudeWCT.W9.T3M.Paired.layersCanonicalBC_witEncF16 output w 4 left right (by decide)) hagree)⟩

theorem digestCap_okHashBy (floors : Layer → Nat) (high : Bool) (hash : Hash)
    (message : SigGolfCandidate.T3.Message) (pk : Digest)
    (sig : SigGolfCandidate.Research.SharedForest.Signature) (output : HashOutput)
    (w : SigGolfCandidate.Research.SharedForest.Witness)
    (he : evalWithAnswerFn (machineAnswers hash 0) (ClaudeWCT.W9.T3M.Paired.expandN message pk sig)=some (output,w)) :
    Final.Paired.DigestCapOk (okHashBy floors high hash) message (ClaudeWCT.W9.T3M.Paired.witEncF16 output w) := by
  obtain ⟨_,_,_,_,hd,ha,_,_,_,_⟩ := ClaudeWCT.W9.T3M.Paired.expandN_recovered _ message pk sig output w he
  have hagree := agree_mrealize (notEnc_digest w.signature.rho message w.digestCounter) (hfg_okBy floors high hash)
  have hd' : evalWithAnswerFn (machineAnswers (okHashBy floors high hash) 0)
      (SigGolfCandidate.T3.digest w.signature.rho message w.digestCounter)=output := by
    rw [←eval_mrealize,←agree_eval hagree,eval_mrealize,hd]
  rw [←eval_mrealize] at hd'
  unfold SigGolfCandidate.T3.digest at hd'
  rw [mrealize_publicHash,eval_liftQ] at hd'
  unfold Final.Paired.DigestCapOk
  rw [ClaudeWCT.W9.T3M.Paired.wrho_witEncF16,ClaudeWCT.W9.T3M.Paired.wdc_witEncF16,hd']
  exact (accepted_conditions output ha).2.2.trans (by norm_num)
end ClaudeWCT.W9.T3M.Final.Credit.Paired
end
