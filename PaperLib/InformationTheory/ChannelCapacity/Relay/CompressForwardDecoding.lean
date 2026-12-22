module

public import PaperLib.InformationTheory.ChannelCapacity.Relay.CompressForwardPacking
public import PaperLib.InformationTheory.ChannelCapacity.Relay.CompressForwardCoupling

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Forward Layered Compress-Forward Decoding and Ordered-Partition Achievability

Forward wave-by-wave ordered-partition layered compress-forward decoder, finite-blocklength
ensemble average decoding error bound, and complete unconditional proof of the Yassaee--Aref
ordered-partition compress-forward achievability theorem over discrete memoryless $d$-node relay
networks ($3 \le d$), proved under standard Lean axioms:

1. **Forward wave-by-wave layered decoder**: `cfLookupWaveIdx`, `cfWaveCandTuple`,
   `cfWaveConsistent`, `cfDecodeWaveStep`, `cfDecodeWaves`, `cfSrcReconTuple`,
   `cfSrcConsistent`, and `cfLayeredDecoder`.
2. **Finite-blocklength ensemble error bound**: `cfEnsemble_layeredDecoder_avgError_le`, combining
   the single-block Markov covering bound, the wave-$w$ leave-one-out packing bound, and the
   Phase-2 wrong-source-message packing bound via a three-event union bound.
3. **Unconditional achievability theorem**: `yassaee_aref_ordered_partition_cf_achievable_aux`,
   establishing `IsAchievableRelayAvgRate hd W R` for every rate below the ordered-partition
   compress-forward rate bound.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### 1. Forward wave-by-wave layered decoder -/

section LayeredDecoder

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}

/-- Lookup of the relay compression index for block `bIdx : ℤ` and relay `i` during wave-`w`
decoding: returns `0` for `bIdx < 0`, `prev ⟨bIdx + stage(i), _⟩ i` when `bIdx + stage(i) < w`,
and the current wave-`w` candidate `kCand i` otherwise. -/
def cfLookupWaveIdx {L : relayNodes d → ℕ} (P : OrderedRelayPartition d) (hL : ∀ i, 0 < L i)
    {w : ℕ} (prev : Fin w → ∀ i : relayNodes d, Fin (L i))
    (kCand : ∀ i : relayNodes d, Fin (L i)) (bIdx : ℤ) (i : relayNodes d) : Fin (L i) :=
  if bIdx < 0 then ⟨0, hL i⟩
  else
    let w_i : ℕ := bIdx.toNat + (stageOf P i).val
    if h : w_i < w then prev ⟨w_i, h⟩ i else kCand i

/-- Definitional unfolding of `cfLookupWaveIdx`. -/
lemma cfLookupWaveIdx_def {L : relayNodes d → ℕ} (P : OrderedRelayPartition d)
    (hL : ∀ i, 0 < L i) {w : ℕ} (prev : Fin w → ∀ i : relayNodes d, Fin (L i))
    (kCand : ∀ i : relayNodes d, Fin (L i)) (bIdx : ℤ) (i : relayNodes d) :
    cfLookupWaveIdx P hL prev kCand bIdx i =
      if bIdx < 0 then ⟨0, hL i⟩
      else
        let w_i : ℕ := bIdx.toNat + (stageOf P i).val
        if h : w_i < w then prev ⟨w_i, h⟩ i else kCand i := by rfl

/-- Evaluating `cfLookupWaveIdx` at a negative block index returns the default index `0`. -/
@[simp] theorem cfLookupWaveIdx_of_neg {L : relayNodes d → ℕ} (P : OrderedRelayPartition d)
    (hL : ∀ i, 0 < L i) {w : ℕ} (prev : Fin w → ∀ i : relayNodes d, Fin (L i))
    (kCand : ∀ i : relayNodes d, Fin (L i)) {bIdx : ℤ} (hb : bIdx < 0) (i : relayNodes d) :
    cfLookupWaveIdx P hL prev kCand bIdx i = ⟨0, hL i⟩ := by
  rw [cfLookupWaveIdx_def]; simp only [hb, ↓reduceIte]

section WaveStageDefs
variable {T n M₁ : ℕ} {L : relayNodes d → ℕ} (P : OrderedRelayPartition d) (hL : ∀ i, 0 < L i)
  (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) (yDest : Fin T → Fin n → Y (destNode d hd))

/-- Candidate stage-`l` decoder tuple at wave `w` built from previously decoded waves `prev`,
candidate wave-`w` tuple `kCand`, codebook `C`, and destination output `yDest`. -/
def cfWaveCandTuple {w : ℕ} (hw : w + 1 < T)
    (prev : Fin w → ∀ i : relayNodes d, Fin (L i))
    (kCand : ∀ i : relayNodes d, Fin (L i)) (l : ℤ) (hl0 : 0 ≤ l) (hlw : l ≤ (w : ℤ) + 1) :
    Fin n → (∀ i : ↥(P.prefixParts l), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ P.prefixParts (l - 1)}, Yhat i.val.val) ×
      Y (destNode d hd) :=
  let b : Fin T := waveStageBlock w hw l hl0 hlw
  fun t ↦
    (fun i ↦
        let r : relayNodes d := ⟨i.val, prefixParts_subset_relay P l i.property⟩
        (C b).relayX r (cfLookupWaveIdx P hL prev kCand ((b.val : ℤ) - 1) r) t,
     fun i ↦
        (C b).relayYhat i.val (cfLookupWaveIdx P hL prev kCand ((b.val : ℤ) - 1) i.val)
          (cfLookupWaveIdx P hL prev kCand (b.val : ℤ) i.val) t,
     yDest b t)

/-- Definitional unfolding of `cfWaveCandTuple`. -/
lemma cfWaveCandTuple_def {w : ℕ} (hw : w + 1 < T)
    (prev : Fin w → ∀ i : relayNodes d, Fin (L i))
    (kCand : ∀ i : relayNodes d, Fin (L i)) (l : ℤ) (hl0 : 0 ≤ l) (hlw : l ≤ (w : ℤ) + 1) :
    cfWaveCandTuple hd P hL C yDest hw prev kCand l hl0 hlw =
      let b : Fin T := waveStageBlock w hw l hl0 hlw
      fun t ↦
        (fun i : ↥(P.prefixParts l) ↦
            let r : relayNodes d := ⟨i.val, prefixParts_subset_relay P l i.property⟩
            (C b).relayX r (cfLookupWaveIdx P hL prev kCand ((b.val : ℤ) - 1) r) t,
         fun i : {i : relayNodes d // i.val ∈ P.prefixParts (l - 1)} ↦
            (C b).relayYhat i.val (cfLookupWaveIdx P hL prev kCand ((b.val : ℤ) - 1) i.val)
              (cfLookupWaveIdx P hL prev kCand (b.val : ℤ) i.val) t,
         yDest b t) := by rfl

end WaveStageDefs

section DecoderWithDecEq
variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
  {T n M₁ : ℕ} {L : relayNodes d → ℕ}
  (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
  (P : OrderedRelayPartition d) (hL : ∀ i, 0 < L i) (δdec : ℝ)
  (C : CFMultiBlockCodebook hd X Yhat T n M₁ L) (yDest : Fin T → Fin n → Y (destNode d hd))

/-- Consistency predicate for a candidate wave-`w` compression-index tuple `kCand`: relays of stage
strictly greater than `w` carry default index `0`, and every active stage `l ∈ [0, min(K, w + 1)]`
passes `δdec`-strong typicality under `stageMarginalPMF hd Q P l`. -/
def cfWaveConsistent {w : ℕ} (hw : w + 1 < T)
    (prev : Fin w → ∀ i : relayNodes d, Fin (L i))
    (kCand : ∀ i : relayNodes d, Fin (L i)) : Prop :=
  (∀ i : relayNodes d, w < (stageOf P i).val → kCand i = ⟨0, hL i⟩) ∧
  (∀ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w : ℤ) + 1)),
    ∀ hl : 0 ≤ l ∧ l ≤ (w : ℤ) + 1,
      cfWaveCandTuple hd P hL C yDest hw prev kCand l hl.1 hl.2 ∈
        strongTypicalSet (stageMarginalPMF hd Q P l) n δdec)

/-- Definitional unfolding of `cfWaveConsistent`. -/
lemma cfWaveConsistent_def {w : ℕ} (hw : w + 1 < T)
    (prev : Fin w → ∀ i : relayNodes d, Fin (L i))
    (kCand : ∀ i : relayNodes d, Fin (L i)) :
    cfWaveConsistent hd Q P hL δdec C yDest hw prev kCand ↔
      (∀ i : relayNodes d, w < (stageOf P i).val → kCand i = ⟨0, hL i⟩) ∧
      (∀ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w : ℤ) + 1)),
        ∀ hl : 0 ≤ l ∧ l ≤ (w : ℤ) + 1,
          cfWaveCandTuple hd P hL C yDest hw prev kCand l hl.1 hl.2 ∈
            strongTypicalSet (stageMarginalPMF hd Q P l) n δdec) := by rfl

/-- Single-wave decoding step selecting a `cfWaveConsistent` candidate tuple when one exists, or
falling back to the all-zero tuple. -/
def cfDecodeWaveStep {w : ℕ} (hw : w + 1 < T)
    (prev : Fin w → ∀ i : relayNodes d, Fin (L i)) :
    ∀ i : relayNodes d, Fin (L i) :=
  let _ := Classical.propDecidable (∃ kCand, cfWaveConsistent hd Q P hL δdec C yDest hw prev kCand)
  if h : ∃ kCand, cfWaveConsistent hd Q P hL δdec C yDest hw prev kCand then
    Classical.choose h
  else fun i ↦ ⟨0, hL i⟩

/-- Definitional unfolding of `cfDecodeWaveStep`. -/
lemma cfDecodeWaveStep_def {w : ℕ} (hw : w + 1 < T)
    (prev : Fin w → ∀ i : relayNodes d, Fin (L i)) :
    cfDecodeWaveStep hd Q P hL δdec C yDest hw prev =
      let _ := Classical.propDecidable
        (∃ kCand, cfWaveConsistent hd Q P hL δdec C yDest hw prev kCand)
      if h : ∃ kCand, cfWaveConsistent hd Q P hL δdec C yDest hw prev kCand then
        Classical.choose h
      else fun i ↦ ⟨0, hL i⟩ := by rfl

private def cfDecodeWavesPrefix :
    ∀ (k : ℕ), k < T → Fin k → ∀ i : relayNodes d, Fin (L i)
  | 0, _ => fun w' ↦ Fin.elim0 w'
  | k + 1, hk =>
    let prev := cfDecodeWavesPrefix k (Nat.lt_of_succ_lt hk)
    fun w' ↦ if h : w'.val < k then prev ⟨w'.val, h⟩
      else cfDecodeWaveStep hd Q P hL δdec C yDest hk prev

private lemma cfDecodeWavesPrefix_lt {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hk₂ : k₂ < T) (w : ℕ)
    (hw : w < k₁) :
    cfDecodeWavesPrefix hd Q P hL δdec C yDest k₂ hk₂ ⟨w, lt_of_lt_of_le hw hle⟩ =
      cfDecodeWavesPrefix hd Q P hL δdec C yDest k₁ (lt_of_le_of_lt hle hk₂) ⟨w, hw⟩ := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : k₁ ≤ m := Nat.lt_succ_iff.mp hlt
      simp only [cfDecodeWavesPrefix, lt_of_lt_of_le hw hle', ↓reduceDIte]
      exact ih hle' (Nat.lt_of_succ_lt hk₂)

end DecoderWithDecEq

section Phase2Defs
variable {B n M₁ : ℕ} {L : relayNodes d → ℕ} (P : OrderedRelayPartition d) (hL : ∀ i, 0 < L i)
  (C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L)
  (yDest : Fin (B + P.numStages) → Fin n → Y (destNode d hd))

/-- Phase-1 forward wave-by-wave decoder producing decoded compression indices for all waves
`w < B + P.numStages - 1`. -/
def cfDecodeWaves [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
    (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
    (δdec : ℝ) : Fin (B + P.numStages - 1) → ∀ i : relayNodes d, Fin (L i) :=
  cfDecodeWavesPrefix hd Q P hL δdec C yDest (B + P.numStages - 1)
    (by have := P.numStages_pos; omega)

/-- Evaluation of `cfDecodeWaves` at wave `w`, showing it invokes `cfDecodeWaveStep` on the prefix
of previously decoded waves `w' < w`. -/
theorem cfDecodeWaves_apply
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
    (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
    (δdec : ℝ) (w : Fin (B + P.numStages - 1)) :
    cfDecodeWaves hd P hL C yDest Q δdec w =
      cfDecodeWaveStep hd Q P hL δdec C yDest
        (show w.val + 1 < B + P.numStages by have := P.numStages_pos; omega)
        (fun w' : Fin w.val ↦
          cfDecodeWaves hd P hL C yDest Q δdec ⟨w'.val, lt_trans w'.isLt w.isLt⟩) := by
  have hw1 : w.val + 1 ≤ B + P.numStages - 1 := Nat.succ_le_of_lt w.isLt
  have hT : B + P.numStages - 1 < B + P.numStages := by have := P.numStages_pos; omega
  rw [cfDecodeWaves, cfDecodeWavesPrefix_lt hd Q P hL δdec C yDest hw1 hT w.val
    (Nat.lt_succ_self w.val)]
  simp only [cfDecodeWavesPrefix, lt_irrefl, ↓reduceDIte]
  congr 1; funext w'
  exact (cfDecodeWavesPrefix_lt hd Q P hL δdec C yDest (Nat.le_of_lt w.isLt) hT w'.val w'.isLt).symm

/-- Phase-2 reconstructed relay-and-destination tuple `(x_R, \hat{y}_R, y_{d-1})` at active block
`b : Fin B`, assembled from the Phase-1 decoded wave indices `kHat`. -/
def cfSrcReconTuple (kHat : Fin (B + P.numStages - 1) → ∀ i : relayNodes d, Fin (L i))
    (b : Fin B) :
    Fin n → (∀ i : ↥(relayNodes d), X i.val) ×
      (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) × Y (destNode d hd) :=
  let bT : Fin (B + P.numStages) := ⟨b.val, by have := P.numStages_pos; omega⟩
  let kPrev : ∀ i : relayNodes d, Fin (L i) := fun i ↦
    if b.val = 0 then ⟨0, hL i⟩
    else kHat ⟨b.val - 1 + (stageOf P i).val, by have := (stageOf P i).isLt; omega⟩ i
  let kCurr : ∀ i : relayNodes d, Fin (L i) := fun i ↦
    kHat ⟨b.val + (stageOf P i).val, by have := (stageOf P i).isLt; omega⟩ i
  fun t ↦
    (fun i ↦ (C bT).relayX ⟨i.val, i.property⟩ (kPrev ⟨i.val, i.property⟩) t,
     fun i ↦ (C bT).relayYhat i.val (kPrev i.val) (kCurr i.val) t,
     yDest bT t)

/-- Definitional unfolding of `cfSrcReconTuple`. -/
lemma cfSrcReconTuple_def (kHat : Fin (B + P.numStages - 1) → ∀ i : relayNodes d, Fin (L i))
    (b : Fin B) :
    cfSrcReconTuple hd P hL C yDest kHat b =
      let bT : Fin (B + P.numStages) := ⟨b.val, by have := P.numStages_pos; omega⟩
      let kPrev : ∀ i : relayNodes d, Fin (L i) := fun i ↦
        if b.val = 0 then ⟨0, hL i⟩
        else kHat ⟨b.val - 1 + (stageOf P i).val, by have := (stageOf P i).isLt; omega⟩ i
      let kCurr : ∀ i : relayNodes d, Fin (L i) := fun i ↦
        kHat ⟨b.val + (stageOf P i).val, by have := (stageOf P i).isLt; omega⟩ i
      fun t ↦
        (fun i : ↥(relayNodes d) ↦ (C bT).relayX ⟨i.val, i.property⟩ (kPrev ⟨i.val, i.property⟩) t,
         fun i : {i : relayNodes d // i.val ∈ relayNodes d} ↦
           (C bT).relayYhat i.val (kPrev i.val) (kCurr i.val) t,
         yDest bT t) := by rfl

variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
  (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))

/-- Phase-2 consistency predicate testing whether candidate source message `m'` is jointly
`δsrc`-strongly typical with the reconstructed relay-and-destination tuple `cfSrcReconTuple` at
active block `b : Fin B`. -/
def cfSrcConsistent (δsrc : ℝ)
    (kHat : Fin (B + P.numStages - 1) → ∀ i : relayNodes d, Fin (L i))
    (b : Fin B) (m' : Fin M₁) : Prop :=
  (fun t ↦ ((C ⟨b.val, by have := P.numStages_pos; omega⟩).src m' t,
      cfSrcReconTuple hd P hL C yDest kHat b t)) ∈
    @strongTypicalSet _ instDecidableEqProd (sourceMarginalPMF hd Q) n δsrc

/-- Definitional unfolding of `cfSrcConsistent`. -/
lemma cfSrcConsistent_def (δsrc : ℝ)
    (kHat : Fin (B + P.numStages - 1) → ∀ i : relayNodes d, Fin (L i))
    (b : Fin B) (m' : Fin M₁) :
    cfSrcConsistent hd P hL C yDest Q δsrc kHat b m' ↔
      (fun t ↦ ((C ⟨b.val, by have := P.numStages_pos; omega⟩).src m' t,
          cfSrcReconTuple hd P hL C yDest kHat b t)) ∈
        @strongTypicalSet _ instDecidableEqProd (sourceMarginalPMF hd Q) n δsrc := by rfl

/-- **Two-phase forward wave-by-wave layered compress-forward decoder**: Phase 1 runs
`cfDecodeWaves` forward across waves `0, ..., B + P.numStages - 2`, and Phase 2 decodes each
active block message `b : Fin B` by joint strong typicality against the reconstructed relay
inputs, compression codewords, and destination output. -/
def cfLayeredDecoder (hM₁ : 0 < M₁) (δdec δsrc : ℝ) : Fin B → Fin M₁ :=
  let kHat := cfDecodeWaves hd P hL C yDest Q δdec
  fun b ↦
    let _ := Classical.propDecidable
      (∃ m' : Fin M₁, cfSrcConsistent hd P hL C yDest Q δsrc kHat b m')
    if h : ∃ m' : Fin M₁, cfSrcConsistent hd P hL C yDest Q δsrc kHat b m' then
      Classical.choose h
    else ⟨0, hM₁⟩

/-- Definitional unfolding of `cfLayeredDecoder`. -/
lemma cfLayeredDecoder_def (hM₁ : 0 < M₁) (δdec δsrc : ℝ) :
    cfLayeredDecoder hd P hL C yDest Q hM₁ δdec δsrc =
      let kHat := cfDecodeWaves hd P hL C yDest Q δdec
      fun b ↦
        let _ := Classical.propDecidable
          (∃ m' : Fin M₁, cfSrcConsistent hd P hL C yDest Q δsrc kHat b m')
        if h : ∃ m' : Fin M₁, cfSrcConsistent hd P hL C yDest Q δsrc kHat b m' then
          Classical.choose h
        else ⟨0, hM₁⟩ := by rfl

/-- Pointwise evaluation of `cfLayeredDecoder` at an active block `b : Fin B`. -/
theorem cfLayeredDecoder_apply (hM₁ : 0 < M₁) (δdec δsrc : ℝ) (b : Fin B) :
    cfLayeredDecoder hd P hL C yDest Q hM₁ δdec δsrc b =
      let kHat := cfDecodeWaves hd P hL C yDest Q δdec
      let _ := Classical.propDecidable
        (∃ m' : Fin M₁, cfSrcConsistent hd P hL C yDest Q δsrc kHat b m')
      if h : ∃ m' : Fin M₁, cfSrcConsistent hd P hL C yDest Q δsrc kHat b m' then
        Classical.choose h
      else ⟨0, hM₁⟩ := by rfl

end Phase2Defs
end LayeredDecoder

/-! ### 2. Finite-blocklength ensemble error upper bound -/

section EnsembleErrorBound

private lemma sum_sum_sum_comm {α β γ : Type*} [Fintype α] [Fintype β]
    (s : Finset γ) (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c ∈ s, f a b c) = ∑ c ∈ s, ∑ a : α, ∑ b : β, f a b c := by
  trans ∑ a : α, ∑ c ∈ s, ∑ b : β, f a b c
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

section DeterministicErrorCases

variable {d B n M₁ : ℕ} {hd : 3 ≤ d} {X Y Yhat : Fin d → Type*} {L : relayNodes d → ℕ}
  (P : OrderedRelayPartition d) (C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L)
  (hL : ∀ i, 0 < L i) (compress : CFCompressRule X Y Yhat (B + P.numStages) n L)
  (yBlk : Fin (B + P.numStages) → Fin n → ∀ i : Fin d, Y i)

private def trueWaveIdx (w : Fin (B + P.numStages - 1)) (i : relayNodes d) : Fin (L i) :=
  if h : (stageOf P i).val ≤ w.val then
    cfBlockCurrIdx C hL compress yBlk ⟨w.val - (stageOf P i).val, by omega⟩ i
  else ⟨0, hL i⟩

private def extendSubsetIdx (S : Finset (Fin d))
    (kS : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val)) : ∀ i : relayNodes d, Fin (L i) :=
  fun i ↦ if hi : i.val ∈ S then kS ⟨i, hi⟩ else ⟨0, hL i⟩

private lemma stageOf_le_of_mem_prefixParts' {l : ℤ} {i : relayNodes d}
    (hi : i.val ∈ P.prefixParts l) : ((stageOf P i).val : ℤ) ≤ l := by
  rw [OrderedRelayPartition.prefixParts_def, Finset.mem_biUnion] at hi
  rcases hi with ⟨q, hq, hiq⟩
  have hql : q ≤ l := (Finset.mem_Icc.mp hq).2
  have hqe : q = ((stageOf P i).val : ℤ) := (mem_partSet_iff P i q).mp hiq
  omega

private lemma lookup_true_prev_eq (w : Fin (B + P.numStages - 1))
    (kCand : ∀ i : relayNodes d, Fin (L i)) {l : ℤ} (hl0 : 0 ≤ l) (hlw : l ≤ (w.val : ℤ) + 1)
    {i : relayNodes d} (hi : i.val ∈ P.prefixParts l)
    (hkEq : ((stageOf P i).val : ℤ) = l → kCand i = trueWaveIdx P C hL compress yBlk w i) :
    let hw : w.val + 1 < B + P.numStages := by have := P.numStages_pos; omega
    let b : Fin (B + P.numStages) := waveStageBlock w.val hw l hl0 hlw
    cfLookupWaveIdx P hL
      (fun w' : Fin w.val ↦ trueWaveIdx P C hL compress yBlk ⟨w'.val, lt_trans w'.isLt w.isLt⟩)
      kCand ((b.val : ℤ) - 1) i = cfBlockPrevIdx C hL compress yBlk b i := by
  intro hw b; rw [cfLookupWaveIdx_def]
  have hrle : ((stageOf P i).val : ℤ) ≤ l := stageOf_le_of_mem_prefixParts' P hi
  by_cases hb0 : b.val = 0
  · simp only [show (b.val : ℤ) - 1 < 0 by omega, ↓reduceIte]
    have hbEq : b = ⟨0, by omega⟩ := Fin.ext hb0
    rw [hbEq, cfBlockPrevIdx_zero]
  · simp only [show ¬((b.val : ℤ) - 1 < 0) by omega, ↓reduceIte]
    have hbval : b.val = w.val + 1 - l.toNat := waveStageBlock_val ..
    let bPred : ℕ := b.val - 1
    have hb_succ : b = ⟨bPred + 1, by dsimp only [bPred]; omega⟩ :=
      Fin.ext (by dsimp only [bPred]; omega)
    have hprev_eq : cfBlockPrevIdx C hL compress yBlk b i =
        cfBlockCurrIdx C hL compress yBlk ⟨bPred, by dsimp only [bPred]; omega⟩ i :=
      (congrArg (fun b' ↦ cfBlockPrevIdx C hL compress yBlk b' i) hb_succ).trans
        (cfBlockPrevIdx_succ C hL compress yBlk (k := bPred) (hk := by dsimp only [bPred]; omega) i)
    rw [hprev_eq]
    by_cases hlt : ((b.val : ℤ) - 1).toNat + (stageOf P i).val < w.val
    · simp only [hlt, ↓reduceDIte, trueWaveIdx,
        show (stageOf P i).val ≤ ((b.val : ℤ) - 1).toNat + (stageOf P i).val by omega]
      congr 1; exact Fin.ext (by dsimp only [bPred]; omega)
    · simp only [hlt, ↓reduceDIte]
      rw [hkEq (by omega), trueWaveIdx]
      simp only [show (stageOf P i).val ≤ w.val by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only [bPred]; omega)

private lemma lookup_true_curr_eq (w : Fin (B + P.numStages - 1))
    (kCand : ∀ i : relayNodes d, Fin (L i)) {l : ℤ} (hl0 : 0 ≤ l) (hlw : l ≤ (w.val : ℤ) + 1)
    {i : relayNodes d} (hi : i.val ∈ P.prefixParts (l - 1))
    (hkEq : ((stageOf P i).val : ℤ) = l - 1 → kCand i = trueWaveIdx P C hL compress yBlk w i) :
    let hw : w.val + 1 < B + P.numStages := by have := P.numStages_pos; omega
    let b : Fin (B + P.numStages) := waveStageBlock w.val hw l hl0 hlw
    cfLookupWaveIdx P hL
      (fun w' : Fin w.val ↦ trueWaveIdx P C hL compress yBlk ⟨w'.val, lt_trans w'.isLt w.isLt⟩)
      kCand (b.val : ℤ) i = cfBlockCurrIdx C hL compress yBlk b i := by
  intro hw b; rw [cfLookupWaveIdx_def]
  simp only [show ¬((b.val : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
  have hrle : ((stageOf P i).val : ℤ) ≤ l - 1 := stageOf_le_of_mem_prefixParts' P hi
  have hbval : b.val = w.val + 1 - l.toNat := waveStageBlock_val ..
  by_cases hlt : b.val + (stageOf P i).val < w.val
  · simp only [hlt, ↓reduceDIte, trueWaveIdx,
      show (stageOf P i).val ≤ b.val + (stageOf P i).val by omega]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · simp only [hlt, ↓reduceDIte]
    rw [hkEq (by omega), trueWaveIdx]
    simp only [show (stageOf P i).val ≤ w.val by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp only; omega)

private lemma cfWaveCandTuple_true_eq [Unique (X (destNode d hd))] (hM₁ : 0 < M₁)
    (m : Fin B → Fin M₁) (w : Fin (B + P.numStages - 1)) {l : ℤ} (hl0 : 0 ≤ l)
    (hlw : l ≤ (w.val : ℤ) + 1) :
    let hw : w.val + 1 < B + P.numStages := by have := P.numStages_pos; omega
    cfWaveCandTuple hd P hL C (fun b s ↦ yBlk b s (destNode d hd)) hw
      (fun w' : Fin w.val ↦ trueWaveIdx P C hL compress yBlk ⟨w'.val, lt_trans w'.isLt w.isLt⟩)
      (trueWaveIdx P C hL compress yBlk w) l hl0 hlw =
    fun t ↦ stageProj hd P l
      (cfBlockOutcome hd C hL compress hM₁ m yBlk (waveStageBlock w.val hw l hl0 hlw) t) := by
  intro hw; funext t; rw [cfWaveCandTuple_def, stageProj_apply]
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
  · dsimp only; rw [xSubRV_apply, cfBlockOutcome_def]; dsimp only
    rw [cfBlockInput_relay (hi := prefixParts_subset_relay P l i.property),
      lookup_true_prev_eq P C hL compress yBlk w _ hl0 hlw i.property (fun _ ↦ rfl)]
  · dsimp only
    have hsub : P.prefixParts (l - 1) ⊆ P.prefixParts l := by
      rw [OrderedRelayPartition.prefixParts_def, OrderedRelayPartition.prefixParts_def]
      exact Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.Icc_subset_Icc_right (by omega))
    rw [yhatSubRV_apply, cfBlockOutcome_def]; dsimp only
    rw [cfBlockYhat_def,
      lookup_true_prev_eq P C hL compress yBlk w _ hl0 hlw (hsub i.property) (fun _ ↦ rfl),
      lookup_true_curr_eq P C hL compress yBlk w _ hl0 hlw i.property (fun _ ↦ rfl)]
  · dsimp only; rw [yDestRV_apply, cfBlockOutcome_def]

private lemma cfWaveCandTuple_eq_stageSplit_symm (w : Fin (B + P.numStages - 1))
    (kCand : ∀ i : relayNodes d, Fin (L i)) (S : Finset (Fin d))
    (hS : S ⊆ P.prefixParts (w.val : ℤ))
    (hS_eq : ∀ i : relayNodes d, i.val ∉ S → kCand i = trueWaveIdx P C hL compress yBlk w i)
    (k' : ∀ i : relayNodes d, Fin (L i)) (hk' : ∀ i : relayNodes d, i.val ∈ S → k' i = kCand i)
    {l : ℤ} (hl0 : 0 ≤ l) (hlw : l ≤ (w.val : ℤ) + 1) :
    let hw : w.val + 1 < B + P.numStages := by have := P.numStages_pos; omega
    let b : Fin (B + P.numStages) := waveStageBlock w.val hw l hl0 hlw
    cfWaveCandTuple hd P hL C (fun b' s ↦ yBlk b' s (destNode d hd)) hw
      (fun w' : Fin w.val ↦ trueWaveIdx P C hL compress yBlk ⟨w'.val, lt_trans w'.isLt w.isLt⟩)
      kCand l hl0 hlw =
    fun t ↦ (stageSplitEquiv hd P S l).symm
      (cfWaveActiveTuple P S l C hL compress yBlk k' b t,
       cfWaveCondTuple P S l C hL compress yBlk b t) := by
  intro hw b; funext t; rw [cfWaveCandTuple_def]
  have hprefix_sub : P.prefixParts (l - 1) ⊆ P.prefixParts l := by
    rw [OrderedRelayPartition.prefixParts_def, OrderedRelayPartition.prefixParts_def]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Icc_subset_Icc_right (by omega))
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
  · by_cases hiA : i.val ∈ P.activeSet S l
    · rw [stageSplitEquiv_symm_apply_x_active hd P S l _ _ i hiA, cfWaveActiveTuple_def]
      dsimp only
      let r : relayNodes d := ⟨i.val, prefixParts_subset_relay P l i.property⟩
      have hiS : r.val ∈ S := (Finset.mem_inter.mp (P.activeSet_def S l ▸ hiA)).1
      have hstage : l = ((stageOf P r).val : ℤ) :=
        (mem_partSet_iff P r l).mp (Finset.mem_inter.mp (P.activeSet_def S l ▸ hiA)).2
      have hle_w : ((stageOf P r).val : ℤ) ≤ (w.val : ℤ) :=
        stageOf_le_of_mem_prefixParts' P (hS hiS)
      have hbval : b.val = w.val + 1 - l.toNat := waveStageBlock_val ..
      rw [cfLookupWaveIdx_def]
      change (C b).relayX r (if (b.val : ℤ) - 1 < 0 then ⟨0, hL r⟩
        else if h : ((b.val : ℤ) - 1).toNat + (stageOf P r).val < w.val then
          trueWaveIdx P C hL compress yBlk ⟨((b.val : ℤ) - 1).toNat + (stageOf P r).val,
            lt_trans h w.isLt⟩ r
        else kCand r) t = (C b).relayX r (k' r) t
      simp only [show ¬((b.val : ℤ) - 1 < 0) by omega, ↓reduceIte,
        show ¬(((b.val : ℤ) - 1).toNat + (stageOf P r).val < w.val) by omega, ↓reduceDIte,
        hk' r hiS]
    · have hiC : i.val ∈ P.condSet S l := by
        rw [OrderedRelayPartition.condSet_def, Finset.mem_sdiff]; exact ⟨i.property, hiA⟩
      rw [stageSplitEquiv_symm_apply_x_cond hd P S l _ _ i hiC, cfWaveCondTuple_def]
      dsimp only
      let r : relayNodes d := ⟨i.val, prefixParts_subset_relay P l i.property⟩
      exact congrArg (fun k ↦ (C b).relayX r k t)
        (lookup_true_prev_eq P C hL compress yBlk w kCand hl0 hlw i.property fun heq ↦
          hS_eq r fun hiS ↦ hiA (by
            rw [OrderedRelayPartition.activeSet_def, Finset.mem_inter]
            exact ⟨hiS, (mem_partSet_iff P r l).mpr heq.symm⟩))
  · have hprev_eq : cfLookupWaveIdx P hL
        (fun w' : Fin w.val ↦ trueWaveIdx P C hL compress yBlk ⟨w'.val, lt_trans w'.isLt w.isLt⟩)
        kCand ((b.val : ℤ) - 1) i.val = cfBlockPrevIdx C hL compress yBlk b i.val := by
      have hstage_lt : ((stageOf P i.val).val : ℤ) ≤ l - 1 :=
        stageOf_le_of_mem_prefixParts' P i.property
      exact lookup_true_prev_eq P C hL compress yBlk w kCand hl0 hlw (hprefix_sub i.property)
        (fun heq ↦ by omega)
    by_cases hiA : i.val.val ∈ P.activeSet S (l - 1)
    · rw [stageSplitEquiv_symm_apply_yhat_active hd P S l _ _ i hiA, cfWaveActiveTuple_def]
      dsimp only
      have hiS : i.val.val ∈ S := (Finset.mem_inter.mp (P.activeSet_def S (l - 1) ▸ hiA)).1
      have hstage : l - 1 = ((stageOf P i.val).val : ℤ) :=
        (mem_partSet_iff P i.val (l - 1)).mp
          (Finset.mem_inter.mp (P.activeSet_def S (l - 1) ▸ hiA)).2
      have hbval : b.val = w.val + 1 - l.toNat := waveStageBlock_val ..
      rw [hprev_eq, cfLookupWaveIdx_def]
      change (C b).relayYhat i.val (cfBlockPrevIdx C hL compress yBlk b i.val)
        (if (b.val : ℤ) < 0 then ⟨0, hL i.val⟩
          else if h : (b.val : ℤ).toNat + (stageOf P i.val).val < w.val then
            trueWaveIdx P C hL compress yBlk ⟨(b.val : ℤ).toNat + (stageOf P i.val).val,
              lt_trans h w.isLt⟩ i.val
          else kCand i.val) t =
        (C b).relayYhat i.val (cfBlockPrevIdx C hL compress yBlk b i.val) (k' i.val) t
      simp only [show ¬((b.val : ℤ) < 0) by omega, ↓reduceIte,
        show ¬((b.val : ℤ).toNat + (stageOf P i.val).val < w.val) by omega, ↓reduceDIte,
        hk' i.val hiS]
    · have hiC : i.val.val ∈ P.condSet S (l - 1) := by
        rw [OrderedRelayPartition.condSet_def, Finset.mem_sdiff]; exact ⟨i.property, hiA⟩
      rw [stageSplitEquiv_symm_apply_yhat_cond hd P S l _ _ i hiC, cfWaveCondTuple_def]
      dsimp only
      rw [cfBlockYhat_def, hprev_eq,
        lookup_true_curr_eq P C hL compress yBlk w kCand hl0 hlw i.property fun heq ↦
          hS_eq i.val fun hiS ↦ hiA (by
            rw [OrderedRelayPartition.activeSet_def, Finset.mem_inter]
            exact ⟨hiS, (mem_partSet_iff P i.val (l - 1)).mpr heq.symm⟩)]
  · rw [stageSplitEquiv_symm_apply_yDest, cfWaveCondTuple_def]

private lemma cfSrcReconTuple_true_eq (b : Fin B) :
    cfSrcReconTuple hd P hL C (fun b' s ↦ yBlk b' s (destNode d hd))
      (trueWaveIdx P C hL compress yBlk) b =
    cfSrcKnownTuple hd C hL compress yBlk ⟨b.val, by have := P.numStages_pos; omega⟩ := by
  funext t; rw [cfSrcReconTuple_def, cfSrcKnownTuple_def]
  have hprev : ∀ i : relayNodes d,
      (if b.val = 0 then ⟨0, hL i⟩
        else trueWaveIdx P C hL compress yBlk
          ⟨b.val - 1 + (stageOf P i).val, by have := (stageOf P i).isLt; omega⟩ i) =
      cfBlockPrevIdx C hL compress yBlk ⟨b.val, by have := P.numStages_pos; omega⟩ i := fun i ↦ by
    by_cases hb0 : b.val = 0
    · simp only [hb0, ↓reduceIte]; rw [cfBlockPrevIdx_zero]
    · simp only [hb0, ↓reduceIte, trueWaveIdx,
        show (stageOf P i).val ≤ b.val - 1 + (stageOf P i).val by omega, ↓reduceDIte]
      let bPred : ℕ := b.val - 1
      have hbEq : (⟨b.val, by have := P.numStages_pos; omega⟩ : Fin (B + P.numStages)) =
          ⟨bPred + 1, by dsimp only [bPred]; have := P.numStages_pos; omega⟩ :=
        Fin.ext (by dsimp only [bPred]; omega)
      rw [hbEq, cfBlockPrevIdx_succ]; congr 1; exact Fin.ext (by dsimp only [bPred]; omega)
  have hcurr : ∀ i : relayNodes d,
      trueWaveIdx P C hL compress yBlk
        ⟨b.val + (stageOf P i).val, by have := (stageOf P i).isLt; omega⟩ i =
      cfBlockCurrIdx C hL compress yBlk ⟨b.val, by have := P.numStages_pos; omega⟩ i := fun i ↦ by
    simp only [trueWaveIdx,
      show (stageOf P i).val ≤ b.val + (stageOf P i).val by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp only; omega)
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl)
  · dsimp only; rw [hprev ⟨i.val, i.property⟩]
  · dsimp only; rw [cfBlockYhat_def, hprev i.val, hcurr i.val]

private lemma cfLayeredDecoder_error_cases [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    [∀ i, DecidableEq (Yhat i)] [Unique (X (destNode d hd))]
    (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
    (hM₁ : 0 < M₁) (δout δdec : ℝ)
    (hδdec : δdec = (Fintype.card ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val)) : ℝ) * δout)
    (m : Fin B → Fin M₁)
    (herr : cfLayeredDecoder hd P hL C (fun b s ↦ yBlk b s (destNode d hd)) Q hM₁ δdec δdec ≠ m) :
    (∃ b : Fin (B + P.numStages),
      cfBlockOutcome hd C hL compress hM₁ m yBlk b ∉ strongTypicalSet Q n δout) ∨
    (∃ w : Fin (B + P.numStages - 1),
      ∃ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
        ∃ _hS : S ⊆ P.prefixParts (w.val : ℤ),
          ∃ kS : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val),
            (∀ i : relayNodes d, i.val ∈ S →
              cfBlockCurrIdx C hL compress yBlk
                ⟨w.val - (stageOf P i).val, by have := P.numStages_pos; omega⟩ i ≠
                extendSubsetIdx hL S kS i) ∧
            (∀ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w.val : ℤ) + 1)),
              ∀ hl : 0 ≤ l ∧ l ≤ (w.val : ℤ) + 1,
                (fun t ↦ (stageSplitEquiv hd P S l).symm
                  (cfWaveActiveTuple P S l C hL compress yBlk (extendSubsetIdx hL S kS)
                      (waveStageBlock w.val (by have := P.numStages_pos; omega) l hl.1 hl.2) t,
                   cfWaveCondTuple P S l C hL compress yBlk
                      (waveStageBlock w.val (by have := P.numStages_pos; omega) l hl.1 hl.2) t)) ∈
                  strongTypicalSet (stageMarginalPMF hd Q P l) n δdec)) ∨
    (∃ b : Fin B, ∃ m' : Fin M₁, m' ≠ m b ∧
      (fun t ↦ ((C ⟨b.val, by have := P.numStages_pos; omega⟩).src m' t,
          cfSrcKnownTuple hd C hL compress yBlk ⟨b.val, by have := P.numStages_pos; omega⟩ t)) ∈
        @strongTypicalSet _ instDecidableEqProd (sourceMarginalPMF hd Q) n δdec) := by
  let yDest : Fin (B + P.numStages) → Fin n → Y (destNode d hd) :=
    fun b s ↦ yBlk b s (destNode d hd)
  by_cases htyp : ∀ b : Fin (B + P.numStages),
      cfBlockOutcome hd C hL compress hM₁ m yBlk b ∈ strongTypicalSet Q n δout
  · right
    let kHat := cfDecodeWaves hd P hL C yDest Q δdec
    let kTrue := trueWaveIdx P C hL compress yBlk
    by_cases hwave : kHat = kTrue
    · right
      have hsrc_true : ∀ b : Fin B, cfSrcConsistent hd P hL C yDest Q δdec kHat b (m b) :=
        fun b ↦ by
        rw [cfSrcConsistent_def, hwave, cfSrcReconTuple_true_eq, hδdec, sourceMarginalPMF_def]
        have hmap := @strongTypicalSet_map _ _ _ _ instDecidableEqProd Q n δout _
          (htyp ⟨b.val, by have := P.numStages_pos; omega⟩) (sourceProj hd)
        have hfun : (fun t ↦ sourceProj hd
            (cfBlockOutcome hd C hL compress hM₁ m yBlk
              ⟨b.val, by have := P.numStages_pos; omega⟩ t)) =
            fun t ↦ ((C ⟨b.val, by have := P.numStages_pos; omega⟩).src (m b) t,
              cfSrcKnownTuple hd C hL compress yBlk
                ⟨b.val, by have := P.numStages_pos; omega⟩ t) := by
          funext t; rw [sourceProj_apply, cfBlockOutcome_def, cfSrcKnownTuple_def]
          refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
          · dsimp only; rw [cfBlockInput_source]; simp [b.isLt]
          · dsimp only; rw [xSubRV_apply]; dsimp only; rw [cfBlockInput_relay (hi := i.property)]
          · dsimp only; exact yhatSubRV_apply (relayNodes d) _ i
          · dsimp only; exact yDestRV_apply hd _
        rwa [hfun] at hmap
      have ⟨b₀, hb₀⟩ : ∃ b : Fin B,
          cfLayeredDecoder hd P hL C yDest Q hM₁ δdec δdec b ≠ m b := by
        by_contra hall; push Not at hall; exact herr (funext hall)
      refine ⟨b₀, cfLayeredDecoder hd P hL C yDest Q hM₁ δdec δdec b₀, hb₀, ?_⟩
      have hex : ∃ m' : Fin M₁, cfSrcConsistent hd P hL C yDest Q δdec kHat b₀ m' :=
        ⟨m b₀, hsrc_true b₀⟩
      have hcons : cfSrcConsistent hd P hL C yDest Q δdec kHat b₀
          (cfLayeredDecoder hd P hL C yDest Q hM₁ δdec δdec b₀) := by
        rw [cfLayeredDecoder_apply]; dsimp only
        simp only [kHat, hex, ↓reduceDIte]; exact Classical.choose_spec hex
      rwa [cfSrcConsistent_def, hwave, cfSrcReconTuple_true_eq] at hcons
    · left
      have hex_ne : ∃ k : ℕ, ∃ hk : k < B + P.numStages - 1, kHat ⟨k, hk⟩ ≠ kTrue ⟨k, hk⟩ := by
        by_contra hall; push Not at hall; exact hwave (funext fun w ↦ hall w.val w.isLt)
      let _ : DecidablePred (fun k : ℕ ↦ ∃ hk : k < B + P.numStages - 1,
          kHat ⟨k, hk⟩ ≠ kTrue ⟨k, hk⟩) := Classical.decPred _
      let w0 : ℕ := Nat.find hex_ne
      obtain ⟨hw0, hne_w0⟩ := Nat.find_spec hex_ne
      let w : Fin (B + P.numStages - 1) := ⟨w0, hw0⟩
      have hwT : w.val + 1 < B + P.numStages := by have := P.numStages_pos; omega
      have hprev_fun : (fun w' : Fin w.val ↦ kHat ⟨w'.val, lt_trans w'.isLt w.isLt⟩) =
          (fun w' : Fin w.val ↦ kTrue ⟨w'.val, lt_trans w'.isLt w.isLt⟩) := funext fun w' ↦ by
        by_contra hne; exact Nat.find_min hex_ne w'.isLt ⟨lt_trans w'.isLt hw0, hne⟩
      have htrue_cons : cfWaveConsistent hd Q P hL δdec C yDest hwT
          (fun w' : Fin w.val ↦ kTrue ⟨w'.val, lt_trans w'.isLt w.isLt⟩) (kTrue w) := by
        rw [cfWaveConsistent_def]
        refine ⟨fun i hi ↦ by simp [kTrue, trueWaveIdx, show ¬((stageOf P i).val ≤ w.val) by omega],
          fun l _ hl ↦ ?_⟩
        rw [cfWaveCandTuple_true_eq P C hL compress yBlk hM₁ m w hl.1 hl.2, hδdec,
          stageMarginalPMF_def]
        exact strongTypicalSet_map (htyp (waveStageBlock w.val hwT l hl.1 hl.2)) (stageProj hd P l)
      have hkHat_cons : cfWaveConsistent hd Q P hL δdec C yDest hwT
          (fun w' : Fin w.val ↦ kTrue ⟨w'.val, lt_trans w'.isLt w.isLt⟩) (kHat w) := by
        have hstep : kHat w = cfDecodeWaveStep hd Q P hL δdec C yDest hwT
            (fun w' : Fin w.val ↦ kTrue ⟨w'.val, lt_trans w'.isLt w.isLt⟩) := by
          dsimp only [kHat]; rw [cfDecodeWaves_apply, ← hprev_fun]
        rw [hstep, cfDecodeWaveStep_def]; dsimp only
        have hex : ∃ kCand, cfWaveConsistent hd Q P hL δdec C yDest hwT
            (fun w' : Fin w.val ↦ kTrue ⟨w'.val, lt_trans w'.isLt w.isLt⟩) kCand :=
          ⟨kTrue w, htrue_cons⟩
        simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
      let _ : DecidablePred (fun r : Fin d ↦ ∃ hr : r ∈ relayNodes d,
          kHat w ⟨r, hr⟩ ≠ kTrue w ⟨r, hr⟩) := Classical.decPred _
      let S : Finset (Fin d) :=
        (relayNodes d).filter fun r ↦ ∃ hr : r ∈ relayNodes d, kHat w ⟨r, hr⟩ ≠ kTrue w ⟨r, hr⟩
      have hS_ne : S.Nonempty := by
        have ⟨i₀, hi₀⟩ : ∃ i : relayNodes d, kHat w i ≠ kTrue w i := by
          by_contra hall; push Not at hall; exact hne_w0 (funext hall)
        exact ⟨i₀.val, Finset.mem_filter.mpr ⟨i₀.property, i₀.property, hi₀⟩⟩
      have hS_mem : S ∈ (relayNodes d).powerset.filter Finset.Nonempty :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hS_ne⟩
      have hS_pref : S ⊆ P.prefixParts (w.val : ℤ) := fun r hr ↦ by
        obtain ⟨hr_rel, _, hne_r⟩ := Finset.mem_filter.mp hr
        let i : relayNodes d := ⟨r, hr_rel⟩
        have hle_w : (stageOf P i).val ≤ w.val := by
          by_contra hgt
          have h1 : kHat w i = ⟨0, hL i⟩ :=
            (cfWaveConsistent_def .. |>.mp hkHat_cons).1 i (by omega)
          have h2 : kTrue w i = ⟨0, hL i⟩ := by simp [kTrue, trueWaveIdx, hgt]
          exact hne_r (h1.trans h2.symm)
        rw [OrderedRelayPartition.prefixParts_def, Finset.mem_biUnion]
        exact ⟨((stageOf P i).val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          (mem_partSet_iff P i _).mpr rfl⟩
      let kS : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val) := fun i ↦ kHat w i.val
      refine ⟨w, S, hS_mem, hS_pref, kS, fun i hiS ↦ ?_, fun l hlI hl ↦ ?_⟩
      · have hne_i : kHat w i ≠ kTrue w i := (Finset.mem_filter.mp hiS).2.2
        have hle_w : (stageOf P i).val ≤ w.val := by
          have := stageOf_le_of_mem_prefixParts' P (hS_pref hiS); omega
        have htrue_i : kTrue w i = cfBlockCurrIdx C hL compress yBlk
            ⟨w.val - (stageOf P i).val, by have := P.numStages_pos; omega⟩ i := by
          simp only [kTrue, trueWaveIdx, hle_w, ↓reduceDIte]
        simp only [extendSubsetIdx, hiS, ↓reduceDIte, kS]; rw [← htrue_i]; exact hne_i.symm
      · have htyp_l := (cfWaveConsistent_def .. |>.mp hkHat_cons).2 l hlI hl
        rwa [cfWaveCandTuple_eq_stageSplit_symm P C hL compress yBlk w (kHat w) S hS_pref
          (fun i hi ↦ by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨i.property, i.property, hne⟩))
          (extendSubsetIdx hL S kS)
          (fun i hiS ↦ by simp only [extendSubsetIdx, hiS, ↓reduceDIte, kS])
          hl.1 hl.2] at htyp_l
  · left; push Not at htyp; exact htyp

end DeterministicErrorCases

section FiniteBlocklengthBound

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
  [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

private lemma cfEnsemble_fixedMsg_error_le {B n M₁ : ℕ} {L : relayNodes d → ℕ}
    (P : OrderedRelayPartition d) (hn : 1 ≤ n) (hM₁ : 0 < M₁) (hL2 : ∀ i, 2 ≤ L i)
    (δcov : ℝ) {δout δdec : ℝ} (hδout : 0 ≤ δout)
    (hδdec : δdec = (Fintype.card ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val)) : ℝ) * δout) (m : Fin B → Fin M₁) :
    (∑ C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L,
      ∑ yBlk : Fin (B + P.numStages) → Fin n → ∀ i : Fin d, Y i,
        if cfLayeredDecoder hd P (fun i ↦ by have := hL2 i; omega) C
            (fun b s ↦ yBlk b s (destNode d hd)) (cfJointPMF hd pX1 pX pYhat W)
            hM₁ δdec δdec ≠ m then
          (cfMultiBlockPMF hd pX1 pX pYhat W (B + P.numStages) n M₁ L C).toReal *
            (cfBlockTrajectoryPMF hd W C (fun i ↦ by have := hL2 i; omega)
              (cfRealCompressRule hd pX1 pX pYhat W (fun i ↦ by have := hL2 i; omega) δcov)
              hM₁ m yBlk).toReal
        else 0) ≤
      ((B + P.numStages : ℕ) : ℝ) *
        cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) (L := L)
          (fun i ↦ by have := hL2 i; omega) δcov δout +
      ((B + P.numStages - 1 : ℕ) : ℝ) *
        ∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
          (∏ i : {i : relayNodes d // i.val ∈ S}, (L i.val : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound (cfJointPMF hd pX1 pX pYhat W) P S -
              orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)) +
      (B : ℝ) * (M₁ : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * (condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
            (fun ω ↦ ω.1 (sourceNode d hd))
            (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
            (xSubRV (relayNodes d)) -
          sourcePackingConst hd pX1 pX pYhat W * δdec)) := by
  let Q := cfJointPMF hd pX1 pX pYhat W
  let hL : ∀ i, 0 < L i := fun i ↦ by have := hL2 i; omega
  let real := cfRealCompressRule hd pX1 pX pYhat W (T := B + P.numStages) (n := n) hL δcov
  let _ : DecidablePred (· ∈ strongTypicalSet Q n δout) := Classical.decPred _
  let _ : ∀ l : ℤ, DecidablePred (· ∈ strongTypicalSet (stageMarginalPMF hd Q P l) n δdec) :=
    fun _ ↦ Classical.decPred _
  let _ : DecidablePred (· ∈ @strongTypicalSet _ instDecidableEqProd
      (sourceMarginalPMF hd Q) n δdec) := Classical.decPred _
  have hδdec_nn : 0 ≤ δdec := hδdec ▸ mul_nonneg (Nat.cast_nonneg _) hδout
  let pC (C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L) : ℝ :=
    (cfMultiBlockPMF hd pX1 pX pYhat W (B + P.numStages) n M₁ L C).toReal
  let pY (C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L)
      (yBlk : Fin (B + P.numStages) → Fin n → ∀ i : Fin d, Y i) : ℝ :=
    (cfBlockTrajectoryPMF hd W C hL real hM₁ m yBlk).toReal
  let Fstage (S : Finset (Fin d)) (l : ℤ)
      (u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val))
      (v : Fin n → (∀ i : ↥(P.condSet S l), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ P.condSet S (l - 1)}, Yhat i.val.val) ×
        Y (destNode d hd)) : ℝ :=
    if (fun t ↦ (stageSplitEquiv hd P S l).symm (u t, v t)) ∈
        strongTypicalSet (stageMarginalPMF hd Q P l) n δdec then 1 else 0
  let Gsrc (x₀ : Fin n → X (sourceNode d hd))
      (v : Fin n → (∀ i : ↥(relayNodes d), X i.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) ×
        Y (destNode d hd)) : ℝ :=
    if (fun t ↦ (x₀ t, v t)) ∈ @strongTypicalSet _ instDecidableEqProd
        (sourceMarginalPMF hd Q) n δdec then 1 else 0
  let wTerm (C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L)
      (yBlk : Fin (B + P.numStages) → Fin n → ∀ i : Fin d, Y i)
      (w : Fin (B + P.numStages - 1)) (S : Finset (Fin d))
      (kS : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val)) : ℝ :=
    if ∀ i : relayNodes d, i.val ∈ S →
        cfBlockCurrIdx C hL real yBlk
          ⟨w.val - (stageOf P i).val, by have := P.numStages_pos; omega⟩ i ≠
          extendSubsetIdx hL S kS i then
      pC C * pY C yBlk *
        ∏ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w.val : ℤ) + 1)),
          if hl : 0 ≤ l ∧ l ≤ (w.val : ℤ) + 1 then
            Fstage S l
              (cfWaveActiveTuple P S l C hL real yBlk (extendSubsetIdx hL S kS)
                (waveStageBlock w.val (by have := P.numStages_pos; omega) l hl.1 hl.2))
              (cfWaveCondTuple P S l C hL real yBlk
                (waveStageBlock w.val (by have := P.numStages_pos; omega) l hl.1 hl.2))
          else 1
    else 0
  let sTerm (C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L)
      (yBlk : Fin (B + P.numStages) → Fin n → ∀ i : Fin d, Y i) (b : Fin B) (m' : Fin M₁) : ℝ :=
    if m' ≠ m b then
      pC C * pY C yBlk *
        Gsrc ((C ⟨b.val, by have := P.numStages_pos; omega⟩).src m')
          (cfSrcKnownTuple hd C hL real yBlk ⟨b.val, by have := P.numStages_pos; omega⟩)
    else 0
  let termA C yBlk : ℝ :=
    ∑ b : Fin (B + P.numStages),
      if cfBlockOutcome hd C hL real hM₁ m yBlk b ∉ strongTypicalSet Q n δout then
        pC C * pY C yBlk else 0
  let termB C yBlk : ℝ :=
    ∑ w : Fin (B + P.numStages - 1),
      ∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
        if S ⊆ P.prefixParts (w.val : ℤ) then
          ∑ kS : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val), wTerm C yBlk w S kS
        else 0
  let termC C yBlk : ℝ := ∑ b : Fin B, ∑ m' : Fin M₁, sTerm C yBlk b m'
  have hwTerm_nn : ∀ C yBlk w S kS, 0 ≤ wTerm C yBlk w S kS := fun C yBlk w S kS ↦ by
    dsimp only [wTerm]; split_ifs
    · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Finset.prod_nonneg fun _ _ ↦ by
          split_ifs <;> [dsimp only [Fstage]; exact zero_le_one]; split_ifs <;> norm_num)
    · exact le_rfl
  have hsTerm_nn : ∀ C yBlk b m', 0 ≤ sTerm C yBlk b m' := fun C yBlk b m' ↦ by
    dsimp only [sTerm]; split_ifs
    · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (by dsimp only [Gsrc]; split_ifs <;> norm_num)
    · exact le_rfl
  have hpoint : ∀ C yBlk,
      (if cfLayeredDecoder hd P hL C (fun b s ↦ yBlk b s (destNode d hd)) Q hM₁ δdec δdec ≠ m then
        pC C * pY C yBlk else 0) ≤ termA C yBlk + termB C yBlk + termC C yBlk := fun C yBlk ↦ by
    have hw_nn : 0 ≤ pC C * pY C yBlk := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hA_nn : 0 ≤ termA C yBlk := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
    have hB_nn : 0 ≤ termB C yBlk := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ hwTerm_nn ..; exact le_rfl]
    have hC_nn : 0 ≤ termC C yBlk :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hsTerm_nn ..
    split_ifs with herr
    · rcases cfLayeredDecoder_error_cases P C hL real yBlk Q hM₁ δout δdec hδdec m herr with
        ⟨b, hb⟩ | ⟨w, S, hSmem, hSpref, kS, hne, htyp⟩ | ⟨b, m', hm', htyp⟩
      · have hleA : pC C * pY C yBlk ≤ termA C yBlk := by
          refine le_trans ?_ (Finset.single_le_sum (s := Finset.univ)
            (f := fun b' ↦ if cfBlockOutcome hd C hL real hM₁ m yBlk b' ∉
              strongTypicalSet Q n δout then pC C * pY C yBlk else 0)
            (fun _ _ ↦ by split_ifs <;> linarith) (Finset.mem_univ b))
          split_ifs
          exact le_rfl
        linarith
      · have hprod1 : (∏ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w.val : ℤ) + 1)),
            if hl : 0 ≤ l ∧ l ≤ (w.val : ℤ) + 1 then
              Fstage S l
                (cfWaveActiveTuple P S l C hL real yBlk (extendSubsetIdx hL S kS)
                  (waveStageBlock w.val (by have := P.numStages_pos; omega) l hl.1 hl.2))
                (cfWaveCondTuple P S l C hL real yBlk
                  (waveStageBlock w.val (by have := P.numStages_pos; omega) l hl.1 hl.2))
            else 1) = 1 := Finset.prod_eq_one fun l hlI ↦ by
          split_ifs with hl
          · dsimp only [Fstage]
            split_ifs with hmem
            · rfl
            · exact absurd (htyp l hlI hl) hmem
          · rfl
        have h1 : pC C * pY C yBlk ≤
            ∑ kS' : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val), wTerm C yBlk w S kS' := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun kS' ↦ wTerm C yBlk w S kS')
            (fun _ _ ↦ hwTerm_nn ..) (Finset.mem_univ kS))
          dsimp only [wTerm]
          split_ifs with hne'
          · rw [hprod1, mul_one]
          · exact absurd hne hne'
        have h2 : (∑ kS', wTerm C yBlk w S kS') ≤
            ∑ S' ∈ (relayNodes d).powerset.filter Finset.Nonempty,
              if S' ⊆ P.prefixParts (w.val : ℤ) then ∑ kS', wTerm C yBlk w S' kS' else 0 := by
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun S' ↦ if S' ⊆ P.prefixParts (w.val : ℤ) then
              ∑ kS', wTerm C yBlk w S' kS' else 0)
            (fun _ _ ↦ by
              split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ hwTerm_nn ..; exact le_rfl])
            hSmem)
          simp only [hSpref, ↓reduceIte, le_refl]
        have hleB : pC C * pY C yBlk ≤ termB C yBlk :=
          h1.trans (h2.trans (Finset.single_le_sum (s := Finset.univ)
            (f := fun w' ↦ ∑ S' ∈ (relayNodes d).powerset.filter Finset.Nonempty,
              if S' ⊆ P.prefixParts (w'.val : ℤ) then ∑ kS', wTerm C yBlk w' S' kS' else 0)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
              split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ hwTerm_nn ..; exact le_rfl])
            (Finset.mem_univ w)))
        linarith
      · have h1 : pC C * pY C yBlk ≤ ∑ m'' : Fin M₁, sTerm C yBlk b m'' := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun m'' ↦ sTerm C yBlk b m'')
            (fun _ _ ↦ hsTerm_nn ..) (Finset.mem_univ m'))
          dsimp only [sTerm, Gsrc]
          split_ifs
          · rw [mul_one]
        have hleC : pC C * pY C yBlk ≤ termC C yBlk :=
          h1.trans (Finset.single_le_sum (f := fun b' ↦ ∑ m'', sTerm C yBlk b' m'')
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hsTerm_nn ..) (Finset.mem_univ b))
        linarith
    · linarith
  have hsumA : (∑ C, ∑ yBlk, termA C yBlk) =
      ((B + P.numStages : ℕ) : ℝ) *
        cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) hL δcov δout := by
    rw [show (∑ C, ∑ yBlk, termA C yBlk) = ∑ b : Fin (B + P.numStages),
        ∑ C, ∑ yBlk, if cfBlockOutcome hd C hL real hM₁ m yBlk b ∉ strongTypicalSet Q n δout then
          pC C * pY C yBlk else 0 from sum_sum_sum_comm Finset.univ _]
    dsimp only [Q, pC, pY, real]
    simp_rw [cfEnsemble_block_notTypical_eq_singleBlock hd pX1 pX pYhat W hL hM₁ m _ δcov δout]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumB : (∑ C, ∑ yBlk, termB C yBlk) ≤
      ((B + P.numStages - 1 : ℕ) : ℝ) *
        ∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
          (∏ i : {i : relayNodes d // i.val ∈ S}, (L i.val : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
              orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)) := by
    have hswap : (∑ C, ∑ yBlk, termB C yBlk) =
        ∑ w : Fin (B + P.numStages - 1),
          ∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
            if S ⊆ P.prefixParts (w.val : ℤ) then
              ∑ kS : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val),
                ∑ C, ∑ yBlk, wTerm C yBlk w S kS
            else 0 := by
      rw [sum_sum_sum_comm Finset.univ]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [sum_sum_sum_comm ((relayNodes d).powerset.filter Finset.Nonempty)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs
      · exact sum_sum_sum_comm Finset.univ (fun C yBlk kS ↦ wTerm C yBlk w S kS)
      · simp only [Finset.sum_const_zero]
    rw [hswap]
    have hcard_w : ((B + P.numStages - 1 : ℕ) : ℝ) *
        (∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
          (∏ i : {i : relayNodes d // i.val ∈ S}, (L i.val : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
              orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec))) =
        ∑ _w : Fin (B + P.numStages - 1),
          ∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
            (∏ i : {i : relayNodes d // i.val ∈ S}, (L i.val : ℝ)) *
              (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
                orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcard_w]
    refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun S _ ↦ ?_
    split_ifs with hSpref
    · have hkS_le : ∀ kS : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val),
          (∑ C, ∑ yBlk, wTerm C yBlk w S kS) ≤
          (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
            orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)) := fun kS ↦ by
        refine cfEnsemble_wave_leaveOneOut_le hd pX1 pX pYhat W P w.val
          (by have := P.numStages_pos; omega) S hSpref hL2 (extendSubsetIdx hL S kS)
          hM₁ m δcov (Fstage S) (fun _ _ _ ↦ by dsimp only [Fstage]; split_ifs <;> norm_num) ?_
        intro v
        have hrew : (∏ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w.val : ℤ) + 1)),
            ∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
                (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
              (∏ i : ↥(P.activeSet S l),
                  (PMF.pi (fun _ : Fin n ↦ pX ⟨i.val, activeSet_subset_relay P S l i.property⟩)
                    (fun t ↦ (u t).1 i)).toReal) *
                (∏ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)},
                  (dmcExtend n (cfYhatGivenX hd pX1 pX pYhat W i.val)
                    (fun t ↦ (v l t).1 ⟨i.val.val, activeSet_pred_subset_condSet P S l i.property⟩)
                    (fun t ↦ (u t).2 i)).toReal) *
                Fstage S l u (v l)) =
            ∏ l ∈ Finset.Icc (0 : ℤ) (min (P.numStages : ℤ) ((w.val : ℤ) + 1)),
              ∑ u : Fin n → (∀ i : ↥(P.activeSet S l), X i.val) ×
                  (∀ i : {i : relayNodes d // i.val ∈ P.activeSet S (l - 1)}, Yhat i.val.val),
                if (fun t ↦ (stageSplitEquiv hd P S l).symm (u t, v l t)) ∈
                    strongTypicalSet (stageMarginalPMF hd Q P l) n δdec then
                  (dmcExtend n (stageWrongChannel hd pX1 pX pYhat W P S l) (v l) u).toReal
                else 0 := by
          refine Finset.prod_congr rfl fun l _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          rw [dmcExtend_stageWrongChannel_apply, ENNReal.toReal_mul, ENNReal.toReal_prod,
            ENNReal.toReal_prod]
          dsimp only [Fstage]; split_ifs <;> ring
        rw [hrew]
        exact orderedPartitionWrongWavePacking_le hd pX1 pX pYhat W P w.val hSpref hn hδdec_nn v
      calc (∑ kS : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val), ∑ C, ∑ yBlk,
        wTerm C yBlk w S kS)
          ≤ ∑ _kS : ∀ i : {i : relayNodes d // i.val ∈ S}, Fin (L i.val),
              (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
                orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)) :=
            Finset.sum_le_sum fun kS _ ↦ hkS_le kS
        _ = (∏ i : {i : relayNodes d // i.val ∈ S}, (L i.val : ℝ)) *
              (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
                orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod]
            simp only [Fintype.card_fin]
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (Real.rpow_pos_of_pos two_pos _).le
  have hsumC : (∑ C, ∑ yBlk, termC C yBlk) ≤
      (B : ℝ) * (M₁ : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * (condMutualInfoRVBits Q
            (fun ω ↦ ω.1 (sourceNode d hd))
            (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
            (xSubRV (relayNodes d)) -
          sourcePackingConst hd pX1 pX pYhat W * δdec)) := by
    have hswap : (∑ C, ∑ yBlk, termC C yBlk) =
        ∑ b : Fin B, ∑ m' : Fin M₁, ∑ C, ∑ yBlk, sTerm C yBlk b m' := by
      rw [sum_sum_sum_comm Finset.univ]
      exact Finset.sum_congr rfl fun b _ ↦
        sum_sum_sum_comm Finset.univ (fun C yBlk m' ↦ sTerm C yBlk b m')
    rw [hswap]
    have hcard_bm : (B : ℝ) * (M₁ : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * (condMutualInfoRVBits Q
            (fun ω ↦ ω.1 (sourceNode d hd))
            (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
            (xSubRV (relayNodes d)) -
          sourcePackingConst hd pX1 pX pYhat W * δdec)) =
        ∑ _b : Fin B, ∑ _m' : Fin M₁,
          (2 : ℝ) ^ (-(n : ℝ) * (condMutualInfoRVBits Q
              (fun ω ↦ ω.1 (sourceNode d hd))
              (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
              (xSubRV (relayNodes d)) -
            sourcePackingConst hd pX1 pX pYhat W * δdec)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    rw [hcard_bm]
    refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun m' _ ↦ ?_
    by_cases hm' : m' ≠ m b
    · have hsEq : (∑ C, ∑ yBlk, sTerm C yBlk b m') =
          ∑ C, ∑ yBlk, pC C * pY C yBlk *
            Gsrc ((C ⟨b.val, by have := P.numStages_pos; omega⟩).src m')
              (cfSrcKnownTuple hd C hL real yBlk ⟨b.val, by have := P.numStages_pos; omega⟩) :=
        Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun yBlk _ ↦ by
          dsimp only [sTerm]; split_ifs; rfl
      rw [hsEq]
      refine cfEnsemble_wrongSource_le hd pX1 pX pYhat W hL real hM₁ m b
        (by have := P.numStages_pos; omega) m' hm' Gsrc fun v ↦ ?_
      have hrew : (∑ x₀ : Fin n → X (sourceNode d hd),
          (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal * Gsrc x₀ v) =
          ∑ x₀ : Fin n → X (sourceNode d hd),
            if (fun t ↦ (x₀ t, v t)) ∈ @strongTypicalSet _ instDecidableEqProd
                (sourceMarginalPMF hd Q) n δdec then
              (PMF.pi (fun _ : Fin n ↦ pX1) x₀).toReal else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Gsrc]; split_ifs <;> ring
      rw [hrew]; exact sourceWrongMsgPacking_le hd pX1 pX pYhat W hn v
    · have hs0 : (∑ C, ∑ yBlk, sTerm C yBlk b m') = 0 :=
        Finset.sum_eq_zero fun C _ ↦ Finset.sum_eq_zero fun yBlk _ ↦ by
          dsimp only [sTerm]; split_ifs; rfl
      rw [hs0]; exact (Real.rpow_pos_of_pos two_pos _).le
  have hle3 : (∑ C, ∑ yBlk, if cfLayeredDecoder hd P hL C (fun b s ↦ yBlk b s (destNode d hd))
          Q hM₁ δdec δdec ≠ m then pC C * pY C yBlk else 0) ≤
      (∑ C, ∑ yBlk, termA C yBlk) + (∑ C, ∑ yBlk, termB C yBlk) +
        (∑ C, ∑ yBlk, termC C yBlk) := by
    calc (∑ C, ∑ yBlk, if cfLayeredDecoder hd P hL C (fun b s ↦ yBlk b s (destNode d hd))
            Q hM₁ δdec δdec ≠ m then pC C * pY C yBlk else 0)
        ≤ ∑ C, ∑ yBlk, (termA C yBlk + termB C yBlk + termC C yBlk) :=
          Finset.sum_le_sum fun C _ ↦ Finset.sum_le_sum fun yBlk _ ↦ hpoint C yBlk
      _ = (∑ C, ∑ yBlk, termA C yBlk) + (∑ C, ∑ yBlk, termB C yBlk) +
            (∑ C, ∑ yBlk, termC C yBlk) := by simp_rw [Finset.sum_add_distrib]
  exact hle3.trans (add_le_add (add_le_add hsumA.le hsumB) hsumC)

/-- **Finite-blocklength ensemble average decoding error upper bound** for the forward wave-by-wave
layered compress-forward decoder `cfLayeredDecoder` paired with `cfRealCompressRule`. -/
theorem cfEnsemble_layeredDecoder_avgError_le {B n M₁ N : ℕ} {L : relayNodes d → ℕ}
    (P : OrderedRelayPartition d) (hn : 1 ≤ n) (hM₁ : 0 < M₁) (hL2 : ∀ i, 2 ≤ L i)
    (hN : (B + P.numStages) * n ≤ N) (δcov : ℝ) {δout δdec : ℝ} (hδout : 0 ≤ δout)
    (hδdec : δdec = (Fintype.card ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val)) : ℝ) * δout) :
    (∑ C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L,
      (cfMultiBlockPMF hd pX1 pX pYhat W (B + P.numStages) n M₁ L C).toReal *
        relayAvgBlockError hd W
          (cfMultiBlockRelayCode hd C (by have := P.numStages_pos; omega) (by omega) hM₁
            (fun i ↦ by have := hL2 i; omega) hN
            (cfRealCompressRule hd pX1 pX pYhat W (fun i ↦ by have := hL2 i; omega) δcov)
            (fun yDest ↦ cfLayeredDecoder hd P (fun i ↦ by have := hL2 i; omega) C yDest
              (cfJointPMF hd pX1 pX pYhat W) hM₁ δdec δdec))) ≤
      ((B + P.numStages : ℕ) : ℝ) *
        cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) (L := L)
          (fun i ↦ by have := hL2 i; omega) δcov δout +
      ((B + P.numStages - 1 : ℕ) : ℝ) *
        ∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
          (∏ i : {i : relayNodes d // i.val ∈ S}, (L i.val : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound (cfJointPMF hd pX1 pX pYhat W) P S -
              orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)) +
      (B : ℝ) * (M₁ : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * (condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
            (fun ω ↦ ω.1 (sourceNode d hd))
            (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
            (xSubRV (relayNodes d)) -
          sourcePackingConst hd pX1 pX pYhat W * δdec)) := by
  let Q := cfJointPMF hd pX1 pX pYhat W
  let hL : ∀ i, 0 < L i := fun i ↦ by have := hL2 i; omega
  let real := cfRealCompressRule hd pX1 pX pYhat W (T := B + P.numStages) (n := n) hL δcov
  set RHS : ℝ :=
    ((B + P.numStages : ℕ) : ℝ) *
      cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) hL δcov δout +
    ((B + P.numStages - 1 : ℕ) : ℝ) *
      ∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
        (∏ i : {i : relayNodes d // i.val ∈ S}, (L i.val : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
            orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)) +
    (B : ℝ) * (M₁ : ℝ) *
      (2 : ℝ) ^ (-(n : ℝ) * (condMutualInfoRVBits Q
          (fun ω ↦ ω.1 (sourceNode d hd))
          (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
          (xSubRV (relayNodes d)) -
        sourcePackingConst hd pX1 pX pYhat W * δdec))
  have hMpos : (0 : ℝ) < ((M₁ ^ B : ℕ) : ℝ) := by exact_mod_cast pow_pos hM₁ B
  have hrew : (∑ C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L,
      (cfMultiBlockPMF hd pX1 pX pYhat W (B + P.numStages) n M₁ L C).toReal *
        relayAvgBlockError hd W
          (cfMultiBlockRelayCode hd C (by have := P.numStages_pos; omega) (by omega) hM₁ hL hN
            real (fun yDest ↦ cfLayeredDecoder hd P hL C yDest Q hM₁ δdec δdec))) =
      (∑ m : Fin B → Fin M₁,
        ∑ C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L,
          ∑ yBlk : Fin (B + P.numStages) → Fin n → ∀ i : Fin d, Y i,
            if cfLayeredDecoder hd P hL C (fun b s ↦ yBlk b s (destNode d hd)) Q
                hM₁ δdec δdec ≠ m then
              (cfMultiBlockPMF hd pX1 pX pYhat W (B + P.numStages) n M₁ L C).toReal *
                (cfBlockTrajectoryPMF hd W C hL real hM₁ m yBlk).toReal
            else 0) / ((M₁ ^ B : ℕ) : ℝ) := by
    simp_rw [relayAvgBlockError_cfMultiBlockRelayCode, ← mul_div_assoc, ← Finset.sum_div]
    congr 1
    trans ∑ C : CFMultiBlockCodebook hd X Yhat (B + P.numStages) n M₁ L,
        ∑ m : Fin B → Fin M₁,
          ∑ yBlk : Fin (B + P.numStages) → Fin n → ∀ i : Fin d, Y i,
            if cfLayeredDecoder hd P hL C (fun b s ↦ yBlk b s (destNode d hd)) Q
                hM₁ δdec δdec ≠ m then
              (cfMultiBlockPMF hd pX1 pX pYhat W (B + P.numStages) n M₁ L C).toReal *
                (cfBlockTrajectoryPMF hd W C hL real hM₁ m yBlk).toReal
            else 0
    · refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · exact Finset.sum_comm
  rw [hrew]; refine (div_le_iff₀ hMpos).mpr ?_
  calc (∑ m : Fin B → Fin M₁, _)
      ≤ ∑ _m : Fin B → Fin M₁, RHS :=
        Finset.sum_le_sum fun m _ ↦ by
          dsimp only [Q, hL, real, RHS]
          exact cfEnsemble_fixedMsg_error_le hd pX1 pX pYhat W P hn hM₁ hL2 δcov hδout hδdec m
    _ = RHS * ((M₁ ^ B : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_comm]

end FiniteBlocklengthBound
end EnsembleErrorBound

/-! ### 3. Unconditional Yassaee--Aref ordered-partition compress-forward achievability -/

section Achievability

private lemma rate_le_logb_div_of_pow {R : ℝ} {N K : ℕ} (hN : 1 ≤ N)
    (hpow : (2 : ℝ) ^ ((N : ℝ) * R) ≤ (K : ℝ)) : R ≤ Real.logb 2 (K : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos two_pos _) hpow
  rw [Real.log_rpow two_pos] at hlog
  refine (le_div_iff₀ hNpos).mpr ?_
  rw [Real.logb, le_div_iff₀ hlog2]; linarith

private lemma tendsto_nat_div_const_atTop {T : ℕ} (hT : 0 < T) :
    Filter.Tendsto (fun N : ℕ ↦ N / T) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  exact fun k ↦ ⟨k * T, fun N hN ↦ (Nat.le_div_iff_mul_le hT).mpr hN⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_subtype_eq_rateSum {d : ℕ} (Rhat : relayNodes d → ℝ) (S : Finset (Fin d)) :
    (∑ i : {i : relayNodes d // i.val ∈ S}, Rhat i.val) = rateSum Rhat S := by
  classical
  rw [rateSum_def, ← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ i.val)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma relayAvgBlockError_cast {d N M₁ M₂ : ℕ} (hd : 3 ≤ d) {X Y : Fin d → Type*}
    [∀ i, Fintype (Y i)] [Unique (X (destNode d hd))]
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (hM : M₁ = M₂) (C : RelayNetworkBlockCode hd X Y N M₁) :
    relayAvgBlockError hd W (hM ▸ C) = relayAvgBlockError hd W C := by
  subst hM; rfl

private lemma tendsto_rpow_gap_zero {c a b γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) (hgap : γ ≤ b - a) :
    Filter.Tendsto (fun n : ℕ ↦ c * (2 : ℝ) ^ ((n : ℝ) * a) * (2 : ℝ) ^ (-(n : ℝ) * b))
      Filter.atTop (nhds 0) := by
  let r : ℝ := (2 : ℝ) ^ (-γ)
  have hdom : Filter.Tendsto (fun n : ℕ ↦ c * r ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_pos_of_pos two_pos _).le
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ))).const_mul c
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      mul_nonneg (mul_nonneg hc (Real.rpow_pos_of_pos two_pos _).le)
        (Real.rpow_pos_of_pos two_pos _).le)
    (Filter.Eventually.of_forall fun n ↦ ?_) hdom
  calc c * (2 : ℝ) ^ ((n : ℝ) * a) * (2 : ℝ) ^ (-(n : ℝ) * b)
      = c * (2 : ℝ) ^ ((n : ℝ) * a + -(n : ℝ) * b) := by rw [mul_assoc, ← Real.rpow_add two_pos]
    _ ≤ c * (2 : ℝ) ^ ((n : ℝ) * (-γ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by nlinarith [Nat.cast_nonneg (α := ℝ) n])) hc
    _ = c * r ^ n := by
        congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; ring_nf

private lemma tendsto_cf_errBound_zero {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Yhat i)]
    [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (P : OrderedRelayPartition d) (Rhat : relayNodes d → ℝ)
    (hcov : ∀ i : relayNodes d, relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i)
    (B : ℕ) (R₀ : ℝ) (hR₀_pos : 0 < R₀)
    {δcov δout δdec γ_wave γ_src : ℝ} (hγw : 0 < γ_wave) (hγs : 0 < γ_src)
    (hδ_wave : ∀ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
      γ_wave ≤ orderedPartitionRateBound (cfJointPMF hd pX1 pX pYhat W) P S -
        orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec - rateSum Rhat S)
    (hδ_src : γ_src ≤ condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (fun ω ↦ ω.1 (sourceNode d hd))
        (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
        (xSubRV (relayNodes d)) -
      sourcePackingConst hd pX1 pX pYhat W * δdec - R₀)
    (L : ℕ → relayNodes d → ℕ) (hL_pos : ∀ n i, 0 < L n i)
    (hL_eq : ∀ n i, L n i = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * Rhat i)))
    (M₁ : ℕ → ℕ) (hM₁_eq : ∀ n, M₁ n = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₀)))
    (htend_cov : Filter.Tendsto
      (fun n ↦ cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) (hL_pos n) δcov δout)
      Filter.atTop (nhds 0)) :
    let Q := cfJointPMF hd pX1 pX pYhat W
    Filter.Tendsto
      (fun n : ℕ ↦
        ((B + P.numStages : ℕ) : ℝ) *
          cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) (hL_pos n) δcov δout +
        ((B + P.numStages - 1 : ℕ) : ℝ) *
          ∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
            (∏ i : {i : relayNodes d // i.val ∈ S}, (L n i.val : ℝ)) *
              (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
                orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)) +
        (B : ℝ) * (M₁ n : ℝ) *
          (2 : ℝ) ^ (-(n : ℝ) * (condMutualInfoRVBits Q
              (fun ω ↦ ω.1 (sourceNode d hd))
              (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
              (xSubRV (relayNodes d)) -
            sourcePackingConst hd pX1 pX pYhat W * δdec)))
      Filter.atTop (nhds 0) := by
  intro Q
  have hterm1 : Filter.Tendsto
      (fun n : ℕ ↦ ((B + P.numStages : ℕ) : ℝ) *
        cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) (hL_pos n) δcov δout)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using htend_cov.const_mul ((B + P.numStages : ℕ) : ℝ)
  have hterm2_S : ∀ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
      Filter.Tendsto
        (fun n : ℕ ↦ (∏ i : {i : relayNodes d // i.val ∈ S}, (L n i.val : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
            orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)))
        Filter.atTop (nhds 0) := fun S hSmem ↦ by
    let C_S : ℝ := (2 : ℝ) ^ (Fintype.card {i : relayNodes d // i.val ∈ S})
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (Real.rpow_pos_of_pos two_pos _).le)
      (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
      (tendsto_rpow_gap_zero (c := C_S) (by positivity) hγw (hδ_wave S hSmem))
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos two_pos _).le
    calc (∏ i : {i : relayNodes d // i.val ∈ S}, (L n i.val : ℝ))
        ≤ ∏ i : {i : relayNodes d // i.val ∈ S}, (2 * (2 : ℝ) ^ ((n : ℝ) * Rhat i.val)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ by
            rw [hL_eq n i.val]
            have hRhat_pos : 0 < Rhat i.val :=
              lt_of_le_of_lt (relayCondMI_nonneg Q i.val) (hcov i.val)
            have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Rhat i.val) :=
              Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) hRhat_pos.le)
            have := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos two_pos ((n : ℝ) * Rhat i.val)).le
            linarith
      _ = (∏ _i : {i : relayNodes d // i.val ∈ S}, (2 : ℝ)) *
            ∏ i : {i : relayNodes d // i.val ∈ S}, (2 : ℝ) ^ ((n : ℝ) * Rhat i.val) :=
          Finset.prod_mul_distrib
      _ = C_S * (2 : ℝ) ^ ((n : ℝ) * rateSum Rhat S) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_sum_of_pos two_pos,
            ← Finset.mul_sum, sum_subtype_eq_rateSum Rhat S]
  have hterm2 : Filter.Tendsto
      (fun n : ℕ ↦ ((B + P.numStages - 1 : ℕ) : ℝ) *
        ∑ S ∈ (relayNodes d).powerset.filter Finset.Nonempty,
          (∏ i : {i : relayNodes d // i.val ∈ S}, (L n i.val : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S -
              orderedPartitionPackingConst hd pX1 pX pYhat W P * δdec)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_finset_sum_zero _ _ hterm2_S).const_mul ((B + P.numStages - 1 : ℕ) : ℝ)
  have hterm3 : Filter.Tendsto
      (fun n : ℕ ↦ (B : ℝ) * (M₁ n : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * (condMutualInfoRVBits Q
            (fun ω ↦ ω.1 (sourceNode d hd))
            (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
            (xSubRV (relayNodes d)) -
          sourcePackingConst hd pX1 pX pYhat W * δdec)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Real.rpow_pos_of_pos two_pos _).le)
      (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
      (tendsto_rpow_gap_zero (c := (B : ℝ) * 2) (by positivity) hγs hδ_src)
    have hM_ub : (M₁ n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R₀) := by
      rw [hM₁_eq n]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₀) :=
        Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) hR₀_pos.le)
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₀) by positivity)
      linarith
    have h1 : (B : ℝ) * (M₁ n : ℝ) ≤ (B : ℝ) * 2 * (2 : ℝ) ^ ((n : ℝ) * R₀) := by
      calc (B : ℝ) * (M₁ n : ℝ) ≤ (B : ℝ) * (2 * (2 : ℝ) ^ ((n : ℝ) * R₀)) :=
            mul_le_mul_of_nonneg_left hM_ub (Nat.cast_nonneg _)
        _ = (B : ℝ) * 2 * (2 : ℝ) ^ ((n : ℝ) * R₀) := by ring
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos two_pos _).le
  simpa only [add_zero] using (hterm1.add hterm2).add hterm3

/-- **Yassaee--Aref ordered-partition compress-forward achievability theorem** over a discrete
memoryless $d$-node relay network ($3 \le d$), proved unconditionally under standard Lean axioms:
any nonnegative rate `R` strictly below
$I(X_0; \hat{Y}_{\mathcal{R}(d)}, Y_{d-1} \mid X_{\mathcal{R}(d)})$ is achievable under average
block decoding error whenever there exists a compression-rate vector `Rhat` satisfying the relay
covering conditions `relayCondMI Q i < Rhat i` and belonging to the ordered-partition decoding
region `orderedPartitionRateRegion Q P`. -/
theorem yassaee_aref_ordered_partition_cf_achievable_aux
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (P : OrderedRelayPartition d)
    (Rhat : relayNodes d → ℝ)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hcov : ∀ i : relayNodes d,
      relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i)
    (hdec : Rhat ∈ orderedPartitionRateRegion (cfJointPMF hd pX1 pX pYhat W) P)
    (hR : R < condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (fun ω ↦ ω.1 (sourceNode d hd))
      (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
      (xSubRV (relayNodes d))) :
    IsAchievableRelayAvgRate hd W R := by
  classical
  have _ : Nonempty (X (sourceNode d hd)) := ⟨pX1.support_nonempty.some⟩
  have _ : ∀ i : relayNodes d, Nonempty (X i.val) := fun i ↦ ⟨(pX i).support_nonempty.some⟩
  rcases hR0.eq_or_lt with rfl | hR_pos
  · exact isAchievableRelayAvgRate_zero hd W
  let Q := cfJointPMF hd pX1 pX pYhat W
  let I : ℝ := condMutualInfoRVBits Q
    (fun ω ↦ ω.1 (sourceNode d hd))
    (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
    (xSubRV (relayNodes d))
  let R₀ : ℝ := (R + I) / 2
  have hR_lt_R₀ : R < R₀ := by dsimp only [R₀, I]; linarith
  have hR₀_lt_I : R₀ < I := by dsimp only [R₀, I]; linarith
  have hR₀_pos : 0 < R₀ := lt_trans hR_pos hR_lt_R₀
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (R * (P.numStages : ℝ) / (R₀ - R))
  let B : ℕ := max 1 B₀
  have hB_gt : R * (P.numStages : ℝ) / (R₀ - R) < (B : ℝ) :=
    lt_of_lt_of_le hB₀ (by exact_mod_cast le_max_right 1 B₀)
  let T : ℕ := B + P.numStages
  have hT_pos : 0 < T := by dsimp only [T]; have := P.numStages_pos; omega
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  let R_eff : ℝ := (B : ℝ) / (T : ℝ) * R₀
  have hR_lt_Reff : R < R_eff := by
    have hmul : R * (P.numStages : ℝ) < (B : ℝ) * (R₀ - R) :=
      (div_lt_iff₀ (sub_pos.mpr hR_lt_R₀)).mp hB_gt
    have hT_cast : (T : ℝ) = (B : ℝ) + (P.numStages : ℝ) := by dsimp only [T]; push_cast; rfl
    dsimp only [R_eff]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hT_pos_real, hT_cast]; linarith
  let Sset : Finset (Finset (Fin d)) := (relayNodes d).powerset.filter Finset.Nonempty
  have hSset_ne : Sset.Nonempty :=
    ⟨relayNodes d, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, relayNodes_nonempty d hd⟩⟩
  let γ_wave : ℝ := Sset.inf' hSset_ne
    (fun S ↦ (orderedPartitionRateBound Q P S - rateSum Rhat S) / 2)
  have hγw_pos : 0 < γ_wave := by
    rw [Finset.lt_inf'_iff]; intro S hSmem
    have hlt := (mem_orderedPartitionRateRegion_iff.mp hdec) S
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hSmem).1) (Finset.mem_filter.mp hSmem).2
    linarith
  let γ_src : ℝ := (I - R₀) / 2
  have hγs_pos : 0 < γ_src := by dsimp only [γ_src]; linarith
  let γ : ℝ := min γ_wave γ_src
  have hγ_pos : 0 < γ := lt_min hγw_pos hγs_pos
  let cardΩ : ℝ := (Fintype.card ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
    (∀ i : relayNodes d, Yhat i.val)) : ℝ)
  have hcardΩ_pos : 0 < cardΩ := by
    have _ : Nonempty ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
        (∀ i : relayNodes d, Yhat i.val)) :=
      ⟨Q.support_nonempty.some⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let C_pack : ℝ := orderedPartitionPackingConst hd pX1 pX pYhat W P
  let C_src : ℝ := sourcePackingConst hd pX1 pX pYhat W
  have hC_pack_nn : 0 ≤ C_pack := orderedPartitionPackingConst_nonneg hd pX1 pX pYhat W P
  have hC_src_nn : 0 ≤ C_src := sourcePackingConst_nonneg hd pX1 pX pYhat W
  let δout : ℝ := γ / (cardΩ * (C_pack + C_src + 1))
  have hδout_pos : 0 < δout := div_pos hγ_pos (mul_pos hcardΩ_pos (by linarith))
  let δdec : ℝ := cardΩ * δout
  have hδdec_eq : δdec = γ / (C_pack + C_src + 1) := by
    dsimp only [δdec, δout]; field_simp [hcardΩ_pos.ne']
  have hCpack_δ : C_pack * δdec ≤ γ_wave := by
    rw [hδdec_eq]
    have hle1 : C_pack / (C_pack + C_src + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc C_pack * (γ / (C_pack + C_src + 1))
        = (C_pack / (C_pack + C_src + 1)) * γ := by ring
      _ ≤ 1 * γ := mul_le_mul_of_nonneg_right hle1 hγ_pos.le
      _ ≤ γ_wave := by rw [one_mul]; exact min_le_left _ _
  have hCsrc_δ : C_src * δdec ≤ γ_src := by
    rw [hδdec_eq]
    have hle1 : C_src / (C_pack + C_src + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc C_src * (γ / (C_pack + C_src + 1))
        = (C_src / (C_pack + C_src + 1)) * γ := by ring
      _ ≤ 1 * γ := mul_le_mul_of_nonneg_right hle1 hγ_pos.le
      _ ≤ γ_src := by rw [one_mul]; exact min_le_right _ _
  have hδ_wave : ∀ S ∈ Sset, γ_wave ≤ orderedPartitionRateBound Q P S - C_pack * δdec -
      rateSum Rhat S := fun S hSmem ↦ by
    have hinf : γ_wave ≤ (orderedPartitionRateBound Q P S - rateSum Rhat S) / 2 :=
      Finset.inf'_le _ hSmem
    linarith
  have hδ_src : γ_src ≤ I - C_src * δdec - R₀ := by dsimp only [γ_src] at hCsrc_δ ⊢; linarith
  let L : ℕ → relayNodes d → ℕ := fun n i ↦ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * Rhat i))
  have hL_pos : ∀ n i, 0 < L n i := fun n i ↦ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos two_pos _)
  have hL2 : ∀ n : ℕ, 1 ≤ n → ∀ i : relayNodes d, 2 ≤ L n i := fun n hn i ↦ by
    have hRhat_pos : 0 < Rhat i := lt_of_le_of_lt (relayCondMI_nonneg Q i) (hcov i)
    have hlt_L : (1 : ℝ) < (L n i : ℝ) :=
      lt_of_lt_of_le (Real.one_lt_rpow one_lt_two (mul_pos (by exact_mod_cast hn) hRhat_pos))
        (Nat.le_ceil _)
    have h1_lt : 1 < L n i := by exact_mod_cast hlt_L
    omega
  let M₁ : ℕ → ℕ := fun n ↦ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₀))
  have hM₁_pos : ∀ n, 0 < M₁ n := fun n ↦ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos two_pos _)
  obtain ⟨δcov, _, _, htend_cov⟩ := cf_singleBlock_not_strongTypical_tendsto_zero
    hd pX1 pX pYhat W Rhat hcov L hL_pos (fun _ _ _ ↦ Nat.le_ceil _) hδout_pos
  let errBound (n : ℕ) : ℝ :=
    ((B + P.numStages : ℕ) : ℝ) *
      cfSingleBlockNotTypicalProb hd pX1 pX pYhat W (n := n) (hL_pos n) δcov δout +
    ((B + P.numStages - 1 : ℕ) : ℝ) *
      ∑ S ∈ Sset,
        (∏ i : {i : relayNodes d // i.val ∈ S}, (L n i.val : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * (orderedPartitionRateBound Q P S - C_pack * δdec)) +
    (B : ℝ) * (M₁ n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (I - C_src * δdec))
  have htend_err : Filter.Tendsto errBound Filter.atTop (nhds 0) :=
    tendsto_cf_errBound_zero hd pX1 pX pYhat W P Rhat hcov B R₀ hR₀_pos hγw_pos hγs_pos
      hδ_wave hδ_src L hL_pos (fun _ _ ↦ rfl) M₁ (fun _ ↦ rfl) htend_cov
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((B : ℝ) * R₀ / (R_eff - R))
  let N₀ : ℕ := max T N₁
  have hex_code : ∀ N : ℕ, N₀ ≤ N →
      ∃ C : RelayNetworkBlockCode hd X Y N ((M₁ (N / T)) ^ B),
        relayAvgBlockError hd W C ≤ errBound (N / T) := fun N hN ↦ by
    have hn1 : 1 ≤ N / T := (Nat.le_div_iff_mul_le hT_pos).mpr
      (by simpa using (le_max_left T N₁).trans hN)
    have hTN : (B + P.numStages) * (N / T) ≤ N := by
      simpa [T, mul_comm] using Nat.div_mul_le_self N T
    have havg := cfEnsemble_layeredDecoder_avgError_le hd pX1 pX pYhat W P hn1
      (hM₁_pos (N / T)) (hL2 (N / T) hn1) hTN δcov hδout_pos.le rfl
    obtain ⟨C, hC⟩ := exists_relayBlockCode_avgError_le_of_ensemble hd W
      (cfMultiBlockPMF hd pX1 pX pYhat W (B + P.numStages) (N / T) (M₁ (N / T)) (L (N / T)))
      (fun C ↦ cfMultiBlockRelayCode hd C (by have := P.numStages_pos; omega) (by omega)
        (hM₁_pos (N / T)) (hL_pos (N / T)) hTN
        (cfRealCompressRule hd pX1 pX pYhat W (hL_pos (N / T)) δcov)
        (fun yDest ↦ cfLayeredDecoder hd P (hL_pos (N / T)) C yDest Q (hM₁_pos (N / T)) δdec δdec))
      havg
    exact ⟨_, hC⟩
  let M : ℕ → ℕ := fun N ↦
    if N₀ ≤ N then (M₁ (N / T)) ^ B else max 1 (Nat.ceil ((2 : ℝ) ^ ((N : ℝ) * R)))
  let code : ∀ N, RelayNetworkBlockCode hd X Y N (M N) := fun N ↦
    if hN : N₀ ≤ N then
      (show (M₁ (N / T)) ^ B = M N by simp only [M, hN, ↓reduceIte]) ▸ (hex_code N hN).choose
    else
      have hMpos : 0 < M N := by
        simp only [M, hN, ↓reduceIte]; exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      { encSource := fun _ _ ↦ pX1.support_nonempty.some
        encRelay := fun i _ _ ↦ (pX i).support_nonempty.some
        decoder := fun _ ↦ ⟨0, hMpos⟩ }
  rw [isAchievableRelayAvgRate_iff]
  refine ⟨hR0, M, code, fun N hN1 ↦ ?_, ?_⟩
  · by_cases hN : N₀ ≤ N
    · rw [show M N = (M₁ (N / T)) ^ B by simp only [M, hN, ↓reduceIte]]
      refine ⟨pow_pos (hM₁_pos (N / T)) B, rate_le_logb_div_of_pow hN1 ?_⟩
      have hN_ge_N₁ : (B : ℝ) * R₀ / (R_eff - R) ≤ (N : ℝ) :=
        hN₁.trans (by exact_mod_cast (le_max_right T N₁).trans hN)
      have hdiv_ge : ((N : ℝ) - (T : ℝ)) / (T : ℝ) ≤ ((N / T : ℕ) : ℝ) := by
        have hnat : N ≤ T * (N / T) + T := by
          have := Nat.div_add_mod N T; have := Nat.mod_lt N hT_pos; omega
        have hreal : (N : ℝ) ≤ (T : ℝ) * ((N / T : ℕ) : ℝ) + (T : ℝ) := by exact_mod_cast hnat
        exact (div_le_iff₀ hT_pos_real).mpr (by linarith)
      have hexp : (N : ℝ) * R ≤ (B : ℝ) * (((N / T : ℕ) : ℝ) * R₀) := by
        have h1 := (div_le_iff₀ (sub_pos.mpr hR_lt_Reff)).mp hN_ge_N₁
        have h2 : (B : ℝ) * (((N : ℝ) - (T : ℝ)) / (T : ℝ) * R₀) =
            R_eff * (N : ℝ) - (B : ℝ) * R₀ := by dsimp only [R_eff]; field_simp [hT_pos_real.ne']
        have h3 : (B : ℝ) * (((N : ℝ) - (T : ℝ)) / (T : ℝ) * R₀) ≤
            (B : ℝ) * (((N / T : ℕ) : ℝ) * R₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv_ge hR₀_pos.le)
            (Nat.cast_nonneg _)
        linarith
      calc (2 : ℝ) ^ ((N : ℝ) * R)
          ≤ (2 : ℝ) ^ ((B : ℝ) * (((N / T : ℕ) : ℝ) * R₀)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = ((2 : ℝ) ^ (((N / T : ℕ) : ℝ) * R₀)) ^ B := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; ring_nf
        _ ≤ ((M₁ (N / T) : ℝ)) ^ B :=
            pow_le_pow_left₀ (Real.rpow_pos_of_pos two_pos _).le (Nat.le_ceil _) B
        _ = (((M₁ (N / T)) ^ B : ℕ) : ℝ) := by push_cast; rfl
    · rw [show M N = max 1 (Nat.ceil ((2 : ℝ) ^ ((N : ℝ) * R))) by simp only [M, hN, ↓reduceIte]]
      exact ⟨le_max_left 1 _, rate_le_logb_div_of_pow hN1
        ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))⟩
  · refine squeeze_zero'
      (Filter.Eventually.of_forall fun N ↦ relayAvgBlockError_nonneg hd W (code N))
      (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
      (htend_err.comp (tendsto_nat_div_const_atTop hT_pos))
    have hcode : code N = (show (M₁ (N / T)) ^ B = M N by simp only [M, hN, ↓reduceIte]) ▸
        (hex_code N hN).choose := by simp only [code, hN, ↓reduceDIte]
    rw [hcode, relayAvgBlockError_cast]
    exact (hex_code N hN).choose_spec

end Achievability

end PaperLib.InformationTheory

end
