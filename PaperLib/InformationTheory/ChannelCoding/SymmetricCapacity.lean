module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.SourceCoding

import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Memoryless Block Extensions, Operational Decoder Capacity, and Symmetric Channel Capacity

This module develops the operational average-error block-coding theory built directly on
finite-output discrete channels `W : DiscreteChannel α β` and the decoder error functionals
`decoderErrProb` and `avgDecoderErrProb`, unified with `InformationTheory.dmcExtend`,
`InformationTheory.ChannelBlockCode`, `InformationTheory.codeWordError`,
`InformationTheory.avgBlockError`, `InformationTheory.IsAchievableAvgRate`,
`InformationTheory.operationalAvgCapacity`, and `InformationTheory.binarySymmetricChannel` from
`PaperLib.InformationTheory.ChannelCapacity.Defs`. We identify the $n$-fold memoryless product
channel `pmfBlockChannel` with `dmcExtend`, bridge `IsAchievableDecoderAvgRate` and
`decoderAvgCapacity` to `IsAchievableAvgRate` and `operationalAvgCapacity`, establishing universal
finite-alphabet boundedness (`R ≤ log₂ |β|`) and nonnegativity on nonempty input alphabets. For
arbitrary finite $q$-ary alphabets `α` with `2 ≤ Fintype.card α` and crossover probability
`ε ∈ [0, 1 - 1 / |α|]`, we prove uniform random-coding achievability and the Chebyshev–likelihood
converse for `symChannel α`, showing that the operational capacity equals
`(log₂ |α|) * (1 - H_{|α|}(ε))` bits per channel use. Combining the $q = 2$ specialization with
output bit complementation extends the characterization to the entire interval `ε ∈ [0, 1]` for the
binary symmetric channel `symChannel Bool` (= `binarySymmetricChannel`).

All results are proved under standard Lean axioms.

## Main declarations

* `InformationTheory.pmfBlockChannel`, `InformationTheory.pmfBlockChannel_def`,
  `InformationTheory.pmfBlockChannel_eq_dmcExtend`, `InformationTheory.pmfBlockChannel_apply`,
  `InformationTheory.pmfBlockChannel_apply_word`,
  `InformationTheory.toReal_pmfBlockChannel_apply`: $n$-fold memoryless product extension of a
  discrete channel `W : α → PMF β`, unified with `dmcExtend`.
* `InformationTheory.IsAchievableDecoderAvgRate`,
  `InformationTheory.decoderErrProb_pmfBlockChannel_eq_codeWordError`,
  `InformationTheory.avgDecoderErrProb_pmfBlockChannel_eq_avgBlockError`,
  `InformationTheory.isAchievableDecoderAvgRate_iff_isAchievableAvgRate`,
  `InformationTheory.decoderAvgCapacity_eq_operationalAvgCapacity`,
  `InformationTheory.IsAchievableDecoderAvgRate.nonneg`,
  `InformationTheory.IsAchievableDecoderAvgRate.mono`,
  `InformationTheory.isAchievableDecoderAvgRate_zero`,
  `InformationTheory.isAchievableDecoderAvgRate_le_logb_card`,
  `InformationTheory.bddAbove_isAchievableDecoderAvgRate`,
  `InformationTheory.decoderAvgCapacity`, `InformationTheory.decoderAvgCapacity_nonneg`:
  operational achievable rates, bridges to `ChannelCapacity.Defs`, output-cardinality rate bound,
  and operational average-error capacity.
* `InformationTheory.isAchievableDecoderAvgRate_symChannel_of_lt`,
  `InformationTheory.isAchievableDecoderAvgRate_symChannel_le`,
  `InformationTheory.decoderAvgCapacity_symChannel`: operational achievability, converse, and
  exact capacity `(log₂ |α|) * (1 - H_{|α|}(ε))` of $q$-ary symmetric channels on
  `ε ∈ [0, 1 - 1 / |α|]`.
* `InformationTheory.symChannel_bool_eq_binarySymmetricChannel`,
  `InformationTheory.isAchievableDecoderAvgRate_symChannel_bool_of_lt`,
  `InformationTheory.isAchievableDecoderAvgRate_symChannel_bool_le`,
  `InformationTheory.decoderAvgCapacity_symChannel_bool`,
  `InformationTheory.exists_symChannel_bool_achievable_and_unachievable`: exact operational
  capacity $1 - H_2(\varepsilon)$ of the binary symmetric channel across $\varepsilon \in [0, 1]$
  and concrete achievable / unachievable rate witnesses at $\varepsilon = 1 / 4$.

## References

* Hibatallah Alwazani, Anas Chaaban, *Disruptive RIS for Enhancing Key Generation and Secret
  Transmission in Low-Entropy Environments*, arXiv:2409.15303 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal
open Filter Finset

namespace InformationTheory

/-! ### Memoryless block channel extension -/

section BlockChannel

/-- The $n$-fold memoryless block extension of a discrete channel `W : α → PMF β`, unified with
`InformationTheory.dmcExtend n W`. -/
noncomputable def pmfBlockChannel {α β : Type*} (n : ℕ) (W : α → PMF β) :
    (Fin n → α) → PMF (Fin n → β) :=
  dmcExtend n W

/-- Definitional unfolding of `pmfBlockChannel`. -/
theorem pmfBlockChannel_def {α β : Type*} (n : ℕ) (W : α → PMF β) :
    pmfBlockChannel n W = fun x ↦ PMF.pi fun i ↦ W (x i) := by rfl

/-- Identification of `pmfBlockChannel n W` with canonical `InformationTheory.dmcExtend n W`. -/
theorem pmfBlockChannel_eq_dmcExtend {α β : Type*} (n : ℕ) (W : α → PMF β) :
    pmfBlockChannel n W = dmcExtend n W := by rfl

/-- Pointwise evaluation of `pmfBlockChannel n W` at input word `x`. -/
@[simp, grind =]
theorem pmfBlockChannel_apply {α β : Type*} (n : ℕ) (W : α → PMF β) (x : Fin n → α) :
    pmfBlockChannel n W x = PMF.pi fun i ↦ W (x i) := by rfl

/-- Transition probability of `pmfBlockChannel n W` from input word `x` to output word `y` as an
`n`-fold product in `ℝ≥0∞`. -/
theorem pmfBlockChannel_apply_word {α β : Type*} (n : ℕ) (W : α → PMF β)
    (x : Fin n → α) (y : Fin n → β) :
    pmfBlockChannel n W x y = ∏ i : Fin n, W (x i) (y i) := by
  rw [pmfBlockChannel_apply, PMF.pi_apply]

/-- Real-valued transition probability of `pmfBlockChannel n W` from `x` to `y`. -/
theorem toReal_pmfBlockChannel_apply {α β : Type*} (n : ℕ) (W : α → PMF β)
    (x : Fin n → α) (y : Fin n → β) :
    (pmfBlockChannel n W x y).toReal = ∏ i : Fin n, (W (x i) (y i)).toReal := by
  rw [pmfBlockChannel_apply_word, ENNReal.toReal_prod]

end BlockChannel

/-! ### Operational achievable rates and average-error capacity -/

section OperationalCapacity

variable {α β : Type*} [Fintype β]

/-- A rate `R ≥ 0` (in bits per channel use) is achievable under average decoding error for
discrete channel `W : α → PMF β` if there exist block codebooks `c n : Fin (M n) → (Fin n → α)`
and decoders `g n : (Fin n → β) → Fin (M n)` with `M n ≥ 1` and `(log₂ (M n)) / n ≥ R` for all
`n ≥ 1` such that `avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n) → 0` as `n → ∞`. -/
def IsAchievableDecoderAvgRate (W : α → PMF β) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (c : ∀ n, Fin (M n) → (Fin n → α))
    (g : ∀ n, (Fin n → β) → Fin (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n : ℝ) / (n : ℝ)) ∧
      Tendsto (fun n ↦ avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n)) atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableDecoderAvgRate`. -/
theorem isAchievableDecoderAvgRate_def (W : α → PMF β) (R : ℝ) :
    IsAchievableDecoderAvgRate W R =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (c : ∀ n, Fin (M n) → (Fin n → α))
        (g : ∀ n, (Fin n → β) → Fin (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n : ℝ) / (n : ℝ)) ∧
          Tendsto (fun n ↦ avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n))
            atTop (nhds 0)) := by rfl

/-- Equivalence characterization of `IsAchievableDecoderAvgRate`. -/
@[simp, grind =]
theorem isAchievableDecoderAvgRate_iff {W : α → PMF β} {R : ℝ} :
    IsAchievableDecoderAvgRate W R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (c : ∀ n, Fin (M n) → (Fin n → α))
        (g : ∀ n, (Fin n → β) → Fin (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n : ℝ) / (n : ℝ)) ∧
          Tendsto (fun n ↦ avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n))
            atTop (nhds 0) := by rfl

/-- Per-message error probability `decoderErrProb (pmfBlockChannel n W) c g m` coincides with
canonical `codeWordError W ⟨c, g⟩ m`. -/
theorem decoderErrProb_pmfBlockChannel_eq_codeWordError {n M : ℕ} (W : DiscreteChannel α β)
    (c : Fin M → (Fin n → α)) (g : (Fin n → β) → Fin M) (m : Fin M) :
    decoderErrProb (pmfBlockChannel n W) c g m = codeWordError W ⟨c, g⟩ m := by
  rw [decoderErrProb_def, codeWordError_def, pmfBlockChannel_eq_dmcExtend]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : g y = m <;> simp [hy]

/-- Average decoding error `avgDecoderErrProb (pmfBlockChannel n W) c g` coincides with canonical
`avgBlockError W ⟨c, g⟩`. -/
theorem avgDecoderErrProb_pmfBlockChannel_eq_avgBlockError {n M : ℕ} (W : DiscreteChannel α β)
    (c : Fin M → (Fin n → α)) (g : (Fin n → β) → Fin M) :
    avgDecoderErrProb (pmfBlockChannel n W) c g = avgBlockError W ⟨c, g⟩ := by
  rw [avgDecoderErrProb_def, avgBlockError_def]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ decoderErrProb_pmfBlockChannel_eq_codeWordError W c g m

/-- Operational average-error achievability `IsAchievableDecoderAvgRate` is equivalent to
canonical `IsAchievableAvgRate`. -/
theorem isAchievableDecoderAvgRate_iff_isAchievableAvgRate {W : DiscreteChannel α β} {R : ℝ} :
    IsAchievableDecoderAvgRate W R ↔ IsAchievableAvgRate W R := by
  rw [isAchievableDecoderAvgRate_iff, isAchievableAvgRate_iff]
  constructor
  · rintro ⟨hR0, M, c, g, hM, herr⟩
    refine ⟨hR0, M, fun n ↦ ⟨c n, g n⟩, hM, ?_⟩
    simpa only [← avgDecoderErrProb_pmfBlockChannel_eq_avgBlockError] using herr
  · rintro ⟨hR0, M, C, hM, herr⟩
    refine ⟨hR0, M, fun n ↦ (C n).encoder, fun n ↦ (C n).decoder, hM, ?_⟩
    simpa only [avgDecoderErrProb_pmfBlockChannel_eq_avgBlockError] using herr

/-- Every achievable average-error rate is nonnegative. -/
theorem IsAchievableDecoderAvgRate.nonneg {W : α → PMF β} {R : ℝ}
    (h : IsAchievableDecoderAvgRate W R) : 0 ≤ R := h.1

/-- Downward closure of `IsAchievableDecoderAvgRate` on `[0, ∞)`. -/
theorem IsAchievableDecoderAvgRate.mono {W : α → PMF β} {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂) (h : IsAchievableDecoderAvgRate W R₂) :
    IsAchievableDecoderAvgRate W R₁ := by
  rcases h with ⟨_, M, c, g, hM, herr⟩
  exact ⟨hR₁, M, c, g, fun n hn ↦ ⟨(hM n hn).1, le_trans hle (hM n hn).2⟩, herr⟩

/-- Zero rate `R = 0` is achievable under average error on any nonempty input alphabet via
canonical `isAchievableAvgRate_zero`. -/
theorem isAchievableDecoderAvgRate_zero [Nonempty α] (W : α → PMF β) :
    IsAchievableDecoderAvgRate W 0 :=
  isAchievableDecoderAvgRate_iff_isAchievableAvgRate.mpr (isAchievableAvgRate_zero W)

/-- For any finite-output channel `W : α → PMF β`, every achievable average-error rate satisfies
`R ≤ log₂ |β|`. -/
theorem isAchievableDecoderAvgRate_le_logb_card {W : α → PMF β} {R : ℝ}
    (h : IsAchievableDecoderAvgRate W R) :
    R ≤ Real.logb 2 (Fintype.card β : ℝ) := by
  classical
  rcases h with ⟨_, M, c, g, hM, herr⟩
  obtain ⟨m₀⟩ : Nonempty (Fin (M 1)) := ⟨⟨0, (hM 1 le_rfl).1⟩⟩
  obtain ⟨y₀, _⟩ := (W (c 1 m₀ 0)).support_nonempty
  have hβ_pos : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨y₀⟩
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (M n : ℝ) * (1 - avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n)) ≤
        (Fintype.card β : ℝ) ^ n := by
    intro n hn
    have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM n hn).1
    have h1 : ∀ m : Fin (M n),
        1 - decoderErrProb (pmfBlockChannel n W) (c n) (g n) m =
          ∑ y ∈ Finset.univ.filter (fun y ↦ g n y = m),
            (pmfBlockChannel n W (c n m) y).toReal := by
      intro m
      rw [decoderErrProb_def, ← PMF.sum_toReal_eq_one (pmfBlockChannel n W (c n m)),
        ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    have havg : (M n : ℝ) * avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n) =
        ∑ m : Fin (M n), decoderErrProb (pmfBlockChannel n W) (c n) (g n) m := by
      rw [avgDecoderErrProb_def]; field_simp [hMn_pos.ne']
    have hsum_succ : (M n : ℝ) * (1 - avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n)) =
        ∑ m : Fin (M n), ∑ y ∈ Finset.univ.filter (fun y ↦ g n y = m),
          (pmfBlockChannel n W (c n m) y).toReal := by
      calc
        (M n : ℝ) * (1 - avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n))
          = (∑ _m : Fin (M n), (1 : ℝ)) -
              ∑ m : Fin (M n), decoderErrProb (pmfBlockChannel n W) (c n) (g n) m := by
            rw [mul_sub, mul_one, havg]; simp
        _ = ∑ m : Fin (M n), (1 - decoderErrProb (pmfBlockChannel n W) (c n) (g n) m) := by
            rw [← Finset.sum_sub_distrib]
        _ = ∑ m : Fin (M n), ∑ y ∈ Finset.univ.filter (fun y ↦ g n y = m),
              (pmfBlockChannel n W (c n m) y).toReal :=
            Finset.sum_congr rfl fun m _ ↦ h1 m
    rw [hsum_succ]
    calc
      (∑ m : Fin (M n), ∑ y ∈ Finset.univ.filter (fun y ↦ g n y = m),
          (pmfBlockChannel n W (c n m) y).toReal)
        ≤ ∑ m : Fin (M n), ∑ _y ∈ Finset.univ.filter (fun y ↦ g n y = m), (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun y _ ↦ by
            let p := pmfBlockChannel n W (c n m)
            have hle := (ENNReal.toReal_le_toReal (PMF.apply_ne_top p y) ENNReal.one_ne_top).mpr
              (PMF.coe_le_one p y)
            rw [ENNReal.toReal_one] at hle
            exact hle
      _ = ∑ m : Fin (M n), ((Finset.univ.filter (fun y ↦ g n y = m)).card : ℝ) := by simp
      _ = (((Finset.univ : Finset (Fin n → β)).card : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_eq_sum_card_fiberwise
            (f := g n) (s := Finset.univ) (t := Finset.univ)
            (fun y _ ↦ Finset.mem_univ _)).symm
      _ = (Fintype.card β : ℝ) ^ n := by simp
  by_contra! hgt
  let δ : ℝ := R - Real.logb 2 (Fintype.card β : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hev := (herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop (max 1 (Nat.ceil (2 / δ))))
  obtain ⟨n, herr_n, hn_ge⟩ := hev.exists
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_δ : 2 / δ ≤ (n : ℝ) := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (le_max_right _ _) hn_ge)
  have hMn_le : (M n : ℝ) ≤ 2 * (Fintype.card β : ℝ) ^ n := by
    have hb := hbound n hn1
    have hMn0 : (0 : ℝ) ≤ (M n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM n hn1).1
  have hβ_posR : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr hβ_pos
  have hlog_le : Real.logb 2 (M n : ℝ) ≤ 1 + (n : ℝ) * Real.logb 2 (Fintype.card β : ℝ) := by
    have h1 := (Real.logb_le_logb (b := 2) (by norm_num) hMn_pos (by positivity)).mpr hMn_le
    rw [Real.logb_mul (by norm_num) (pow_ne_zero n hβ_posR.ne'),
      Real.logb_self_eq_one (by norm_num), Real.logb_pow] at h1
    exact h1
  have hR_le : R * (n : ℝ) ≤ Real.logb 2 (M n : ℝ) := (le_div_iff₀ hn_pos).mp (hM n hn1).2
  have h2_le : 2 ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn_δ
  dsimp only [δ] at h2_le
  nlinarith

/-- The set of achievable average-error rates of any finite-output channel is bounded above. -/
theorem bddAbove_isAchievableDecoderAvgRate (W : α → PMF β) :
    BddAbove {R : ℝ | IsAchievableDecoderAvgRate W R} :=
  ⟨Real.logb 2 (Fintype.card β : ℝ), fun _ hR ↦ isAchievableDecoderAvgRate_le_logb_card hR⟩

/-- Operational average-error channel capacity
`decoderAvgCapacity W = sSup {R : ℝ | IsAchievableDecoderAvgRate W R}`. -/
noncomputable def decoderAvgCapacity (W : α → PMF β) : ℝ :=
  sSup {R : ℝ | IsAchievableDecoderAvgRate W R}

/-- Definitional unfolding of `decoderAvgCapacity`. -/
theorem decoderAvgCapacity_def (W : α → PMF β) :
    decoderAvgCapacity W = sSup {R : ℝ | IsAchievableDecoderAvgRate W R} := by rfl

/-- On a nonempty input alphabet, `decoderAvgCapacity W` is nonnegative. -/
theorem decoderAvgCapacity_nonneg [Nonempty α] (W : α → PMF β) :
    0 ≤ decoderAvgCapacity W := by
  rw [decoderAvgCapacity_def]
  exact le_csSup (bddAbove_isAchievableDecoderAvgRate W) (isAchievableDecoderAvgRate_zero W)

/-- Operational average-error capacity `decoderAvgCapacity W` coincides with canonical
`operationalAvgCapacity W`. -/
theorem decoderAvgCapacity_eq_operationalAvgCapacity (W : DiscreteChannel α β) :
    decoderAvgCapacity W = operationalAvgCapacity W := by
  rw [decoderAvgCapacity_def, operationalAvgCapacity_def]
  congr 1
  ext R
  exact isAchievableDecoderAvgRate_iff_isAchievableAvgRate

end OperationalCapacity

/-! ### Operational capacity of $q$-ary symmetric channels -/

section QarySymmetricCapacity

private theorem toReal_symChannel_apply {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : α) :
    (symChannel α hcard ε hε0 hε1 x y).toReal =
      if y = x then 1 - ε else ε / ((Fintype.card α - 1 : ℕ) : ℝ) := by
  by_cases hyx : y = x
  · subst hyx
    rw [toReal_symChannel_apply_self, ite_eq_left rfl]
  · rw [toReal_symChannel_apply_ne hcard ε hε0 hε1 hyx, ite_eq_right hyx]

private theorem toReal_pmfBlockChannel_symChannel {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x y : Fin n → α) :
    (pmfBlockChannel n (symChannel α hcard ε hε0 hε1) x y).toReal =
      (1 - ε) ^ (n - hammingDist x y) *
        (ε / ((Fintype.card α - 1 : ℕ) : ℝ)) ^ hammingDist x y := by
  let p_err : ℝ := ε / ((Fintype.card α - 1 : ℕ) : ℝ)
  rw [toReal_pmfBlockChannel_apply]
  have hcongr : (∏ i : Fin n, (symChannel α hcard ε hε0 hε1 (x i) (y i)).toReal) =
      ∏ i : Fin n, if x i ≠ y i then p_err else 1 - ε := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [toReal_symChannel_apply hcard hε0 hε1]
    by_cases hxy : x i = y i
    · simp [hxy]
    · have hyx : y i ≠ x i := fun h ↦ hxy h.symm
      simp [hxy, hyx, p_err]
  rw [hcongr, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ x i ≠ y i),
    mul_comm]
  have hd : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = hammingDist x y := rfl
  have hc : (Finset.univ.filter fun i : Fin n ↦ ¬ x i ≠ y i).card = n - hammingDist x y := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n ↦ x i ≠ y i)
    rw [hd, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hp1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i),
      if x i ≠ y i then p_err else 1 - ε) = p_err ^ hammingDist x y := by
    calc
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i),
          if x i ≠ y i then p_err else 1 - ε)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i), p_err :=
          Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2
      _ = p_err ^ hammingDist x y := by rw [Finset.prod_const, hd]
  have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ y i),
      if x i ≠ y i then p_err else 1 - ε) = (1 - ε) ^ (n - hammingDist x y) := by
    calc
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ y i),
          if x i ≠ y i then p_err else 1 - ε)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ y i), (1 - ε) :=
          Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
      _ = (1 - ε) ^ (n - hammingDist x y) := by rw [Finset.prod_const, hc]
  rw [hp1, hp2]

private theorem sum_erase_toReal_symChannel {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : α) :
    (∑ b ∈ Finset.univ.erase x, (symChannel α hcard ε hε0 hε1 x b).toReal) = ε := by
  have hq1_pos : (0 : ℝ) < ((Fintype.card α - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card α - 1)
  have hcongr : (∑ b ∈ Finset.univ.erase x, (symChannel α hcard ε hε0 hε1 x b).toReal) =
      ∑ _b ∈ Finset.univ.erase x, (ε / ((Fintype.card α - 1 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun b hb ↦
      toReal_symChannel_apply_ne hcard ε hε0 hε1 (Finset.ne_of_mem_erase hb)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hq1_pos.ne']

/-- Exact second central moment of `hammingDist x y` under `pmfBlockChannel n (symChannel α ...)`.
-/
private theorem sum_hammingDist_sub_sq_symChannel {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Fin n → α) :
    (∑ y : Fin n → α,
      (pmfBlockChannel n (symChannel α hcard ε hε0 hε1) x y).toReal *
        ((hammingDist x y : ℝ) - (n : ℝ) * ε) ^ 2) =
      (n : ℝ) * (ε * (1 - ε)) := by
  let W := symChannel α hcard ε hε0 hε1
  let δBit : Fin n → α → ℝ := fun i b ↦ (if x i ≠ b then (1 : ℝ) else 0) - ε
  have hsum_δ : ∀ y : Fin n → α,
      (hammingDist x y : ℝ) - (n : ℝ) * ε = ∑ i : Fin n, δBit i (y i) := by
    intro y
    have hd : (hammingDist x y : ℝ) = ∑ i : Fin n, if x i ≠ y i then (1 : ℝ) else 0 := by
      have : hammingDist x y = (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card := rfl
      rw [this, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hd]
    simp only [δBit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hbit_mean : ∀ i : Fin n, ∑ b : α, (W (x i) b).toReal * δBit i b = 0 := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (x i))]
    have hself : (W (x i) (x i)).toReal * δBit i (x i) = (1 - ε) * (-ε) := by
      dsimp only [W, δBit]
      rw [toReal_symChannel_apply_self]
      simp
    have herase : (∑ b ∈ Finset.univ.erase (x i), (W (x i) b).toReal * δBit i b) =
        ε * (1 - ε) := by
      have hc : (∑ b ∈ Finset.univ.erase (x i), (W (x i) b).toReal * δBit i b) =
          ∑ b ∈ Finset.univ.erase (x i), (W (x i) b).toReal * (1 - ε) :=
        Finset.sum_congr rfl fun b hb ↦ by
          have hxb : x i ≠ b := (Finset.ne_of_mem_erase hb).symm
          dsimp only [δBit]
          rw [ite_eq_left hxb]
      rw [hc, ← Finset.sum_mul, sum_erase_toReal_symChannel hcard hε0 hε1 (x i)]
    rw [hself, herase]
    ring
  have hbit_var : ∀ i : Fin n, ∑ b : α, (W (x i) b).toReal * (δBit i b) ^ 2 = ε * (1 - ε) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (x i))]
    have hself : (W (x i) (x i)).toReal * (δBit i (x i)) ^ 2 = (1 - ε) * (-ε) ^ 2 := by
      dsimp only [W, δBit]
      rw [toReal_symChannel_apply_self]
      simp
    have herase : (∑ b ∈ Finset.univ.erase (x i), (W (x i) b).toReal * (δBit i b) ^ 2) =
        ε * (1 - ε) ^ 2 := by
      have hc : (∑ b ∈ Finset.univ.erase (x i), (W (x i) b).toReal * (δBit i b) ^ 2) =
          ∑ b ∈ Finset.univ.erase (x i), (W (x i) b).toReal * (1 - ε) ^ 2 :=
        Finset.sum_congr rfl fun b hb ↦ by
          have hxb : x i ≠ b := (Finset.ne_of_mem_erase hb).symm
          dsimp only [δBit]
          rw [ite_eq_left hxb]
      rw [hc, ← Finset.sum_mul, sum_erase_toReal_symChannel hcard hε0 hε1 (x i)]
    rw [hself, herase]
    ring
  have hpair : ∀ i j : Fin n,
      (∑ y : Fin n → α,
        (pmfBlockChannel n W x y).toReal * (δBit i (y i) * δBit j (y j))) =
        if i = j then ε * (1 - ε) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      let f : Fin n → α → ℝ := fun k b ↦
        (W (x k) b).toReal * if k = i then (δBit i b) ^ 2 else 1
      have hrewrite : (∑ y : Fin n → α,
          (pmfBlockChannel n W x y).toReal * (δBit i (y i) * δBit i (y i))) =
          ∑ y : Fin n → α, ∏ k : Fin n, f k (y k) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [f]
        rw [toReal_pmfBlockChannel_apply, Finset.prod_mul_distrib,
          Finset.prod_ite_eq' Finset.univ i (fun k ↦ (δBit i (y k)) ^ 2),
          ite_eq_left (Finset.mem_univ i), sq]
      rw [hrewrite, ← Fintype.prod_sum f, ite_eq_left rfl]
      have hprod : (∏ k : Fin n, ∑ b : α, f k b) =
          ∏ k : Fin n, if k = i then ε * (1 - ε) else 1 := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        dsimp only [f]
        by_cases hki : k = i
        · subst hki; simpa using hbit_var k
        · simp only [ite_eq_right hki, mul_one]
          exact PMF.sum_toReal_eq_one (W (x k))
      rw [hprod, Finset.prod_ite_eq' Finset.univ i (fun _ ↦ ε * (1 - ε)),
        ite_eq_left (Finset.mem_univ i)]
    · let f : Fin n → α → ℝ := fun k b ↦
        (W (x k) b).toReal * if k = i then δBit i b else if k = j then δBit j b else 1
      have hji : j ≠ i := Ne.symm hij
      have hrewrite : (∑ y : Fin n → α,
          (pmfBlockChannel n W x y).toReal * (δBit i (y i) * δBit j (y j))) =
          ∑ y : Fin n → α, ∏ k : Fin n, f k (y k) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [f]
        rw [toReal_pmfBlockChannel_apply, Finset.prod_mul_distrib]
        congr 1
        have hsplit := Finset.mul_prod_erase Finset.univ
          (fun k : Fin n ↦ if k = i then δBit i (y k) else if k = j then δBit j (y k) else 1)
          (Finset.mem_univ i)
        rw [← hsplit, ite_eq_left rfl]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hsplit2 := Finset.mul_prod_erase (Finset.univ.erase i)
          (fun k : Fin n ↦ if k = i then δBit i (y k) else if k = j then δBit j (y k) else 1)
          hj_mem
        rw [← hsplit2, ite_eq_right hji, ite_eq_left rfl]
        have h1 : (∏ k ∈ (Finset.univ.erase i).erase j,
            if k = i then δBit i (y k) else if k = j then δBit j (y k) else 1) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hki, hkj]
        rw [h1, mul_one]
      rw [hrewrite, ← Fintype.prod_sum f, ite_eq_right hij]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      dsimp only [f]
      simpa using hbit_mean i
  calc
    (∑ y : Fin n → α, (pmfBlockChannel n W x y).toReal *
        ((hammingDist x y : ℝ) - (n : ℝ) * ε) ^ 2)
      = ∑ y : Fin n → α, (pmfBlockChannel n W x y).toReal *
          (∑ i : Fin n, ∑ j : Fin n, δBit i (y i) * δBit j (y j)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hsum_δ y, sq, Finset.sum_mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ y : Fin n → α,
          (pmfBlockChannel n W x y).toReal * (δBit i (y i) * δBit j (y j)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, if i = j then ε * (1 - ε) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair i j
    _ = (n : ℝ) * (ε * (1 - ε)) := by simp

/-- Chebyshev tail inequality for `hammingDist x y` under `pmfBlockChannel n (symChannel α ...)`.
-/
private theorem chebyshev_hammingDist_symChannel {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Fin n → α) {t : ℝ} (ht : 0 < t) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin n → α ↦ t ≤ |(hammingDist x y : ℝ) - (n : ℝ) * ε|),
      (pmfBlockChannel n (symChannel α hcard ε hε0 hε1) x y).toReal) ≤
      (n : ℝ) * (ε * (1 - ε)) / t ^ 2 := by
  let W := symChannel α hcard ε hε0 hε1
  let S := Finset.univ.filter (fun y : Fin n → α ↦ t ≤ |(hammingDist x y : ℝ) - (n : ℝ) * ε|)
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  calc
    (∑ y ∈ S, (pmfBlockChannel n W x y).toReal) * t ^ 2
      = ∑ y ∈ S, (pmfBlockChannel n W x y).toReal * t ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ y ∈ S, (pmfBlockChannel n W x y).toReal * ((hammingDist x y : ℝ) - (n : ℝ) * ε) ^ 2 := by
        refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hty : t ≤ |(hammingDist x y : ℝ) - (n : ℝ) * ε| := (Finset.mem_filter.mp hy).2
        have hsq := mul_self_le_mul_self ht.le hty
        simpa [sq, sq_abs] using hsq
    _ ≤ ∑ y : Fin n → α,
          (pmfBlockChannel n W x y).toReal * ((hammingDist x y : ℝ) - (n : ℝ) * ε) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    _ = (n : ℝ) * (ε * (1 - ε)) := sum_hammingDist_sub_sq_symChannel hcard hε0 hε1 x

/-- Operational average-error achievability for $q$-ary symmetric channels: for any finite alphabet
`α` with `2 ≤ Fintype.card α` and crossover probability `ε ∈ [0, 1 - 1 / |α|]`, every rate
`0 ≤ R < (log₂ |α|) * (1 - H_{|α|}(ε))` is achievable under average decoding error on
`symChannel α hcard ε hε0 hε1`. -/
theorem isAchievableDecoderAvgRate_symChannel_of_lt
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε_le : ε ≤ 1 - 1 / (Fintype.card α : ℝ))
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < Real.logb 2 (Fintype.card α : ℝ) *
      (1 - Real.qaryEntropyBase (Fintype.card α) ε)) :
    IsAchievableDecoderAvgRate (symChannel α hcard ε hε0 hε1) R := by
  classical
  let q : ℕ := Fintype.card α
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hcard)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq_gt1
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := Real.logb_pos (by norm_num) hq_gt1
  obtain ⟨x₀⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let W := symChannel α hcard ε hε0 hε1
  have hε_lt : ε < 1 - 1 / (q : ℝ) := by
    by_contra! hge
    have heq : ε = 1 - 1 / (q : ℝ) := le_antisymm hε_le hge
    have hH1 : Real.qaryEntropyBase q ε = 1 := by
      rw [heq]; exact Real.qaryEntropyBase_one_sub_inv hcard
    change R < Real.logb 2 (q : ℝ) * (1 - Real.qaryEntropyBase q ε) at hR
    rw [hH1, sub_self, mul_zero] at hR
    linarith
  let δR : ℝ := Real.logb 2 (q : ℝ) * (1 - Real.qaryEntropyBase q ε) - R
  have hδR : 0 < δR := sub_pos.mpr hR
  have hδq : 0 < δR / (2 * Real.logb 2 (q : ℝ)) := by positivity
  have hcont := (Real.qaryEntropyBase_continuous q).continuousAt (x := ε)
  have hev := hcont.eventually (gt_mem_nhds (by linarith :
    Real.qaryEntropyBase q ε < Real.qaryEntropyBase q ε + δR / (2 * Real.logb 2 (q : ℝ))))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
  let η : ℝ := min (r₀ / 2) ((1 - 1 / (q : ℝ) - ε) / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
  let ρ : ℝ := ε + η
  have hρ_lt : ρ < 1 - 1 / (q : ℝ) := by
    dsimp only [ρ]
    have : η ≤ (1 - 1 / (q : ℝ) - ε) / 2 := min_le_right _ _
    linarith
  have hρ_mem : ρ ∈ Set.Icc (0 : ℝ) (1 - 1 / (q : ℝ)) := ⟨by positivity, hρ_lt.le⟩
  have hHρ_lt :
      Real.qaryEntropyBase q ρ < Real.qaryEntropyBase q ε + δR / (2 * Real.logb 2 (q : ℝ)) := by
    refine hr₀ (y := ρ) ?_
    rw [Real.dist_eq, show ρ - ε = η by ring, abs_of_pos hη_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrate_gap : R + Real.logb 2 (q : ℝ) * (Real.qaryEntropyBase q ρ - 1) ≤ -(δR / 2) := by
    have hmul := mul_lt_mul_of_pos_left hHρ_lt hlogq_pos
    have hsimp : Real.logb 2 (q : ℝ) *
        (Real.qaryEntropyBase q ε + δR / (2 * Real.logb 2 (q : ℝ))) =
        Real.logb 2 (q : ℝ) * Real.qaryEntropyBase q ε + δR / 2 := by
      field_simp [hlogq_pos.ne']
    rw [hsimp] at hmul
    dsimp only [δR] at hmul ⊢
    linarith
  let M : ℕ → ℕ := fun n ↦ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
  have hM_props : ∀ n : ℕ, 1 ≤ M n ∧ (M n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
    intro n
    have hrpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    exact ⟨Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hrpow_ge1),
      by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) * R))]⟩
  have hM_rate : ∀ n : ℕ, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n : ℝ) / (n : ℝ) := by
    intro n hn
    refine ⟨(hM_props n).1, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos]
    have hle : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M n : ℝ) := Nat.le_ceil _
    have hlog := (Real.logb_le_logb (b := 2) (by norm_num)
      (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)).mpr hle
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  let r : ℕ → ℕ := fun n ↦ ⌊ρ * (n : ℝ)⌋₊
  let decFor (n : ℕ) (c : Fin (M n) → (Fin n → α)) : (Fin n → α) → Fin (M n) :=
    fun y ↦ if h : ∃ m : Fin (M n), hammingDist (c m) y ≤ r n then Classical.choose h
      else ⟨0, (hM_props n).1⟩
  have hex_code : ∀ n : ℕ, ∃ c : Fin (M n) → (Fin n → α),
      2 / η < (n : ℝ) →
        avgDecoderErrProb (pmfBlockChannel n W) c (decFor n c) ≤
          1 / (η ^ 2 * (n : ℝ)) + 2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ)) := by
    intro n
    by_cases hn_big : 2 / η < (n : ℝ)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn_big
      have hn1 : 1 ≤ n := by exact_mod_cast hn_pos
      have : Nonempty α := ⟨x₀⟩
      let Q : PMF (Fin n → α) := PMF.uniformFintype (Fin n → α)
      let Pcode : PMF (Fin (M n) → (Fin n → α)) := PMF.pi fun _ ↦ Q
      have hQ_toReal : ∀ z : Fin n → α, (Q z).toReal = ((q : ℝ) ^ n)⁻¹ := fun z ↦ by
        dsimp only [Q, q]
        rw [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_inv,
          Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast]
      have hball_sum : ∀ y : Fin n → α,
          (∑ z : Fin n → α, (Q z).toReal * (if hammingDist z y ≤ r n then (1 : ℝ) else 0)) =
            (TauCeti.hammingBallVolume q n (r n) : ℝ) / (q : ℝ) ^ n := by
        intro y
        simp_rw [hQ_toReal, ← Finset.mul_sum, Finset.sum_boole]
        have hset : (Finset.univ.filter fun z : Fin n → α ↦ hammingDist z y ≤ r n) =
            TauCeti.hammingBall y (r n) := by
          ext z; simp [TauCeti.mem_hammingBall, hammingDist_comm]
        rw [hset, TauCeti.card_hammingBall, Fintype.card_fin, inv_mul_eq_div]
      have htail : ∀ x : Fin n → α,
          (∑ y : Fin n → α, (pmfBlockChannel n W x y).toReal *
            (if r n < hammingDist x y then (1 : ℝ) else 0)) ≤ 1 / (η ^ 2 * (n : ℝ)) := by
        intro x
        have hηn : 2 < η * (n : ℝ) := by
          have := (div_lt_iff₀ hη_pos).mp hn_big
          linarith
        have ht_pos : 0 < (η / 2) * (n : ℝ) := by positivity
        have hsub : (∑ y : Fin n → α, (pmfBlockChannel n W x y).toReal *
            (if r n < hammingDist x y then (1 : ℝ) else 0)) ≤
            ∑ y ∈ Finset.univ.filter (fun y : Fin n → α ↦
              (η / 2) * (n : ℝ) ≤ |(hammingDist x y : ℝ) - (n : ℝ) * ε|),
              (pmfBlockChannel n W x y).toReal := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : r n < hammingDist x y
          · have hr_gt : ρ * (n : ℝ) - 1 < (r n : ℝ) := Nat.sub_one_lt_floor (ρ * (n : ℝ))
            have hd_gt : (r n : ℝ) < (hammingDist x y : ℝ) := by exact_mod_cast hy
            have hd_diff : (η / 2) * (n : ℝ) ≤ |(hammingDist x y : ℝ) - (n : ℝ) * ε| := by
              refine le_trans ?_ (le_abs_self _)
              dsimp only [ρ] at hr_gt
              linarith
            simp [hy, hd_diff]
          · simp only [ite_eq_right hy, mul_zero]
            split_ifs
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
        refine le_trans hsub
          (le_trans (chebyshev_hammingDist_symChannel hcard hε0 hε1 x ht_pos) ?_)
        have hε_prod : ε * (1 - ε) ≤ 1 / 4 := by nlinarith [sq_nonneg (ε - 1 / 2)]
        have hnum : (n : ℝ) * (ε * (1 - ε)) ≤ (n : ℝ) / 4 := by nlinarith
        have hden : ((η / 2) * (n : ℝ)) ^ 2 = η ^ 2 * (n : ℝ) ^ 2 / 4 := by ring
        rw [hden, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hpair_avg : ∀ (m k : Fin (M n)), k ≠ m →
          (∑ c : Fin (M n) → (Fin n → α), (Pcode c).toReal *
            ∑ y : Fin n → α, (pmfBlockChannel n W (c m) y).toReal *
              (if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0)) =
            (TauCeti.hammingBallVolume q n (r n) : ℝ) / (q : ℝ) ^ n := by
        intro m k hkm
        have hswap : (∑ c : Fin (M n) → (Fin n → α), (Pcode c).toReal *
            ∑ y : Fin n → α, (pmfBlockChannel n W (c m) y).toReal *
              (if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0)) =
            ∑ y : Fin n → α, ∑ c : Fin (M n) → (Fin n → α),
              (Pcode c).toReal * ((pmfBlockChannel n W (c m) y).toReal *
                (if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0)) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        rw [hswap]
        have hinner : ∀ y : Fin n → α,
            (∑ c : Fin (M n) → (Fin n → α),
              (Pcode c).toReal * ((pmfBlockChannel n W (c m) y).toReal *
                (if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0))) =
              (∑ x : Fin n → α, (Q x).toReal * (pmfBlockChannel n W x y).toReal) *
                ((TauCeti.hammingBallVolume q n (r n) : ℝ) / (q : ℝ) ^ n) := by
          intro y
          let f : Fin (M n) → (Fin n → α) → ℝ := fun j z ↦
            (Q z).toReal *
              if j = m then (pmfBlockChannel n W z y).toReal
              else if j = k then (if hammingDist z y ≤ r n then (1 : ℝ) else 0)
              else 1
          have hprod_form : (∑ c : Fin (M n) → (Fin n → α),
              (Pcode c).toReal * ((pmfBlockChannel n W (c m) y).toReal *
                (if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0))) =
              ∑ c : Fin (M n) → (Fin n → α), ∏ j : Fin (M n), f j (c j) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            dsimp only [f]
            have hP : (Pcode c).toReal = ∏ j : Fin (M n), (Q (c j)).toReal := by
              rw [PMF.pi_apply, ENNReal.toReal_prod]
            rw [hP, Finset.prod_mul_distrib]
            congr 1
            have hs1 := Finset.mul_prod_erase Finset.univ
              (fun j : Fin (M n) ↦ if j = m then (pmfBlockChannel n W (c j) y).toReal
                else if j = k then (if hammingDist (c j) y ≤ r n then (1 : ℝ) else 0) else 1)
              (Finset.mem_univ m)
            rw [← hs1, ite_eq_left rfl]
            have hk_mem : k ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩
            have hs2 := Finset.mul_prod_erase (Finset.univ.erase m)
              (fun j : Fin (M n) ↦ if j = m then (pmfBlockChannel n W (c j) y).toReal
                else if j = k then (if hammingDist (c j) y ≤ r n then (1 : ℝ) else 0) else 1)
              hk_mem
            rw [← hs2, ite_eq_right hkm, ite_eq_left rfl]
            have h1 : (∏ j ∈ (Finset.univ.erase m).erase k,
                if j = m then (pmfBlockChannel n W (c j) y).toReal
                else if j = k then (if hammingDist (c j) y ≤ r n then (1 : ℝ) else 0) else 1) = 1 :=
              Finset.prod_eq_one fun j hj ↦ by
                have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
                have hjm : j ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [hjm, hjk]
            rw [h1, mul_one]
          rw [hprod_form, ← Fintype.prod_sum f]
          have hs1 := Finset.mul_prod_erase Finset.univ
            (fun j : Fin (M n) ↦ ∑ z : Fin n → α, f j z) (Finset.mem_univ m)
          rw [← hs1]
          have hk_mem : k ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩
          have hs2 := Finset.mul_prod_erase (Finset.univ.erase m)
            (fun j : Fin (M n) ↦ ∑ z : Fin n → α, f j z) hk_mem
          rw [← hs2]
          have h1 : (∏ j ∈ (Finset.univ.erase m).erase k, ∑ z : Fin n → α, f j z) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              dsimp only [f]
              have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
              have hjm : j ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp only [ite_eq_right hjm, ite_eq_right hjk, mul_one]
              exact PMF.sum_toReal_eq_one Q
          rw [h1, mul_one]
          dsimp only [f]
          simp only [ite_true, ite_eq_right hkm]
          rw [hball_sum y]
        simp_rw [hinner, ← Finset.sum_mul]
        have hsum1 : (∑ y : Fin n → α, ∑ x : Fin n → α,
            (Q x).toReal * (pmfBlockChannel n W x y).toReal) = 1 := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
          exact PMF.sum_toReal_eq_one Q
        rw [hsum1, one_mul]
      have hpt_err : ∀ (c : Fin (M n) → (Fin n → α)) (m : Fin (M n)),
          decoderErrProb (pmfBlockChannel n W) c (decFor n c) m ≤
            1 / (η ^ 2 * (n : ℝ)) +
              ∑ k ∈ Finset.univ.erase m, ∑ y : Fin n → α,
                (pmfBlockChannel n W (c m) y).toReal *
                  (if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0) := by
        intro c m
        refine le_trans ?_ (add_le_add (htail (c m)) le_rfl)
        rw [decoderErrProb_def, Finset.sum_comm (s := Finset.univ.erase m),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        by_cases hdec : decFor n c y = m
        · rw [ite_eq_left hdec]
          exact add_nonneg (mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            (mul_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
        · rw [ite_eq_right hdec]
          by_cases hout : r n < hammingDist (c m) y
          · rw [ite_eq_left hout, mul_one]
            exact le_add_of_nonneg_right
              (mul_nonneg ENNReal.toReal_nonneg
                (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
          · have hin : hammingDist (c m) y ≤ r n := le_of_not_gt hout
            have hex : ∃ j : Fin (M n), hammingDist (c j) y ≤ r n := ⟨m, hin⟩
            let j₀ := Classical.choose hex
            have hj₀_spec : hammingDist (c j₀) y ≤ r n := Classical.choose_spec hex
            have hj₀_eq : decFor n c y = j₀ := dite_eq_left hex
            have hj₀_ne : j₀ ≠ m := fun h ↦ hdec (hj₀_eq.trans h)
            have hj₀_mem : j₀ ∈ Finset.univ.erase m :=
              Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩
            have h1_le : (1 : ℝ) ≤ ∑ k ∈ Finset.univ.erase m,
                if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0 := by
              calc
                (1 : ℝ) = if hammingDist (c j₀) y ≤ r n then (1 : ℝ) else 0 :=
                  (ite_eq_left hj₀_spec).symm
                _ ≤ ∑ k ∈ Finset.univ.erase m,
                      if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0 :=
                    Finset.single_le_sum
                      (f := fun k : Fin (M n) ↦ if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0)
                      (fun k _ ↦ by split_ifs <;> norm_num) hj₀_mem
            calc
              (pmfBlockChannel n W (c m) y).toReal
                = (pmfBlockChannel n W (c m) y).toReal * 1 := (mul_one _).symm
              _ ≤ (pmfBlockChannel n W (c m) y).toReal *
                    ∑ k ∈ Finset.univ.erase m,
                      if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0 :=
                  mul_le_mul_of_nonneg_left h1_le ENNReal.toReal_nonneg
              _ ≤ (pmfBlockChannel n W (c m) y).toReal *
                    (if r n < hammingDist (c m) y then (1 : ℝ) else 0) +
                  (pmfBlockChannel n W (c m) y).toReal *
                    ∑ k ∈ Finset.univ.erase m,
                      if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0 :=
                  le_add_of_nonneg_left
                    (mul_nonneg ENNReal.toReal_nonneg (by rw [ite_eq_right hout]))
      have havg_c : (∑ c : Fin (M n) → (Fin n → α),
          (Pcode c).toReal * avgDecoderErrProb (pmfBlockChannel n W) c (decFor n c)) ≤
          1 / (η ^ 2 * (n : ℝ)) + 2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ)) := by
        have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM_props n).1
        have hmsg_avg : ∀ m : Fin (M n),
            (∑ c : Fin (M n) → (Fin n → α),
              (Pcode c).toReal * decoderErrProb (pmfBlockChannel n W) c (decFor n c) m) ≤
              1 / (η ^ 2 * (n : ℝ)) +
                (M n : ℝ) * ((TauCeti.hammingBallVolume q n (r n) : ℝ) / (q : ℝ) ^ n) := by
          intro m
          calc
            (∑ c : Fin (M n) → (Fin n → α),
                (Pcode c).toReal * decoderErrProb (pmfBlockChannel n W) c (decFor n c) m)
              ≤ ∑ c : Fin (M n) → (Fin n → α), (Pcode c).toReal *
                  (1 / (η ^ 2 * (n : ℝ)) +
                    ∑ k ∈ Finset.univ.erase m, ∑ y : Fin n → α,
                      (pmfBlockChannel n W (c m) y).toReal *
                        (if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0)) :=
                Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hpt_err c m)
                  ENNReal.toReal_nonneg
            _ = (∑ c, (Pcode c).toReal) * (1 / (η ^ 2 * (n : ℝ))) +
                  ∑ k ∈ Finset.univ.erase m, ∑ c, (Pcode c).toReal *
                    ∑ y : Fin n → α, (pmfBlockChannel n W (c m) y).toReal *
                      (if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
                congr 1
                exact Finset.sum_comm
            _ = 1 / (η ^ 2 * (n : ℝ)) +
                  ((Finset.univ.erase m).card : ℝ) *
                    ((TauCeti.hammingBallVolume q n (r n) : ℝ) / (q : ℝ) ^ n) := by
                rw [PMF.sum_toReal_eq_one Pcode, one_mul]
                congr 1
                have hcongr : (∑ k ∈ Finset.univ.erase m, ∑ c, (Pcode c).toReal *
                    ∑ y : Fin n → α, (pmfBlockChannel n W (c m) y).toReal *
                      (if hammingDist (c k) y ≤ r n then (1 : ℝ) else 0)) =
                    ∑ _k ∈ Finset.univ.erase m,
                      ((TauCeti.hammingBallVolume q n (r n) : ℝ) / (q : ℝ) ^ n) :=
                  Finset.sum_congr rfl fun k hk ↦ hpair_avg m k (Finset.mem_erase.mp hk).1
                rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 / (η ^ 2 * (n : ℝ)) +
                  (M n : ℝ) * ((TauCeti.hammingBallVolume q n (r n) : ℝ) / (q : ℝ) ^ n) := by
                refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
                  (div_nonneg (Nat.cast_nonneg _) (by positivity)))
                have : (Finset.univ.erase m).card ≤ M n := by
                  calc (Finset.univ.erase m).card ≤ (Finset.univ : Finset (Fin (M n))).card :=
                        Finset.card_le_card (Finset.erase_subset _ _)
                  _ = M n := by simp
                exact_mod_cast this
        have hball_le : (M n : ℝ) * ((TauCeti.hammingBallVolume q n (r n) : ℝ) / (q : ℝ) ^ n) ≤
            2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ)) := by
          have hb := TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase
            (q := q) (n := n) (ρ := ρ) hcard hn1 hρ_mem
          have hqpow : ((q : ℝ) ^ n : ℝ) = (q : ℝ) ^ (n : ℝ) := (Real.rpow_natCast (q : ℝ) n).symm
          have hq_rpow : (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ρ) / (q : ℝ) ^ (n : ℝ) =
              (2 : ℝ) ^ ((n : ℝ) * (Real.logb 2 (q : ℝ) * (Real.qaryEntropyBase q ρ - 1))) := by
            rw [← Real.rpow_sub hq_pos, show (n : ℝ) * Real.qaryEntropyBase q ρ - (n : ℝ) =
              (n : ℝ) * (Real.qaryEntropyBase q ρ - 1) by ring]
            conv_lhs =>
              rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hq_pos]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            ring
          calc
            (M n : ℝ) * ((TauCeti.hammingBallVolume q n (r n) : ℝ) / (q : ℝ) ^ n)
              ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * R)) *
                  ((q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ρ) / (q : ℝ) ^ (n : ℝ)) := by
                rw [hqpow]
                exact mul_le_mul (hM_props n).2
                  (div_le_div_of_nonneg_right hb (by positivity)) (by positivity) (by positivity)
            _ = 2 * (2 : ℝ) ^
                  ((n : ℝ) * (R + Real.logb 2 (q : ℝ) * (Real.qaryEntropyBase q ρ - 1))) := by
                rw [hq_rpow, mul_assoc, ← Real.rpow_add (by norm_num)]
                congr 2
                ring
            _ ≤ 2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ)) := by
                refine mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
                nlinarith
        calc
          (∑ c : Fin (M n) → (Fin n → α),
              (Pcode c).toReal * avgDecoderErrProb (pmfBlockChannel n W) c (decFor n c))
            = (∑ m : Fin (M n), ∑ c, (Pcode c).toReal *
                decoderErrProb (pmfBlockChannel n W) c (decFor n c) m) / (M n : ℝ) := by
              have h1 : ∀ c : Fin (M n) → (Fin n → α),
                  (Pcode c).toReal * avgDecoderErrProb (pmfBlockChannel n W) c (decFor n c) =
                    (∑ m : Fin (M n),
                      (Pcode c).toReal * decoderErrProb (pmfBlockChannel n W) c (decFor n c) m) /
                      (M n : ℝ) := by
                intro c
                rw [avgDecoderErrProb_def, ← mul_div_assoc, Finset.mul_sum]
              simp_rw [h1, ← Finset.sum_div]
              rw [Finset.sum_comm]
          _ ≤ (∑ _m : Fin (M n), (1 / (η ^ 2 * (n : ℝ)) +
                2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ)))) / (M n : ℝ) := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦
                le_trans (hmsg_avg m) (add_le_add le_rfl hball_le)) hMn_pos.le
          _ = 1 / (η ^ 2 * (n : ℝ)) + 2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_div_cancel_left₀ _ hMn_pos.ne']
      by_contra! hall
      have hgt : 1 / (η ^ 2 * (n : ℝ)) + 2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ)) <
          ∑ c : Fin (M n) → (Fin n → α),
            (Pcode c).toReal * avgDecoderErrProb (pmfBlockChannel n W) c (decFor n c) := by
        obtain ⟨c₀, hc₀⟩ := Pcode.support_nonempty
        have hc₀_pos : 0 < (Pcode c₀).toReal :=
          ENNReal.toReal_pos hc₀ (PMF.apply_ne_top Pcode c₀)
        let U := 1 / (η ^ 2 * (n : ℝ)) + 2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ))
        calc
          U = (∑ c, (Pcode c).toReal) * U := by rw [PMF.sum_toReal_eq_one Pcode, one_mul]
          _ = ∑ c, (Pcode c).toReal * U := Finset.sum_mul _ _ _
          _ < ∑ c, (Pcode c).toReal * avgDecoderErrProb (pmfBlockChannel n W) c (decFor n c) := by
              refine Finset.sum_lt_sum (fun c _ ↦ mul_le_mul_of_nonneg_left
                (hall c).2.le ENNReal.toReal_nonneg) ⟨c₀, Finset.mem_univ c₀, ?_⟩
              exact mul_lt_mul_of_pos_left (hall c₀).2 hc₀_pos
      linarith
    · exact ⟨fun _ _ ↦ x₀, fun h ↦ False.elim (hn_big h)⟩
  let c : ∀ n, Fin (M n) → (Fin n → α) := fun n ↦ Classical.choose (hex_code n)
  let g : ∀ n, (Fin n → α) → Fin (M n) := fun n ↦ decFor n (c n)
  refine ⟨hR0, M, c, g, hM_rate, ?_⟩
  have ht1 : Tendsto (fun n : ℕ ↦ 1 / (η ^ 2 * (n : ℝ))) atTop (nhds 0) := by
    have hfun : (fun n : ℕ ↦ 1 / (η ^ 2 * (n : ℝ))) =
        fun n : ℕ ↦ (1 / η ^ 2) * (1 / (n : ℝ)) := by funext n; ring
    rw [hfun, show (0 : ℝ) = (1 / η ^ 2) * 0 by ring]
    exact tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
  have ht2 : Tendsto (fun n : ℕ ↦ 2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ))) atTop (nhds 0) := by
    have hbase : (fun n : ℕ ↦ (2 : ℝ) ^ (-(δR / 2) * (n : ℝ))) =
        fun n : ℕ ↦ ((2 : ℝ) ^ (-(δR / 2))) ^ n := by
      funext n
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(δR / 2))) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (0 : ℝ) = 2 * 0 by ring]
    refine tendsto_const_nhds.mul ?_
    rw [hbase]
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht_sum : Tendsto (fun n : ℕ ↦ 1 / (η ^ 2 * (n : ℝ)) +
      2 * (2 : ℝ) ^ (-(δR / 2) * (n : ℝ))) atTop (nhds 0) := by
    rw [show (0 : ℝ) = 0 + 0 by ring]
    exact ht1.add ht2
  refine squeeze_zero' (Eventually.of_forall fun n ↦ avgDecoderErrProb_nonneg _ _ _) ?_ ht_sum
  filter_upwards [eventually_gt_atTop (Nat.floor (2 / η) + 1)] with n hn
  have hn_big : 2 / η < (n : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one (2 / η)) (by exact_mod_cast hn.le)
  exact Classical.choose_spec (hex_code n) hn_big

/-- Operational average-error converse for $q$-ary symmetric channels: for any finite alphabet `α`
with `2 ≤ Fintype.card α` and crossover probability `ε ∈ [0, 1 - 1 / |α|]`, every rate achievable
under average decoding error on `symChannel α hcard ε hε0 hε1` satisfies
`R ≤ (log₂ |α|) * (1 - H_{|α|}(ε))`. -/
theorem isAchievableDecoderAvgRate_symChannel_le
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε_le : ε ≤ 1 - 1 / (Fintype.card α : ℝ)) {R : ℝ}
    (h : IsAchievableDecoderAvgRate (symChannel α hcard ε hε0 hε1) R) :
    R ≤ Real.logb 2 (Fintype.card α : ℝ) *
      (1 - Real.qaryEntropyBase (Fintype.card α) ε) := by
  classical
  let q : ℕ := Fintype.card α
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hcard)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq_gt1
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
  let W := symChannel α hcard ε hε0 hε1
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · rw [Real.qaryEntropyBase_zero, sub_zero, mul_one]
    exact isAchievableDecoderAvgRate_le_logb_card h
  rcases eq_or_lt_of_le hε_le with hε_eq | hε_lt
  · change R ≤ Real.logb 2 (q : ℝ) * (1 - Real.qaryEntropyBase q ε)
    rw [hε_eq, Real.qaryEntropyBase_one_sub_inv hcard, sub_self, mul_zero]
    rcases h with ⟨_, M, c, g, hM, herr⟩
    obtain ⟨n, herr_n, hn1⟩ :=
      ((herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (eventually_ge_atTop 1)).exists
    have hflat : ∀ (x y : Fin n → α),
        (pmfBlockChannel n W x y).toReal = (1 / (q : ℝ)) ^ n := by
      intro x y
      dsimp only [W]
      rw [toReal_pmfBlockChannel_symChannel hcard hε0 hε1]
      change (1 - ε) ^ (n - hammingDist x y) * (ε / ((q - 1 : ℕ) : ℝ)) ^ hammingDist x y =
        (1 / (q : ℝ)) ^ n
      have h1 : 1 - ε = 1 / (q : ℝ) := by rw [hε_eq]; ring
      have h2 : ε / ((q - 1 : ℕ) : ℝ) = 1 / (q : ℝ) := by
        rw [hε_eq, hq1_cast]
        change (1 - 1 / (q : ℝ)) / ((q : ℝ) - 1) = 1 / (q : ℝ)
        field_simp [hq_pos.ne', hq1_pos.ne']
      rw [h1, h2, ← pow_add, Nat.sub_add_cancel (hammingDist_le_card_fintype.trans (by simp))]
    have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM n hn1).1
    have hsum_one : (M n : ℝ) * (1 - avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n)) = 1 := by
      have h1 : ∀ m : Fin (M n),
          1 - decoderErrProb (pmfBlockChannel n W) (c n) (g n) m =
            ∑ _y ∈ Finset.univ.filter (fun y ↦ g n y = m), (1 / (q : ℝ)) ^ n := by
        intro m
        calc
          1 - decoderErrProb (pmfBlockChannel n W) (c n) (g n) m
            = (∑ y : Fin n → α, (pmfBlockChannel n W (c n m) y).toReal) -
                ∑ y : Fin n → α, if g n y = m then 0 else
                  (pmfBlockChannel n W (c n m) y).toReal := by
              rw [PMF.sum_toReal_eq_one, decoderErrProb_def]
          _ = ∑ y : Fin n → α,
                if g n y = m then (pmfBlockChannel n W (c n m) y).toReal else 0 := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              split_ifs <;> ring
          _ = ∑ y ∈ Finset.univ.filter (fun y ↦ g n y = m),
                (pmfBlockChannel n W (c n m) y).toReal := by
              rw [Finset.sum_filter]
          _ = ∑ _y ∈ Finset.univ.filter (fun y ↦ g n y = m), (1 / (q : ℝ)) ^ n :=
              Finset.sum_congr rfl fun y _ ↦ hflat (c n m) y
      have havg : (M n : ℝ) * avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n) =
          ∑ m : Fin (M n), decoderErrProb (pmfBlockChannel n W) (c n) (g n) m := by
        rw [avgDecoderErrProb_def]; field_simp [hMn_pos.ne']
      calc
        (M n : ℝ) * (1 - avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n))
          = (∑ _m : Fin (M n), (1 : ℝ)) -
              ∑ m : Fin (M n), decoderErrProb (pmfBlockChannel n W) (c n) (g n) m := by
            rw [mul_sub, mul_one, havg]; simp
        _ = ∑ m : Fin (M n), (1 - decoderErrProb (pmfBlockChannel n W) (c n) (g n) m) := by
            rw [← Finset.sum_sub_distrib]
        _ = ∑ m : Fin (M n), ∑ _y ∈ Finset.univ.filter (fun y ↦ g n y = m), (1 / (q : ℝ)) ^ n :=
            Finset.sum_congr rfl fun m _ ↦ h1 m
        _ = (∑ m : Fin (M n), ((Finset.univ.filter (fun y ↦ g n y = m)).card : ℝ)) *
              (1 / (q : ℝ)) ^ n := by simp [Finset.sum_mul]
        _ = (((Finset.univ : Finset (Fin n → α)).card : ℕ) : ℝ) * (1 / (q : ℝ)) ^ n := by
            congr 1
            exact_mod_cast (Finset.card_eq_sum_card_fiberwise
              (f := g n) (s := Finset.univ) (t := Finset.univ)
              (fun y _ ↦ Finset.mem_univ _)).symm
        _ = 1 := by
            simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
              ← mul_pow]
            change ((q : ℝ) * (1 / (q : ℝ))) ^ n = 1
            rw [mul_one_div_cancel hq_pos.ne', one_pow]
    have hMn_lt2 : (M n : ℝ) < 2 := by
      dsimp only [W] at hsum_one
      nlinarith
    have hMn_eq1 : M n = 1 := by
      have hlt : M n < 2 := by exact_mod_cast hMn_lt2
      have hge := (hM n hn1).1
      omega
    have hR_le := (hM n hn1).2
    rw [hMn_eq1, Nat.cast_one, Real.logb_one, zero_div] at hR_le
    exact hR_le
  · rcases h with ⟨_, M, c, g, hM, herr⟩
    change R ≤ Real.logb 2 (q : ℝ) * (1 - Real.qaryEntropyBase q ε)
    by_contra! hgt
    have hinv_pos : 0 < 1 / (q : ℝ) := by positivity
    have h1mε_pos : 0 < 1 - ε := by linarith
    let denom : ℝ := ((q : ℝ) - 1) * (1 - ε)
    have hdenom_pos : 0 < denom := mul_pos hq1_pos h1mε_pos
    have hε_lt_denom : ε < denom := by
      have hid : denom - ε = (q : ℝ) * (1 - 1 / (q : ℝ) - ε) := by
        dsimp only [denom]
        field_simp [hq_pos.ne']
        ring
      have hpos : 0 < (q : ℝ) * (1 - 1 / (q : ℝ) - ε) := mul_pos hq_pos (by linarith)
      linarith
    have hratio_gt1 : 1 < denom / ε := (one_lt_div hε_pos).mpr hε_lt_denom
    let L : ℝ := Real.logb 2 (denom / ε)
    have hL_pos : 0 < L := Real.logb_pos (by norm_num) hratio_gt1
    let gap : ℝ := R - Real.logb 2 (q : ℝ) * (1 - Real.qaryEntropyBase q ε)
    have hgap : 0 < gap := sub_pos.mpr hgt
    let η : ℝ := min (ε / 2) (gap / (2 * (1 + L)))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    let B : ℝ := (1 - ε) * (ε / denom) ^ (ε - η)
    have hB_pos : 0 < B := mul_pos h1mε_pos (Real.rpow_pos_of_pos (div_pos hε_pos hdenom_pos) _)
    have hlogqB : Real.logb 2 ((q : ℝ) * B) =
        Real.logb 2 (q : ℝ) * (1 - Real.qaryEntropyBase q ε) + η * L := by
      have hchg : ∀ x : ℝ, Real.logb 2 x = Real.logb 2 (q : ℝ) * Real.logb (q : ℝ) x := fun x ↦ by
        rw [Real.logb, Real.logb, Real.logb]
        have hlogq_ne : Real.log (q : ℝ) ≠ 0 :=
          Real.log_ne_zero_of_pos_of_ne_one hq_pos hq_gt1.ne'
        field_simp [hlogq_ne]
      dsimp only [B, L, denom]
      rw [hchg ((q : ℝ) * ((1 - ε) * (ε / (((q : ℝ) - 1) * (1 - ε))) ^ (ε - η))),
        hchg ((((q : ℝ) - 1) * (1 - ε)) / ε),
        Real.logb_mul hq_pos.ne'
          (mul_pos h1mε_pos
            (Real.rpow_pos_of_pos (div_pos hε_pos (mul_pos hq1_pos h1mε_pos)) _)).ne',
        Real.logb_self_eq_one hq_gt1,
        Real.logb_mul h1mε_pos.ne'
          (Real.rpow_pos_of_pos (div_pos hε_pos (mul_pos hq1_pos h1mε_pos)) _).ne',
        Real.logb_rpow_eq_mul_logb_of_pos (div_pos hε_pos (mul_pos hq1_pos h1mε_pos)),
        Real.logb_div hε_pos.ne' (mul_pos hq1_pos h1mε_pos).ne',
        Real.logb_div (mul_pos hq1_pos h1mε_pos).ne' hε_pos.ne',
        Real.logb_mul hq1_pos.ne' h1mε_pos.ne',
        Real.qaryEntropyBase_eq_logb]
      ring
    have hpt_le : ∀ (n : ℕ) (x y : Fin n → α),
        (ε - η) * (n : ℝ) ≤ (hammingDist x y : ℝ) →
          (pmfBlockChannel n W x y).toReal ≤ B ^ n := by
      intro n x y hd_ge
      dsimp only [W]
      rw [toReal_pmfBlockChannel_symChannel hcard hε0 hε1]
      change (1 - ε) ^ (n - hammingDist x y) * (ε / ((q - 1 : ℕ) : ℝ)) ^ hammingDist x y ≤ B ^ n
      rw [hq1_cast]
      have hd_le : hammingDist x y ≤ n :=
        hammingDist_le_card_fintype.trans (by simp)
      have hpow_eq : (1 - ε) ^ (n - hammingDist x y) * (ε / ((q : ℝ) - 1)) ^ hammingDist x y =
          (1 - ε) ^ n * (ε / denom) ^ hammingDist x y := by
        dsimp only [denom]
        rw [div_pow, div_pow, mul_pow]
        have h1 : (1 - ε) ^ n = (1 - ε) ^ (n - hammingDist x y) * (1 - ε) ^ hammingDist x y := by
          rw [← pow_add, Nat.sub_add_cancel hd_le]
        rw [h1]
        field_simp [pow_ne_zero (hammingDist x y) hq1_pos.ne',
          pow_ne_zero (hammingDist x y) h1mε_pos.ne']
      rw [hpow_eq, ← Real.rpow_natCast (ε / denom) (hammingDist x y)]
      have hbase_le1 : ε / denom ≤ 1 := (div_le_one hdenom_pos).mpr hε_lt_denom.le
      have hrpow_le : (ε / denom) ^ (hammingDist x y : ℝ) ≤
          (ε / denom) ^ ((ε - η) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hε_pos hdenom_pos) hbase_le1 hd_ge
      calc
        (1 - ε) ^ n * (ε / denom) ^ (hammingDist x y : ℝ)
          ≤ (1 - ε) ^ n * (ε / denom) ^ ((ε - η) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg h1mε_pos.le n)
        _ = B ^ n := by
            dsimp only [B]
            rw [mul_pow, Real.rpow_mul (div_nonneg hε_pos.le hdenom_pos.le),
              Real.rpow_natCast]
    have ht_tail : Tendsto (fun n : ℕ ↦ 1 / (4 * η ^ 2 * (n : ℝ))) atTop (nhds 0) := by
      have hfun : (fun n : ℕ ↦ 1 / (4 * η ^ 2 * (n : ℝ))) =
          fun n : ℕ ↦ (1 / (4 * η ^ 2)) * (1 / (n : ℝ)) := by funext n; ring
      rw [hfun, show (0 : ℝ) = (1 / (4 * η ^ 2)) * 0 by ring]
      exact tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
    have hev := ((herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (ht_tail.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
      (eventually_ge_atTop (max 1 (Nat.ceil (1 / η))))
    obtain ⟨n, ⟨herr_n, htail_n⟩, hn_ge⟩ := hev.exists
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h1_div_n : 1 / (n : ℝ) ≤ η := by
      have : 1 / η ≤ (n : ℝ) := le_trans (Nat.le_ceil _)
        (by exact_mod_cast le_trans (le_max_right _ _) hn_ge)
      exact (div_le_iff₀ hn_pos).mpr (((div_le_iff₀ hη_pos).mp this).trans_eq (mul_comm _ _))
    have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM n hn1).1
    have hpack : (M n : ℝ) * (1 - avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n)) ≤
        (M n : ℝ) * (1 / (4 * η ^ 2 * (n : ℝ))) + ((q : ℝ) * B) ^ n := by
      have hmsg : ∀ m : Fin (M n),
          1 - decoderErrProb (pmfBlockChannel n W) (c n) (g n) m ≤
            1 / (4 * η ^ 2 * (n : ℝ)) +
              ((Finset.univ.filter (fun y ↦ g n y = m)).card : ℝ) * B ^ n := by
        intro m
        have h1 : 1 - decoderErrProb (pmfBlockChannel n W) (c n) (g n) m =
            ∑ y ∈ Finset.univ.filter (fun y ↦ g n y = m),
              (pmfBlockChannel n W (c n m) y).toReal := by
          rw [decoderErrProb_def, ← PMF.sum_toReal_eq_one (pmfBlockChannel n W (c n m)),
            ← Finset.sum_sub_distrib, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> ring
        rw [h1, ← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun y ↦ g n y = m))
          (fun y ↦ (ε - η) * (n : ℝ) ≤ (hammingDist (c n m) y : ℝ)), add_comm]
        refine add_le_add ?_ ?_
        · have hsub : (∑ y ∈ (Finset.univ.filter (fun y ↦ g n y = m)).filter
              (fun y ↦ ¬ (ε - η) * (n : ℝ) ≤ (hammingDist (c n m) y : ℝ)),
              (pmfBlockChannel n W (c n m) y).toReal) ≤
              ∑ y ∈ Finset.univ.filter (fun y : Fin n → α ↦
                η * (n : ℝ) ≤ |(hammingDist (c n m) y : ℝ) - (n : ℝ) * ε|),
                (pmfBlockChannel n W (c n m) y).toReal := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_)
              (fun _ _ _ ↦ ENNReal.toReal_nonneg)
            have hlt : (hammingDist (c n m) y : ℝ) < (ε - η) * (n : ℝ) :=
              lt_of_not_ge (Finset.mem_filter.mp hy).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ y, le_trans ?_ (neg_le_abs _)⟩
            linarith
          refine le_trans hsub (le_trans
            (chebyshev_hammingDist_symChannel hcard hε0 hε1 (c n m) (by positivity)) ?_)
          have hε_prod : ε * (1 - ε) ≤ 1 / 4 := by nlinarith [sq_nonneg (ε - 1 / 2)]
          have hnum : (n : ℝ) * (ε * (1 - ε)) ≤ (n : ℝ) / 4 := by nlinarith
          have hden : (η * (n : ℝ)) ^ 2 = η ^ 2 * (n : ℝ) ^ 2 := by ring
          rw [hden, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · let S_m := (Finset.univ.filter (fun y ↦ g n y = m)).filter
            (fun y ↦ (ε - η) * (n : ℝ) ≤ (hammingDist (c n m) y : ℝ))
          calc
            (∑ y ∈ S_m, (pmfBlockChannel n W (c n m) y).toReal)
              ≤ ∑ _y ∈ S_m, B ^ n :=
                Finset.sum_le_sum fun y hy ↦ hpt_le n (c n m) y (Finset.mem_filter.mp hy).2
            _ = (S_m.card : ℝ) * B ^ n := by simp
            _ ≤ ((Finset.univ.filter (fun y ↦ g n y = m)).card : ℝ) * B ^ n := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB_pos.le n)
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have havg : (M n : ℝ) * avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n) =
          ∑ m : Fin (M n), decoderErrProb (pmfBlockChannel n W) (c n) (g n) m := by
        rw [avgDecoderErrProb_def]; field_simp [hMn_pos.ne']
      calc
        (M n : ℝ) * (1 - avgDecoderErrProb (pmfBlockChannel n W) (c n) (g n))
          = (∑ _m : Fin (M n), (1 : ℝ)) -
              ∑ m : Fin (M n), decoderErrProb (pmfBlockChannel n W) (c n) (g n) m := by
            rw [mul_sub, mul_one, havg]; simp
        _ = ∑ m : Fin (M n), (1 - decoderErrProb (pmfBlockChannel n W) (c n) (g n) m) := by
            rw [← Finset.sum_sub_distrib]
        _ ≤ ∑ m : Fin (M n), (1 / (4 * η ^ 2 * (n : ℝ)) +
              ((Finset.univ.filter (fun y ↦ g n y = m)).card : ℝ) * B ^ n) :=
            Finset.sum_le_sum fun m _ ↦ hmsg m
        _ = (M n : ℝ) * (1 / (4 * η ^ 2 * (n : ℝ))) +
              (∑ m : Fin (M n), ((Finset.univ.filter (fun y ↦ g n y = m)).card : ℝ)) * B ^ n := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]; simp
        _ = (M n : ℝ) * (1 / (4 * η ^ 2 * (n : ℝ))) +
              (((Finset.univ : Finset (Fin n → α)).card : ℕ) : ℝ) * B ^ n := by
            congr 2
            exact_mod_cast (Finset.card_eq_sum_card_fiberwise
              (f := g n) (s := Finset.univ) (t := Finset.univ)
              (fun y _ ↦ Finset.mem_univ _)).symm
        _ = (M n : ℝ) * (1 / (4 * η ^ 2 * (n : ℝ))) + ((q : ℝ) * B) ^ n := by
            simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
              mul_pow]
            rfl
    have hMn_le : (M n : ℝ) ≤ 2 * ((q : ℝ) * B) ^ n := by
      dsimp only [W] at hpack
      nlinarith
    have hlog_le : Real.logb 2 (M n : ℝ) ≤ 1 + (n : ℝ) * Real.logb 2 ((q : ℝ) * B) := by
      have h1 := (Real.logb_le_logb (b := 2) (by norm_num) hMn_pos (by positivity)).mpr hMn_le
      rw [Real.logb_mul (by norm_num) (pow_ne_zero n (by positivity)),
        Real.logb_self_eq_one (by norm_num), Real.logb_pow] at h1
      exact h1
    have hR_le : R ≤ 1 / (n : ℝ) + Real.logb 2 ((q : ℝ) * B) := by
      have h3 : R * (n : ℝ) ≤ Real.logb 2 (M n : ℝ) := (le_div_iff₀ hn_pos).mp (hM n hn1).2
      have h4 : (1 / (n : ℝ) + Real.logb 2 ((q : ℝ) * B)) * (n : ℝ) =
          1 + (n : ℝ) * Real.logb 2 ((q : ℝ) * B) := by field_simp [hn_pos.ne']
      have h5 : R * (n : ℝ) ≤ (1 / (n : ℝ) + Real.logb 2 ((q : ℝ) * B)) * (n : ℝ) := by linarith
      exact le_of_mul_le_mul_right h5 hn_pos
    rw [hlogqB] at hR_le
    have hη_bound : η * (1 + L) ≤ gap / 2 := by
      have : η ≤ gap / (2 * (1 + L)) := min_le_right _ _
      have h1L : 0 < 1 + L := by linarith
      calc
        η * (1 + L) ≤ (gap / (2 * (1 + L))) * (1 + L) := mul_le_mul_of_nonneg_right this h1L.le
        _ = gap / 2 := by field_simp [h1L.ne']
    dsimp only [gap] at hη_bound hgap
    nlinarith

/-- Exact operational average-error capacity of a $q$-ary symmetric channel on
`ε ∈ [0, 1 - 1 / |α|]`:
`decoderAvgCapacity (symChannel α hcard ε hε0 hε1) = (log₂ |α|) * (1 - H_{|α|}(ε))`. -/
theorem decoderAvgCapacity_symChannel
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε_le : ε ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    decoderAvgCapacity (symChannel α hcard ε hε0 hε1) =
      Real.logb 2 (Fintype.card α : ℝ) *
        (1 - Real.qaryEntropyBase (Fintype.card α) ε) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let W := symChannel α hcard ε hε0 hε1
  let C := Real.logb 2 (Fintype.card α : ℝ) *
    (1 - Real.qaryEntropyBase (Fintype.card α) ε)
  rw [decoderAvgCapacity_def]
  refine le_antisymm
    (csSup_le ⟨0, isAchievableDecoderAvgRate_zero W⟩ fun R hR ↦
      isAchievableDecoderAvgRate_symChannel_le hcard hε0 hε1 hε_le hR) ?_
  have hlog_nonneg : 0 ≤ Real.logb 2 (Fintype.card α : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ Fintype.card α))
  have hcap_nonneg : 0 ≤ C :=
    mul_nonneg hlog_nonneg (sub_nonneg.mpr (Real.qaryEntropyBase_le_one hcard hε0 hε1))
  rcases eq_or_lt_of_le hcap_nonneg with heq | hpos
  · change C ≤ _
    rw [← heq]
    exact le_csSup (bddAbove_isAchievableDecoderAvgRate W) (isAchievableDecoderAvgRate_zero W)
  · refine le_of_forall_lt fun R hR ↦ ?_
    rcases lt_or_ge R 0 with hneg | hR0
    · exact lt_of_lt_of_le hneg
        (le_csSup (bddAbove_isAchievableDecoderAvgRate W) (isAchievableDecoderAvgRate_zero W))
    · have hmid1 : R < (R + C) / 2 := by linarith
      have hmid2 : (R + C) / 2 < C := by linarith
      exact lt_of_lt_of_le hmid1
        (le_csSup (bddAbove_isAchievableDecoderAvgRate W)
          (isAchievableDecoderAvgRate_symChannel_of_lt hcard hε0 hε1 hε_le (by linarith) hmid2))

end QarySymmetricCapacity

/-! ### Operational capacity of the binary symmetric channel across `[0, 1]` -/

section BinarySymmetricCapacity

private theorem qaryEntropyBase_two_one_sub (ε : ℝ) :
    Real.qaryEntropyBase 2 (1 - ε) = Real.qaryEntropyBase 2 ε := by
  rw [Real.qaryEntropyBase_eq_logb, Real.qaryEntropyBase_eq_logb]
  have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h21, Real.logb_one, mul_zero, mul_zero, zero_sub, zero_sub, sub_sub_cancel]
  ring

private def flipBoolVec {n : ℕ} (y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ !(y i)

private def flipBoolVecEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flipBoolVec
  invFun := flipBoolVec
  left_inv y := by funext i; simp [flipBoolVec]
  right_inv y := by funext i; simp [flipBoolVec]

private theorem pmfBlockChannel_symChannel_bool_flip
    {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Fin n → Bool) :
    pmfBlockChannel n (symChannel Bool (by decide) ε hε0 hε1) x (flipBoolVec y) =
      pmfBlockChannel n (symChannel Bool (by decide) (1 - ε)
        (sub_nonneg.mpr hε1) (sub_le_self _ hε0)) x y := by
  rw [pmfBlockChannel_apply_word, pmfBlockChannel_apply_word]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [symChannel_apply, symChannel_apply]
  have hcard1 : ((Fintype.card Bool - 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hcard1, div_one, div_one, sub_sub_cancel]
  dsimp only [flipBoolVec]
  rcases Bool.dichotomy (x i) with hx | hx <;> rcases Bool.dichotomy (y i) with hy | hy <;>
    simp [hx, hy]

private theorem isAchievableDecoderAvgRate_symChannel_bool_one_sub
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R : ℝ}
    (h : IsAchievableDecoderAvgRate (symChannel Bool (by decide) (1 - ε)
      (sub_nonneg.mpr hε1) (sub_le_self _ hε0)) R) :
    IsAchievableDecoderAvgRate (symChannel Bool (by decide) ε hε0 hε1) R := by
  rcases h with ⟨hR0, M, c, g, hM, herr⟩
  let g' : ∀ n, (Fin n → Bool) → Fin (M n) := fun n y ↦ g n (flipBoolVec y)
  refine ⟨hR0, M, c, g', hM, ?_⟩
  have heq : ∀ n, avgDecoderErrProb (pmfBlockChannel n (symChannel Bool (by decide) ε hε0 hε1))
      (c n) (g' n) =
      avgDecoderErrProb (pmfBlockChannel n (symChannel Bool (by decide) (1 - ε)
        (sub_nonneg.mpr hε1) (sub_le_self _ hε0))) (c n) (g n) := by
    intro n
    rw [avgDecoderErrProb_def, avgDecoderErrProb_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [decoderErrProb_def, decoderErrProb_def]
    refine (Equiv.sum_comp (flipBoolVecEquiv n)
      (fun y ↦ if g' n y = m then 0 else
        (pmfBlockChannel n (symChannel Bool (by decide) ε hε0 hε1) (c n m) y).toReal)).symm.trans
      (Finset.sum_congr rfl fun y _ ↦ ?_)
    have hinv : g' n ((flipBoolVecEquiv n) y) = g n y := by
      have hff : flipBoolVec (flipBoolVec y) = y := by funext i; simp [flipBoolVec]
      exact congrArg (g n) hff
    have hprob := pmfBlockChannel_symChannel_bool_flip hε0 hε1 (c n m) y
    change pmfBlockChannel n (symChannel Bool (by decide) ε hε0 hε1) (c n m)
        ((flipBoolVecEquiv n) y) = _ at hprob
    rw [hinv, hprob]
  simp_rw [heq]
  exact herr

/-- The binary specialization `symChannel Bool (by decide) ε hε0 hε1` coincides with canonical
`InformationTheory.binarySymmetricChannel ε hε0 hε1`. -/
theorem symChannel_bool_eq_binarySymmetricChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    symChannel Bool (by decide) ε hε0 hε1 = binarySymmetricChannel ε hε0 hε1 := by
  funext x
  ext y
  rw [symChannel_apply, binarySymmetricChannel_apply]
  have hcard1 : ((Fintype.card Bool - 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hcard1, div_one]
  split_ifs <;> rfl

/-- Operational average-error achievability for the binary symmetric channel: every rate
`0 ≤ R < 1 - H_2(ε)` is achievable under average decoding error on
`symChannel Bool (by decide) ε hε0 hε1`. -/
theorem isAchievableDecoderAvgRate_symChannel_bool_of_lt
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < 1 - Real.qaryEntropyBase 2 ε) :
    IsAchievableDecoderAvgRate (symChannel Bool (by decide) ε hε0 hε1) R := by
  have hcard_eq : Fintype.card Bool = 2 := Fintype.card_bool
  have hlog2 : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
    rw [hcard_eq, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hthresh : 1 - 1 / (Fintype.card Bool : ℝ) = 1 / 2 := by
    rw [hcard_eq, Nat.cast_ofNat]; norm_num
  rcases le_or_gt ε (1 / 2) with hle | hgt
  · refine isAchievableDecoderAvgRate_symChannel_of_lt (by decide) hε0 hε1
      (hthresh.symm ▸ hle) hR0 ?_
    rwa [hlog2, hcard_eq, one_mul]
  · refine isAchievableDecoderAvgRate_symChannel_bool_one_sub hε0 hε1 ?_
    refine isAchievableDecoderAvgRate_symChannel_of_lt (by decide)
      (sub_nonneg.mpr hε1) (sub_le_self _ hε0)
      (by rw [hthresh]; linarith) hR0 ?_
    rwa [hlog2, hcard_eq, one_mul, qaryEntropyBase_two_one_sub]

/-- Operational average-error converse for the binary symmetric channel: every rate achievable
under average decoding error on `symChannel Bool (by decide) ε hε0 hε1` satisfies `R ≤
  1 - H_2(ε)`. -/
theorem isAchievableDecoderAvgRate_symChannel_bool_le
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R : ℝ}
    (h : IsAchievableDecoderAvgRate (symChannel Bool (by decide) ε hε0 hε1) R) :
    R ≤ 1 - Real.qaryEntropyBase 2 ε := by
  have hcard_eq : Fintype.card Bool = 2 := Fintype.card_bool
  have hlog2 : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
    rw [hcard_eq, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hthresh : 1 - 1 / (Fintype.card Bool : ℝ) = 1 / 2 := by
    rw [hcard_eq, Nat.cast_ofNat]; norm_num
  rcases le_or_gt ε (1 / 2) with hle | hgt
  · have hle_q := isAchievableDecoderAvgRate_symChannel_le (by decide) hε0 hε1
      (hthresh.symm ▸ hle) h
    rwa [hlog2, hcard_eq, one_mul] at hle_q
  · have h' : IsAchievableDecoderAvgRate
        (symChannel Bool (by decide) (1 - ε) (sub_nonneg.mpr hε1) (sub_le_self _ hε0)) R := by
      have heq : symChannel Bool (by decide) ε hε0 hε1 =
          symChannel Bool (by decide) (1 - (1 - ε)) (by linarith) (by linarith) := by
        funext x; ext y; simp [symChannel_apply]
      rw [heq] at h
      exact isAchievableDecoderAvgRate_symChannel_bool_one_sub
        (sub_nonneg.mpr hε1) (sub_le_self _ hε0) h
    have hle_q := isAchievableDecoderAvgRate_symChannel_le (by decide)
      (sub_nonneg.mpr hε1) (sub_le_self _ hε0) (by rw [hthresh]; linarith) h'
    rwa [hlog2, hcard_eq, one_mul, qaryEntropyBase_two_one_sub] at hle_q

/-- Exact operational average-error capacity of the binary symmetric channel across `[0, 1]`:
`decoderAvgCapacity (symChannel Bool (by decide) ε hε0 hε1) = 1 - H_2(ε)`. -/
theorem decoderAvgCapacity_symChannel_bool
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    decoderAvgCapacity (symChannel Bool (by decide) ε hε0 hε1) =
      1 - Real.qaryEntropyBase 2 ε := by
  let W := symChannel Bool (by decide) ε hε0 hε1
  rw [decoderAvgCapacity_def]
  refine le_antisymm
    (csSup_le ⟨0, isAchievableDecoderAvgRate_zero W⟩ fun R hR ↦
      isAchievableDecoderAvgRate_symChannel_bool_le hε0 hε1 hR) ?_
  have hcap_nonneg : 0 ≤ 1 - Real.qaryEntropyBase 2 ε :=
    sub_nonneg.mpr (Real.qaryEntropyBase_le_one (le_refl 2) hε0 hε1)
  rcases eq_or_lt_of_le hcap_nonneg with heq | hpos
  · rw [← heq]
    exact le_csSup (bddAbove_isAchievableDecoderAvgRate W) (isAchievableDecoderAvgRate_zero W)
  · refine le_of_forall_lt fun R hR ↦ ?_
    rcases lt_or_ge R 0 with hneg | hR0
    · exact lt_of_lt_of_le hneg
        (le_csSup (bddAbove_isAchievableDecoderAvgRate W) (isAchievableDecoderAvgRate_zero W))
    · have hmid1 : R < (R + (1 - Real.qaryEntropyBase 2 ε)) / 2 := by linarith
      have hmid2 : (R + (1 - Real.qaryEntropyBase 2 ε)) / 2 < 1 - Real.qaryEntropyBase 2 ε := by
        linarith
      exact lt_of_lt_of_le hmid1
        (le_csSup (bddAbove_isAchievableDecoderAvgRate W)
          (isAchievableDecoderAvgRate_symChannel_bool_of_lt hε0 hε1 (by linarith) hmid2))

/-- Concrete benchmark witness at crossover probability `ε = 1 / 4`: rate `1 / 10` is achievable
under average decoding error, whereas rate `9 / 10` is unachievable. -/
theorem exists_symChannel_bool_achievable_and_unachievable :
    ∃ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      ε = 1 / 4 ∧
        IsAchievableDecoderAvgRate (symChannel Bool (by decide) ε hε0 hε1) (1 / 10) ∧
        ¬ IsAchievableDecoderAvgRate (symChannel Bool (by decide) ε hε0 hε1) (9 / 10) := by
  refine ⟨1 / 4, by norm_num, by norm_num, rfl, ?_⟩
  have hlog3_gt : (3 / 2 : ℝ) < Real.logb 2 3 := by
    have hlt : ((2 : ℝ) ^ (6 : ℕ)) < ((3 : ℝ) ^ (4 : ℕ)) := by norm_num
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog
    linarith
  have hlog3_lt : Real.logb 2 3 < (8 / 5 : ℝ) := by
    have hlt : ((3 : ℝ) ^ (5 : ℕ)) < ((2 : ℝ) ^ (8 : ℕ)) := by norm_num
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog
    linarith
  have hH_quarter : Real.qaryEntropyBase 2 (1 / 4) = 2 - (3 / 4) * Real.logb 2 3 := by
    rw [Real.qaryEntropyBase_eq_logb]
    norm_num only [Nat.cast_ofNat]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [Real.logb_one,
      Real.logb_div (by norm_num) (by norm_num), Real.logb_div (by norm_num) (by norm_num),
      Real.logb_one, h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
    ring
  have hcap_gt : (1 / 10 : ℝ) < 1 - Real.qaryEntropyBase 2 (1 / 4) := by linarith
  have hcap_lt : 1 - Real.qaryEntropyBase 2 (1 / 4) < (9 / 10 : ℝ) := by linarith
  refine ⟨isAchievableDecoderAvgRate_symChannel_bool_of_lt
    (by norm_num) (by norm_num) (by norm_num) hcap_gt, fun h9 ↦ ?_⟩
  have hle := isAchievableDecoderAvgRate_symChannel_bool_le (by norm_num) (by norm_num) h9
  linarith

end BinarySymmetricCapacity

end InformationTheory
