module

public import PaperLib.Probability.Martingale.VanRyzin
public import PaperLib.Statistics.Conformal.PinballLoss

import PaperLib.Probability.Independence.CesaroStrongLaw.Summation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Online Adaptive Conformal Inference (ACI and DtACI)

Distribution-free online conformal calibration on sequential and nonstationary data streams via
**Adaptive Conformal Inference (`ACI`)** and **Dynamically-Tuned Adaptive Conformal Inference
(`DtACI`)**, built on `PaperLib.Statistics.Conformal.PinballLoss`,
`PaperLib.Probability.Martingale.VanRyzin`, and
`PaperLib.Probability.Independence.CesaroStrongLaw.Summation`:

1. **Adaptive Conformal Inference (`ACI`)**: miscoverage indicators `ProbabilityTheory.aciErr`,
   level recursion `ProbabilityTheory.aciLevel`, invariant interval `[-γ, 1 + γ]`
   (`ProbabilityTheory.aciLevel_mem_Icc`), finite-horizon error bound
   (`ProbabilityTheory.abs_mean_aciErr_sub_le`), and Cesàro convergence
   (`ProbabilityTheory.tendsto_mean_aciErr`).
2. **Dynamically-Tuned Adaptive Conformal Inference (`DtACI`)**: effective miscoverage threshold
   `ProbabilityTheory.dtaciPinnedBeta`, subgradient inequality
   `ProbabilityTheory.pinballLoss_sub_le_aciErr`, exponential-weights + fixed-share mixing updates
   (`ProbabilityTheory.dtaciWeight`, `ProbabilityTheory.dtaciProb`), finite-horizon expected
   coverage bound (`ProbabilityTheory.dtaci_expectedErr_bound`), almost-sure empirical convergence
   (`ProbabilityTheory.ae_tendsto_mean_dtaciSampleErr`), fixed-share + OGD dynamic regret bounds
   (`ProbabilityTheory.dtaci_fixedShare_regret_le`, `ProbabilityTheory.aci_ogd_dynamic_regret_le`,
   `ProbabilityTheory.dtaci_dynamic_regret_le`), fixed-point learning rate existence
   (`ProbabilityTheory.exists_dtaci_optimal_eta`), and convergence/sharpness witnesses.

## Main declarations

- `ProbabilityTheory.aciErr`, `ProbabilityTheory.aciStep`, `ProbabilityTheory.aciLevel`,
  `ProbabilityTheory.aciLevel_mem_Icc`, `ProbabilityTheory.abs_mean_aciErr_sub_le`,
  `ProbabilityTheory.tendsto_mean_aciErr`.
- `ProbabilityTheory.dtaciPinnedBeta`, `ProbabilityTheory.pinballLoss_sub_le_aciErr`,
  `ProbabilityTheory.dtaciExpertLevel`, `ProbabilityTheory.dtaciSampleErr`,
  `ProbabilityTheory.dtaciWeight`, `ProbabilityTheory.dtaciTildeWeight`,
  `ProbabilityTheory.dtaciProb`, `ProbabilityTheory.dtaciTildeProb`,
  `ProbabilityTheory.dtaciExpectedErr`, `ProbabilityTheory.dtaciExpectedLoss`,
  `ProbabilityTheory.dtaciExpectedLossSq`, `ProbabilityTheory.dtaciTildeAlpha`,
  `ProbabilityTheory.dtaciRemainder`, `ProbabilityTheory.dtaciProb_ge_sigma_div`,
  `ProbabilityTheory.dtaci_expectedErr_bound`, `ProbabilityTheory.tendsto_mean_dtaciExpectedErr`,
  `ProbabilityTheory.ae_tendsto_mean_dtaciSampleErr`.
- `ProbabilityTheory.dtaci_fixedShare_regret_le`, `ProbabilityTheory.aci_ogd_dynamic_regret_le`,
  `ProbabilityTheory.dtaciProb_ge_inv_two_mul`, `ProbabilityTheory.exists_dtaci_optimal_eta`,
  `ProbabilityTheory.dtaci_dynamic_regret_le`.
- `ProbabilityTheory.exists_aci_convergence_witness`, `ProbabilityTheory.exists_dtaci_witness`,
  `ProbabilityTheory.exists_unbounded_aci_counterexample`.

## References

* Simone Cuonzo, Nina Deliu, *Conformal Prediction Intervals with Tail-Specific Guarantees*,
  arXiv:2606.18199 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Adaptive Conformal Inference (ACI) -/
/-- Miscoverage indicator at quantile function `Q`, conformity score `s`, and level `α`. -/
noncomputable def aciErr (Q : ℝ → EReal) (s α : ℝ) : ℝ := if (s : EReal) ≤ Q (1 - α) then 0 else 1

@[grind =] theorem aciErr_def (Q : ℝ → EReal) (s α : ℝ) :
    aciErr Q s α = if (s : EReal) ≤ Q (1 - α) then 0 else 1 := rfl

alias aciErr_apply := aciErr_def

theorem aciErr_of_neg {Q : ℝ → EReal} (hQ : ∀ x > 1, Q x = ⊤) (s : ℝ) {α : ℝ} (hα : α < 0) :
    aciErr Q s α = 0 := by rw [aciErr_apply, hQ (1 - α) (by linarith)]; simp

theorem aciErr_of_one_lt {Q : ℝ → EReal} (hQ : ∀ x < 0, Q x = ⊥) (s : ℝ) {α : ℝ} (hα : 1 < α) :
    aciErr Q s α = 1 := by rw [aciErr_apply, hQ (1 - α) (by linarith)]; simp [EReal.coe_ne_bot]

theorem aciErr_eq_zero_or_one (Q : ℝ → EReal) (s α : ℝ) :
    aciErr Q s α = 0 ∨ aciErr Q s α = 1 := by rw [aciErr_apply]; split_ifs <;> simp

private lemma aciErr_nonneg (Q : ℝ → EReal) (s α : ℝ) : 0 ≤ aciErr Q s α := by
  rcases aciErr_eq_zero_or_one Q s α with h | h <;> rw [h]; norm_num

private lemma aciErr_le_one (Q : ℝ → EReal) (s α : ℝ) : aciErr Q s α ≤ 1 := by
  rcases aciErr_eq_zero_or_one Q s α with h | h <;> rw [h]; norm_num

/-- One-step ACI level update `α_t + γ * (α - aciErr Q s α_t)`. -/
noncomputable def aciStep (α γ : ℝ) (Q : ℝ → EReal) (s α_t : ℝ) : ℝ :=
  α_t + γ * (α - aciErr Q s α_t)

@[simp, grind =] theorem aciStep_def (α γ : ℝ) (Q : ℝ → EReal) (s α_t : ℝ) :
    aciStep α γ Q s α_t = α_t + γ * (α - aciErr Q s α_t) := rfl

alias aciStep_apply := aciStep_def

/-- Adaptive Conformal Inference (`ACI`) level trajectory starting at `α₀`. -/
noncomputable def aciLevel (α γ α₀ : ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => α₀
  | t + 1 => aciLevel α γ α₀ Q s t + γ * (α - aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t))

theorem aciLevel_def (α γ α₀ : ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ) (t : ℕ) :
    aciLevel α γ α₀ Q s t = match t with
      | 0 => α₀
      | k + 1 => aciLevel α γ α₀ Q s k + γ * (α - aciErr (Q k) (s k) (aciLevel α γ α₀ Q s k)) := by
  cases t <;> rfl

@[simp, grind =] theorem aciLevel_zero (α γ α₀ : ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ) :
    aciLevel α γ α₀ Q s 0 = α₀ := rfl

@[simp, grind =] theorem aciLevel_succ (α γ α₀ : ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ) (t : ℕ) :
    aciLevel α γ α₀ Q s (t + 1) =
      aciLevel α γ α₀ Q s t + γ * (α - aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t)) := rfl

theorem aciLevel_succ_eq_aciStep (α γ α₀ : ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ) (t : ℕ) :
    aciLevel α γ α₀ Q s (t + 1) = aciStep α γ (Q t) (s t) (aciLevel α γ α₀ Q s t) := rfl

/-- **Gibbs–Candès (2021) boundedness**: `aciLevel` remains in `[-γ, 1 + γ]`. -/
theorem aciLevel_mem_Icc {α γ α₀ : ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : 0 ≤ γ) (hα₀ : α₀ ∈ Icc (-γ) (1 + γ))
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) (t : ℕ) :
    aciLevel α γ α₀ Q s t ∈ Icc (-γ) (1 + γ) := by
  induction t with | zero => exact hα₀ | succ t ih =>
    rw [aciLevel_succ]; set a := aciLevel α γ α₀ Q s t
    rcases lt_or_ge a 0 with ha | ha
    · rw [aciErr_of_neg (hQ_top t) (s t) ha, sub_zero]
      exact ⟨by nlinarith [hα.1, ih.1], by nlinarith [hα.2]⟩
    · rcases lt_or_ge 1 a with hb | hb
      · rw [aciErr_of_one_lt (hQ_bot t) (s t) hb]
        exact ⟨by nlinarith [hα.1], by nlinarith [hα.2, ih.2]⟩
      · exact ⟨by nlinarith [hα.1, aciErr_le_one (Q t) (s t) a],
          by nlinarith [hα.2, aciErr_nonneg (Q t) (s t) a]⟩

/-- Finite-horizon **ACI coverage deviation bound**. -/
theorem abs_mean_aciErr_sub_le {α γ α₀ : ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hα₀ : α₀ ∈ Icc (-γ) (1 + γ))
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤)
    {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t) - α| ≤
      (max α₀ (1 - α₀) + γ) / ((N : ℝ) * γ) := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : ∑ t ∈ Finset.range N, (aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t) - α) =
      (α₀ - aciLevel α γ α₀ Q s N) / γ := by
    simp_rw [show ∀ t, aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t) - α =
      (aciLevel α γ α₀ Q s t - aciLevel α γ α₀ Q s (t + 1)) / γ from fun t ↦ by
        rw [aciLevel_succ]; field_simp [hγ.ne']; ring,
      ← Finset.sum_div, Finset.sum_range_sub' (fun t ↦ aciLevel α γ α₀ Q s t) N, aciLevel_zero]
  have hmean : (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t) - α =
      (α₀ - aciLevel α γ α₀ Q s N) / ((N : ℝ) * γ) := by
    rw [show (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t) - α =
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t) - α) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      field_simp [hNp.ne'], hsum]; field_simp [hNp.ne', hγ.ne']
  have hmem := aciLevel_mem_Icc (s := s) hα hγ.le hα₀ hQ_bot hQ_top N
  rw [hmean, abs_div, abs_of_pos (mul_pos hNp hγ)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hmem.2, le_max_right α₀ (1 - α₀)],
    by linarith [hmem.1, le_max_left α₀ (1 - α₀)]⟩) (mul_pos hNp hγ).le

/-- Asymptotic **ACI empirical coverage convergence**. -/
theorem tendsto_mean_aciErr {α γ α₀ : ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hα₀ : α₀ ∈ Icc (-γ) (1 + γ))
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t)) atTop (𝓝 α) := by
  have hC : Tendsto (fun N : ℕ ↦ (max α₀ (1 - α₀) + γ) / ((N : ℝ) * γ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := max α₀ (1 - α₀) + γ)).mul
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hγ))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, fun N hN ↦ by
      simpa only [Real.norm_eq_abs] using abs_mean_aciErr_sub_le hα hγ hα₀ hQ_bot hQ_top hN⟩) hC)

/-! ### 3. Dynamically Tuned Adaptive Conformal Inference (DtACI) -/

/-- Pinned threshold `β_t = sup {β ∈ [0, 1] | y ≤ Q(1 - β)}`. -/
noncomputable def dtaciPinnedBeta (Q : ℝ → EReal) (y : ℝ) : ℝ :=
  sSup {β ∈ Icc (0 : ℝ) 1 | (y : EReal) ≤ Q (1 - β)}

theorem dtaciPinnedBeta_def (Q : ℝ → EReal) (y : ℝ) :
    dtaciPinnedBeta Q y = sSup {β ∈ Icc (0 : ℝ) 1 | (y : EReal) ≤ Q (1 - β)} := rfl

theorem dtaciPinnedBeta_mem_Icc (Q : ℝ → EReal) (y : ℝ) : dtaciPinnedBeta Q y ∈ Icc (0 : ℝ) 1 := by
  let S : Set ℝ := {β ∈ Icc (0 : ℝ) 1 | (y : EReal) ≤ Q (1 - β)}
  change sSup S ∈ Icc (0 : ℝ) 1; rcases S.eq_empty_or_nonempty with h_emp | ⟨β₀, hβ₀⟩
  · simp [h_emp]
  · exact ⟨hβ₀.1.1.trans (le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hβ₀), csSup_le ⟨β₀, hβ₀⟩ fun _ h ↦ h.1.2⟩

theorem aciErr_eq_zero_of_lt_dtaciPinnedBeta {Q : ℝ → EReal} (hQ_mono : Monotone Q)
    (hQ_top : ∀ x > 1, Q x = ⊤) {y α : ℝ} (hα : α < dtaciPinnedBeta Q y) : aciErr Q y α = 0 := by
  rcases lt_or_ge α 0 with hlt | hge
  · exact aciErr_of_neg hQ_top y hlt
  · let S : Set ℝ := {β ∈ Icc (0 : ℝ) 1 | (y : EReal) ≤ Q (1 - β)}
    have hne : S.Nonempty := by
      by_contra h
      have h0 : dtaciPinnedBeta Q y = 0 := by
        change sSup S = 0; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
      linarith
    obtain ⟨β, hβS, hαβ⟩ := exists_lt_of_lt_csSup hne hα
    have hle : (y : EReal) ≤ Q (1 - α) := hβS.2.trans (hQ_mono (by linarith))
    simp [aciErr_apply, hle]

theorem aciErr_eq_one_of_dtaciPinnedBeta_lt {Q : ℝ → EReal} (hQ_bot : ∀ x < 0, Q x = ⊥)
    {y α : ℝ} (hα : dtaciPinnedBeta Q y < α) : aciErr Q y α = 1 := by
  have h0 : 0 ≤ dtaciPinnedBeta Q y := (dtaciPinnedBeta_mem_Icc Q y).1
  rcases lt_or_ge 1 α with hgt | hle
  · exact aciErr_of_one_lt hQ_bot y hgt
  · have hnot : ¬ ((y : EReal) ≤ Q (1 - α)) := fun hleQ ↦ by
      have hs : α ≤ dtaciPinnedBeta Q y := le_csSup (⟨1, fun _ h ↦ h.1.2⟩ :
        BddAbove {β ∈ Icc (0 : ℝ) 1 | (y : EReal) ≤ Q (1 - β)}) ⟨⟨h0.trans hα.le, hle⟩, hleQ⟩
      linarith
    simp [aciErr_apply, hnot]

/-- Pinball-loss subgradient inequality with `dtaciPinnedBeta (Q t) (s t)` and `aciErr`. -/
theorem pinballLoss_sub_le_aciErr {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} (t : ℕ)
    (hQ_mono : Monotone (Q t)) (hQ_bot : ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ x > 1, Q t x = ⊤)
    (α α_t τStar : ℝ) :
    pinballLoss α (dtaciPinnedBeta (Q t) (s t)) α_t -
        pinballLoss α (dtaciPinnedBeta (Q t) (s t)) τStar ≤
      (aciErr (Q t) (s t) α_t - α) * (α_t - τStar) :=
  pinballLoss_sub_le_subgrad ⟨fun h ↦ aciErr_eq_one_of_dtaciPinnedBeta_lt hQ_bot h,
    fun h ↦ aciErr_eq_zero_of_lt_dtaciPinnedBeta hQ_mono hQ_top h,
    aciErr_nonneg _ _ _, aciErr_le_one _ _ _⟩
section
variable {k : ℕ} (α : ℝ) (γ α₀ w₀ : Fin k → ℝ) (η σ : ℕ → ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ)
/-- Level `aciLevel α (γ j) (α₀ j) Q s t` of DtACI expert `j` at step `t`. -/
noncomputable def dtaciExpertLevel (t : ℕ) (j : Fin k) : ℝ := aciLevel α (γ j) (α₀ j) Q s t

@[grind =] theorem dtaciExpertLevel_def (t : ℕ) (j : Fin k) :
    dtaciExpertLevel α γ α₀ Q s t j = aciLevel α (γ j) (α₀ j) Q s t := rfl

alias dtaciExpertLevel_apply := dtaciExpertLevel_def

/-- Realized miscoverage error of expert `J t` at step `t`. -/
noncomputable def dtaciSampleErr (J : ℕ → Fin k) (t : ℕ) : ℝ :=
  aciErr (Q t) (s t) (dtaciExpertLevel α γ α₀ Q s t (J t))

@[grind =] theorem dtaciSampleErr_def (J : ℕ → Fin k) (t : ℕ) :
    dtaciSampleErr α γ α₀ Q s J t = aciErr (Q t) (s t) (dtaciExpertLevel α γ α₀ Q s t (J t)) := rfl

alias dtaciSampleErr_apply := dtaciSampleErr_def

/-- DtACI expert weight `w_t^j` with initial `w₀` and Fixed-Share mixing `σ`. -/
noncomputable def dtaciWeight : ℕ → Fin k → ℝ
  | 0, j => w₀ j
  | t + 1, j => let tw : Fin k → ℝ := fun i ↦ dtaciWeight t i * Real.exp (-η t * pinballLoss α
      (dtaciPinnedBeta (Q t) (s t)) (dtaciExpertLevel α γ α₀ Q s t i))
    (1 - σ t) * tw j + (σ t / (k : ℝ)) * ∑ i : Fin k, tw i

/-- Unnormalized exponentially reweighted DtACI expert weight `w̃_t^j`. -/
noncomputable def dtaciTildeWeight (t : ℕ) (j : Fin k) : ℝ := dtaciWeight α γ α₀ w₀ η σ Q s t j *
  Real.exp (-η t * pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (dtaciExpertLevel α γ α₀ Q s t j))

@[grind =] theorem dtaciTildeWeight_def (t : ℕ) (j : Fin k) :
    dtaciTildeWeight α γ α₀ w₀ η σ Q s t j = dtaciWeight α γ α₀ w₀ η σ Q s t j *
      Real.exp (-η t * pinballLoss α (dtaciPinnedBeta (Q t) (s t))
        (dtaciExpertLevel α γ α₀ Q s t j)) := rfl

alias dtaciTildeWeight_apply := dtaciTildeWeight_def

theorem dtaciWeight_def (t : ℕ) (j : Fin k) : dtaciWeight α γ α₀ w₀ η σ Q s t j = match t with
    | 0 => w₀ j | n + 1 => (1 - σ n) * dtaciTildeWeight α γ α₀ w₀ η σ Q s n j +
        (σ n / (k : ℝ)) * ∑ i : Fin k, dtaciTildeWeight α γ α₀ w₀ η σ Q s n i := by cases t <;> rfl

@[simp, grind =] theorem dtaciWeight_zero (j : Fin k) :
    dtaciWeight α γ α₀ w₀ η σ Q s 0 j = w₀ j := rfl

@[simp, grind =] theorem dtaciWeight_succ (t : ℕ) (j : Fin k) :
    dtaciWeight α γ α₀ w₀ η σ Q s (t + 1) j = (1 - σ t) * dtaciTildeWeight α γ α₀ w₀ η σ Q s t j +
      (σ t / (k : ℝ)) * ∑ i : Fin k, dtaciTildeWeight α γ α₀ w₀ η σ Q s t i := rfl

/-- Normalized DtACI aggregation probability `p_t^j = w_t^j / ∑_i w_t^i`. -/
noncomputable def dtaciProb (t : ℕ) (j : Fin k) : ℝ :=
  dtaciWeight α γ α₀ w₀ η σ Q s t j / ∑ i : Fin k, dtaciWeight α γ α₀ w₀ η σ Q s t i

@[grind =] theorem dtaciProb_def (t : ℕ) (j : Fin k) : dtaciProb α γ α₀ w₀ η σ Q s t j =
    dtaciWeight α γ α₀ w₀ η σ Q s t j / ∑ i : Fin k, dtaciWeight α γ α₀ w₀ η σ Q s t i := rfl

alias dtaciProb_apply := dtaciProb_def

/-- Normalized exponentially reweighted DtACI probability `p̃_t^j`. -/
noncomputable def dtaciTildeProb (t : ℕ) (j : Fin k) : ℝ :=
  dtaciTildeWeight α γ α₀ w₀ η σ Q s t j / ∑ i : Fin k, dtaciTildeWeight α γ α₀ w₀ η σ Q s t i

@[grind =] theorem dtaciTildeProb_def (t : ℕ) (j : Fin k) : dtaciTildeProb α γ α₀ w₀ η σ Q s t j =
    dtaciTildeWeight α γ α₀ w₀ η σ Q s t j /
      ∑ i : Fin k, dtaciTildeWeight α γ α₀ w₀ η σ Q s t i := rfl

alias dtaciTildeProb_apply := dtaciTildeProb_def

/-- Expected DtACI miscoverage error `∑_j p_t^j err_t^j` at step `t`. -/
noncomputable def dtaciExpectedErr (t : ℕ) : ℝ := ∑ j : Fin k,
  dtaciProb α γ α₀ w₀ η σ Q s t j * aciErr (Q t) (s t) (dtaciExpertLevel α γ α₀ Q s t j)

@[grind =] theorem dtaciExpectedErr_def (t : ℕ) :
    dtaciExpectedErr α γ α₀ w₀ η σ Q s t = ∑ j : Fin k,
      dtaciProb α γ α₀ w₀ η σ Q s t j * aciErr (Q t) (s t) (dtaciExpertLevel α γ α₀ Q s t j) := rfl

alias dtaciExpectedErr_apply := dtaciExpectedErr_def

/-- Expected DtACI pinball loss `∑_j p_t^j ℓ_α(β_t, α_t^j)` at step `t`. -/
noncomputable def dtaciExpectedLoss (t : ℕ) : ℝ := ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j *
  pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (dtaciExpertLevel α γ α₀ Q s t j)

@[grind =] theorem dtaciExpectedLoss_def (t : ℕ) : dtaciExpectedLoss α γ α₀ w₀ η σ Q s t =
    ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j *
      pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (dtaciExpertLevel α γ α₀ Q s t j) := rfl

alias dtaciExpectedLoss_apply := dtaciExpectedLoss_def

/-- Expected DtACI squared pinball loss `∑_j p_t^j ℓ_α(β_t, α_t^j)^2` at step `t`. -/
noncomputable def dtaciExpectedLossSq (t : ℕ) : ℝ := ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j *
  (pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (dtaciExpertLevel α γ α₀ Q s t j)) ^ 2

@[grind =] theorem dtaciExpectedLossSq_def (t : ℕ) : dtaciExpectedLossSq α γ α₀ w₀ η σ Q s t =
    ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j *
      (pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (dtaciExpertLevel α γ α₀ Q s t j)) ^ 2 := rfl

alias dtaciExpectedLossSq_apply := dtaciExpectedLossSq_def

/-- Weighted inverse-step-size level `α̃_t = ∑_j p_t^j α_t^j / γ_j` for telescoping. -/
noncomputable def dtaciTildeAlpha (t : ℕ) : ℝ :=
  ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * (dtaciExpertLevel α γ α₀ Q s t j / γ j)

theorem dtaciTildeAlpha_def (t : ℕ) : dtaciTildeAlpha α γ α₀ w₀ η σ Q s t =
    ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * (dtaciExpertLevel α γ α₀ Q s t j / γ j) := rfl

/-- Stepwise weight-drift remainder `R_t = ∑_j (p_{t+1}^j - p_t^j) α_{t+1}^j / γ_j`. -/
noncomputable def dtaciRemainder (t : ℕ) : ℝ :=
  ∑ j : Fin k, (dtaciProb α γ α₀ w₀ η σ Q s (t + 1) j - dtaciProb α γ α₀ w₀ η σ Q s t j) *
    (dtaciExpertLevel α γ α₀ Q s (t + 1) j / γ j)

theorem dtaciRemainder_def (t : ℕ) : dtaciRemainder α γ α₀ w₀ η σ Q s t = ∑ j : Fin k,
    (dtaciProb α γ α₀ w₀ η σ Q s (t + 1) j - dtaciProb α γ α₀ w₀ η σ Q s t j) *
      (dtaciExpertLevel α γ α₀ Q s (t + 1) j / γ j) := rfl

theorem dtaciExpertLevel_mem_Icc {α : ℝ} {γ α₀ : Fin k → ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 ≤ γ j) (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j))
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) (t : ℕ) (j : Fin k) :
    dtaciExpertLevel α γ α₀ Q s t j ∈ Icc (-γ j) (1 + γ j) :=
  aciLevel_mem_Icc hα (hγ j) (hα₀ j) hQ_bot hQ_top t
end
section
variable {k : ℕ} [NeZero k]
section
variable {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ}
theorem dtaciWeight_pos (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (t : ℕ) (j : Fin k) : 0 < dtaciWeight α γ α₀ w₀ η σ Q s t j := by
  induction t generalizing j with | zero => exact hw₀ j | succ t ih =>
    rw [dtaciWeight_succ]
    have ht : ∀ i, 0 < dtaciTildeWeight α γ α₀ w₀ η σ Q s t i :=
      fun i ↦ mul_pos (ih i) (Real.exp_pos _)
    have hs : 0 < ∑ i : Fin k, dtaciTildeWeight α γ α₀ w₀ η σ Q s t i :=
      Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    rcases (hσ t).1.eq_or_lt with h0 | hp
    · exact add_pos_of_pos_of_nonneg (by rw [← h0, sub_zero, one_mul]; exact ht j)
        (mul_nonneg (div_nonneg (hσ t).1 hk.le) hs.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hσ t).2) (ht j).le)
        (mul_pos (div_pos hp hk) hs)

theorem dtaciTildeWeight_pos (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (t : ℕ)
    (j : Fin k) : 0 < dtaciTildeWeight α γ α₀ w₀ η σ Q s t j :=
  mul_pos (dtaciWeight_pos hw₀ hσ t j) (Real.exp_pos _)

theorem sum_dtaciWeight_pos (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (t : ℕ) :
    0 < ∑ j : Fin k, dtaciWeight α γ α₀ w₀ η σ Q s t j :=
  Finset.sum_pos (fun j _ ↦ dtaciWeight_pos hw₀ hσ t j) Finset.univ_nonempty

theorem sum_dtaciTildeWeight_pos (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (t : ℕ) :
    0 < ∑ j : Fin k, dtaciTildeWeight α γ α₀ w₀ η σ Q s t j :=
  Finset.sum_pos (fun j _ ↦ dtaciTildeWeight_pos hw₀ hσ t j) Finset.univ_nonempty

theorem sum_dtaciWeight_succ (α : ℝ) (γ α₀ w₀ : Fin k → ℝ) (η σ : ℕ → ℝ) (Q : ℕ → ℝ → EReal)
    (s : ℕ → ℝ) (t : ℕ) : ∑ j : Fin k, dtaciWeight α γ α₀ w₀ η σ Q s (t + 1) j =
      ∑ i : Fin k, dtaciTildeWeight α γ α₀ w₀ η σ Q s t i := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp_rw [dtaciWeight_succ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hk]; ring

theorem dtaciProb_pos (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (t : ℕ)
    (j : Fin k) : 0 < dtaciProb α γ α₀ w₀ η σ Q s t j :=
  div_pos (dtaciWeight_pos hw₀ hσ t j) (sum_dtaciWeight_pos hw₀ hσ t)

theorem dtaciProb_nonneg (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (t : ℕ)
    (j : Fin k) : 0 ≤ dtaciProb α γ α₀ w₀ η σ Q s t j := (dtaciProb_pos hw₀ hσ t j).le

@[simp] theorem sum_dtaciProb_eq_one (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (t : ℕ) : ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j = 1 := by
  simp_rw [dtaciProb_apply, ← Finset.sum_div]; exact div_self (sum_dtaciWeight_pos hw₀ hσ t).ne'

theorem dtaciProb_le_one (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (t : ℕ)
    (j : Fin k) : dtaciProb α γ α₀ w₀ η σ Q s t j ≤ 1 :=
  (Finset.single_le_sum (f := fun i ↦ dtaciProb α γ α₀ w₀ η σ Q s t i) (fun i _ ↦
    dtaciProb_nonneg hw₀ hσ t i) (Finset.mem_univ j)).trans_eq (sum_dtaciProb_eq_one hw₀ hσ t)

theorem dtaciTildeProb_nonneg (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (t : ℕ)
    (j : Fin k) : 0 ≤ dtaciTildeProb α γ α₀ w₀ η σ Q s t j :=
  div_nonneg (dtaciTildeWeight_pos hw₀ hσ t j).le (sum_dtaciTildeWeight_pos hw₀ hσ t).le

@[simp] theorem sum_dtaciTildeProb_eq_one (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (t : ℕ) : ∑ j : Fin k, dtaciTildeProb α γ α₀ w₀ η σ Q s t j = 1 := by
  simp_rw [dtaciTildeProb_apply, ← Finset.sum_div]
  exact div_self (sum_dtaciTildeWeight_pos hw₀ hσ t).ne'

theorem dtaciProb_succ_eq (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (t : ℕ)
    (j : Fin k) : dtaciProb α γ α₀ w₀ η σ Q s (t + 1) j =
      (1 - σ t) * dtaciTildeProb α γ α₀ w₀ η σ Q s t j + σ t / (k : ℝ) := by
  have hs := (sum_dtaciTildeWeight_pos (α := α) (γ := γ) (α₀ := α₀) (η := η) (Q := Q) (s := s)
    hw₀ hσ t).ne'
  rw [dtaciProb_apply, dtaciWeight_succ, sum_dtaciWeight_succ, dtaciTildeProb_apply]
  field_simp [hs]

/-- Fixed-Share exploration floor: `σ_t / k ≤ p_{t+1, j}` whenever `σ_t ∈ [0, 1]`. -/
theorem dtaciProb_ge_sigma_div (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (t : ℕ) (j : Fin k) : σ t / (k : ℝ) ≤ dtaciProb α γ α₀ w₀ η σ Q s (t + 1) j := by
  rw [dtaciProb_succ_eq hw₀ hσ t j]; have htp := dtaciTildeProb_nonneg (α := α) (γ := γ) (α₀ := α₀)
    (η := η) (Q := Q) (s := s) hw₀ hσ t j; linarith [mul_nonneg (sub_nonneg.mpr (hσ t).2) htp]
end
private lemma dtaciTildeProb_eq_div_Z {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (t : ℕ) (j : Fin k) :
    let ℓ : Fin k → ℝ := fun i ↦
      pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (dtaciExpertLevel α γ α₀ Q s t i)
    let Z : ℝ := ∑ i : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t i * Real.exp (-η t * ℓ i)
    dtaciTildeProb α γ α₀ w₀ η σ Q s t j =
      dtaciProb α γ α₀ w₀ η σ Q s t j * Real.exp (-η t * ℓ j) / Z := by
  intro ℓ Z
  have hW : (∑ i : Fin k, dtaciWeight α γ α₀ w₀ η σ Q s t i) ≠ 0 :=
    (sum_dtaciWeight_pos hw₀ hσ t).ne'
  have hZ : 0 < Z := Finset.sum_pos
    (fun i _ ↦ mul_pos (dtaciProb_pos hw₀ hσ t i) (Real.exp_pos _)) Finset.univ_nonempty
  have hZe : ∑ i : Fin k, dtaciTildeWeight α γ α₀ w₀ η σ Q s t i =
      (∑ i : Fin k, dtaciWeight α γ α₀ w₀ η σ Q s t i) * Z := by
    simp only [Z, dtaciProb_apply, dtaciTildeWeight_apply, ℓ]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hW]
  rw [dtaciTildeProb_apply, dtaciTildeWeight_apply, dtaciProb_apply, hZe]; field_simp [hW, hZ.ne']
  rfl

/-- Exact telescoping decomposition for the cumulative DtACI coverage deviation. -/
theorem sum_dtaciExpectedErr_sub_eq {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hγ : ∀ j, γ j ≠ 0) (N : ℕ) :
    ∑ t ∈ Finset.range N, (dtaciExpectedErr α γ α₀ w₀ η σ Q s t - α) =
      dtaciTildeAlpha α γ α₀ w₀ η σ Q s 0 - dtaciTildeAlpha α γ α₀ w₀ η σ Q s N +
        ∑ t ∈ Finset.range N, dtaciRemainder α γ α₀ w₀ η σ Q s t := by
  have hstep : ∀ t, dtaciExpectedErr α γ α₀ w₀ η σ Q s t - α =
      (dtaciTildeAlpha α γ α₀ w₀ η σ Q s t - dtaciTildeAlpha α γ α₀ w₀ η σ Q s (t + 1)) +
        dtaciRemainder α γ α₀ w₀ η σ Q s t := fun t ↦ by
    have hαs : ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * α = α := by
      rw [← Finset.sum_mul, sum_dtaciProb_eq_one hw₀ hσ t, one_mul]
    rw [dtaciExpectedErr_apply]; conv_lhs => rhs; rw [← hαs]
    rw [← Finset.sum_sub_distrib, show ∑ j : Fin k, (dtaciProb α γ α₀ w₀ η σ Q s t j *
          aciErr (Q t) (s t) (dtaciExpertLevel α γ α₀ Q s t j) -
          dtaciProb α γ α₀ w₀ η σ Q s t j * α) =
        ∑ j : Fin k, (dtaciProb α γ α₀ w₀ η σ Q s t j * (dtaciExpertLevel α γ α₀ Q s t j / γ j) -
          dtaciProb α γ α₀ w₀ η σ Q s (t + 1) j * (dtaciExpertLevel α γ α₀ Q s (t + 1) j / γ j) +
          (dtaciProb α γ α₀ w₀ η σ Q s (t + 1) j - dtaciProb α γ α₀ w₀ η σ Q s t j) *
            (dtaciExpertLevel α γ α₀ Q s (t + 1) j / γ j)) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [dtaciExpertLevel_apply, dtaciExpertLevel_apply, aciLevel_succ]; field_simp [hγ j]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; rfl
  simp_rw [hstep, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun t ↦ dtaciTildeAlpha α γ α₀ w₀ η σ Q s t) N]

/-- Uniform bound on `|dtaciTildeAlpha 0 - dtaciTildeAlpha N|` for levels in `[-B, 1 + B]`. -/
theorem abs_dtaciTildeAlpha_sub_le {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hγ : ∀ j, 0 < γ j) {B : ℝ} (hB : 0 ≤ B) {N : ℕ}
    (h0 : ∀ j, dtaciExpertLevel α γ α₀ Q s 0 j ∈ Icc (-B) (1 + B))
    (hN : ∀ j, dtaciExpertLevel α γ α₀ Q s N j ∈ Icc (-B) (1 + B)) :
    |dtaciTildeAlpha α γ α₀ w₀ η σ Q s 0 - dtaciTildeAlpha α γ α₀ w₀ η σ Q s N| ≤
      (1 + 2 * B) / Finset.univ.inf' Finset.univ_nonempty γ := by
  set γ_min := Finset.univ.inf' Finset.univ_nonempty γ
  have hγp : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hγ j
  have hmem : ∀ t, (∀ j, dtaciExpertLevel α γ α₀ Q s t j ∈ Icc (-B) (1 + B)) →
      dtaciTildeAlpha α γ α₀ w₀ η σ Q s t ∈ Icc (-B / γ_min) ((1 + B) / γ_min) := fun t ht ↦ by
    have hlj : ∀ j, -B / γ_min ≤ dtaciExpertLevel α γ α₀ Q s t j / γ j := fun j ↦
      ((by rw [neg_div, neg_div, neg_le_neg_iff]
           exact div_le_div_of_nonneg_left hB hγp (Finset.inf'_le γ (Finset.mem_univ j)) :
          -B / γ_min ≤ -B / γ j)).trans (div_le_div_of_nonneg_right (ht j).1 (hγ j).le)
    have hlo : ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * (-B / γ_min) ≤
        dtaciTildeAlpha α γ α₀ w₀ η σ Q s t :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hlj j) (dtaciProb_nonneg hw₀ hσ t j)
    have hhi : dtaciTildeAlpha α γ α₀ w₀ η σ Q s t ≤
        ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * ((1 + B) / γ_min) := Finset.sum_le_sum
      fun j _ ↦ mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (ht j).2 (hγ j).le).trans
        (div_le_div_of_nonneg_left (by linarith) hγp (Finset.inf'_le γ (Finset.mem_univ j))))
        (dtaciProb_nonneg hw₀ hσ t j)
    rw [← Finset.sum_mul, sum_dtaciProb_eq_one hw₀ hσ t, one_mul] at hlo hhi; exact ⟨hlo, hhi⟩
  have hm0 := hmem 0 h0; have hmN := hmem N hN; rw [abs_le]
  have hd : (1 + 2 * B) / γ_min = (1 + B) / γ_min - (-B / γ_min) := by ring
  exact ⟨by linarith [hm0.1, hmN.2], by linarith [hm0.2, hmN.1]⟩

private lemma one_sub_exp_neg_le (u : ℝ) : 1 - Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

private lemma exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := mul_le_mul_of_nonneg_right (one_sub_exp_neg_le u) (Real.exp_pos u).le
  have he : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

/-- Stepwise bound on `|dtaciRemainder t|` when levels lie in `[-B, 1 + B]`. -/
theorem abs_dtaciRemainder_le {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j)
    (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j) {t : ℕ} (hη : 0 ≤ η t)
    {B : ℝ} (hB : 0 ≤ B) (ht : ∀ j, dtaciExpertLevel α γ α₀ Q s t j ∈ Icc (-B) (1 + B))
    (ht1 : ∀ j, dtaciExpertLevel α γ α₀ Q s (t + 1) j ∈ Icc (-B) (1 + B)) :
    |dtaciRemainder α γ α₀ w₀ η σ Q s t| ≤
      ((1 + B) ^ 2 / Finset.univ.inf' Finset.univ_nonempty γ) * η t * Real.exp (η t * (1 + B)) +
        2 * ((1 + B) / Finset.univ.inf' Finset.univ_nonempty γ) * σ t := by
  set γ_min := Finset.univ.inf' Finset.univ_nonempty γ
  have hγp : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hγ j
  let ℓ : Fin k → ℝ := fun j ↦
    pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (dtaciExpertLevel α γ α₀ Q s t j)
  have hℓ : ∀ j, ℓ j ∈ Icc (0 : ℝ) (1 + B) := fun j ↦ by
    have hβ := dtaciPinnedBeta_mem_Icc (Q t) (s t); have ha := ht j
    refine ⟨pinballLoss_nonneg hα _ _, ?_⟩; dsimp only [ℓ]; rw [pinballLoss_eq_ite]
    split_ifs <;> nlinarith [hα.1, hα.2, hβ.1, hβ.2, ha.1, ha.2]
  let Z : ℝ := ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * Real.exp (-η t * ℓ j)
  have hZp : 0 < Z := Finset.sum_pos
    (fun j _ ↦ mul_pos (dtaciProb_pos hw₀ hσ t j) (Real.exp_pos _)) Finset.univ_nonempty
  have hZ1 : Z ≤ 1 := (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (hℓ j).1))
    (dtaciProb_nonneg hw₀ hσ t j)).trans_eq (by simp [sum_dtaciProb_eq_one hw₀ hσ t])
  have hs1 := sum_dtaciProb_eq_one (α := α) (γ := γ) (α₀ := α₀) (η := η) (Q := Q) (s := s) hw₀ hσ t
  have hZg : Real.exp (-η t * (1 + B)) ≤ Z := by
    rw [show Real.exp (-η t * (1 + B)) = ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j *
        Real.exp (-η t * (1 + B)) by rw [← Finset.sum_mul, hs1, one_mul]]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [(hℓ j).2])) (dtaciProb_nonneg hw₀ hσ t j)
  have htp : ∑ j : Fin k,
      |dtaciProb α γ α₀ w₀ η σ Q s t j - dtaciTildeProb α γ α₀ w₀ η σ Q s t j| ≤
      η t * (1 + B) * Real.exp (η t * (1 + B)) := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hs1, one_mul])
    rw [dtaciTildeProb_eq_div_Z hw₀ hσ t j, show dtaciProb α γ α₀ w₀ η σ Q s t j -
        dtaciProb α γ α₀ w₀ η σ Q s t j * Real.exp (-η t * ℓ j) / Z =
        dtaciProb α γ α₀ w₀ η σ Q s t j * (1 - Real.exp (-η t * ℓ j) / Z) by ring,
      abs_mul, abs_of_nonneg (dtaciProb_nonneg hw₀ hσ t j)]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (dtaciProb_nonneg hw₀ hσ t j)
    · have hup : Real.exp (-η t * ℓ j) / Z ≤ Real.exp (η t * (1 + B)) := (div_le_div_of_nonneg_right
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (hℓ j).1))
        hZp.le).trans ((div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) hZg).trans_eq
        (by rw [one_div, ← Real.exp_neg]; ring_nf))
      linarith [exp_sub_one_le_mul_exp (η t * (1 + B))]
    · have h1 : 1 - η t * (1 + B) ≤ Real.exp (-η t * ℓ j) := by
        have hsub := one_sub_exp_neg_le (η t * ℓ j)
        have hmul : η t * ℓ j ≤ η t * (1 + B) := mul_le_mul_of_nonneg_left (hℓ j).2 hη
        rw [← neg_mul] at hsub; linarith
      have h2 := le_div_self (Real.exp_pos (-η t * ℓ j)).le hZp hZ1
      have h3 : η t * (1 + B) ≤ η t * (1 + B) * Real.exp (η t * (1 + B)) :=
        le_mul_of_one_le_right (mul_nonneg hη (by linarith))
          (Real.one_le_exp (mul_nonneg hη (by linarith)))
      linarith
  have hmix : ∑ j : Fin k, |dtaciTildeProb α γ α₀ w₀ η σ Q s t j - 1 / (k : ℝ)| ≤ 2 := by
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    refine (Finset.sum_le_sum fun j _ ↦ (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (dtaciTildeProb_nonneg hw₀ hσ t j),
        abs_of_nonneg (by positivity)])).trans_eq ?_
    rw [Finset.sum_add_distrib, sum_dtaciTildeProb_eq_one hw₀ hσ t, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hk]; ring
  have hcf : ∀ j, |dtaciExpertLevel α γ α₀ Q s (t + 1) j / γ j| ≤ (1 + B) / γ_min := fun j ↦ by
    rw [abs_div, abs_of_pos (hγ j)]; exact (div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [(ht1 j).1], (ht1 j).2⟩) (hγ j).le).trans (div_le_div_of_nonneg_left
      (by linarith) hγp (Finset.inf'_le γ (Finset.mem_univ j)))
  have hpd : ∀ j, |dtaciProb α γ α₀ w₀ η σ Q s (t + 1) j - dtaciProb α γ α₀ w₀ η σ Q s t j| ≤
      |dtaciProb α γ α₀ w₀ η σ Q s t j - dtaciTildeProb α γ α₀ w₀ η σ Q s t j| +
        σ t * |dtaciTildeProb α γ α₀ w₀ η σ Q s t j - 1 / (k : ℝ)| := fun j ↦ by
    rw [dtaciProb_succ_eq hw₀ hσ t j, show (1 - σ t) * dtaciTildeProb α γ α₀ w₀ η σ Q s t j +
          σ t / (k : ℝ) - dtaciProb α γ α₀ w₀ η σ Q s t j = -(dtaciProb α γ α₀ w₀ η σ Q s t j -
          dtaciTildeProb α γ α₀ w₀ η σ Q s t j) - σ t * (dtaciTildeProb α γ α₀ w₀ η σ Q s t j -
          1 / (k : ℝ)) by ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg (hσ t).1])
  calc |dtaciRemainder α γ α₀ w₀ η σ Q s t|
      ≤ ((∑ j : Fin k, |dtaciProb α γ α₀ w₀ η σ Q s t j - dtaciTildeProb α γ α₀ w₀ η σ Q s t j|) +
          σ t * ∑ j : Fin k, |dtaciTildeProb α γ α₀ w₀ η σ Q s t j - 1 / (k : ℝ)|) *
          ((1 + B) / γ_min) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
          (abs_mul _ _).le.trans (mul_le_mul (hpd j) (hcf j) (abs_nonneg _) (add_nonneg
            (abs_nonneg _) (mul_nonneg (hσ t).1 (abs_nonneg _)))))
    _ ≤ (η t * (1 + B) * Real.exp (η t * (1 + B)) + σ t * 2) * ((1 + B) / γ_min) :=
        mul_le_mul_of_nonneg_right (add_le_add htp (mul_le_mul_of_nonneg_left hmix (hσ t).1))
          (div_nonneg (by linarith) hγp.le)
    _ = ((1 + B) ^ 2 / γ_min) * η t * Real.exp (η t * (1 + B)) +
          2 * ((1 + B) / γ_min) * σ t := by ring

/-- Finite-horizon expected miscoverage bound for Dynamically-tuned Adaptive Conformal Inference
(DtACI) in terms of the initial/terminal surrogate gap, exponential-weights learning rates, and
uniform mixing rates. -/
theorem dtaci_expectedErr_bound {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j) (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j))
    (hw₀ : ∀ j, 0 < w₀ j) (hη : ∀ t, 0 ≤ η t) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) :
    let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, dtaciExpectedErr α γ α₀ w₀ η σ Q s t - α| ≤
      (1 + 2 * γ_max) / ((N : ℝ) * γ_min) + ((1 + 2 * γ_max) ^ 2 / γ_min) *
          ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, η t * Real.exp (η t * (1 + 2 * γ_max))) +
        2 * ((1 + γ_max) / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, σ t) := by
  intro γ_min γ_max; have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hγp : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hγ j
  have hγmp : 0 < γ_max :=
    (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨0, Finset.mem_univ _, hγ 0⟩
  have hmem : ∀ t j, dtaciExpertLevel α γ α₀ Q s t j ∈ Icc (-γ_max) (1 + γ_max) := fun t j ↦
    let hm := dtaciExpertLevel_mem_Icc (s := s) hα (fun i ↦ (hγ i).le) hα₀ hQ_bot hQ_top t j
    have hle : γ j ≤ γ_max := Finset.le_sup' γ (Finset.mem_univ j)
    ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have h_tilde : |dtaciTildeAlpha α γ α₀ w₀ η σ Q s 0 - dtaciTildeAlpha α γ α₀ w₀ η σ Q s N| ≤
      (1 + 2 * γ_max) / γ_min :=
    abs_dtaciTildeAlpha_sub_le (η := η) hw₀ hσ hγ hγmp.le (hmem 0) (hmem N)
  have h_rem : ∀ t, |dtaciRemainder α γ α₀ w₀ η σ Q s t| ≤ ((1 + 2 * γ_max) ^ 2 / γ_min) *
      (η t * Real.exp (η t * (1 + 2 * γ_max))) + 2 * ((1 + γ_max) / γ_min) * σ t := fun t ↦
    (abs_dtaciRemainder_le hα hw₀ hσ hγ (hη t) hγmp.le (hmem t) (hmem (t + 1))).trans (add_le_add
      (by rw [mul_assoc]; exact mul_le_mul (div_le_div_of_nonneg_right (by nlinarith [hγmp.le])
        hγp.le) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hη t, hγmp.le]))
        (hη t)) (mul_nonneg (hη t) (Real.exp_pos _).le) (div_nonneg (sq_nonneg _) hγp.le)) le_rfl)
  have hmean : (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, dtaciExpectedErr α γ α₀ w₀ η σ Q s t - α =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (dtaciExpectedErr α γ α₀ w₀ η σ Q s t - α) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp [hNp.ne']
  rw [hmean, sum_dtaciExpectedErr_sub_eq hw₀ hσ (fun j ↦ (hγ j).ne') N, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hNp.le)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h_tilde
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ h_rem t))))
    (inv_nonneg.mpr hNp.le)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp [hNp.ne', hγp.ne']; ring

private lemma tendsto_inv_mul_sum_range_zero_of_tendsto_zero {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a t) atTop (𝓝 0) := by
  refine (PaperLib.ProbabilityTheory.tendsto_cesaroMean_of_tendsto
    (ha.comp (tendsto_atTop_atTop.mpr
      fun b ↦ ⟨b + 1, fun n hn ↦ Nat.le_sub_of_add_le hn⟩))).congr fun N ↦ ?_
  rw [PaperLib.ProbabilityTheory.cesaroMean_real_eq]
  congr 1; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact Finset.sum_bij' (fun l _ ↦ l - 1) (fun t _ ↦ t + 1)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega)
      (fun t ht ↦ by rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)

/-- Asymptotic **DtACI expected coverage convergence**. -/
theorem tendsto_mean_dtaciExpectedErr {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hw₀ : ∀ j, 0 < w₀ j)
    (hη : ∀ t, 0 ≤ η t) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hη_lim : Tendsto η atTop (𝓝 0)) (hσ_lim : Tendsto σ atTop (𝓝 0))
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      dtaciExpectedErr α γ α₀ w₀ η σ Q s t) atTop (𝓝 α) := by
  set γ_min := Finset.univ.inf' Finset.univ_nonempty γ
  set γ_max := Finset.univ.sup' Finset.univ_nonempty γ
  have hγp : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hγ j
  have h1 : Tendsto (fun N : ℕ ↦ (1 + 2 * γ_max) / ((N : ℝ) * γ_min)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 1 + 2 * γ_max)).mul
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hγp))
  have hη_exp : Tendsto (fun t ↦ η t * Real.exp (η t * (1 + 2 * γ_max))) atTop (𝓝 0) := by
    simpa using hη_lim.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (by simpa using hη_lim.mul_const (1 + 2 * γ_max)))
  have h2 : Tendsto (fun N : ℕ ↦ ((1 + 2 * γ_max) ^ 2 / γ_min) * ((N : ℝ)⁻¹ *
      ∑ t ∈ Finset.range N, η t * Real.exp (η t * (1 + 2 * γ_max)))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_mul_sum_range_zero_of_tendsto_zero hη_exp).const_mul _
  have h3 : Tendsto (fun N : ℕ ↦ 2 * ((1 + γ_max) / γ_min) *
      ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, σ t)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_mul_sum_range_zero_of_tendsto_zero hσ_lim).const_mul _
  have hlim := (h1.add h2).add h3; rw [zero_add, zero_add] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, fun N hN ↦ by
      simpa only [Real.norm_eq_abs] using
        dtaci_expectedErr_bound hN hα hγ hα₀ hw₀ hη hσ hQ_bot hQ_top⟩) hlim)

/-- Almost-sure **DtACI empirical coverage convergence** via Azuma–Hoeffding + Borel–Cantelli. -/
theorem ae_tendsto_mean_dtaciSampleErr {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s : ℕ → Ω → ℝ} {J : ℕ → Ω → Fin k}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hw₀ : ∀ j, 0 < w₀ j)
    (hη : ∀ t, 0 ≤ η t) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hη_lim : Tendsto η atTop (𝓝 0)) (hσ_lim : Tendsto σ atTop (𝓝 0))
    (hQ_bot : ∀ t ω, ∀ x < 0, Q t ω x = ⊥) (hQ_top : ∀ t ω, ∀ x > 1, Q t ω x = ⊤)
    (h_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ dtaciSampleErr α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s n ω) (fun n ↦ J n ω) t))
    (h_cond : ∀ t, P[fun ω ↦ dtaciSampleErr α γ α₀ (fun n ↦ Q n ω)
        (fun n ↦ s n ω) (fun n ↦ J n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s n ω) t) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      dtaciSampleErr α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s n ω) (fun n ↦ J n ω) t) atTop (𝓝 α) := by
  let E : ℕ → Ω → ℝ := fun t ω ↦
    dtaciSampleErr α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s n ω) (fun n ↦ J n ω) t
  let μ : ℕ → Ω → ℝ :=
    fun t ω ↦ dtaciExpectedErr α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s n ω) t
  let D : ℕ → Ω → ℝ := fun t ω ↦ E t ω - (P[E t | ℱ t]) ω
  have hEm : ∀ t ω, E t ω ∈ Icc (0 : ℝ) 1 := fun _ _ ↦ ⟨aciErr_nonneg _ _ _, aciErr_le_one _ _ _⟩
  have hEi : ∀ t, Integrable (E t) P := fun t ↦ Integrable.of_bound
    ((h_meas t).mono (ℱ.le (t + 1))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hEm t ω).1]; exact (hEm t ω).2)
  have hDm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t) := fun t ↦
    (h_meas t).sub (stronglyMeasurable_condExp.mono (ℱ.mono t.le_succ))
  have hDb : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ 1 := fun t ↦ by
    have h0 := condExp_nonneg (m := ℱ t) (ae_of_all P fun ω ↦ (hEm t ω).1)
    have h1 := condExp_mono (m := ℱ t) (hEi t) (integrable_const (1 : ℝ))
      (ae_of_all _ fun ω ↦ (hEm t ω).2)
    rw [condExp_const (ℱ.le t)] at h1; filter_upwards [h0, h1] with ω hω0 hω1
    simp only [Pi.zero_apply] at hω0; exact abs_le.mpr ⟨by linarith [(hEm t ω).1],
      by linarith [(hEm t ω).2]⟩
  have hD0 : ∀ t, P[D t | ℱ t] =ᵐ[P] 0 := fun t ↦ by
    have hce := condExp_of_stronglyMeasurable (ℱ.le t)
      (stronglyMeasurable_condExp (m := ℱ t) (μ := P) (f := E t)) integrable_condExp
    exact (condExp_sub (hEi t) integrable_condExp (ℱ t)).trans
      (by rw [hce]; exact ae_of_all _ fun _ ↦ by simp)
  have h_ae_m : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, D t ω| < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    let ε : ℝ := ((m : ℝ) + 1)⁻¹
    let A : ℕ → Set Ω := fun N ↦ {ω | ε ≤ |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, D t ω|}
    have hA : ∀ N : ℕ, P.real (A N) ≤ 2 * (Real.exp (-(ε ^ 2 / 2))) ^ N := fun N ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have hemp : A 0 = ∅ := by
          ext ω; simp only [A, Set.mem_ofPred_eq, Finset.range_zero, Finset.sum_empty, mul_zero,
            abs_zero, not_le, mem_empty_iff_false, iff_false]; exact inv_pos.mpr (by positivity)
        rw [hemp, measureReal_empty]; positivity
      · have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hEq : A N = {ω | (N : ℝ) * ε ≤ |∑ t ∈ Finset.range N, D t ω|} := by
          ext ω; simp only [A, Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNp.le)]
          rw [← div_eq_inv_mul, le_div_iff₀ hNp, mul_comm ε (N : ℝ)]
        rw [hEq]; refine (azuma_hoeffding_abs_ge_le_of_const_bound hDm zero_le_one hDb hD0 N
          (by positivity)).trans_eq ?_; rw [← Real.exp_natCast_mul]; congr 2; field_simp [hNp.ne']
    have hs : Summable fun N ↦ P.real (A N) := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      hA ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (by positivity)))).mul_left 2)
    have hnt : ∑' N, P (A N) ≠ ⊤ := by
      rw [tsum_congr fun N ↦ (ENNReal.ofReal_toReal (measure_ne_top P (A N))).symm]
      exact hs.tsum_ofReal_ne_top
    exact (ae_eventually_notMem hnt).mono fun _ hω ↦ hω.mono fun _ hN ↦ lt_of_not_ge hN
  have h_ae_zero : ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, D t ω) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr h_ae_m] with ω hω; rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ; exact eventually_atTop.mp ((hω m).mono fun N hN ↦ by
      rw [Real.dist_eq, sub_zero]; exact hN.trans (by simpa [one_div] using hm))
  change ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, E t ω) atTop (𝓝 α)
  filter_upwards [h_ae_zero, ae_all_iff.mpr h_cond] with ω hω0 hω_cond
  have h_exp_lim := tendsto_mean_dtaciExpectedErr (s := fun n ↦ s n ω) hα hγ hα₀ hw₀ hη hσ
    hη_lim hσ_lim (fun t ↦ hQ_bot t ω) (fun t ↦ hQ_top t ω)
  have h_sum_eq : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, E t ω =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, D t ω + (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, μ t ω :=
    fun N ↦ by have hD : ∀ t, D t ω = E t ω - μ t ω := fun t ↦ by dsimp [D]; rw [hω_cond t]
               simp_rw [hD, Finset.sum_sub_distrib, mul_sub]; ring
  exact (by simpa using hω0.add h_exp_lim : Tendsto (fun N : ℕ ↦
    (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, D t ω + (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, μ t ω)
    atTop (𝓝 α)).congr fun N ↦ (h_sum_eq N).symm

private lemma exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
    (by fun_prop : Differentiable ℝ g).differentiableOn fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
        (hasDerivAt_neg x).exp.congr_deriv (by simp)
      have hd : HasDerivAt g (-1 + x + Real.exp (-x)) x :=
        ((h1.add h2).sub h3).congr_deriv (by ring)
      rw [hd.deriv]; linarith [Real.add_one_le_exp (-x)]
  have hle := hmono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
  dsimp only [g] at hle; linarith [show (1 : ℝ) - 0 + 0 ^ 2 / 2 - Real.exp (-0) = 0 by simp]

private lemma sum_Ico_sub (f : ℕ → ℝ) {r s : ℕ} (hrs : r ≤ s) :
    ∑ t ∈ Finset.Ico r s, (f (t + 1) - f t) = f s - f r := by
  induction s, hrs using Nat.le_induction with | base => simp | succ s' hs' ih =>
    rw [Finset.sum_Ico_succ_top hs', ih]; ring

/-- **Fixed-Share second-order Hedge regret** on `Finset.Ico r s` against expert `j`. -/
theorem dtaci_fixedShare_regret_le {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s_seq : ℕ → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    {η₀ σ₀ : ℝ} (hη₀ : 0 < η₀) (hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1)
    (hη_eq : ∀ t ∈ Finset.Ico r s, η t = η₀) (hσ_eq : ∀ t ∈ Finset.Ico r s, σ t = σ₀)
    (j : Fin k) :
    ∑ t ∈ Finset.Ico r s, (dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t -
        pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (dtaciExpertLevel α γ α₀ Q s_seq t j)) ≤
      (-Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq r j) +
          ((s - r : ℕ) : ℝ) * (-Real.log (1 - σ₀))) / η₀ +
        (η₀ / 2) * ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t := by
  let ℓ : ℕ → Fin k → ℝ := fun t i ↦
    pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (dtaciExpertLevel α γ α₀ Q s_seq t i)
  have hstep : ∀ t ∈ Finset.Ico r s, η₀ * (dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t - ℓ t j) ≤
      (η₀ ^ 2 / 2) * dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t +
        (Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq (t + 1) j) -
          Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq t j)) + (-Real.log (1 - σ₀)) := fun t ht ↦ by
    let Z : ℝ := ∑ i : Fin k, dtaciProb α γ α₀ w₀ η σ Q s_seq t i * Real.exp (-η₀ * ℓ t i)
    have hZ_pos : 0 < Z := Finset.sum_pos
      (fun i _ ↦ mul_pos (dtaciProb_pos hw₀ hσ_all t i) (Real.exp_pos _)) Finset.univ_nonempty
    have hZ_le : Z ≤ 1 - η₀ * dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t +
        (η₀ ^ 2 / 2) * dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t := calc
      Z ≤ ∑ i : Fin k, dtaciProb α γ α₀ w₀ η σ Q s_seq t i *
            (1 - η₀ * ℓ t i + (η₀ * ℓ t i) ^ 2 / 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (by rw [neg_mul]; exact exp_neg_le_one_sub_add_half_sq (mul_nonneg hη₀.le
              (pinballLoss_nonneg hα _ _))) (dtaciProb_nonneg hw₀ hσ_all t i)
      _ = _ := by
          simp_rw [show ∀ i : Fin k, dtaciProb α γ α₀ w₀ η σ Q s_seq t i *
              (1 - η₀ * ℓ t i + (η₀ * ℓ t i) ^ 2 / 2) = dtaciProb α γ α₀ w₀ η σ Q s_seq t i -
                η₀ * (dtaciProb α γ α₀ w₀ η σ Q s_seq t i * ℓ t i) +
                (η₀ ^ 2 / 2) * (dtaciProb α γ α₀ w₀ η σ Q s_seq t i * ℓ t i ^ 2) from
            fun _ ↦ by ring]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_dtaciProb_eq_one hw₀ hσ_all t,
            ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    have hlogZ := Real.log_le_sub_one_of_pos hZ_pos
    have htp : dtaciTildeProb α γ α₀ w₀ η σ Q s_seq t j =
        dtaciProb α γ α₀ w₀ η σ Q s_seq t j * Real.exp (-η₀ * ℓ t j) / Z := by
      simpa only [hη_eq t ht] using dtaciTildeProb_eq_div_Z (α := α) (γ := γ) (α₀ := α₀)
        (η := η) (Q := Q) (s := s_seq) hw₀ hσ_all t j
    have hp_ge : (1 - σ₀) * dtaciProb α γ α₀ w₀ η σ Q s_seq t j * Real.exp (-η₀ * ℓ t j) / Z ≤
        dtaciProb α γ α₀ w₀ η σ Q s_seq (t + 1) j := by
      rw [dtaciProb_succ_eq hw₀ hσ_all t j, hσ_eq t ht,
        show (1 - σ₀) * dtaciProb α γ α₀ w₀ η σ Q s_seq t j * Real.exp (-η₀ * ℓ t j) / Z =
          (1 - σ₀) * dtaciTildeProb α γ α₀ w₀ η σ Q s_seq t j by rw [htp]; ring]
      linarith [div_nonneg hσ₀.1.le (Nat.cast_nonneg k)]
    have hlog_p := Real.log_le_log (div_pos (mul_pos (mul_pos (sub_pos.mpr hσ₀.2)
      (dtaciProb_pos hw₀ hσ_all t j)) (Real.exp_pos _)) hZ_pos) hp_ge
    rw [Real.log_div (mul_pos (mul_pos (sub_pos.mpr hσ₀.2) (dtaciProb_pos hw₀ hσ_all t j))
        (Real.exp_pos _)).ne' hZ_pos.ne', Real.log_mul (mul_pos (sub_pos.mpr hσ₀.2)
        (dtaciProb_pos hw₀ hσ_all t j)).ne' (Real.exp_pos _).ne', Real.log_mul
        (sub_pos.mpr hσ₀.2).ne' (dtaciProb_pos hw₀ hσ_all t j).ne', Real.log_exp] at hlog_p
    linarith
  have hsum := Finset.sum_le_sum hstep
  have hlog_s : Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq s j) ≤ 0 :=
    Real.log_nonpos (dtaciProb_nonneg hw₀ hσ_all s j) (dtaciProb_le_one hw₀ hσ_all s j)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Ico_sub (fun t ↦ Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq t j)) hrs.le,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hη₀.le; rw [mul_div_cancel_left₀ _ hη₀.ne'] at hdiv
  have hnum : η₀ ^ 2 / 2 * ∑ x ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq x +
        (Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq s j) -
          Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq r j)) + ↑(s - r) * -Real.log (1 - σ₀) ≤
      η₀ ^ 2 / 2 * ∑ x ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq x +
        (-Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq r j) + ↑(s - r) * -Real.log (1 - σ₀)) := by
    linarith
  refine (hdiv.trans (div_le_div_of_nonneg_right hnum hη₀.le)).trans_eq ?_
  field_simp [hη₀.ne']; ring

/-- Single-expert **ACI online gradient descent dynamic regret bound**. -/
theorem aci_ogd_dynamic_regret_le {α γ α₀ : ℝ} {Q : ℕ → ℝ → EReal} {s_seq αStar : ℕ → ℝ}
    {r s : ℕ} (hrs : r < s) (hα : α ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hα₀ : α₀ ∈ Icc (-γ) (1 + γ)) (hQ_mono : ∀ t, Monotone (Q t))
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤)
    (hαStar : ∀ t ∈ Finset.Ico r s, αStar t ∈ Icc (0 : ℝ) 1) :
    ∑ t ∈ Finset.Ico r s,
      (pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (aciLevel α γ α₀ Q s_seq t) -
        pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (αStar t)) ≤
      (1 + γ) ^ 2 / (2 * γ) + ((1 + γ) / γ) * ∑ t ∈ Finset.Ico (r + 1) s,
        |αStar t - αStar (t - 1)| + ((s - r : ℕ) : ℝ) * (γ / 2) := by
  let a : ℕ → ℝ := aciLevel α γ α₀ Q s_seq
  have ham : ∀ t, a t ∈ Icc (-γ) (1 + γ) := fun t ↦ aciLevel_mem_Icc hα hγ.le hα₀ hQ_bot hQ_top t
  have hsum := Finset.sum_le_sum (s := Finset.Ico r s) fun t _ ↦ by
    have hs := pinballLoss_sub_le_aciErr (s := s_seq) t (hQ_mono t) (hQ_bot t) (hQ_top t)
      α (a t) (αStar t)
    set g := aciErr (Q t) (s_seq t) (a t) - α; have hg : g ^ 2 ≤ 1 := by
      have h0 : -1 ≤ g := by linarith [aciErr_nonneg (Q t) (s_seq t) (a t), hα.2]
      have h1 : g ≤ 1 := by linarith [aciErr_le_one (Q t) (s_seq t) (a t), hα.1]
      nlinarith
    have hid : g * (a t - αStar t) = ((a t - αStar t) ^ 2 - (a (t + 1) - αStar t) ^ 2) /
        (2 * γ) + (γ / 2) * g ^ 2 := by
      rw [show a (t + 1) = a t - γ * g by simp only [a, g, aciLevel_succ]; ring]
      field_simp [hγ.ne']; ring
    exact (by nlinarith [hs, hid, hg, hγ] : pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (a t) -
      pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (αStar t) ≤
      ((a t - αStar t) ^ 2 - (a (t + 1) - αStar t) ^ 2) / (2 * γ) + γ / 2)
  have hsplit : ∑ t ∈ Finset.Ico r s, ((a t - αStar t) ^ 2 - (a (t + 1) - αStar t) ^ 2) =
      (a r - αStar r) ^ 2 - (a s - αStar (s - 1)) ^ 2 +
        ∑ t ∈ Finset.Ico (r + 1) s, ((a t - αStar t) ^ 2 - (a t - αStar (t - 1)) ^ 2) := by
    rw [Finset.sum_sub_distrib,
      Finset.sum_eq_sum_Ico_succ_bot hrs (f := fun t ↦ (a t - αStar t) ^ 2),
      show ∑ t ∈ Finset.Ico r s, (a (t + 1) - αStar t) ^ 2 = ∑ t ∈ Finset.Ico (r + 1) s,
        (a t - αStar (t - 1)) ^ 2 + (a s - αStar (s - 1)) ^ 2 by
      rw [← Finset.sum_Ico_succ_top (by omega : r + 1 ≤ s)]
      exact Finset.sum_bij' (fun t _ ↦ t + 1) (fun t _ ↦ t - 1) (fun t ht ↦ by
        rw [Finset.mem_Ico] at ht ⊢; omega) (fun t ht ↦ by rw [Finset.mem_Ico] at ht ⊢; omega)
        (fun _ _ ↦ by omega) (fun t ht ↦ by rw [Finset.mem_Ico] at ht; omega) (fun _ _ ↦ rfl),
      Finset.sum_sub_distrib]; ring
  have hrb : (a r - αStar r) ^ 2 ≤ (1 + γ) ^ 2 := by
    have ha : |a r - αStar r| ≤ 1 + γ := abs_le.mpr
      ⟨by linarith [(ham r).1, (hαStar r (Finset.mem_Ico.mpr ⟨le_rfl, hrs⟩)).2],
        by linarith [(ham r).2, (hαStar r (Finset.mem_Ico.mpr ⟨le_rfl, hrs⟩)).1]⟩
    nlinarith [sq_abs (a r - αStar r), abs_nonneg (a r - αStar r)]
  have hsh : ∑ t ∈ Finset.Ico (r + 1) s, ((a t - αStar t) ^ 2 - (a t - αStar (t - 1)) ^ 2) ≤
      2 * (1 + γ) * ∑ t ∈ Finset.Ico (r + 1) s, |αStar t - αStar (t - 1)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have htm := Finset.mem_Ico.mp ht; have hat := ham t
    have hs0 := hαStar t (Finset.mem_Ico.mpr ⟨by omega, htm.2⟩)
    have hs1 := hαStar (t - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have h1 : |2 * a t - αStar t - αStar (t - 1)| ≤ 2 * (1 + γ) :=
      abs_le.mpr ⟨by linarith [hat.1, hs0.2, hs1.2], by linarith [hat.2, hs0.1, hs1.1]⟩
    calc (a t - αStar t) ^ 2 - (a t - αStar (t - 1)) ^ 2
        = (αStar (t - 1) - αStar t) * (2 * a t - αStar t - αStar (t - 1)) := by ring
      _ ≤ |αStar t - αStar (t - 1)| * |2 * a t - αStar t - αStar (t - 1)| := by
          rw [abs_sub_comm]; exact (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ 2 * (1 + γ) * |αStar t - αStar (t - 1)| := by
          rw [mul_comm (2 * (1 + γ))]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, hsplit, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul] at hsum
  have hdiv : ((a r - αStar r) ^ 2 - (a s - αStar (s - 1)) ^ 2 +
        ∑ t ∈ Finset.Ico (r + 1) s, ((a t - αStar t) ^ 2 - (a t - αStar (t - 1)) ^ 2)) / (2 * γ) ≤
      ((1 + γ) ^ 2 + 2 * (1 + γ) * ∑ t ∈ Finset.Ico (r + 1) s, |αStar t - αStar (t - 1)|) /
        (2 * γ) := div_le_div_of_nonneg_right
    (by linarith [hrb, hsh, sq_nonneg (a s - αStar (s - 1))]) (by positivity)
  exact (hsum.trans (add_le_add hdiv le_rfl)).trans_eq (by field_simp [hγ.ne'])

/-- Exploration floor at the interval start `r` for `σ _ = 1 / (2 * (s - r))`. -/
theorem dtaciProb_ge_inv_two_mul {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s_seq : ℕ → ℝ} {r s : ℕ} (hrs : r < s)
    (hw₀ : ∀ j, 0 < w₀ j) (hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (h_init : (0 < r ∧ 1 / (2 * ((s - r : ℕ) : ℝ)) ≤ σ (r - 1)) ∨
      (r = 0 ∧ ∀ i j, w₀ i = w₀ j)) (j : Fin k) :
    1 / (2 * (k : ℝ) * ((s - r : ℕ) : ℝ)) ≤ dtaciProb α γ α₀ w₀ η σ Q s_seq r j := by
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hlg : (1 : ℝ) ≤ ((s - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - r)
  rcases h_init with ⟨hr, hσr⟩ | ⟨rfl, hw⟩
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'; rw [Nat.succ_sub_one] at hσr
    exact ((le_of_eq (by ring : 1 / (2 * (k : ℝ) * ((s - r'.succ : ℕ) : ℝ)) =
      (1 / (2 * ((s - r'.succ : ℕ) : ℝ))) / (k : ℝ))).trans (div_le_div_of_nonneg_right hσr
      hkp.le)).trans (dtaciProb_ge_sigma_div hw₀ hσ_all r' j)
  · have hsum : ∑ i : Fin k, dtaciWeight α γ α₀ w₀ η σ Q s_seq 0 i = (k : ℝ) * w₀ j := by
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [dtaciWeight_zero, hw i j], Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [dtaciProb_apply, dtaciWeight_zero, hsum, div_mul_cancel_right₀ (hw₀ j).ne', ← one_div,
      one_div_le_one_div (by positivity) hkp]; nlinarith

/-- Existence of a fixed-point constant learning rate `η₀ ≥ 0` on `Finset.Ico r s`. -/
theorem exists_dtaci_optimal_eta {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {Q : ℕ → ℝ → EReal}
    {s_seq : ℕ → ℝ} {r s : ℕ} (hrs : r < s) (hw₀ : ∀ j, 0 < w₀ j) :
    let σ : ℕ → ℝ := fun _ ↦ 1 / (2 * ((s - r : ℕ) : ℝ))
    ∃ η₀ : ℝ, 0 ≤ η₀ ∧
      η₀ = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
        ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ Q s_seq t) := by
  intro σ
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  have hl1 : (1 : ℝ) ≤ ((s - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - r)
  have hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun _ ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  let ℓ : ℕ → Fin k → ℝ := fun t j ↦
    pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (dtaciExpertLevel α γ α₀ Q s_seq t j)
  let S : ℝ → ℝ := fun x ↦
    ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ x) σ Q s_seq t
  let C : ℝ := Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2
  have hC : 0 < C := by linarith [Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk1 hl1)]
  by_cases hS0 : S 0 = 0
  · refine ⟨0, le_rfl, ?_⟩; change 0 = Real.sqrt (C / S 0); rw [hS0, div_zero, Real.sqrt_zero]
  · have hnz : ∃ t₀ ∈ Finset.Ico r s, ∃ j₀ : Fin k, 0 < ℓ t₀ j₀ ^ 2 := by
      by_contra h_all; push Not at h_all; exact hS0 (Finset.sum_eq_zero fun t ht ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [ℓ, le_antisymm (h_all t ht j) (sq_nonneg _)])
    obtain ⟨t₀, ht₀, j₀, hℓ⟩ := hnz
    let p_min : ℝ := min (1 / (2 * (k : ℝ) * ((s - r : ℕ) : ℝ)))
      (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ w₀ j / ∑ i : Fin k, w₀ i))
    have hpm : 0 < p_min := lt_min (by positivity) ((Finset.lt_inf'_iff
      Finset.univ_nonempty).mpr fun j _ ↦ div_pos (hw₀ j) (Finset.sum_pos (fun i _ ↦ hw₀ i)
      Finset.univ_nonempty))
    have hSg : ∀ x, p_min * ℓ t₀ j₀ ^ 2 ≤ S x := fun x ↦ by
      have hp : p_min ≤ dtaciProb α γ α₀ w₀ (fun _ ↦ x) σ Q s_seq t₀ j₀ := by
        cases t₀ with
        | zero => exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j₀))
        | succ m =>
          have heq : 1 / (2 * (k : ℝ) * ((s - r : ℕ) : ℝ)) = σ m / (k : ℝ) := by
            simp only [σ]; ring
          exact (min_le_left _ _).trans (heq.le.trans (dtaciProb_ge_sigma_div hw₀ hσ_all m j₀))
      exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans ((Finset.single_le_sum (f := fun j ↦
        dtaciProb α γ α₀ w₀ (fun _ ↦ x) σ Q s_seq t₀ j * ℓ t₀ j ^ 2) (fun j _ ↦ mul_nonneg
        (dtaciProb_nonneg hw₀ hσ_all t₀ j) (sq_nonneg _)) (Finset.mem_univ j₀)).trans
        (Finset.single_le_sum (f := fun t ↦ dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ x) σ Q s_seq t)
        (fun t _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (dtaciProb_nonneg hw₀ hσ_all t j)
        (sq_nonneg _)) ht₀))
    let M : ℝ := Real.sqrt (C / (p_min * ℓ t₀ j₀ ^ 2))
    have hcw : ∀ t j, Continuous (fun x : ℝ ↦ dtaciWeight α γ α₀ w₀ (fun _ ↦ x) σ Q s_seq t j) :=
      fun t ↦ by induction t with
        | zero => intro j; simp only [dtaciWeight_zero]; exact continuous_const
        | succ t ih =>
          intro j; simp only [dtaciWeight_succ, dtaciTildeWeight_apply]
          have htw : ∀ i, Continuous (fun x : ℝ ↦ dtaciWeight α γ α₀ w₀ (fun _ ↦ x) σ Q s_seq t i *
              Real.exp (-x * ℓ t i)) := fun i ↦ (ih i).mul (Real.continuous_exp.comp
            ((continuous_neg).mul continuous_const))
          exact (continuous_const.mul (htw j)).add (continuous_const.mul (by fun_prop))
    have hcS : Continuous S := by
      have hcp : ∀ t j, Continuous (fun x : ℝ ↦ dtaciProb α γ α₀ w₀ (fun _ ↦ x) σ Q s_seq t j) :=
        fun t j ↦ (hcw t j).div (by fun_prop) (fun x ↦ (sum_dtaciWeight_pos hw₀ hσ_all t).ne')
      dsimp only [S]; simp_rw [dtaciExpectedLossSq_apply]; fun_prop
    let g : ℝ → ℝ := fun x ↦ Real.sqrt (C / S x) - x
    have hgc : ContinuousOn g (Icc 0 M) := (Real.continuous_sqrt.comp (continuous_const.div hcS
      (fun x ↦ (lt_of_lt_of_le (mul_pos hpm hℓ) (hSg x)).ne'))).continuousOn.sub continuousOn_id
    have hgM : g M ≤ 0 := by
      linarith [Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hC.le (mul_pos hpm hℓ) (hSg M))]
    obtain ⟨η₀, hm, he⟩ := intermediate_value_Icc' (Real.sqrt_nonneg _) hgc ⟨hgM, by simp [g]⟩
    exact ⟨η₀, hm.1, by linarith⟩

private lemma dtaci_grid_choose (γ : Fin k → ℝ) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_rat : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    {target : ℝ} (h_bot : γ 0 ≤ target)
    (h_top : target ≤ γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) :
    ∃ jStar : Fin k, target ≤ γ jStar ∧ γ jStar ≤ 2 * target := by
  by_cases hex : ∃ j : Fin k, γ j = target
  · obtain ⟨j, hj⟩ := hex; exact ⟨j, hj.symm.le, by linarith [hγ_pos j]⟩
  · have hkl : target < γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ :=
      lt_of_le_of_ne h_top (fun h ↦ hex ⟨_, h.symm⟩)
    let A := Finset.univ.filter (fun j : Fin k ↦ γ j ≤ target)
    have hAn : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h_bot⟩⟩
    set j₀ := A.max' hAn
    have hj₀ : j₀ ∈ Finset.univ ∧ γ j₀ ≤ target := Finset.mem_filter.mp (Finset.max'_mem A hAn)
    have hlt : j₀.val + 1 < k := by
      by_contra hge; have hkp : 0 < k := NeZero.pos k
      have hlast : j₀ = ⟨k - 1, Nat.sub_lt hkp Nat.one_pos⟩ :=
        Fin.ext (by have := j₀.isLt; dsimp; omega)
      rw [hlast] at hj₀; linarith
    let jStar : Fin k := ⟨j₀.val + 1, hlt⟩; have hjgt : target < γ jStar := by
      by_contra hle; have hm := Finset.le_max' A jStar
        (Finset.mem_filter.mpr ⟨Finset.mem_univ jStar, not_lt.mp hle⟩)
      change jStar.val ≤ j₀.val at hm; dsimp [jStar] at hm; omega
    have hrat := hγ_rat j₀.val hlt; rw [Fin.eta j₀ _] at hrat
    exact ⟨jStar, hjgt.le, ((div_le_iff₀ (hγ_pos j₀)).mp hrat).trans (by linarith [hj₀.2])⟩

private lemma len_mul_neg_log_one_sub_half_div_le {len : ℝ} (hlen : 1 ≤ len) :
    len * (-Real.log (1 - 1 / (2 * len))) ≤ 1 := by
  have hp : 0 < len := lt_of_lt_of_le zero_lt_one hlen
  have hs : 0 < 1 - 1 / (2 * len) := sub_pos.mpr (by rw [div_lt_one (by positivity)]; linarith)
  have h21 : 2 * len - 1 ≠ 0 := by linarith
  have hl : -Real.log (1 - 1 / (2 * len)) ≤ (1 / (2 * len)) / (1 - 1 / (2 * len)) := by
    rw [← Real.log_inv]; refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)).trans_eq ?_
    field_simp [hs.ne', hp.ne', h21]; ring
  have hi : (1 / (2 * len)) / (1 - 1 / (2 * len)) ≤ 1 / len := by
    rw [div_le_div_iff₀ hs hp]; have h1 : (1 / (2 * len)) * len = 1 / 2 := by field_simp [hp.ne']
    have h2 : 1 / (2 * len) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  exact (mul_le_mul_of_nonneg_left (hl.trans hi) hp.le).trans_eq (mul_one_div_cancel hp.ne')

private lemma dtaci_fs_sqrt_le {C S len : ℝ} (hC : 0 ≤ C) (hS : 0 < S) (hlen : 0 < len) :
    len⁻¹ * (C / Real.sqrt (C / S) + Real.sqrt (C / S) / 2 * S) ≤
      2 * Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S) := by
  have hsp : Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S) = len⁻¹ * Real.sqrt (C * S) := by
    rw [← Real.sqrt_mul (div_nonneg hC hlen.le), show C / len * (len⁻¹ * S) = len⁻¹ ^ 2 * (C * S)
      by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hlen.le)]
  have hCe : C / Real.sqrt (C / S) = Real.sqrt (C * S) := by
    rcases hC.eq_or_lt with rfl | hCp
    · simp
    · rw [div_eq_iff (Real.sqrt_pos.mpr (div_pos hCp hS)).ne', ← Real.sqrt_mul
        (mul_nonneg hCp.le hS.le), show C * S * (C / S) = C ^ 2 by field_simp [hS.ne']]
      exact (Real.sqrt_sq hCp.le).symm
  have hSe : Real.sqrt (C / S) * S = Real.sqrt (C * S) := by
    rw [show Real.sqrt (C / S) * S = Real.sqrt (C / S) * Real.sqrt (S ^ 2) by
      rw [Real.sqrt_sq hS.le], ← Real.sqrt_mul (div_nonneg hC hS.le)]
    congr 1; field_simp [hS.ne']
  have hnn : 0 ≤ Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S) := by positivity
  calc len⁻¹ * (C / Real.sqrt (C / S) + Real.sqrt (C / S) / 2 * S)
      = len⁻¹ * (C / Real.sqrt (C / S) + Real.sqrt (C / S) * S / 2) := by ring
    _ = (3 / 2) * (len⁻¹ * Real.sqrt (C * S)) := by rw [hCe, hSe]; ring
    _ = (3 / 2) * Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S) := by rw [← hsp]; ring
    _ ≤ 2 * Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S) := by linarith

private lemma dtaci_ogd_target_le {γ_j γ_max V len : ℝ} (hγj : 0 < γ_j) (hγ_max : γ_j ≤ γ_max)
    (hV : 0 ≤ V) (hlen : 0 < len) (hlo : Real.sqrt ((V + 1) / len) ≤ γ_j)
    (hhi : γ_j ≤ 2 * Real.sqrt ((V + 1) / len)) :
    len⁻¹ * ((1 + γ_j) ^ 2 / (2 * γ_j) + ((1 + γ_j) / γ_j) * V + len * (γ_j / 2)) ≤
      4 * (1 + γ_max) ^ 2 * Real.sqrt ((V + 1) / len) := by
  set t := Real.sqrt ((V + 1) / len); have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hγm : 0 < γ_max := hγj.trans_le hγ_max; have h1 : 1 + γ_j ≤ (1 + γ_max) ^ 2 := by nlinarith
  have h2 : (1 + γ_j) ^ 2 ≤ (1 + γ_max) ^ 2 := by nlinarith
  calc len⁻¹ * ((1 + γ_j) ^ 2 / (2 * γ_j) + ((1 + γ_j) / γ_j) * V + len * (γ_j / 2))
      ≤ len⁻¹ * ((1 + γ_max) ^ 2 / γ_j + ((1 + γ_max) ^ 2 / γ_j) * V + len * (γ_j / 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl)
          (inv_nonneg.mpr hlen.le)
        · rw [div_le_div_iff₀ (by linarith) hγj]; nlinarith
        · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hγj.le) hV
    _ = (1 + γ_max) ^ 2 * ((V + 1) / len) / γ_j + γ_j / 2 := by field_simp [hlen.ne', hγj.ne']; ring
    _ ≤ (1 + γ_max) ^ 2 * t ^ 2 / t + (2 * t) / 2 := by
        refine add_le_add ?_ (div_le_div_of_nonneg_right hhi zero_le_two)
        rw [show t ^ 2 = (V + 1) / len from Real.sq_sqrt (by positivity)]
        exact div_le_div_of_nonneg_left (by positivity) ht hlo
    _ = (1 + γ_max) ^ 2 * t + t := by field_simp [ht.ne']
    _ ≤ 4 * (1 + γ_max) ^ 2 * t := by
        have hle1 : t ≤ (1 + γ_max) ^ 2 * t := le_mul_of_one_le_left ht.le (by nlinarith)
        linarith

/-- **Gibbs–Candès (2024) dynamic regret bound for DtACI**. -/
theorem dtaci_dynamic_regret_le {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s_seq αStar : ℕ → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j))
    (hγ_pos : ∀ j, 0 < γ j)
    (hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    (hγ_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (hγ_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      |αStar t - αStar (t - 1)| + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη : ∀ t, η t = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∑ t' ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t'))
    (hp_r : ∀ j, 1 / (2 * (k : ℝ) * ((s - r : ℕ) : ℝ)) ≤ dtaciProb α γ α₀ w₀ η σ Q s_seq r j)
    (hQ_mono : ∀ t, Monotone (Q t))
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤)
    (hαStar : ∀ t ∈ Finset.Ico r s, αStar t ∈ Icc (0 : ℝ) 1) :
    let len : ℝ := ((s - r : ℕ) : ℝ)
    let V : ℝ := ∑ t ∈ Finset.Ico (r + 1) s, |αStar t - αStar (t - 1)|
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t -
        len⁻¹ * ∑ t ∈ Finset.Ico r s, pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (αStar t) ≤
      2 * Real.sqrt ((Real.log ((k : ℝ) * len) + 2) / len) *
          Real.sqrt (len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t) +
        4 * (1 + γ_max) ^ 2 * Real.sqrt ((V + 1) / len) := by
  intro len V γ_max; have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  have hl1 : (1 : ℝ) ≤ len := by
    change (1 : ℝ) ≤ ((s - r : ℕ) : ℝ); exact_mod_cast (by omega : 1 ≤ s - r)
  have hlp : 0 < len := lt_of_lt_of_le zero_lt_one hl1
  have hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    rw [hσ t]; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hVn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set S : ℝ := ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t
  set C : ℝ := Real.log ((k : ℝ) * len) + 2; have hCp : 0 < C := by
    linarith [Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk1 hl1)]
  have hSn : 0 ≤ S := Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (dtaciProb_nonneg hw₀ hσ_all t j) (sq_nonneg _)
  rcases hSn.eq_or_lt with hS0 | hSp
  · have hl0 : ∀ t ∈ Finset.Ico r s, dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t = 0 :=
      fun t ht ↦ Finset.sum_eq_zero fun j _ ↦ by
        rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦
          mul_nonneg (dtaciProb_nonneg hw₀ hσ_all t j') (sq_nonneg _))).mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun t' _ ↦ Finset.sum_nonneg fun j _ ↦
            mul_nonneg (dtaciProb_nonneg hw₀ hσ_all t' j) (sq_nonneg _))).mp hS0.symm t ht)
          j (Finset.mem_univ j)) with hp0 | hq0
        · exact absurd hp0 (dtaciProb_pos hw₀ hσ_all t j).ne'
        · rw [sq_eq_zero_iff.mp hq0, mul_zero]
    rw [Finset.sum_eq_zero hl0, mul_zero, zero_sub]
    have hc0 : 0 ≤ len⁻¹ * ∑ t ∈ Finset.Ico r s,
        pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (αStar t) :=
      mul_nonneg (inv_nonneg.mpr hlp.le) (Finset.sum_nonneg fun t _ ↦ pinballLoss_nonneg hα _ _)
    have hr0 : 0 ≤ 2 * Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S) +
        4 * (1 + γ_max) ^ 2 * Real.sqrt ((V + 1) / len) := by positivity
    linarith
  · have hVl : V ≤ len := calc
      V ≤ ∑ _t ∈ Finset.Ico (r + 1) s, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦ by
            have hm := Finset.mem_Ico.mp ht
            have h1 := hαStar t (Finset.mem_Ico.mpr ⟨by omega, hm.2⟩)
            have h2 := hαStar (t - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      _ = ((s - (r + 1) : ℕ) : ℝ) := by simp [Nat.card_Ico]
      _ ≤ len := by
          change ((s - (r + 1) : ℕ) : ℝ) ≤ ((s - r : ℕ) : ℝ)
          exact_mod_cast (by omega : s - (r + 1) ≤ s - r)
    obtain ⟨jStar, hj_lo, hj_hi⟩ := dtaci_grid_choose γ hγ_pos hγ_ratio hγ_bot ((Real.sqrt_le_sqrt
      (by rw [add_div]; exact add_le_add (div_le_one_of_le₀ hVl hlp.le) le_rfl)).trans hγ_top)
    set η₀ : ℝ := Real.sqrt (C / S); have hη₀ : 0 < η₀ := Real.sqrt_pos.mpr (div_pos hCp hSp)
    have hσ₀ : (1 / (2 * len)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    have hfs := dtaci_fixedShare_regret_le (α := α) (γ := γ) (α₀ := α₀) (w₀ := w₀) (Q := Q)
      (s_seq := s_seq) hrs hα hw₀ hσ_all hη₀ hσ₀ (fun t _ ↦ hη t) (fun t _ ↦ hσ t) jStar
    have hlbd : -Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq r jStar) +
        len * (-Real.log (1 - 1 / (2 * len))) ≤ C := by
      have h1 : -Real.log (dtaciProb α γ α₀ w₀ η σ Q s_seq r jStar) ≤
          Real.log ((k : ℝ) * len) + Real.log 2 := (neg_le_neg (Real.log_le_log (by positivity)
        (hp_r jStar))).trans_eq (by rw [one_div, Real.log_inv, neg_neg,
        show 2 * (k : ℝ) * len = ((k : ℝ) * len) * 2 by ring, Real.log_mul (by positivity)
        (by norm_num)])
      linarith [Real.log_two_lt_d9, len_mul_neg_log_one_sub_half_div_le hl1]
    let ℓ_fs := dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq
    let ℓ_j : ℕ → ℝ := fun t ↦
      pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (dtaciExpertLevel α γ α₀ Q s_seq t jStar)
    let ℓ_st : ℕ → ℝ := fun t ↦ pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (αStar t)
    have hfs2 : len⁻¹ * ∑ t ∈ Finset.Ico r s, (ℓ_fs t - ℓ_j t) ≤
        2 * Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S) :=
      (mul_le_mul_of_nonneg_left hfs (inv_nonneg.mpr hlp.le)).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right hlbd hη₀.le) le_rfl) (inv_nonneg.mpr hlp.le)).trans
        (dtaci_fs_sqrt_le hCp.le hSp hlp))
    have hogd2 : len⁻¹ * ∑ t ∈ Finset.Ico r s, (ℓ_j t - ℓ_st t) ≤
        4 * (1 + γ_max) ^ 2 * Real.sqrt ((V + 1) / len) :=
      (mul_le_mul_of_nonneg_left (aci_ogd_dynamic_regret_le (Q := Q) (s_seq := s_seq) hrs hα
        (hγ_pos jStar) (hα₀ jStar) hQ_mono hQ_bot hQ_top hαStar) (inv_nonneg.mpr hlp.le)).trans
        (dtaci_ogd_target_le (hγ_pos jStar) (Finset.le_sup' γ (Finset.mem_univ jStar)) hVn hlp
          hj_lo hj_hi)
    rw [show len⁻¹ * ∑ t ∈ Finset.Ico r s, ℓ_fs t - len⁻¹ * ∑ t ∈ Finset.Ico r s, ℓ_st t =
        len⁻¹ * ∑ t ∈ Finset.Ico r s, (ℓ_fs t - ℓ_j t) +
        len⁻¹ * ∑ t ∈ Finset.Ico r s, (ℓ_j t - ℓ_st t) by simp_rw [Finset.sum_sub_distrib]; ring]
    exact add_le_add hfs2 hogd2
end
/-! ### 4. Non-vacuity and sharpness witnesses -/
private lemma unitIcc_quantile_props :
    let Q : ℕ → ℝ → EReal := fun _ x ↦ if x < 0 then ⊥ else if 1 < x then ⊤ else (x : EReal)
    ∀ t, Monotone (Q t) ∧ (∀ x < 0, Q t x = ⊥) ∧ (∀ x > 1, Q t x = ⊤) := by
  intro Q t; refine ⟨fun x y hxy ↦ ?_, fun x hx ↦ by simp [Q, hx], fun x hx ↦ ?_⟩
  · dsimp only [Q]; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top |
      exact EReal.coe_le_coe_iff.mpr hxy | linarith
  · have hn : ¬ x < 0 := by linarith
    simp [Q, hn, hx]

/-- Non-vacuity witness for **ACI** with drifting quantile maps and oscillating scores. -/
theorem exists_aci_convergence_witness : ∃ (α γ α₀ : ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ),
      α ∈ Icc (0 : ℝ) 1 ∧ 0 < γ ∧ α₀ ∈ Icc (-γ) (1 + γ) ∧
      (∀ t, Monotone (Q t) ∧ (∀ x < 0, Q t x = ⊥) ∧ (∀ x > 1, Q t x = ⊤)) ∧
      aciLevel α γ α₀ Q s 1 ≠ α₀ ∧ (∀ t, aciLevel α γ α₀ Q s t ∈ Icc (-γ) (1 + γ)) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t)) atTop (𝓝 α) := by
  let Q : ℕ → ℝ → EReal := fun t x ↦
    if x < 0 then ⊥ else if 1 < x then ⊤ else ((x + (t : ℝ) / ((t : ℝ) + 1) : ℝ) : EReal)
  let s : ℕ → ℝ := fun t ↦ (t : ℝ) / ((t : ℝ) + 1) + if Even t then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  have hQb : ∀ t, ∀ x < 0, Q t x = ⊥ := fun t x hx ↦ by simp [Q, hx]
  have hQt : ∀ t, ∀ x > 1, Q t x = ⊤ := fun t x hx ↦ by
    have hn : ¬ x < 0 := by linarith
    simp [Q, hn, hx]
  have hQ0 : Q 0 (1 - 1 / 2) = ((1 / 2 : ℝ) : EReal) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; dsimp only [Q]
    split_ifs <;> first | linarith | norm_num
  have h1 : aciLevel (1 / 2) (1 / 4) (1 / 2) Q s 1 ≠ 1 / 2 := by
    have h0 : (s 0 : EReal) ≤ Q 0 (1 - 1 / 2) := by
      rw [show s 0 = 1 / 4 by simp [s], hQ0, EReal.coe_le_coe_iff]; norm_num
    rw [aciLevel_succ, aciLevel_zero, aciErr_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    norm_num
  have hQm : ∀ t, Monotone (Q t) ∧ (∀ x < 0, Q t x = ⊥) ∧ (∀ x > 1, Q t x = ⊤) := fun t ↦
    ⟨fun x y hxy ↦ by
      dsimp only [Q]
      split_ifs <;> (first | exact le_rfl | exact bot_le | exact le_top |
        exact EReal.coe_le_coe_iff.mpr (by linarith) | linarith), hQb t, hQt t⟩
  have hc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Icc (-(1 / 4 : ℝ)) (1 + 1 / 4) := by
    norm_num
  exact ⟨1 / 2, 1 / 4, 1 / 2, Q, s, hc.1, by norm_num, hc.2, hQm, h1,
    aciLevel_mem_Icc hc.1 (by norm_num) hc.2 hQb hQt,
    tendsto_mean_aciErr hc.1 (by norm_num) hc.2 hQb hQt⟩

/-- Non-vacuity witness for **DtACI** on 2 experts (`Fin 2`, `γ = ![0.05, 0.1]`). -/
theorem exists_dtaci_witness :
    ∃ (α : ℝ) (γ α₀ w₀ : Fin 2 → ℝ) (η σ : ℕ → ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ),
      γ = ![0.05, 0.1] ∧ α ∈ Icc (0 : ℝ) 1 ∧ (∀ j, 0 < γ j) ∧
      (∀ j, α₀ j ∈ Icc (0 : ℝ) 1) ∧ (∀ j, 0 < w₀ j) ∧ (∀ t, 0 ≤ η t) ∧ (∀ t, σ t ∈ Icc (0 : ℝ) 1) ∧
      Tendsto η atTop (𝓝 0) ∧ Tendsto σ atTop (𝓝 0) ∧
      (∀ t, Monotone (Q t) ∧ (∀ x < 0, Q t x = ⊥) ∧ (∀ x > 1, Q t x = ⊤)) ∧
      (∀ t j, σ t / 2 ≤ dtaciProb α γ α₀ w₀ η σ Q s (t + 1) j) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        dtaciExpectedErr α γ α₀ w₀ η σ Q s t) atTop (𝓝 α) := by
  let γ : Fin 2 → ℝ := ![0.05, 0.1]; let α₀ : Fin 2 → ℝ := ![0.1, 0.5]
  let w₀ : Fin 2 → ℝ := ![1, 2]; let η : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
  let σ : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 2)
  let s : ℕ → ℝ := fun t ↦ if Even t then 1 / 4 else 3 / 4
  let Q : ℕ → ℝ → EReal := fun _ x ↦ if x < 0 then ⊥ else if 1 < x then ⊤ else (x : EReal)
  have hγ : ∀ j, 0 < γ j := fun j ↦ by fin_cases j <;> norm_num [γ]
  have hα₀ : ∀ j, α₀ j ∈ Icc (0 : ℝ) 1 := fun j ↦ by fin_cases j <;> norm_num [α₀]
  have hw₀ : ∀ j, 0 < w₀ j := fun j ↦ by fin_cases j <;> norm_num [w₀]
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun _ ↦
    ⟨by dsimp [σ]; positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hηl : Tendsto η atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
    (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr fun t ↦ by simp [η, one_div]
  have hσl : Tendsto σ atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
    (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).congr fun t ↦ by simp [σ, one_div]
  exact ⟨0.1, γ, α₀, w₀, η, σ, Q, s, rfl, ⟨by norm_num, by norm_num⟩, hγ, hα₀, hw₀,
    fun _ ↦ by dsimp [η]; positivity, hσ, hηl, hσl, unitIcc_quantile_props,
    fun t j ↦ dtaciProb_ge_sigma_div hw₀ hσ t j,
    tendsto_mean_dtaciExpectedErr ⟨by norm_num, by norm_num⟩ hγ
      (fun j ↦ ⟨by linarith [(hγ j).le, (hα₀ j).1], by linarith [(hγ j).le, (hα₀ j).2]⟩) hw₀
      (fun _ ↦ by dsimp [η]; positivity) hσ hηl hσl (fun t ↦ (unitIcc_quantile_props t).2.1)
      (fun t ↦ (unitIcc_quantile_props t).2.2)⟩

private lemma aciLevel_const_err {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} {c : ℝ}
    (hc : ∀ t a, aciErr (Q t) (s t) a = c) (n : ℕ) :
    aciLevel (1 / 2) (1 / 2) (1 / 2) Q s n = 1 / 2 + (n : ℝ) * (1 / 2 * (1 / 2 - c)) := by
  induction n with | zero => simp | succ k ih => rw [aciLevel_succ, ih, hc k _]; push_cast; ring

/-- Negative sharpness witness: dropping `∀ x > 1, Q t x = ⊤` or dropping `∀ x < 0, Q t x = ⊥`
breaks `aciLevel ∈ [-γ, 1 + γ]`, even for monotone quantile maps with `α, α₀ ∈ [0, 1]`. -/
theorem exists_unbounded_aci_counterexample :
    (∃ (α γ α₀ : ℝ) (Q₁ : ℕ → ℝ → EReal) (s₁ : ℕ → ℝ) (t : ℕ),
      α ∈ Icc (0 : ℝ) 1 ∧ 0 < γ ∧ α₀ ∈ Icc 0 1 ∧
      (∀ n, Monotone (Q₁ n) ∧ (∀ x < 0, Q₁ n x = ⊥)) ∧
      aciLevel α γ α₀ Q₁ s₁ t ∉ Icc (-γ) (1 + γ)) ∧
    (∃ (α γ α₀ : ℝ) (Q₂ : ℕ → ℝ → EReal) (s₂ : ℕ → ℝ) (t : ℕ),
      α ∈ Icc (0 : ℝ) 1 ∧ 0 < γ ∧ α₀ ∈ Icc 0 1 ∧
      (∀ n, Monotone (Q₂ n) ∧ (∀ x > 1, Q₂ n x = ⊤)) ∧
      aciLevel α γ α₀ Q₂ s₂ t ∉ Icc (-γ) (1 + γ)) := by
  let Q₁ : ℕ → ℝ → EReal := fun _ x ↦ if x < 0 then ⊥ else (0 : EReal)
  let Q₂ : ℕ → ℝ → EReal := fun _ x ↦ if 1 < x then ⊤ else (1 : EReal)
  have h1 : ∀ t a, aciErr (Q₁ t) 1 a = 1 := fun t a ↦ by
    have hn : ¬ ((1 : EReal) ≤ Q₁ t (1 - a)) := by
      dsimp only [Q₁]; split_ifs
      · exact not_le.mpr (EReal.bot_lt_coe 1)
      · exact not_le.mpr (EReal.coe_lt_coe_iff.mpr zero_lt_one)
    simp [aciErr_apply, hn]
  have h2 : ∀ t a, aciErr (Q₂ t) 0 a = 0 := fun t a ↦ by
    have hl : (0 : EReal) ≤ Q₂ t (1 - a) := by
      dsimp only [Q₂]; split_ifs <;> [exact le_top; exact EReal.coe_le_coe_iff.mpr zero_le_one]
    simp [aciErr_apply, hl]
  exact ⟨⟨1 / 2, 1 / 2, 1 / 2, Q₁, fun _ ↦ 1, 5, ⟨by norm_num, by norm_num⟩, by norm_num,
    ⟨by norm_num, by norm_num⟩, fun n ↦ ⟨fun x y hxy ↦ by dsimp only [Q₁]; split_ifs <;>
      first | exact le_rfl | exact bot_le | linarith, fun x hx ↦ by simp [Q₁, hx]⟩,
    fun hm ↦ by linarith [hm.1, aciLevel_const_err h1 5]⟩, ⟨1 / 2, 1 / 2, 1 / 2, Q₂, fun _ ↦ 0, 5,
    ⟨by norm_num, by norm_num⟩, by norm_num, ⟨by norm_num, by norm_num⟩, fun n ↦ ⟨fun x y hxy ↦ by
      dsimp only [Q₂]; split_ifs <;> first | exact le_rfl | exact le_top | linarith, fun x hx ↦ by
      simp [Q₂, hx]⟩, fun hm ↦ by linarith [hm.2, aciLevel_const_err h2 5]⟩⟩
end ProbabilityTheory
