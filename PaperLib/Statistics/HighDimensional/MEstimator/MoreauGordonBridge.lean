module

public import PaperLib.Probability.GaussianComparison.CGMT
public import PaperLib.Statistics.HighDimensional.MEstimator.SystemExistence

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Convex.Deriv

/-!
# Moreau--Gordon Minimax Bridge for High-Dimensional M-Estimation

Deterministic convex-analytic, stability, and Sion minimax / Moreau-envelope bridge lemmas linking
empirical M-estimation objectives to separable auxiliary Gaussian minimax programs:

1. **Loss normalization (`ProbabilityTheory.normLoss`)**: reduction from general convex
   `L`-Lipschitz losses uniquely minimized at `0` to normalized losses (`ρ 0 = 0`, `L = 1`),
   radial coercivity, monotonicity away from `0`, and system/empirical-risk equivalence.
2. **Strict profile optimality and off-solution gap**: strict negativity of `mEstimatorProfile`
   at the unique system solution `α`, strict global minimality at `α`, and uniform positive gap
   on compact shells bounded away from `α`.
3. **Shifted empirical loss stability (`ProbabilityTheory.shiftedEmpiricalLoss`)**: convexity,
   Euclidean `(√n)⁻¹`-Lipschitz stability in both fitted residual and noise perturbation, and
   quantile-tail perturbation bounds under `G.toEuclideanLin`.
4. **Moreau--Gordon kernel and comparison bounds (`ProbabilityTheory.moreauGordonPsi`)**:
   joint continuity, convex-concave saddle structure, joint continuity of `gordonPrimalVal` and
   `gordonAuxVal`, exact primal dual representation on bounded linear images, shell lower bound via
   Sion minimax and Moreau envelopes, and point upper bound.

## Main declarations

* `ProbabilityTheory.normLoss`, `ProbabilityTheory.normLoss_def`,
  `ProbabilityTheory.normLoss_zero`, `ProbabilityTheory.convexOn_normLoss`,
  `ProbabilityTheory.lipschitzWith_normLoss`, `ProbabilityTheory.min_normLoss`,
  `ProbabilityTheory.coercive_normLoss`, `ProbabilityTheory.monotone_away_zero_normLoss`,
  `ProbabilityTheory.isMEstimatorSystemSol_normLoss_iff`,
  `ProbabilityTheory.isMinOn_normLoss_iff`.
* `ProbabilityTheory.mEstimatorProfile_sol_neg`,
  `ProbabilityTheory.mEstimatorProfile_lt_of_ne_sol`,
  `ProbabilityTheory.exists_gap_mEstimatorProfile_off_sol`.
* `ProbabilityTheory.shiftedEmpiricalLoss`, `ProbabilityTheory.shiftedEmpiricalLoss_def`,
  `ProbabilityTheory.shiftedEmpiricalLoss_zero`,
  `ProbabilityTheory.convexOn_shiftedEmpiricalLoss`,
  `ProbabilityTheory.abs_shiftedEmpiricalLoss_sub_le`,
  `ProbabilityTheory.abs_shiftedEmpiricalLoss_sub_noise_le`,
  `ProbabilityTheory.shiftedEmpiricalLoss_perturbation_le`.
* `ProbabilityTheory.moreauGordonPsi`, `ProbabilityTheory.moreauGordonPsi_def`,
  `ProbabilityTheory.continuousOn_moreauGordonPsi`,
  `ProbabilityTheory.convexOn_moreauGordonPsi`,
  `ProbabilityTheory.concaveOn_moreauGordonPsi`,
  `ProbabilityTheory.continuous_gordonPrimalVal_moreauGordonPsi`,
  `ProbabilityTheory.continuous_gordonAuxVal_moreauGordonPsi`,
  `ProbabilityTheory.shiftedEmpiricalLoss_le_iSup_gordonPrimalKernel`,
  `ProbabilityTheory.iSup_gordonPrimalKernel_eq_shiftedEmpiricalLoss_of_norm_le`,
  `ProbabilityTheory.moreauGordon_shell_aux_lower`,
  `ProbabilityTheory.moreauGordon_point_aux_upper`.

## Formalization notes

None.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Loss normalization (`ρ 0 = 0`, `L = 1`) -/

section Normalization

/-- Normalized loss `(ρ x - ρ 0) / L` with value `0` at `0` and unit Lipschitz constant when
`ρ` is `L`-Lipschitz (`0 < L`). -/
def normLoss (ρ : ℝ → ℝ) (L x : ℝ) : ℝ :=
  (ρ x - ρ 0) / L

/-- Definitional unfolding of `ProbabilityTheory.normLoss`. -/
theorem normLoss_def (ρ : ℝ → ℝ) (L x : ℝ) :
    normLoss ρ L x = (ρ x - ρ 0) / L := by rfl

/-- At the origin `x = 0`, `normLoss ρ L 0 = 0`. -/
@[simp]
theorem normLoss_zero (ρ : ℝ → ℝ) (L : ℝ) : normLoss ρ L 0 = 0 := by
  simp [normLoss_def]

/-- Normalization by `L > 0` preserves global convexity on `ℝ`. -/
theorem convexOn_normLoss {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hconv : ConvexOn ℝ univ ρ) :
    ConvexOn ℝ univ (normLoss ρ L) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hc := hconv.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [normLoss_def, smul_eq_mul] at hc ⊢
  have h1 : (ρ (a * x + b * y) - ρ 0) / L ≤ (a * ρ x + b * ρ y - ρ 0) / L :=
    div_le_div_of_nonneg_right (sub_le_sub_right hc _) hL.le
  have h2 : (a * ρ x + b * ρ y - ρ 0) / L =
      a * ((ρ x - ρ 0) / L) + b * ((ρ y - ρ 0) / L) := by
    linear_combination (ρ 0 / L) * hab
  exact h1.trans_eq h2

/-- Normalization of an `L`-Lipschitz loss (`0 < L`) is `1`-Lipschitz. -/
theorem lipschitzWith_normLoss {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hLip : LipschitzWith ⟨L, hL.le⟩ ρ) : LipschitzWith 1 (normLoss ρ L) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, normLoss_def]
  have h0 := hLip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h0
  rw [show (ρ x - ρ 0) / L - (ρ y - ρ 0) / L = (ρ x - ρ y) / L by ring,
    abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_comm]
  exact h0

/-- If `ρ` is uniquely minimized at `0` and `0 < L`, then `normLoss ρ L x > 0` for `x ≠ 0`. -/
theorem min_normLoss {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) : ∀ x : ℝ, x ≠ 0 → 0 < normLoss ρ L x :=
  fun x hx ↦ div_pos (sub_pos.2 (hmin x hx)) hL

/-- Radial monotonicity away from `0` for `normLoss`: if `0 < t ≤ |x|`, then
`min (normLoss ρ L t) (normLoss ρ L (-t)) ≤ normLoss ρ L x`. -/
theorem monotone_away_zero_normLoss {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hconv : ConvexOn ℝ univ ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) :
    ∀ {t x : ℝ}, 0 < t → t ≤ |x| → min (normLoss ρ L t) (normLoss ρ L (-t)) ≤ normLoss ρ L x := by
  intro t x ht htx
  have hconv_n := convexOn_normLoss hL hconv
  have hmin_n := min_normLoss hL hmin
  have hx0 : x ≠ 0 := fun hx ↦ by rw [hx, abs_zero] at htx; linarith
  have hfx_pos : 0 < normLoss ρ L x := hmin_n x hx0
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · have htx' : t ≤ x := by rwa [abs_of_nonneg hx_nn] at htx
    have hx_pos : 0 < x := ht.trans_le htx'
    have hsl := hconv_n.secant_mono (mem_univ 0) (mem_univ t) (mem_univ x)
      ht.ne' hx_pos.ne' htx'
    simp only [normLoss_zero, sub_zero] at hsl
    have hmul : normLoss ρ L t ≤ (t / x) * normLoss ρ L x := by
      have h1 := mul_le_mul_of_nonneg_right hsl ht.le
      rw [div_mul_cancel₀ _ ht.ne'] at h1
      linarith [show normLoss ρ L x / x * t = (t / x) * normLoss ρ L x by ring]
    have hle_fx : (t / x) * normLoss ρ L x ≤ 1 * normLoss ρ L x :=
      mul_le_mul_of_nonneg_right ((div_le_one hx_pos).2 htx') hfx_pos.le
    exact (min_le_left _ _).trans (hmul.trans (hle_fx.trans_eq (one_mul _)))
  · have htx' : x ≤ -t := by rw [abs_of_neg hx_neg] at htx; linarith
    have hsl := hconv_n.secant_mono (mem_univ 0) (mem_univ x) (mem_univ (-t))
      hx_neg.ne (neg_ne_zero.2 ht.ne') htx'
    simp only [normLoss_zero, sub_zero] at hsl
    have hmul : normLoss ρ L (-t) ≤ ((-t) / x) * normLoss ρ L x := by
      have h1 := mul_le_mul_of_nonpos_right hsl (neg_nonpos.2 ht.le)
      rw [div_mul_cancel₀ _ (neg_ne_zero.2 ht.ne')] at h1
      linarith [show normLoss ρ L x / x * (-t) = ((-t) / x) * normLoss ρ L x by ring]
    have hle1 : (-t) / x ≤ 1 := by rw [div_le_iff_of_neg hx_neg, one_mul]; exact htx'
    have hle_fx : ((-t) / x) * normLoss ρ L x ≤ 1 * normLoss ρ L x :=
      mul_le_mul_of_nonneg_right hle1 hfx_pos.le
    exact (min_le_right _ _).trans (hmul.trans (hle_fx.trans_eq (one_mul _)))

/-- Linear coercivity of `normLoss ρ L` with slope `r₀ = min (normLoss ρ L 1) (normLoss ρ L (-1))`
in `(0, 1]`. -/
theorem coercive_normLoss {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL.le⟩ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) :
    ∃ r₀ > (0 : ℝ), r₀ ≤ 1 ∧ ∀ x : ℝ, r₀ * (|x| - 1) ≤ normLoss ρ L x := by
  set r₀ := min (normLoss ρ L 1) (normLoss ρ L (-1))
  have hmin_n := min_normLoss hL hmin
  have hconv_n := convexOn_normLoss hL hconv
  have hLip_n := lipschitzWith_normLoss hL hLip
  have hr₀_pos : 0 < r₀ := lt_min (hmin_n 1 one_ne_zero) (hmin_n (-1) (by norm_num))
  have hr₀_le : r₀ ≤ 1 := by
    have h1 : |normLoss ρ L 1 - normLoss ρ L 0| ≤ (1 : ℝ) * |1 - 0| := by
      simpa [Real.dist_eq] using hLip_n.dist_le_mul 1 0
    rw [normLoss_zero, sub_zero, sub_zero, abs_one, mul_one] at h1
    exact (min_le_left _ _).trans ((le_abs_self _).trans h1)
  refine ⟨r₀, hr₀_pos, hr₀_le, fun x ↦ ?_⟩
  have hfx_nn : 0 ≤ normLoss ρ L x := by
    rcases eq_or_ne x 0 with rfl | hne
    · simp
    · exact (hmin_n x hne).le
  rcases le_or_gt |x| 1 with hx1 | hx1
  · exact (mul_nonpos_of_nonneg_of_nonpos hr₀_pos.le (by linarith)).trans hfx_nn
  · rcases le_or_gt 0 x with hx_nn | hx_neg
    · have hx_gt : 1 < x := by rwa [abs_of_nonneg hx_nn] at hx1
      have hsl := hconv_n.secant_mono (mem_univ 0) (mem_univ 1) (mem_univ x)
        one_ne_zero (zero_lt_one.trans hx_gt).ne' hx_gt.le
      simp only [normLoss_zero, sub_zero, div_one] at hsl
      have hmul : normLoss ρ L 1 * x ≤ normLoss ρ L x := by
        have h1 := mul_le_mul_of_nonneg_right hsl (zero_lt_one.trans hx_gt).le
        rwa [div_mul_cancel₀ _ (zero_lt_one.trans hx_gt).ne'] at h1
      have hr1 : r₀ * (x - 1) ≤ normLoss ρ L 1 * x :=
        (mul_le_mul_of_nonneg_left (by linarith) hr₀_pos.le).trans
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hx_nn)
      rw [abs_of_nonneg hx_nn]; exact hr1.trans hmul
    · have hx_lt : x < -1 := by rw [abs_of_neg hx_neg] at hx1; linarith
      have hsl := hconv_n.secant_mono (mem_univ 0) (mem_univ x) (mem_univ (-1))
        hx_neg.ne (by norm_num) hx_lt.le
      simp only [normLoss_zero, sub_zero] at hsl
      have hmul : normLoss ρ L (-1) * (-x) ≤ normLoss ρ L x := by
        have h1 := mul_le_mul_of_nonpos_right hsl hx_neg.le
        rw [div_mul_cancel₀ _ hx_neg.ne] at h1
        linarith [show normLoss ρ L (-1) / (-1) * x = normLoss ρ L (-1) * (-x) by ring]
      have hr1 : r₀ * (-x - 1) ≤ normLoss ρ L (-1) * (-x) :=
        (mul_le_mul_of_nonneg_left (by linarith) hr₀_pos.le).trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (neg_nonneg.2 hx_neg.le))
      rw [abs_of_neg hx_neg]; exact hr1.trans hmul

private lemma scalarProx_normLoss {ρ : ℝ → ℝ} {L κ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    (hconv : ConvexOn ℝ univ ρ) (x : ℝ) :
    scalarProx (fun u ↦ (κ * L) * normLoss ρ L u) x = scalarProx (fun u ↦ κ * ρ u) x := by
  have hcn : ConvexOn ℝ univ (fun u ↦ (κ * L) * normLoss ρ L u) := by
    simpa [smul_eq_mul] using (convexOn_normLoss hL hconv).smul (mul_nonneg hκ hL.le)
  symm; refine scalarProx_unique hcn fun u ↦ ?_
  have hle := scalarProx_le (by simpa [smul_eq_mul] using hconv.smul hκ) x u
  have heq (v : ℝ) : (κ * L) * normLoss ρ L v = κ * ρ v - κ * ρ 0 := by
    simp only [normLoss_def]; field_simp [hL.ne']
  rw [heq, heq]; linarith

/-- Equivalence of nonlinear system solutions under loss normalization `normLoss ρ L`. -/
theorem isMEstimatorSystemSol_normLoss_iff {ρ : ℝ → ℝ} {L γ α κ : ℝ} (hL : 0 < L)
    (hconv : ConvexOn ℝ univ ρ) (F : Measure ℝ) :
    IsMEstimatorSystemSol ρ F γ α κ ↔ IsMEstimatorSystemSol (normLoss ρ L) F γ α (κ * L) := by
  simp only [isMEstimatorSystemSol_iff]
  constructor
  · rintro ⟨hα, hκ, h1, h2⟩
    refine ⟨hα, mul_pos hκ hL, ?_, ?_⟩
    · simpa [scalarProx_normLoss hL hκ.le hconv] using h1
    · simpa [scalarProx_normLoss hL hκ.le hconv] using h2
  · rintro ⟨hα, hκL, h1, h2⟩
    have hκ : 0 < κ := (mul_pos_iff_of_pos_right hL).1 hκL
    refine ⟨hα, hκ, ?_, ?_⟩
    · simpa [scalarProx_normLoss hL hκ.le hconv] using h1
    · simpa [scalarProx_normLoss hL hκ.le hconv] using h2

/-- Equivalence of empirical ridge-regularized M-estimator minimizers under loss normalization. -/
theorem isMinOn_normLoss_iff {ρ : ℝ → ℝ} {L μ : ℝ} {n p : ℕ} (hL : 0 < L)
    (ε : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin n) (Fin p) ℝ)
    (hHat : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (fun h : EuclideanSpace ℝ (Fin p) ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i) + (μ / 2) * ‖h‖ ^ 2)
      univ hHat ↔
    IsMinOn (fun h : EuclideanSpace ℝ (Fin p) ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (normLoss ρ L (ε i - (G.toEuclideanLin h) i) - normLoss ρ L (ε i)) +
        (μ / (2 * L)) * ‖h‖ ^ 2)
      univ hHat := by
  simp only [isMinOn_univ_iff]
  have hid (h : EuclideanSpace ℝ (Fin p)) :
      (n : ℝ)⁻¹ * ∑ i : Fin n,
          (normLoss ρ L (ε i - (G.toEuclideanLin h) i) - normLoss ρ L (ε i)) +
          (μ / (2 * L)) * ‖h‖ ^ 2 =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i) + (μ / 2) * ‖h‖ ^ 2 -
          (n : ℝ)⁻¹ * ∑ i : Fin n, ρ (ε i)) / L := by
    have hsum : ∑ i : Fin n, (normLoss ρ L (ε i - (G.toEuclideanLin h) i) - normLoss ρ L (ε i)) =
        (∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i) - ∑ i : Fin n, ρ (ε i)) / L := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [normLoss_def]; ring
    rw [hsum]; ring
  refine ⟨fun hmin h ↦ ?_, fun hmin h ↦ ?_⟩
  · rw [hid hHat, hid h]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hmin h) _) hL.le
  · have hle := hmin h
    rw [hid hHat, hid h, div_le_div_iff_of_pos_right hL] at hle
    linarith

end Normalization

/-! ### 2. Strict optimality and off-solution gap of `mEstimatorProfile` -/

section ProfileGap

private lemma isMinOn_mEstimatorProfile_of_sol {ρ₀ : ℝ → ℝ} {γ α κ₀ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hconv : ConvexOn ℝ univ ρ₀) (hLip : LipschitzWith 1 ρ₀)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ₀ 0 < ρ₀ x) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hsol : IsMEstimatorSystemSol ρ₀ F γ α κ₀) :
    0 < α ∧ 0 < κ₀ ∧ ∀ r : ℝ, 0 < r → mEstimatorProfile ρ₀ F γ α ≤ mEstimatorProfile ρ₀ F γ r := by
  obtain ⟨hα, hκ₀, h1, h2⟩ := isMEstimatorSystemSol_iff.1 hsol
  set βs := α / κ₀
  have hβs : 0 < βs := div_pos hα hκ₀
  have hκ_eq : α / βs = κ₀ := by dsimp only [βs]; field_simp [hα.ne', hκ₀.ne']
  obtain ⟨-, -, -, hbeta_uniq, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα
  have hbeta_eq : βs = mEstimatorSaddleBeta ρ₀ F γ α :=
    hbeta_uniq βs hβs (by rw [mEstimatorResSqInt_def, hκ_eq]; exact h1.symm)
  have hsol' : IsMEstimatorSystemSol ρ₀ F γ α (α / βs) := by rwa [hκ_eq]
  have hd_saddle := (isMEstimatorSystemSol_iff_saddle_deriv_zero zero_le_one hα hβs hconv hLip F).1
    hsol'
  have hd_prof := hasDerivAt_mEstimatorProfile hconv hLip hmin F hγ0 hγ1 hα
  rw [← hbeta_eq, hd_saddle.2] at hd_prof
  have hcv := convexOn_mEstimatorProfile hconv hLip hmin F hγ0 hγ1
  refine ⟨hα, hκ₀, fun r hr ↦ ?_⟩
  rcases lt_trichotomy r α with hlt | rfl | hgt
  · have hsl := hcv.slope_le_of_hasDerivAt hr hα hlt hd_prof
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hsl; linarith
  · exact le_rfl
  · have hsl := hcv.deriv_le_slope hα hr hgt hd_prof.differentiableAt
    rw [hd_prof.deriv, slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at hsl; linarith

/-- At the nonlinear system solution `α`, `0 < α`, `0 < κ₀`, and
`mEstimatorProfile ρ₀ F γ α < 0`. -/
theorem mEstimatorProfile_sol_neg {ρ₀ : ℝ → ℝ} {γ α κ₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hconv : ConvexOn ℝ univ ρ₀) (hLip : LipschitzWith 1 ρ₀)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ₀ 0 < ρ₀ x) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hW : 0 < (F {w : ℝ | w ≠ 0}).toReal)
    (hdom : ∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
      1 - γ + δ ≤ ∫ q : ℝ × ℝ, subdiffDistSq ρ₀ q.1 q.2 lam ∂((gaussianReal 0 1).prod F))
    (hsol : IsMEstimatorSystemSol ρ₀ F γ α κ₀) :
    0 < α ∧ 0 < κ₀ ∧ mEstimatorProfile ρ₀ F γ α < 0 := by
  obtain ⟨hα, hκ₀, hglob⟩ := isMinOn_mEstimatorProfile_of_sol hγ0 hγ1 hconv hLip hmin F hsol
  obtain ⟨α₀, hα₀, hneg⟩ := exists_alpha_mEstimatorProfile_neg hconv hLip hmin F hW hγ0 hγ1 hdom
  exact ⟨hα, hκ₀, (hglob α₀ hα₀).trans_lt hneg⟩

/-- Whenever `(α, κ₀)` is the unique solution to `IsMEstimatorSystemSol ρ₀ F γ`, `α` is the
strict global minimizer of `mEstimatorProfile ρ₀ F γ` on `(0, ∞)`. -/
theorem mEstimatorProfile_lt_of_ne_sol {ρ₀ : ℝ → ℝ} {γ α κ₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hconv : ConvexOn ℝ univ ρ₀) (hLip : LipschitzWith 1 ρ₀)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ₀ 0 < ρ₀ x) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hsol : IsMEstimatorSystemSol ρ₀ F γ α κ₀)
    (huniq : ∀ α' κ' : ℝ, IsMEstimatorSystemSol ρ₀ F γ α' κ' → α' = α ∧ κ' = κ₀)
    {r : ℝ} (hr : 0 < r) (hne : r ≠ α) :
    mEstimatorProfile ρ₀ F γ α < mEstimatorProfile ρ₀ F γ r := by
  obtain ⟨-, -, hglob⟩ := isMinOn_mEstimatorProfile_of_sol hγ0 hγ1 hconv hLip hmin F hsol
  by_contra hle; push Not at hle
  have hloc : IsLocalMin (mEstimatorProfile ρ₀ F γ) r :=
    Filter.Eventually.mono (Ioi_mem_nhds hr) fun u hu ↦ hle.trans (hglob u hu)
  have hd_prof := hasDerivAt_mEstimatorProfile hconv hLip hmin F hγ0 hγ1 hr
  have hd_alpha : deriv (fun α' ↦ mEstimatorSaddle ρ₀ F γ α' (mEstimatorSaddleBeta ρ₀ F γ r)) r =
      0 := by rw [← hd_prof.deriv, hloc.deriv_eq_zero]
  obtain ⟨hβr_pos, -, hβr_eq, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hr
  have hd_beta : deriv (fun β' ↦ mEstimatorSaddle ρ₀ F γ r β') (mEstimatorSaddleBeta ρ₀ F γ r) =
      0 := by
    rw [(hasDerivAt_mEstimatorSaddle_beta zero_le_one hr hβr_pos hconv hLip F).deriv,
      ← mEstimatorResSqInt_def, hβr_eq, sub_self, zero_div]
  have hsol_r : IsMEstimatorSystemSol ρ₀ F γ r (r / mEstimatorSaddleBeta ρ₀ F γ r) :=
    (isMEstimatorSystemSol_iff_saddle_deriv_zero zero_le_one hr hβr_pos hconv hLip F).2
      ⟨hd_beta, hd_alpha⟩
  exact hne (huniq r (r / mEstimatorSaddleBeta ρ₀ F γ r) hsol_r).1

/-- Uniform positive profile gap away from `α` on `Icc ε₀ (α - δ') ∪ Icc (α + δ') R`. -/
theorem exists_gap_mEstimatorProfile_off_sol {ρ₀ : ℝ → ℝ} {γ α κ₀ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hconv : ConvexOn ℝ univ ρ₀) (hLip : LipschitzWith 1 ρ₀)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ₀ 0 < ρ₀ x) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hsol : IsMEstimatorSystemSol ρ₀ F γ α κ₀)
    (huniq : ∀ α' κ' : ℝ, IsMEstimatorSystemSol ρ₀ F γ α' κ' → α' = α ∧ κ' = κ₀)
    {ε₀ δ' R : ℝ} (hε₀ : 0 < ε₀) (hδ' : 0 < δ') (hlo : ε₀ ≤ α - δ') :
    ∃ η > (0 : ℝ), ∀ r ∈ Icc ε₀ (α - δ') ∪ Icc (α + δ') R,
      mEstimatorProfile ρ₀ F γ α + η ≤ mEstimatorProfile ρ₀ F γ r := by
  have hα : 0 < α := (isMEstimatorSystemSol_iff.1 hsol).1
  let K : Set ℝ := Icc ε₀ (α - δ') ∪ Icc (α + δ') R
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_ne : K.Nonempty := ⟨ε₀, Or.inl ⟨le_rfl, hlo⟩⟩
  have hK_sub : K ⊆ Ioi 0 := by
    rintro r (⟨hr1, _⟩ | ⟨hr1, _⟩)
    · exact hε₀.trans_le hr1
    · exact (add_pos hα hδ').trans_le hr1
  have hcont : ContinuousOn (mEstimatorProfile ρ₀ F γ) K := fun r hr ↦
    (hasDerivAt_mEstimatorProfile hconv hLip hmin F hγ0 hγ1 (hK_sub hr)).continuousAt
      |>.continuousWithinAt
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont
  have hr₀_ne : r₀ ≠ α := by
    rcases hr₀_mem with ⟨_, hle⟩ | ⟨hle, _⟩ <;> linarith
  have hlt := mEstimatorProfile_lt_of_ne_sol hγ0 hγ1 hconv hLip hmin F hsol huniq
    (hK_sub hr₀_mem) hr₀_ne
  refine ⟨mEstimatorProfile ρ₀ F γ r₀ - mEstimatorProfile ρ₀ F γ α, sub_pos.2 hlt,
    fun r hr ↦ ?_⟩
  have hle : mEstimatorProfile ρ₀ F γ r₀ ≤ mEstimatorProfile ρ₀ F γ r := hr₀_min hr
  linarith

end ProfileGap

/-! ### 3. Shifted empirical loss and stability bounds -/

section ShiftedEmpiricalLoss

/-- Centered empirical loss `(1 / n) * ∑ i, (ρ (δ i - w i) - ρ (δ i))` on
`EuclideanSpace ℝ (Fin n)`. -/
def shiftedEmpiricalLoss (ρ : ℝ → ℝ) {n : ℕ} (δ w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (ρ (δ i - w i) - ρ (δ i))

/-- Definitional unfolding of `ProbabilityTheory.shiftedEmpiricalLoss`. -/
theorem shiftedEmpiricalLoss_def (ρ : ℝ → ℝ) {n : ℕ} (δ w : EuclideanSpace ℝ (Fin n)) :
    shiftedEmpiricalLoss ρ δ w = (n : ℝ)⁻¹ * ∑ i : Fin n, (ρ (δ i - w i) - ρ (δ i)) := by rfl

/-- At `w = 0`, `shiftedEmpiricalLoss ρ δ 0 = 0`. -/
@[simp]
theorem shiftedEmpiricalLoss_zero (ρ : ℝ → ℝ) {n : ℕ} (δ : EuclideanSpace ℝ (Fin n)) :
    shiftedEmpiricalLoss ρ δ 0 = 0 := by
  simp [shiftedEmpiricalLoss_def]

/-- Convexity of `w ↦ shiftedEmpiricalLoss ρ δ w` when `ρ` is convex on `ℝ`. -/
theorem convexOn_shiftedEmpiricalLoss {ρ : ℝ → ℝ} {n : ℕ} (hconv : ConvexOn ℝ univ ρ)
    (δ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ univ (fun w : EuclideanSpace ℝ (Fin n) ↦ shiftedEmpiricalLoss ρ δ w) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp only [shiftedEmpiricalLoss_def, smul_eq_mul]
  have hterm : ∀ i : Fin n,
      ρ (δ i - (a • w₁ + b • w₂) i) - ρ (δ i) ≤
        a * (ρ (δ i - w₁ i) - ρ (δ i)) + b * (ρ (δ i - w₂ i) - ρ (δ i)) := fun i ↦ by
    have harg : δ i - (a • w₁ + b • w₂) i = a * (δ i - w₁ i) + b * (δ i - w₂ i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc δ i - (a * w₁ i + b * w₂ i) = (a + b) * δ i - (a * w₁ i + b * w₂ i) := by
            rw [hab, one_mul]
        _ = a * (δ i - w₁ i) + b * (δ i - w₂ i) := by ring
    have hc := hconv.2 (mem_univ (δ i - w₁ i)) (mem_univ (δ i - w₂ i)) ha hb hab
    simp only [smul_eq_mul] at hc
    rw [harg]
    have hρ : ρ (δ i) = a * ρ (δ i) + b * ρ (δ i) := by rw [← add_mul, hab, one_mul]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  linarith

private lemma sum_abs_le_sqrt_card_mul_norm {d : ℕ} (s : Finset (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i ∈ s, |u i| ≤ √(s.card : ℝ) * ‖u‖ := by
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if i ∈ s then (1 : ℝ) else 0
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ |u i|
  have hinner : ⟪a, b⟫ = ∑ i ∈ s, |u i| := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, a, b]
    simp_rw [mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_mem]
  have ha_norm : ‖a‖ = √(s.card : ℝ) := by
    have hsq : ‖a‖ ^ 2 = (s.card : ℝ) := by
      have hterm : ∀ i : Fin d, (if i ∈ s then (1 : ℝ) else 0) ^ 2 = if i ∈ s then 1 else 0 :=
        fun i ↦ by split_ifs <;> norm_num
      simp only [a, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm]
      simp
    rw [← Real.sqrt_sq (norm_nonneg a), hsq]
  have hb_norm : ‖b‖ = ‖u‖ := by
    have hsq : ‖b‖ ^ 2 = ‖u‖ ^ 2 := by simp [b, EuclideanSpace.norm_sq_eq]
    exact sq_eq_sq₀ (norm_nonneg b) (norm_nonneg u) |>.1 hsq
  calc ∑ i ∈ s, |u i| = ⟪a, b⟫ := hinner.symm
    _ ≤ |⟪a, b⟫| := le_abs_self _
    _ ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
    _ = √(s.card : ℝ) * ‖u‖ := by rw [ha_norm, hb_norm]

/-- `(√n)⁻¹`-Lipschitz stability of `shiftedEmpiricalLoss ρ δ` in `w` for `1`-Lipschitz `ρ`. -/
theorem abs_shiftedEmpiricalLoss_sub_le {ρ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hLip : LipschitzWith 1 ρ) (δ w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    |shiftedEmpiricalLoss ρ δ w₁ - shiftedEmpiricalLoss ρ δ w₂| ≤
      (√(n : ℝ))⁻¹ * ‖w₁ - w₂‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq_n : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  simp only [shiftedEmpiricalLoss_def, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hn_pos.le), ← Finset.sum_sub_distrib]
  have hsum_le : |∑ i : Fin n, ((ρ (δ i - w₁ i) - ρ (δ i)) - (ρ (δ i - w₂ i) - ρ (δ i)))| ≤
      √(n : ℝ) * ‖w₁ - w₂‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin n,
        |(ρ (δ i - w₁ i) - ρ (δ i)) - (ρ (δ i - w₂ i) - ρ (δ i))| ≤ |(w₁ - w₂) i| := fun i ↦ by
      have h0 := hLip.dist_le_mul (δ i - w₁ i) (δ i - w₂ i)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h0
      rw [show (ρ (δ i - w₁ i) - ρ (δ i)) - (ρ (δ i - w₂ i) - ρ (δ i)) =
          ρ (δ i - w₁ i) - ρ (δ i - w₂ i) by ring]
      rwa [show (δ i - w₁ i) - (δ i - w₂ i) = -((w₁ - w₂) i) by simp, abs_neg] at h0
    have hcs := sum_abs_le_sqrt_card_mul_norm Finset.univ (w₁ - w₂)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans hcs
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ρ (δ i - w₁ i) - ρ (δ i)) - (ρ (δ i - w₂ i) - ρ (δ i)))|
      ≤ (n : ℝ)⁻¹ * (√(n : ℝ) * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hn_pos.le)
    _ = (√(n : ℝ))⁻¹ * ‖w₁ - w₂‖ := by
        nth_rw 1 [← hsq_n]
        field_simp [(Real.sqrt_pos.2 hn_pos).ne']

/-- `2 (√n)⁻¹`-Lipschitz stability of `shiftedEmpiricalLoss ρ · w` in the noise vector `δ`. -/
theorem abs_shiftedEmpiricalLoss_sub_noise_le {ρ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hLip : LipschitzWith 1 ρ) (δ₁ δ₂ w : EuclideanSpace ℝ (Fin n)) :
    |shiftedEmpiricalLoss ρ δ₁ w - shiftedEmpiricalLoss ρ δ₂ w| ≤
      2 * (√(n : ℝ))⁻¹ * ‖δ₁ - δ₂‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq_n : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  simp only [shiftedEmpiricalLoss_def, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hn_pos.le), ← Finset.sum_sub_distrib]
  have hsum_le : |∑ i : Fin n, ((ρ (δ₁ i - w i) - ρ (δ₁ i)) - (ρ (δ₂ i - w i) - ρ (δ₂ i)))| ≤
      2 * (√(n : ℝ) * ‖δ₁ - δ₂‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin n,
        |(ρ (δ₁ i - w i) - ρ (δ₁ i)) - (ρ (δ₂ i - w i) - ρ (δ₂ i))| ≤ 2 * |(δ₁ - δ₂) i| :=
        fun i ↦ by
      have h1 := hLip.dist_le_mul (δ₁ i - w i) (δ₂ i - w i)
      have h2 := hLip.dist_le_mul (δ₂ i) (δ₁ i)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
      rw [show (δ₁ i - w i) - (δ₂ i - w i) = (δ₁ - δ₂) i by simp] at h1
      rw [show δ₂ i - δ₁ i = -((δ₁ - δ₂) i) by simp, abs_neg] at h2
      calc |(ρ (δ₁ i - w i) - ρ (δ₁ i)) - (ρ (δ₂ i - w i) - ρ (δ₂ i))|
          = |(ρ (δ₁ i - w i) - ρ (δ₂ i - w i)) + (ρ (δ₂ i) - ρ (δ₁ i))| := by ring_nf
        _ ≤ |ρ (δ₁ i - w i) - ρ (δ₂ i - w i)| + |ρ (δ₂ i) - ρ (δ₁ i)| := abs_add_le _ _
        _ ≤ |(δ₁ - δ₂) i| + |(δ₁ - δ₂) i| := add_le_add h1 h2
        _ = 2 * |(δ₁ - δ₂) i| := by ring
    have hcs := sum_abs_le_sqrt_card_mul_norm Finset.univ (δ₁ - δ₂)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    calc ∑ i : Fin n, |(ρ (δ₁ i - w i) - ρ (δ₁ i)) - (ρ (δ₂ i - w i) - ρ (δ₂ i))|
        ≤ ∑ i : Fin n, 2 * |(δ₁ - δ₂) i| := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * ∑ i : Fin n, |(δ₁ - δ₂) i| := by rw [Finset.mul_sum]
      _ ≤ 2 * (√(n : ℝ) * ‖δ₁ - δ₂‖) := mul_le_mul_of_nonneg_left hcs zero_le_two
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ρ (δ₁ i - w i) - ρ (δ₁ i)) - (ρ (δ₂ i - w i) - ρ (δ₂ i)))|
      ≤ (n : ℝ)⁻¹ * (2 * (√(n : ℝ) * ‖δ₁ - δ₂‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hn_pos.le)
    _ = 2 * (√(n : ℝ))⁻¹ * ‖δ₁ - δ₂‖ := by
        nth_rw 1 [← hsq_n]
        field_simp [(Real.sqrt_pos.2 hn_pos).ne']

/-- Threshold-split perturbation bound for `shiftedEmpiricalLoss` under noise replacement `ε ↦ δ`
at level `η > 0`. -/
theorem shiftedEmpiricalLoss_perturbation_le {ρ : ℝ → ℝ} {n p : ℕ} {η : ℝ} (hn : 1 ≤ n)
    (hLip : LipschitzWith 1 ρ) (hη : 0 < η) (G : Matrix (Fin n) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin p)) (ε δ : EuclideanSpace ℝ (Fin n)) :
    |shiftedEmpiricalLoss ρ ε (G.toEuclideanLin h) -
        shiftedEmpiricalLoss ρ δ (G.toEuclideanLin h)| ≤
      2 * η + 2 * √(((Finset.univ.filter fun i : Fin n ↦ η < |ε i - δ i|).card : ℝ) / (n : ℝ)) *
        (‖G.toEuclideanLin.toContinuousLinearMap‖ / √(n : ℝ)) * ‖h‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  set u := G.toEuclideanLin h
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ η < |ε i - δ i|
  let T : Fin n → ℝ := fun i ↦ (ρ (ε i - u i) - ρ (ε i)) - (ρ (δ i - u i) - ρ (δ i))
  have hsplit : ∑ i : Fin n, T i = (∑ i ∈ S, T i) + ∑ i ∈ Sᶜ, T i :=
    (Finset.sum_add_sum_compl S T).symm
  have hSc_bd : ∀ i ∈ Sᶜ, |T i| ≤ 2 * η := fun i hi ↦ by
    have hle : |ε i - δ i| ≤ η := by simpa [S] using hi
    have h1 := hLip.dist_le_mul (ε i - u i) (δ i - u i)
    have h2 := hLip.dist_le_mul (δ i) (ε i)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
    rw [show (ε i - u i) - (δ i - u i) = ε i - δ i by ring] at h1
    rw [show δ i - ε i = -(ε i - δ i) by ring, abs_neg] at h2
    calc |T i| = |(ρ (ε i - u i) - ρ (δ i - u i)) + (ρ (δ i) - ρ (ε i))| := by
          dsimp only [T]; ring_nf
      _ ≤ |ρ (ε i - u i) - ρ (δ i - u i)| + |ρ (δ i) - ρ (ε i)| := abs_add_le _ _
      _ ≤ |ε i - δ i| + |ε i - δ i| := add_le_add h1 h2
      _ ≤ η + η := add_le_add hle hle
      _ = 2 * η := by ring
  have hS_bd : ∀ i ∈ S, |T i| ≤ 2 * |u i| := fun i _ ↦ by
    have h1 := hLip.dist_le_mul (ε i - u i) (ε i)
    have h2 := hLip.dist_le_mul (δ i - u i) (δ i)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_cancel_left, abs_neg] at h1 h2
    calc |T i| ≤ |ρ (ε i - u i) - ρ (ε i)| + |ρ (δ i - u i) - ρ (δ i)| := abs_sub _ _
      _ ≤ |u i| + |u i| := add_le_add h1 h2
      _ = 2 * |u i| := by ring
  have hsum_Sc : |∑ i ∈ Sᶜ, T i| ≤ (n : ℝ) * (2 * η) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Sᶜ, |T i| ≤ ∑ _ ∈ Sᶜ, (2 * η) := Finset.sum_le_sum hSc_bd
      _ = (Sᶜ.card : ℝ) * (2 * η) := by simp
      _ ≤ (n : ℝ) * (2 * η) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Sᶜ.card_le_univ).trans_eq (Fintype.card_fin n)
  have hsum_S : |∑ i ∈ S, T i| ≤
      2 * √(S.card : ℝ) * ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖h‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcs := sum_abs_le_sqrt_card_mul_norm S u
    have hop : ‖u‖ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖h‖ :=
      G.toEuclideanLin.toContinuousLinearMap.le_opNorm h
    calc ∑ i ∈ S, |T i| ≤ ∑ i ∈ S, (2 * |u i|) := Finset.sum_le_sum hS_bd
      _ = 2 * ∑ i ∈ S, |u i| := by rw [Finset.mul_sum]
      _ ≤ 2 * (√(S.card : ℝ) * ‖u‖) := mul_le_mul_of_nonneg_left hcs zero_le_two
      _ ≤ 2 * (√(S.card : ℝ) * (‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖h‖)) := by gcongr
      _ = 2 * √(S.card : ℝ) * ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖h‖ := by ring
  rw [shiftedEmpiricalLoss_def, shiftedEmpiricalLoss_def, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hn_pos.le), ← Finset.sum_sub_distrib]
  change (n : ℝ)⁻¹ * |∑ i : Fin n, T i| ≤ _
  rw [hsplit]
  have htri : |∑ i ∈ S, T i + ∑ i ∈ Sᶜ, T i| ≤
      2 * √(S.card : ℝ) * ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖h‖ + (n : ℝ) * (2 * η) :=
    (abs_add_le _ _).trans (add_le_add hsum_S hsum_Sc)
  have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hn_pos.le)
  have halg1 : (n : ℝ)⁻¹ * ((n : ℝ) * (2 * η)) = 2 * η := by field_simp [hn_pos.ne']
  have halg2 : (n : ℝ)⁻¹ * (2 * √(S.card : ℝ) * ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖h‖) =
      2 * √((S.card : ℝ) / (n : ℝ)) * (‖G.toEuclideanLin.toContinuousLinearMap‖ / √(n : ℝ)) *
        ‖h‖ := by
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp [hn_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]; ring
  rw [mul_add, halg1, halg2] at hmul
  linarith

end ShiftedEmpiricalLoss

/-! ### 4. Moreau--Gordon kernel, Sion duality, and comparison bounds -/

section MoreauGordonBridge

/-- Auxiliary Moreau--Gordon kernel
`ψ(x, y) = inf_{‖w‖ ≤ R_w} (shiftedEmpiricalLoss ρ δ w - ⟪y, w⟫)` (independent of `x`). -/
def moreauGordonPsi (ρ : ℝ → ℝ) {n p : ℕ} (R_w : ℝ) (δ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun _ y ↦ ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
    (shiftedEmpiricalLoss ρ δ w - ⟪y, (w : EuclideanSpace ℝ (Fin n))⟫)

/-- Definitional unfolding of `ProbabilityTheory.moreauGordonPsi`. -/
theorem moreauGordonPsi_def (ρ : ℝ → ℝ) {n p : ℕ} (R_w : ℝ) (δ : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin n)) :
    moreauGordonPsi ρ R_w δ x y =
      ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
        (shiftedEmpiricalLoss ρ δ w - ⟪y, (w : EuclideanSpace ℝ (Fin n))⟫) := by rfl

private lemma norm_le_of_mem_closedBall {E : Type*} [SeminormedAddCommGroup E] {R : ℝ}
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R) : ‖x‖ ≤ R := by
  rw [← dist_zero_right]
  exact Metric.mem_closedBall.1 hx

private lemma real_add_iInf {ι : Type*} [Nonempty ι] (c : ℝ) {f : ι → ℝ}
    (hf : BddBelow (range f)) : c + ⨅ i : ι, f i = ⨅ i : ι, (c + f i) := by
  have hbdd : BddBelow (range fun i : ι ↦ c + f i) := by
    obtain ⟨M, hM⟩ := hf
    exact ⟨c + M, forall_mem_range.2 fun i ↦ by gcongr; exact hM ⟨i, rfl⟩⟩
  refine le_antisymm (le_ciInf fun i ↦ by gcongr; exact ciInf_le hf i) ?_
  have hsub : (⨅ i : ι, (c + f i)) - c ≤ ⨅ i : ι, f i :=
    le_ciInf fun i ↦ sub_le_iff_le_add'.2 (ciInf_le hbdd i)
  linarith

private lemma real_add_iSup {ι : Type*} [Nonempty ι] (c : ℝ) {f : ι → ℝ}
    (hf : BddAbove (range f)) : c + ⨆ i : ι, f i = ⨆ i : ι, (c + f i) := by
  have hbdd : BddAbove (range fun i : ι ↦ c + f i) := by
    obtain ⟨M, hM⟩ := hf
    exact ⟨c + M, forall_mem_range.2 fun i ↦ by gcongr; exact hM ⟨i, rfl⟩⟩
  refine le_antisymm ?_ (ciSup_le fun i ↦ by gcongr; exact le_ciSup hf i)
  have hle : ⨆ i : ι, f i ≤ (⨆ i : ι, (c + f i)) - c :=
    ciSup_le fun i ↦ le_sub_iff_add_le'.2 (le_ciSup hbdd i)
  linarith

private lemma bddBelow_sub_inner_iff {ρ : ℝ → ℝ} {n : ℕ} {R_w : ℝ}
    (δ y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
      shiftedEmpiricalLoss ρ δ w - ⟪y₁, (w : EuclideanSpace ℝ (Fin n))⟫) ↔
    BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
      shiftedEmpiricalLoss ρ δ w - ⟪y₂, (w : EuclideanSpace ℝ (Fin n))⟫) := by
  have himpl (a b : EuclideanSpace ℝ (Fin n)) :
      BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
        shiftedEmpiricalLoss ρ δ w - ⟪a, (w : EuclideanSpace ℝ (Fin n))⟫) →
      BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
        shiftedEmpiricalLoss ρ δ w - ⟪b, (w : EuclideanSpace ℝ (Fin n))⟫) := by
    rintro ⟨M, hM⟩
    refine ⟨M - ‖a - b‖ * R_w, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hw_norm : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ R_w := norm_le_of_mem_closedBall w.property
    have hdiff : |⟪a - b, (w : EuclideanSpace ℝ (Fin n))⟫| ≤ ‖a - b‖ * R_w :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _))
    have h1 := hM ⟨w, rfl⟩
    have h2 : (shiftedEmpiricalLoss ρ δ w - ⟪a, (w : EuclideanSpace ℝ (Fin n))⟫) -
        (shiftedEmpiricalLoss ρ δ w - ⟪b, (w : EuclideanSpace ℝ (Fin n))⟫) =
        -⟪a - b, (w : EuclideanSpace ℝ (Fin n))⟫ := by
      rw [inner_sub_left]; ring
    linarith [(abs_le.1 hdiff).1]
  exact ⟨himpl y₁ y₂, himpl y₂ y₁⟩

private lemma abs_moreauGordonPsi_sub_le {ρ : ℝ → ℝ} {n p : ℕ} {R_w : ℝ} (hRw : 0 ≤ R_w)
    (δ : EuclideanSpace ℝ (Fin n)) (x₁ x₂ : EuclideanSpace ℝ (Fin p))
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    |moreauGordonPsi ρ R_w δ x₁ y₁ - moreauGordonPsi ρ R_w δ x₂ y₂| ≤ R_w * ‖y₁ - y₂‖ := by
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w) :=
    ⟨⟨0, Metric.mem_closedBall_self hRw⟩⟩
  rw [moreauGordonPsi_def, moreauGordonPsi_def]
  by_cases hbdd : BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
      shiftedEmpiricalLoss ρ δ w - ⟪y₁, (w : EuclideanSpace ℝ (Fin n))⟫)
  · have hbdd₂ := (bddBelow_sub_inner_iff δ y₁ y₂).1 hbdd
    have hle_diff (a b : EuclideanSpace ℝ (Fin n))
        (ha : BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
          shiftedEmpiricalLoss ρ δ w - ⟪a, (w : EuclideanSpace ℝ (Fin n))⟫)) :
        (⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
          (shiftedEmpiricalLoss ρ δ w - ⟪a, (w : EuclideanSpace ℝ (Fin n))⟫)) -
        (⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
          (shiftedEmpiricalLoss ρ δ w - ⟪b, (w : EuclideanSpace ℝ (Fin n))⟫)) ≤
          R_w * ‖a - b‖ := by
      have hlow : (⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
            (shiftedEmpiricalLoss ρ δ w - ⟪a, (w : EuclideanSpace ℝ (Fin n))⟫)) - R_w * ‖a - b‖ ≤
          ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
            (shiftedEmpiricalLoss ρ δ w - ⟪b, (w : EuclideanSpace ℝ (Fin n))⟫) := by
        refine le_ciInf fun w ↦ ?_
        have hw_norm : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ R_w :=
            norm_le_of_mem_closedBall w.property
        have hdiff : |⟪a - b, (w : EuclideanSpace ℝ (Fin n))⟫| ≤ R_w * ‖a - b‖ :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)).trans_eq (mul_comm _ _))
        have hci := ciInf_le ha w
        have hid : shiftedEmpiricalLoss ρ δ w - ⟪a, (w : EuclideanSpace ℝ (Fin n))⟫ =
            (shiftedEmpiricalLoss ρ δ w - ⟪b, (w : EuclideanSpace ℝ (Fin n))⟫) -
              ⟪a - b, (w : EuclideanSpace ℝ (Fin n))⟫ := by
          rw [inner_sub_left]; ring
        linarith [(abs_le.1 hdiff).1]
      linarith
    refine abs_sub_le_iff.2 ⟨hle_diff y₁ y₂ hbdd, ?_⟩
    simpa only [norm_sub_rev] using hle_diff y₂ y₁ hbdd₂
  · have hbdd₂ : ¬ BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
        shiftedEmpiricalLoss ρ δ w - ⟪y₂, (w : EuclideanSpace ℝ (Fin n))⟫) :=
      fun h ↦ hbdd ((bddBelow_sub_inner_iff δ y₁ y₂).2 h)
    rw [Real.iInf_of_not_bddBelow hbdd, Real.iInf_of_not_bddBelow hbdd₂, sub_self, abs_zero]
    exact mul_nonneg hRw (norm_nonneg _)

/-- Joint continuity of `(x, y) ↦ moreauGordonPsi ρ R_w δ x y` on `S_x ×ˢ S_y` for `0 ≤ R_w`. -/
theorem continuousOn_moreauGordonPsi (ρ : ℝ → ℝ) {n p : ℕ} {R_w : ℝ} (hRw : 0 ≤ R_w)
    (δ : EuclideanSpace ℝ (Fin n))
    (S_x : Set (EuclideanSpace ℝ (Fin p))) (S_y : Set (EuclideanSpace ℝ (Fin n))) :
    ContinuousOn (Function.uncurry (moreauGordonPsi (p := p) ρ R_w δ)) (S_x ×ˢ S_y) := by
  have hcont : Continuous (Function.uncurry (moreauGordonPsi (p := p) ρ R_w δ)) := by
    refine continuous_iff_continuousAt.2 fun q₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hbd : Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
        R_w * ‖q.2 - q₀.2‖) := by fun_prop
    refine ((hbd.tendsto q₀).eventually (by simpa using gt_mem_nhds hε)).mono fun q hq ↦ ?_
    rw [Real.dist_eq]
    exact (abs_moreauGordonPsi_sub_le hRw δ q.1 q₀.1 q.2 q₀.2).trans_lt hq
  exact hcont.continuousOn

/-- Convexity of `moreauGordonPsi ρ R_w δ · y` on any convex set `S_x`. -/
theorem convexOn_moreauGordonPsi (ρ : ℝ → ℝ) {n p : ℕ} (R_w : ℝ)
    (δ : EuclideanSpace ℝ (Fin n)) {S_x : Set (EuclideanSpace ℝ (Fin p))} (hSx : Convex ℝ S_x)
    (y : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ S_x (fun x ↦ moreauGordonPsi ρ R_w δ x y) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin p) ↦ moreauGordonPsi ρ R_w δ x y) =
      fun _ ↦ moreauGordonPsi (p := p) ρ R_w δ 0 y := funext fun _ ↦ rfl
  rw [heq]; exact convexOn_const _ hSx

/-- Concavity of `moreauGordonPsi ρ R_w δ x ·` on any convex set `S_y`. -/
theorem concaveOn_moreauGordonPsi (ρ : ℝ → ℝ) {n p : ℕ} (R_w : ℝ)
    (δ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin p))
    {S_y : Set (EuclideanSpace ℝ (Fin n))} (hSy : Convex ℝ S_y) :
    ConcaveOn ℝ S_y (fun y ↦ moreauGordonPsi ρ R_w δ x y) := by
  refine ⟨hSy, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  rcases lt_or_ge R_w 0 with hRw | hRw
  · have : IsEmpty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w) :=
      ⟨fun w ↦ by
        have hw : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ R_w := norm_le_of_mem_closedBall w.property
        linarith [norm_nonneg (w : EuclideanSpace ℝ (Fin n))]⟩
    dsimp only; simp [moreauGordonPsi_def]
  · have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w) :=
      ⟨⟨0, Metric.mem_closedBall_self hRw⟩⟩
    dsimp only
    rw [moreauGordonPsi_def, moreauGordonPsi_def, moreauGordonPsi_def]
    by_cases hbdd : BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
        shiftedEmpiricalLoss ρ δ w - ⟪a • y₁ + b • y₂, (w : EuclideanSpace ℝ (Fin n))⟫)
    · have hbdd₁ := (bddBelow_sub_inner_iff δ (a • y₁ + b • y₂) y₁).1 hbdd
      have hbdd₂ := (bddBelow_sub_inner_iff δ (a • y₁ + b • y₂) y₂).1 hbdd
      refine le_ciInf fun w ↦ ?_
      have h1 := ciInf_le hbdd₁ w
      have h2 := ciInf_le hbdd₂ w
      have hlin : shiftedEmpiricalLoss ρ δ w - ⟪a • y₁ + b • y₂, (w : EuclideanSpace ℝ (Fin n))⟫ =
          a * (shiftedEmpiricalLoss ρ δ w - ⟪y₁, (w : EuclideanSpace ℝ (Fin n))⟫) +
          b * (shiftedEmpiricalLoss ρ δ w - ⟪y₂, (w : EuclideanSpace ℝ (Fin n))⟫) := by
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp only [conj_trivial]
        have hmul : shiftedEmpiricalLoss ρ δ w =
            a * shiftedEmpiricalLoss ρ δ w + b * shiftedEmpiricalLoss ρ δ w := by
          rw [← add_mul, hab, one_mul]
        linarith
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    · have hbdd₁ : ¬ BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
          shiftedEmpiricalLoss ρ δ w - ⟪y₁, (w : EuclideanSpace ℝ (Fin n))⟫) :=
        fun h ↦ hbdd ((bddBelow_sub_inner_iff δ (a • y₁ + b • y₂) y₁).2 h)
      have hbdd₂ : ¬ BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
          shiftedEmpiricalLoss ρ δ w - ⟪y₂, (w : EuclideanSpace ℝ (Fin n))⟫) :=
        fun h ↦ hbdd ((bddBelow_sub_inner_iff δ (a • y₁ + b • y₂) y₂).2 h)
      rw [Real.iInf_of_not_bddBelow hbdd, Real.iInf_of_not_bddBelow hbdd₁,
        Real.iInf_of_not_bddBelow hbdd₂]
      simp

private lemma bddBelow_sub_inner_of_lip {ρ : ℝ → ℝ} {n : ℕ} (R_w : ℝ)
    (hn : 1 ≤ n) (hLip : LipschitzWith 1 ρ)
    (δ y : EuclideanSpace ℝ (Fin n)) :
    BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
      shiftedEmpiricalLoss ρ δ w - ⟪y, (w : EuclideanSpace ℝ (Fin n))⟫) := by
  refine ⟨-((√(n : ℝ))⁻¹ + ‖y‖) * R_w, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hw_norm : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ R_w := norm_le_of_mem_closedBall w.property
  have hloss := abs_shiftedEmpiricalLoss_sub_le hn hLip δ w 0
  rw [shiftedEmpiricalLoss_zero, sub_zero, sub_zero] at hloss
  have hinner := abs_real_inner_le_norm y (w : EuclideanSpace ℝ (Fin n))
  linarith [(abs_le.1 hloss).1, (abs_le.1 hinner).2,
    mul_le_mul_of_nonneg_left hw_norm (by positivity : 0 ≤ (√(n : ℝ))⁻¹ + ‖y‖)]

private lemma abs_moreauGordonPsi_sub_noise_le {ρ : ℝ → ℝ} {n p : ℕ} {R_w : ℝ}
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ)
    (δ₁ δ₂ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin n)) :
    |moreauGordonPsi ρ R_w δ₁ x y - moreauGordonPsi ρ R_w δ₂ x y| ≤
      2 * (√(n : ℝ))⁻¹ * ‖δ₁ - δ₂‖ := by
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w) :=
    ⟨⟨0, Metric.mem_closedBall_self hRw⟩⟩
  have hbdd₁ := bddBelow_sub_inner_of_lip R_w hn hLip δ₁ y
  have hbdd₂ := bddBelow_sub_inner_of_lip R_w hn hLip δ₂ y
  have hle (a b : EuclideanSpace ℝ (Fin n))
      (ha : BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
        shiftedEmpiricalLoss ρ a w - ⟪y, (w : EuclideanSpace ℝ (Fin n))⟫)) :
      moreauGordonPsi ρ R_w a x y - moreauGordonPsi ρ R_w b x y ≤
        2 * (√(n : ℝ))⁻¹ * ‖a - b‖ := by
    rw [moreauGordonPsi_def, moreauGordonPsi_def]
    have hlow : (⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
          (shiftedEmpiricalLoss ρ a w - ⟪y, (w : EuclideanSpace ℝ (Fin n))⟫)) -
          2 * (√(n : ℝ))⁻¹ * ‖a - b‖ ≤
        ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
          (shiftedEmpiricalLoss ρ b w - ⟪y, (w : EuclideanSpace ℝ (Fin n))⟫) := by
      refine le_ciInf fun w ↦ ?_
      have hns := abs_shiftedEmpiricalLoss_sub_noise_le hn hLip a b w
      have hci := ciInf_le ha w
      linarith [(abs_le.1 hns).2]
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hle δ₁ δ₂ hbdd₁, by simpa only [norm_sub_rev] using hle δ₂ δ₁ hbdd₂⟩

private lemma abs_gordonMinMax_sub_le_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    {S_x : Set α} {S_y : Set β}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {L₁ L₂ : α → β → ℝ}
    (hL₁ : ContinuousOn (Function.uncurry L₁) (S_x ×ˢ S_y))
    (hL₂ : ContinuousOn (Function.uncurry L₂) (S_x ×ˢ S_y))
    {δ : ℝ} (hδ : ∀ x ∈ S_x, ∀ y ∈ S_y, |L₁ x y - L₂ x y| ≤ δ) :
    |gordonMinMax S_x S_y L₁ - gordonMinMax S_x S_y L₂| ≤ δ := by
  have : Nonempty S_x := hSx_ne.to_subtype
  have : Nonempty S_y := hSy_ne.to_subtype
  obtain ⟨M₁, hM₁⟩ := (hSx.prod hSy).exists_bound_of_continuousOn hL₁
  obtain ⟨M₂, hM₂⟩ := (hSx.prod hSy).exists_bound_of_continuousOn hL₂
  have hb (L : α → β → ℝ) (M : ℝ) (hM : ∀ x ∈ S_x, ∀ y ∈ S_y, |L x y| ≤ M) :
      (∀ x ∈ S_x, BddAbove (range fun y : S_y ↦ L x y)) ∧
        BddBelow (range fun x : S_x ↦ ⨆ y : S_y, L x y) := by
    have hba : ∀ x ∈ S_x, BddAbove (range fun y : S_y ↦ L x y) := fun x hx ↦
      ⟨M, forall_mem_range.2 fun y ↦ (abs_le.1 (hM x hx y.val y.property)).2⟩
    obtain ⟨y₀, hy₀⟩ := hSy_ne
    refine ⟨hba, ⟨-M, forall_mem_range.2 fun x ↦ ?_⟩⟩
    exact (abs_le.1 (hM x.val x.property y₀ hy₀)).1.trans (le_ciSup
        (hba x.val x.property) ⟨y₀, hy₀⟩)
  obtain ⟨hb1, hl1⟩ := hb L₁ M₁ fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using hM₁ (x, y) ⟨hx, hy⟩
  obtain ⟨hb2, hl2⟩ := hb L₂ M₂ fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using hM₂ (x, y) ⟨hx, hy⟩
  have hle {A B : α → β → ℝ}
      (hB : ∀ x ∈ S_x, BddAbove (range fun y : S_y ↦ B x y))
      (hlA : BddBelow (range fun x : S_x ↦ ⨆ y : S_y, A x y))
      (hAB : ∀ x ∈ S_x, ∀ y ∈ S_y, A x y ≤ B x y + δ) :
      gordonMinMax S_x S_y A - gordonMinMax S_x S_y B ≤ δ := by
    rw [gordonMinMax_def, gordonMinMax_def]
    have hlow : (⨅ x : S_x, ⨆ y : S_y, A x y) - δ ≤ ⨅ x : S_x, ⨆ y : S_y, B x y :=
      le_ciInf fun x ↦ sub_le_iff_le_add.2 <| (ciInf_le hlA x).trans <|
        ciSup_le fun y ↦ (hAB x.val x.property y.val y.property).trans <| by
          have := le_ciSup (hB x.val x.property) y; linarith
    linarith
  refine abs_sub_le_iff.2 ⟨hle hb2 hl1 fun x hx y hy ↦ ?_, hle hb1 hl2 fun x hx y hy ↦ ?_⟩
  · linarith [(abs_le.1 (hδ x hx y hy)).2]
  · linarith [(abs_le.1 (hδ x hx y hy)).1]

private lemma continuous_primalInner_eucl {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ⟪q.2, WithLp.toLp 2 (G *ᵥ q.1.ofLp)⟫) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ⟪q.2, WithLp.toLp 2 (G *ᵥ q.1.ofLp)⟫) =
      fun q ↦ ∑ i : Fin m, (∑ j : Fin n, G i j * q.1 j) * q.2 i := by
    ext q; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct]
  rw [heq]; fun_prop

private lemma continuous_auxInner_eucl {m n : ℕ} (g : Fin m → ℝ) (h : Fin n → ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ‖q.1‖ * ⟪q.2, WithLp.toLp 2 g⟫ + ‖q.2‖ * ⟪q.1, WithLp.toLp 2 h⟫) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ‖q.1‖ * ⟪q.2, WithLp.toLp 2 g⟫ + ‖q.2‖ * ⟪q.1, WithLp.toLp 2 h⟫) =
      fun q ↦ ‖q.1‖ * ∑ i : Fin m, g i * q.2 i + ‖q.2‖ * ∑ j : Fin n, h j * q.1 j := by
    ext q; simp [PiLp.inner_apply]
  rw [heq]; fun_prop

/-- Joint continuity of `(G, δ) ↦ gordonPrimalVal S_x S_y (moreauGordonPsi ρ R_w δ) G` for compact
nonempty `S_x, S_y`. -/
theorem continuous_gordonPrimalVal_moreauGordonPsi {ρ : ℝ → ℝ} {n p : ℕ} {R_w : ℝ}
    {S_x : Set (EuclideanSpace ℝ (Fin p))} {S_y : Set (EuclideanSpace ℝ (Fin n))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ) :
    Continuous (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      gordonPrimalVal S_x S_y (moreauGordonPsi ρ R_w q.2) q.1) := by
  obtain ⟨R_x, hRx⟩ := hSx.isBounded.subset_closedBall 0
  obtain ⟨R_y, hRy⟩ := hSy.isBounded.subset_closedBall 0
  refine continuous_iff_continuousAt.2 fun q₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hcont : Continuous (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      R_x * R_y * √(∑ i : Fin n, ∑ j : Fin p, (q.1 i j - q₀.1 i j) ^ 2) +
        2 * (√(n : ℝ))⁻¹ * ‖q.2 - q₀.2‖) := by fun_prop
  refine ((hcont.tendsto q₀).eventually (by simpa using gt_mem_nhds hε)).mono fun q hq ↦ ?_
  rw [Real.dist_eq]
  have h1 := abs_gordonPrimalVal_sub_le hSx hSx_ne hSy hSy_ne
    (continuousOn_moreauGordonPsi ρ hRw q.2 S_x S_y) hRx hRy q.1 q₀.1
  have hcont_ker (δ' : EuclideanSpace ℝ (Fin n)) :
      ContinuousOn (Function.uncurry (gordonPrimalKernel (moreauGordonPsi ρ R_w δ') q₀.1))
        (S_x ×ˢ S_y) := by
    have heq : Function.uncurry (gordonPrimalKernel (moreauGordonPsi ρ R_w δ') q₀.1) =
        (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
          ⟪z.2, WithLp.toLp 2 (q₀.1 *ᵥ z.1.ofLp)⟫) +
          Function.uncurry (moreauGordonPsi (p := p) ρ R_w δ') := by
      ext ⟨x, y⟩; rfl
    rw [heq]
    exact (continuous_primalInner_eucl q₀.1).continuousOn.add
      (continuousOn_moreauGordonPsi ρ hRw δ' S_x S_y)
  have h2 : |gordonPrimalVal S_x S_y (moreauGordonPsi ρ R_w q.2) q₀.1 -
      gordonPrimalVal S_x S_y (moreauGordonPsi ρ R_w q₀.2) q₀.1| ≤
      2 * (√(n : ℝ))⁻¹ * ‖q.2 - q₀.2‖ := by
    rw [gordonPrimalVal_def, gordonPrimalVal_def]
    refine abs_gordonMinMax_sub_le_of_continuousOn hSx hSx_ne hSy hSy_ne
      (hcont_ker q.2) (hcont_ker q₀.2) fun x _ y _ ↦ ?_
    simp only [gordonPrimalKernel_def, add_sub_add_left_eq_sub]
    exact abs_moreauGordonPsi_sub_noise_le hn hRw hLip q.2 q₀.2 x y
  exact (abs_sub_le _ (gordonPrimalVal S_x S_y (moreauGordonPsi ρ R_w q.2) q₀.1) _).trans_lt
    ((add_le_add h1 h2).trans_lt hq)

/-- Joint continuity of `((g, h), δ) ↦ gordonAuxVal S_x S_y (moreauGordonPsi ρ R_w δ) g h` for
compact nonempty `S_x, S_y`. -/
theorem continuous_gordonAuxVal_moreauGordonPsi {ρ : ℝ → ℝ} {n p : ℕ} {R_w : ℝ}
    {S_x : Set (EuclideanSpace ℝ (Fin p))} {S_y : Set (EuclideanSpace ℝ (Fin n))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ) :
    Continuous (fun q : ((Fin n → ℝ) × (Fin p → ℝ)) × EuclideanSpace ℝ (Fin n) ↦
      gordonAuxVal S_x S_y (moreauGordonPsi ρ R_w q.2) q.1.1 q.1.2) := by
  obtain ⟨R_x, hRx⟩ := hSx.isBounded.subset_closedBall 0
  obtain ⟨R_y, hRy⟩ := hSy.isBounded.subset_closedBall 0
  refine continuous_iff_continuousAt.2 fun q₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hcont : Continuous (fun q : ((Fin n → ℝ) × (Fin p → ℝ)) × EuclideanSpace ℝ (Fin n) ↦
      √2 * R_x * R_y *
        √((∑ i : Fin n, (q.1.1 i - q₀.1.1 i) ^ 2) + ∑ j : Fin p, (q.1.2 j - q₀.1.2 j) ^ 2) +
        2 * (√(n : ℝ))⁻¹ * ‖q.2 - q₀.2‖) := by fun_prop
  refine ((hcont.tendsto q₀).eventually (by simpa using gt_mem_nhds hε)).mono fun q hq ↦ ?_
  rw [Real.dist_eq]
  have h1 := abs_gordonAuxVal_sub_le hSx hSx_ne hSy hSy_ne
    (continuousOn_moreauGordonPsi ρ hRw q.2 S_x S_y) hRx hRy q.1.1 q₀.1.1 q.1.2 q₀.1.2
  have hcont_ker (δ' : EuclideanSpace ℝ (Fin n)) :
      ContinuousOn (Function.uncurry
        (gordonAuxKernel (moreauGordonPsi ρ R_w δ') q₀.1.1 q₀.1.2)) (S_x ×ˢ S_y) := by
    have heq : Function.uncurry (gordonAuxKernel (moreauGordonPsi ρ R_w δ') q₀.1.1 q₀.1.2) =
        (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
          ‖z.1‖ * ⟪z.2, WithLp.toLp 2 q₀.1.1⟫ + ‖z.2‖ * ⟪z.1, WithLp.toLp 2 q₀.1.2⟫) +
          Function.uncurry (moreauGordonPsi (p := p) ρ R_w δ') := by
      ext ⟨x, y⟩; rfl
    rw [heq]
    exact (continuous_auxInner_eucl q₀.1.1 q₀.1.2).continuousOn.add
      (continuousOn_moreauGordonPsi ρ hRw δ' S_x S_y)
  have h2 : |gordonAuxVal S_x S_y (moreauGordonPsi ρ R_w q.2) q₀.1.1 q₀.1.2 -
      gordonAuxVal S_x S_y (moreauGordonPsi ρ R_w q₀.2) q₀.1.1 q₀.1.2| ≤
      2 * (√(n : ℝ))⁻¹ * ‖q.2 - q₀.2‖ := by
    rw [gordonAuxVal_def, gordonAuxVal_def]
    refine abs_gordonMinMax_sub_le_of_continuousOn hSx hSx_ne hSy hSy_ne
      (hcont_ker q.2) (hcont_ker q₀.2) fun x _ y _ ↦ ?_
    simp only [gordonAuxKernel_def, add_sub_add_left_eq_sub]
    exact abs_moreauGordonPsi_sub_noise_le hn hRw hLip q.2 q₀.2 x y
  exact (abs_sub_le _ (gordonAuxVal S_x S_y (moreauGordonPsi ρ R_w q.2) q₀.1.1 q₀.1.2) _)
    |>.trans_lt ((add_le_add h1 h2).trans_lt hq)

private lemma toLp_mulVec_eq_toEuclideanLin {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    WithLp.toLp 2 (G *ᵥ x.ofLp) = G.toEuclideanLin x := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma iSup_closedBall_inner_sub_norm_mul {n : ℕ} {R b : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b)
    (a : EuclideanSpace ℝ (Fin n)) :
    (⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      (⟪(y : EuclideanSpace ℝ (Fin n)), a⟫ - b * ‖(y : EuclideanSpace ℝ (Fin n))‖)) =
      R * max (‖a‖ - b) 0 := by
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    ⟨⟨0, Metric.mem_closedBall_self hR⟩⟩
  have hup : ∀ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ⟪(y : EuclideanSpace ℝ (Fin n)), a⟫ - b * ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤
        R * max (‖a‖ - b) 0 := fun y ↦ by
    have hy_norm : ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤ R := norm_le_of_mem_closedBall y.property
    have hcs : ⟪(y : EuclideanSpace ℝ (Fin n)), a⟫ ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖ * ‖a‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h1 : (‖a‖ - b) * ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤
        max (‖a‖ - b) 0 * ‖(y : EuclideanSpace ℝ (Fin n))‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h2 : max (‖a‖ - b) 0 * ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤ max (‖a‖ - b) 0 * R :=
      mul_le_mul_of_nonneg_left hy_norm (le_max_right _ _)
    linarith [mul_comm (max (‖a‖ - b) 0) R]
  refine le_antisymm (ciSup_le hup) ?_
  have hbdd : BddAbove (range fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ↦
      ⟪(y : EuclideanSpace ℝ (Fin n)), a⟫ - b * ‖(y : EuclideanSpace ℝ (Fin n))‖) :=
    ⟨R * max (‖a‖ - b) 0, forall_mem_range.2 hup⟩
  rcases le_or_gt ‖a‖ b with hle | hlt
  · rw [max_eq_right (sub_nonpos.2 hle), mul_zero]
    simpa using le_ciSup hbdd ⟨0, Metric.mem_closedBall_self hR⟩
  · have ha_pos : 0 < ‖a‖ := hb.trans_lt hlt
    let y₀ : EuclideanSpace ℝ (Fin n) := (R / ‖a‖) • a
    have hy₀_norm : ‖y₀‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR ha_pos.le),
        div_mul_cancel₀ _ ha_pos.ne']
    have hy₀_mem : y₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      simp [Metric.mem_closedBall, dist_zero_right, hy₀_norm]
    have hval : ⟪y₀, a⟫ - b * ‖y₀‖ = R * max (‖a‖ - b) 0 := by
      rw [hy₀_norm, max_eq_left (sub_nonneg.2 hlt.le), inner_smul_left,
        conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [ha_pos.ne']
    exact hval ▸ le_ciSup hbdd ⟨y₀, hy₀_mem⟩

private lemma sion_shiftedLoss_closedBall_eq {ρ : ℝ → ℝ} {n : ℕ} {R_w R_y b : ℝ}
    (hRw : 0 ≤ R_w) (hRy : 0 ≤ R_y) (hb : 0 ≤ b)
    (hLip : LipschitzWith 1 ρ) (hconv : ConvexOn ℝ univ ρ)
    (δ a : EuclideanSpace ℝ (Fin n)) :
    (⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_y,
      ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
        (shiftedEmpiricalLoss ρ δ w + ⟪(y : EuclideanSpace ℝ (Fin n)), a - w⟫ -
          b * ‖(y : EuclideanSpace ℝ (Fin n))‖)) =
    ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
      (shiftedEmpiricalLoss ρ δ w + R_y * max (‖a - (w : EuclideanSpace ℝ (Fin n))‖ - b) 0) := by
  let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_w
  let S_y : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_y
  have hW_ne : W.Nonempty := ⟨0, Metric.mem_closedBall_self hRw⟩
  have hSy_ne : S_y.Nonempty := ⟨0, Metric.mem_closedBall_self hRy⟩
  have hW_comp : IsCompact W := isCompact_closedBall 0 R_w
  have hSy_comp : IsCompact S_y := isCompact_closedBall 0 R_y
  have hW_conv : Convex ℝ W := convex_closedBall 0 R_w
  have hSy_conv : Convex ℝ S_y := convex_closedBall 0 R_y
  let L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w y ↦ shiftedEmpiricalLoss ρ δ w + ⟪y, a - w⟫ - b * ‖y‖
  have hloss_cont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ shiftedEmpiricalLoss ρ δ w) := by
    simp only [shiftedEmpiricalLoss_def]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    exact (hLip.continuous.comp (continuous_const.sub (PiLp.continuous_apply 2 _ i))).sub
      continuous_const
  have hcont_w : ∀ y ∈ S_y, ContinuousOn (fun w ↦ L w y) W := fun y _ ↦
    ((hloss_cont.add (continuous_const.inner (continuous_const.sub continuous_id))).sub
      continuous_const).continuousOn
  have hcont_y : ∀ w ∈ W, ContinuousOn (fun y ↦ L w y) S_y := fun w _ ↦
    ((continuous_const.add (continuous_id.inner continuous_const)).sub
      (continuous_const.mul continuous_norm)).continuousOn
  have hconv_w : ∀ y ∈ S_y, ConvexOn ℝ W (fun w ↦ L w y) := fun y _ ↦ by
    refine ((convexOn_shiftedEmpiricalLoss hconv δ).subset (subset_univ W) hW_conv).add ?_
      |>.add (convexOn_const _ hW_conv)
    let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ -⟪y, w⟫
        map_add' := fun u v ↦ by rw [inner_add_right]; ring
        map_smul' := fun r u ↦ by simp [inner_smul_right] }
    have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪y, a - w⟫) = fun w ↦ ⟪y, a⟫ + f w := by
      ext w; simp [f, inner_sub_right]; ring
    rw [heq]
    exact (convexOn_const _ hW_conv).add (f.convexOn hW_conv)
  have hconc_y : ∀ w ∈ W, ConcaveOn ℝ S_y (fun y ↦ L w y) := fun w _ ↦ by
    let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ⟪y, a - w⟫
        map_add' := fun u v ↦ inner_add_left _ _ _
        map_smul' := fun r u ↦ by simp [inner_smul_left] }
    have hnorm_conc : ConcaveOn ℝ S_y (fun y : EuclideanSpace ℝ (Fin n) ↦ -(b * ‖y‖)) :=
      ((convexOn_univ_norm.subset (subset_univ S_y) hSy_conv).smul hb).neg
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ L w y) =
        fun y ↦ (shiftedEmpiricalLoss ρ δ w + f y) + -(b * ‖y‖) := by
      ext y; simp [L, f, sub_eq_add_neg]
    rw [heq]
    exact ((concaveOn_const _ hSy_conv).add (f.concaveOn hSy_conv)).add hnorm_conc
  have hbdd_below : ∀ y ∈ S_y, BddBelow ((fun w ↦ L w y) '' W) := fun y hy ↦
    (hW_comp.image_of_continuousOn (hcont_w y hy)).bddBelow
  have hminmax := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    hW_ne hSy_ne hSy_comp hbdd_below hcont_w hconv_w hcont_y hconc_y
  have : Nonempty W := hW_ne.to_subtype
  have : Nonempty S_y := hSy_ne.to_subtype
  have hlhs : GameTheory.maximinValue W S_y L = ⨆ y : S_y, ⨅ w : W, L w.val y.val := by
    rw [GameTheory.maximinValue_def, iSup]; congr 1; ext r
    simp only [mem_image, mem_range, Subtype.exists, exists_prop]
    exact ⟨fun ⟨y, hy, hry⟩ ↦ ⟨y, hy, by rw [← hry, iInf]; congr 1; ext s; simp⟩,
      fun ⟨y, hy, hry⟩ ↦ ⟨y, hy, by rw [← hry, iInf]; congr 1; ext s; simp⟩⟩
  have hrhs : GameTheory.minimaxValue W S_y L =
      ⨅ w : W, (shiftedEmpiricalLoss ρ δ w.val + R_y * max (‖a - w.val‖ - b) 0) := by
    have hsup (w : EuclideanSpace ℝ (Fin n)) : sSup ((fun y ↦ L w y) '' S_y) =
        shiftedEmpiricalLoss ρ δ w + R_y * max (‖a - w‖ - b) 0 := by
      have hsup_bdd : BddAbove (range fun y : S_y ↦ ⟪y.val, a - w⟫ - b * ‖y.val‖) :=
        ⟨R_y * max (‖a - w‖ - b) 0, forall_mem_range.2 fun y ↦ by
          have hy_norm : ‖y.val‖ ≤ R_y := norm_le_of_mem_closedBall y.property
          have hcs := (le_abs_self _).trans (abs_real_inner_le_norm y.val (a - w))
          have h1 : (‖a - w‖ - b) * ‖y.val‖ ≤ max (‖a - w‖ - b) 0 * ‖y.val‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          have h2 : max (‖a - w‖ - b) 0 * ‖y.val‖ ≤ max (‖a - w‖ - b) 0 * R_y :=
            mul_le_mul_of_nonneg_left hy_norm (le_max_right _ _)
          linarith [mul_comm (max (‖a - w‖ - b) 0) R_y]⟩
      have h1 : sSup ((fun y ↦ L w y) '' S_y) =
          ⨆ y : S_y, (shiftedEmpiricalLoss ρ δ w + (⟪y.val, a - w⟫ - b * ‖y.val‖)) := by
        rw [iSup]; congr 1; ext r; simp [L, add_sub_assoc]
      rw [h1, ← real_add_iSup _ hsup_bdd, iSup_closedBall_inner_sub_norm_mul hRy hb (a - w)]
    rw [GameTheory.minimaxValue_def, iInf]; congr 1; ext r
    simp only [mem_image, mem_range, Subtype.exists, exists_prop]
    exact ⟨fun ⟨w, hw, hrw⟩ ↦ ⟨w, hw, by rw [← hsup w, hrw]⟩,
      fun ⟨w, hw, hrw⟩ ↦ ⟨w, hw, by rw [hsup w, hrw]⟩⟩
  exact hlhs.symm.trans (hminmax.trans hrhs)

private lemma gordonPrimalKernel_moreauGordonPsi_eq_iInf {ρ : ℝ → ℝ} {n p : ℕ} {R_w : ℝ}
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ)
    (δ : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin n)) :
    gordonPrimalKernel (moreauGordonPsi ρ R_w δ) G x y =
      ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
        (shiftedEmpiricalLoss ρ δ w +
          ⟪y, G.toEuclideanLin x - (w : EuclideanSpace ℝ (Fin n))⟫) := by
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w) :=
    ⟨⟨0, Metric.mem_closedBall_self hRw⟩⟩
  have hbdd := bddBelow_sub_inner_of_lip R_w hn hLip δ y
  rw [gordonPrimalKernel_def, toLp_mulVec_eq_toEuclideanLin, moreauGordonPsi_def,
    real_add_iInf _ hbdd]
  refine iInf_congr fun w ↦ ?_
  rw [inner_sub_right]; ring

/-- Dual Sion lower bound: for every `x`, `shiftedEmpiricalLoss ρ δ (G.toEuclideanLin x)` is bounded
above by the supremum over `closedBall 0 (√n)⁻¹` of `gordonPrimalKernel (moreauGordonPsi ρ R_w δ)`.
-/
theorem shiftedEmpiricalLoss_le_iSup_gordonPrimalKernel {ρ : ℝ → ℝ} {n p : ℕ} {R_w : ℝ}
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ) (hconv : ConvexOn ℝ univ ρ)
    (δ : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    shiftedEmpiricalLoss ρ δ (G.toEuclideanLin x) ≤
      ⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹,
        gordonPrimalKernel (moreauGordonPsi ρ R_w δ) G x y := by
  have hsion := sion_shiftedLoss_closedBall_eq hRw (by positivity : 0 ≤ (√(n : ℝ))⁻¹) le_rfl
    hLip hconv δ (G.toEuclideanLin x)
  have heq_lhs :
      (⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹,
        ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
          (shiftedEmpiricalLoss ρ δ w +
            ⟪(y : EuclideanSpace ℝ (Fin n)),
              G.toEuclideanLin x - (w : EuclideanSpace ℝ (Fin n))⟫ -
            0 * ‖(y : EuclideanSpace ℝ (Fin n))‖)) =
      ⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹,
        gordonPrimalKernel (moreauGordonPsi ρ R_w δ) G x y := by
    refine iSup_congr fun y ↦ ?_
    rw [gordonPrimalKernel_moreauGordonPsi_eq_iInf hn hRw hLip δ G x y.val]
    simp
  rw [← heq_lhs, hsion]
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w) :=
    ⟨⟨0, Metric.mem_closedBall_self hRw⟩⟩
  refine le_ciInf fun w ↦ ?_
  rw [sub_zero, max_eq_left (norm_nonneg _)]
  linarith [(abs_le.1 (abs_shiftedEmpiricalLoss_sub_le hn hLip δ (G.toEuclideanLin x) w.val)).2]

/-- Exact primal dual equality when `‖G.toEuclideanLin x‖ ≤ R_w`. -/
theorem iSup_gordonPrimalKernel_eq_shiftedEmpiricalLoss_of_norm_le {ρ : ℝ → ℝ} {n p : ℕ}
    {R_w : ℝ} (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ)
    (hconv : ConvexOn ℝ univ ρ) (δ : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin n) (Fin p) ℝ)
    {x : EuclideanSpace ℝ (Fin p)} (hx : ‖G.toEuclideanLin x‖ ≤ R_w) :
    (⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹,
      gordonPrimalKernel (moreauGordonPsi ρ R_w δ) G x y) =
      shiftedEmpiricalLoss ρ δ (G.toEuclideanLin x) := by
  refine le_antisymm ?_ (shiftedEmpiricalLoss_le_iSup_gordonPrimalKernel hn hRw hLip hconv δ G x)
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹) :=
    ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
  refine ciSup_le fun y ↦ ?_
  rw [gordonPrimalKernel_moreauGordonPsi_eq_iInf hn hRw hLip δ G x y.val]
  have hbdd' : BddBelow (range fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w ↦
      shiftedEmpiricalLoss ρ δ w +
          ⟪y.val, G.toEuclideanLin x - (w : EuclideanSpace ℝ (Fin n))⟫) := by
    obtain ⟨M, hM⟩ := bddBelow_sub_inner_of_lip R_w hn hLip δ y.val
    refine ⟨⟪y.val, G.toEuclideanLin x⟫ + M, ?_⟩
    rintro _ ⟨w, rfl⟩
    have h1 := hM ⟨w, rfl⟩
    have hid : shiftedEmpiricalLoss ρ δ w +
        ⟪y.val, G.toEuclideanLin x - (w : EuclideanSpace ℝ (Fin n))⟫ =
        ⟪y.val, G.toEuclideanLin x⟫ +
          (shiftedEmpiricalLoss ρ δ w - ⟪y.val, (w : EuclideanSpace ℝ (Fin n))⟫) := by
      rw [inner_sub_right]; ring
    linarith
  have hmem : G.toEuclideanLin x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  simpa using ciInf_le hbdd' ⟨G.toEuclideanLin x, hmem⟩

private lemma shell_moreau_projection_le {ρ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hLip : LipschitzWith 1 ρ) (hconv : ConvexOn ℝ univ ρ) {β r_k h_norm : ℝ}
    (hβ : 0 < β) (hrk : 0 < r_k) (hh : 0 ≤ h_norm)
    (δ : EuclideanSpace ℝ (Fin n)) (g : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (moreauEnvelope ρ (r_k / β) (δ i - r_k * g i) - ρ (δ i)) -
      (r_k * β / 2) * (h_norm / √(n : ℝ)) ^ 2 ≤
      shiftedEmpiricalLoss ρ δ w +
        (√(n : ℝ))⁻¹ * max (‖r_k • WithLp.toLp 2 g - w‖ - r_k * h_norm) 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let g_vec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 g
  let b := r_k * h_norm
  have hb : 0 ≤ b := mul_nonneg hrk.le hh
  let d := w - r_k • g_vec
  have hd_norm : ‖d‖ = ‖r_k • g_vec - w‖ := by rw [← norm_neg]; congr 1; simp [d]
  let w' : EuclideanSpace ℝ (Fin n) :=
    if ‖d‖ ≤ b then w else r_k • g_vec + (b / ‖d‖) • d
  have hw'_dist : ‖r_k • g_vec - w'‖ ≤ b := by
    dsimp only [w']
    split_ifs with hd
    · rwa [← hd_norm]
    · push Not at hd
      have hd_pos : 0 < ‖d‖ := hb.trans_lt hd
      rw [show r_k • g_vec - (r_k • g_vec + (b / ‖d‖) • d) = -((b / ‖d‖) • d) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hb hd_pos.le),
        div_mul_cancel₀ _ hd_pos.ne']
  have hw'_diff : ‖w' - w‖ = max (‖r_k • g_vec - w‖ - b) 0 := by
    dsimp only [w']
    split_ifs with hd
    · rw [sub_self, norm_zero, eq_comm, max_eq_right]; linarith [hd_norm]
    · push Not at hd
      have hd_pos : 0 < ‖d‖ := hb.trans_lt hd
      have heq : r_k • g_vec + (b / ‖d‖) • d - w = -(1 - b / ‖d‖) • d := by
        simp only [d]; module
      have h1mb : 0 ≤ 1 - b / ‖d‖ := sub_nonneg.2 ((div_le_one hd_pos).2 hd.le)
      rw [heq, norm_smul, norm_neg, Real.norm_of_nonneg h1mb, sub_mul, one_mul,
        div_mul_cancel₀ _ hd_pos.ne', hd_norm, max_eq_left (sub_nonneg.2 (hd_norm ▸ hd.le))]
  have hloss_w' : shiftedEmpiricalLoss ρ δ w' ≤
      shiftedEmpiricalLoss ρ δ w + (√(n : ℝ))⁻¹ * max (‖r_k • g_vec - w‖ - b) 0 := by
    have hlip := abs_shiftedEmpiricalLoss_sub_le hn hLip δ w' w
    rw [hw'_diff] at hlip
    linarith [(abs_le.1 hlip).2]
  have hpt : ∀ i : Fin n, moreauEnvelope ρ (r_k / β) (δ i - r_k * g i) - ρ (δ i) ≤
      (ρ (δ i - w' i) - ρ (δ i)) + (w' i - r_k * g i) ^ 2 / (2 * (r_k / β)) := fun i ↦ by
    have hm := moreauEnvelope_le (div_pos hrk hβ) hconv (δ i - r_k * g i) (δ i - w' i)
    rw [show (δ i - r_k * g i) - (δ i - w' i) = w' i - r_k * g i by ring] at hm
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
  rw [mul_add, ← shiftedEmpiricalLoss_def] at hmul
  have hnorm_sq : ∑ i : Fin n, (w' i - r_k * g i) ^ 2 ≤ b ^ 2 := by
    have hsq : ∑ i : Fin n, (w' i - r_k * g i) ^ 2 = ‖r_k • g_vec - w'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [g_vec, Real.norm_eq_abs, sq_abs]; ring
    rw [hsq]; exact pow_le_pow_left₀ (norm_nonneg _) hw'_dist 2
  have hquad : (n : ℝ)⁻¹ * ((∑ i : Fin n, (w' i - r_k * g i) ^ 2) / (2 * (r_k / β))) ≤
      (r_k * β / 2) * (h_norm / √(n : ℝ)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hnorm_sq (by positivity : 0 ≤ 2 * (r_k / β)))
      (inv_nonneg.2 hn_pos.le)
    have halg : (n : ℝ)⁻¹ * (b ^ 2 / (2 * (r_k / β))) =
        (r_k * β / 2) * (h_norm / √(n : ℝ)) ^ 2 := by
      dsimp only [b]; rw [div_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne', hrk.ne', hβ.ne']
    exact h1.trans_eq halg
  linarith

private lemma shell_aux_inner_lower {ρ : ℝ → ℝ} {n p : ℕ} {R_w r_lo r_hi : ℝ}
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ) (hr_hi : r_lo ≤ r_hi)
    (δ : EuclideanSpace ℝ (Fin n)) (g : Fin n → ℝ) (h_p : Fin p → ℝ)
    {h : EuclideanSpace ℝ (Fin p)} (hh_lo : r_lo ≤ ‖h‖) (hh_hi : ‖h‖ ≤ r_hi)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : ‖y₀‖ ≤ (√(n : ℝ))⁻¹) :
    let r_k := (r_lo + r_hi) / 2
    let Δ := (r_hi - r_lo) / 2
    (⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
      (shiftedEmpiricalLoss ρ δ w + ⟪y₀, r_k • WithLp.toLp 2 g - (w : EuclideanSpace ℝ (Fin n))⟫ -
        (r_k * ‖WithLp.toLp 2 h_p‖) * ‖y₀‖)) -
      Δ * ((‖WithLp.toLp 2 g‖ + ‖WithLp.toLp 2 h_p‖) / √(n : ℝ)) ≤
      gordonAuxKernel (moreauGordonPsi ρ R_w δ) g h_p h y₀ := by
  intro r_k Δ
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; linarith
  let g_vec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 g
  let h_p_vec : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 h_p
  have hr_diff : |‖h‖ - r_k| ≤ Δ := by
    rw [abs_le]; dsimp only [r_k, Δ]; constructor <;> linarith
  have hterm1 : r_k * ⟪y₀, g_vec⟫ - Δ * (‖g_vec‖ / √(n : ℝ)) ≤ ‖h‖ * ⟪y₀, g_vec⟫ := by
    have habs : |(‖h‖ - r_k) * ⟪y₀, g_vec⟫| ≤ Δ * (‖g_vec‖ / √(n : ℝ)) := by
      rw [abs_mul]
      have h1 : |⟪y₀, g_vec⟫| ≤ ‖g_vec‖ / √(n : ℝ) :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right hy₀ (norm_nonneg _)).trans_eq (inv_mul_eq_div _ _))
      exact mul_le_mul hr_diff h1 (abs_nonneg _) hΔ
    linarith [(abs_le.1 habs).1]
  have hterm2 : -(r_k * ‖h_p_vec‖ * ‖y₀‖) - Δ * (‖h_p_vec‖ / √(n : ℝ)) ≤
      ‖y₀‖ * ⟪h, h_p_vec⟫ := by
    have hcs : |⟪h, h_p_vec⟫| ≤ ‖h‖ * ‖h_p_vec‖ := abs_real_inner_le_norm _ _
    have h1 : ‖h‖ * ‖h_p_vec‖ ≤ (r_k + Δ) * ‖h_p_vec‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [r_k, Δ]; linarith
    have h2 : -(‖y₀‖ * ((r_k + Δ) * ‖h_p_vec‖)) ≤ ‖y₀‖ * ⟪h, h_p_vec⟫ := by
      have hm := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hcs).1] :
        -((r_k + Δ) * ‖h_p_vec‖) ≤ ⟪h, h_p_vec⟫) (norm_nonneg y₀)
      linarith
    have h3 : ‖y₀‖ * (Δ * ‖h_p_vec‖) ≤ Δ * (‖h_p_vec‖ / √(n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hy₀ (mul_nonneg hΔ (norm_nonneg h_p_vec))
      linarith [show (√(n : ℝ))⁻¹ * (Δ * ‖h_p_vec‖) = Δ * (‖h_p_vec‖ / √(n : ℝ)) by ring]
    linarith
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w) :=
    ⟨⟨0, Metric.mem_closedBall_self hRw⟩⟩
  have hbdd_psi := bddBelow_sub_inner_of_lip R_w hn hLip δ y₀
  have hinf_eq : (⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
      (shiftedEmpiricalLoss ρ δ w + ⟪y₀, r_k • g_vec - (w : EuclideanSpace ℝ (Fin n))⟫ -
        (r_k * ‖h_p_vec‖) * ‖y₀‖)) =
      (r_k * ⟪y₀, g_vec⟫ - (r_k * ‖h_p_vec‖) * ‖y₀‖) + moreauGordonPsi ρ R_w δ h y₀ := by
    rw [moreauGordonPsi_def, real_add_iInf _ hbdd_psi]
    refine iInf_congr fun w ↦ ?_
    rw [inner_sub_right, inner_smul_right]; ring
  rw [gordonAuxKernel_def, hinf_eq]
  have halg : Δ * ((‖g_vec‖ + ‖h_p_vec‖) / √(n : ℝ)) =
      Δ * (‖g_vec‖ / √(n : ℝ)) + Δ * (‖h_p_vec‖ / √(n : ℝ)) := by ring
  change _ ≤ ‖h‖ * ⟪y₀, g_vec⟫ + ‖y₀‖ * ⟪h, h_p_vec⟫ + moreauGordonPsi ρ R_w δ h y₀
  linarith

/-- Shell auxiliary lower bound via Sion minimax and Moreau envelopes. -/
theorem moreauGordon_shell_aux_lower {ρ : ℝ → ℝ} {n p : ℕ} {R_w β r_lo r_hi : ℝ}
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ) (hconv : ConvexOn ℝ univ ρ)
    (hβ : 0 < β) (hr_lo : 0 < r_lo) (hr_hi : r_lo ≤ r_hi)
    (hD_ne : {h : EuclideanSpace ℝ (Fin p) | r_lo ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi}.Nonempty)
    (δ : EuclideanSpace ℝ (Fin n)) (g : Fin n → ℝ) (h_p : Fin p → ℝ) :
    let r_k := (r_lo + r_hi) / 2
    let Δ := (r_hi - r_lo) / 2
    let D : Set (EuclideanSpace ℝ (Fin p)) := {h | r_lo ≤ ‖h‖ ∧ ‖h‖ ≤ r_hi}
    let S_y := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹
    (n : ℝ)⁻¹ * ∑ i : Fin n, (moreauEnvelope ρ (r_k / β) (δ i - r_k * g i) - ρ (δ i)) -
      (r_k * β / 2) * (‖WithLp.toLp 2 h_p‖ / √(n : ℝ)) ^ 2 -
      Δ * ((‖WithLp.toLp 2 g‖ + ‖WithLp.toLp 2 h_p‖) / √(n : ℝ)) ≤
      gordonAuxVal D S_y (moreauGordonPsi ρ R_w δ) g h_p := by
  intro r_k Δ D S_y
  have hrk : 0 < r_k := by dsimp only [r_k]; linarith
  have hb : 0 ≤ r_k * ‖WithLp.toLp 2 h_p‖ := mul_nonneg hrk.le (norm_nonneg _)
  have hsion := sion_shiftedLoss_closedBall_eq hRw (by positivity : 0 ≤ (√(n : ℝ))⁻¹) hb
    hLip hconv δ (r_k • WithLp.toLp 2 g)
  have hinf_ge : (n : ℝ)⁻¹ * ∑ i : Fin n,
      (moreauEnvelope ρ (r_k / β) (δ i - r_k * g i) - ρ (δ i)) -
      (r_k * β / 2) * (‖WithLp.toLp 2 h_p‖ / √(n : ℝ)) ^ 2 ≤
      ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
        (shiftedEmpiricalLoss ρ δ w +
          (√(n : ℝ))⁻¹ *
            max (‖r_k • WithLp.toLp 2 g - (w : EuclideanSpace ℝ (Fin n))‖ -
              r_k * ‖WithLp.toLp 2 h_p‖) 0) := by
    have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w) :=
      ⟨⟨0, Metric.mem_closedBall_self hRw⟩⟩
    exact le_ciInf fun w ↦ shell_moreau_projection_le hn hLip hconv hβ hrk (norm_nonneg _) δ g w.val
  have : Nonempty D := hD_ne.to_subtype
  have hSy_comp : IsCompact S_y := isCompact_closedBall 0 (√(n : ℝ))⁻¹
  have hSy_ne : S_y.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have : Nonempty S_y := hSy_ne.to_subtype
  rw [gordonAuxVal_def, gordonMinMax_def]
  refine le_ciInf fun h ↦ ?_
  have hbdd_sup : BddAbove (range fun y : S_y ↦
      gordonAuxKernel (moreauGordonPsi ρ R_w δ) g h_p h.val y.val) := by
    have heq : (fun y ↦ gordonAuxKernel (moreauGordonPsi ρ R_w δ) g h_p h.val y) =
        fun y ↦ (‖h.val‖ * ⟪y, WithLp.toLp 2 g⟫ + ‖y‖ * ⟪h.val, WithLp.toLp 2 h_p⟫) +
          (Function.uncurry (moreauGordonPsi (p := p) ρ R_w δ)) (h.val, y) := by
      ext y; rfl
    have hc : ContinuousOn (fun y ↦ gordonAuxKernel
        (moreauGordonPsi ρ R_w δ) g h_p h.val y) S_y := by
      rw [heq]
      exact ((continuous_auxInner_eucl g h_p).comp (continuous_const.prodMk continuous_id)
        |>.continuousOn).add
        ((continuousOn_moreauGordonPsi ρ hRw δ {h.val} S_y).comp
          (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨mem_singleton h.val, hy⟩)
    obtain ⟨M, hM⟩ := (hSy_comp.image_of_continuousOn hc).bddAbove
    refine ⟨M, forall_mem_range.2 fun y ↦ hM ⟨y.val, y.property, rfl⟩⟩
  have hsup_le :
      (⨆ y : S_y, ⨅ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w,
        (shiftedEmpiricalLoss ρ δ w +
          ⟪(y : EuclideanSpace ℝ (Fin n)),
            r_k • WithLp.toLp 2 g - (w : EuclideanSpace ℝ (Fin n))⟫ -
          (r_k * ‖WithLp.toLp 2 h_p‖) * ‖(y : EuclideanSpace ℝ (Fin n))‖)) -
      Δ * ((‖WithLp.toLp 2 g‖ + ‖WithLp.toLp 2 h_p‖) / √(n : ℝ)) ≤
      ⨆ y : S_y, gordonAuxKernel (moreauGordonPsi ρ R_w δ) g h_p h.val y.val := by
    rw [sub_le_iff_le_add]
    refine ciSup_le fun y₀ ↦ ?_
    have h1 := shell_aux_inner_lower hn hRw hLip hr_hi δ g h_p h.property.1 h.property.2
      (norm_le_of_mem_closedBall y₀.property)
    have h2 := le_ciSup hbdd_sup y₀
    dsimp only [r_k, Δ]
    dsimp only at h1
    linarith
  rw [hsion] at hsup_le
  exact (sub_le_sub_right hinf_ge _).trans hsup_le

/-- Point auxiliary upper bound via explicit primal and dual trial points. -/
theorem moreauGordon_point_aux_upper {ρ : ℝ → ℝ} {n p : ℕ} {R_w R α κ : ℝ}
    (hn : 1 ≤ n) (hRw : 0 ≤ R_w) (hLip : LipschitzWith 1 ρ) (hconv : ConvexOn ℝ univ ρ)
    (hα : 0 < α) (hαR : α ≤ R) (hκ : 0 < κ)
    (δ : EuclideanSpace ℝ (Fin n)) (g : Fin n → ℝ) (h_p : Fin p → ℝ)
    (hhp : 0 < ‖WithLp.toLp 2 h_p‖)
    (hRw_bd : κ + α * (‖WithLp.toLp 2 g‖ / √(n : ℝ)) ≤ R_w / √(n : ℝ)) :
    let S_x := Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R
    let S_y := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹
    gordonAuxVal S_x S_y (moreauGordonPsi ρ R_w δ) g h_p ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (moreauEnvelope ρ κ (δ i - α * g i) - ρ (δ i)) -
        (2 * κ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((δ i - α * g i) - scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i)) ^ 2) +
        max (√((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((δ i - α * g i) - scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i)) ^ 2) -
          α * (‖WithLp.toLp 2 h_p‖ / √(n : ℝ))) 0 := by
  intro S_x S_y
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  let g_vec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 g
  let h_p_vec : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 h_p
  let x₀ : EuclideanSpace ℝ (Fin p) := -(α / ‖h_p_vec‖) • h_p_vec
  have hx₀_norm : ‖x₀‖ = α := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hα.le hhp.le),
      div_mul_cancel₀ _ hhp.ne']
  have hx₀_mem : x₀ ∈ S_x := by
    simpa [S_x, Metric.mem_closedBall, dist_zero_right, hx₀_norm] using hαR
  have hx₀_inner : ⟪x₀, h_p_vec⟫ = -α * ‖h_p_vec‖ := by
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    field_simp [hhp.ne']
  let p_vec : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i)
  let r_vec : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ (δ i - α * g i) - p_vec i
  let w₀ : EuclideanSpace ℝ (Fin n) := δ - p_vec
  have hw₀_eq : w₀ = r_vec + α • g_vec := by
    ext i; simp [w₀, r_vec, p_vec, g_vec]; ring
  have hr_norm : ‖r_vec‖ ≤ √(n : ℝ) * κ := by
    have hsq : ‖r_vec‖ ^ 2 ≤ (√(n : ℝ) * κ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hn_pos.le]
      have hterm : ∀ i : Fin n, ‖r_vec i‖ ^ 2 ≤ κ ^ 2 := fun i ↦ by
        rw [Real.norm_eq_abs]
        have hres := abs_sub_scalarProx_mul_le hκ.le zero_le_one hconv hLip (δ i - α * g i)
        rw [mul_one] at hres
        exact pow_le_pow_left₀ (abs_nonneg _) hres 2
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
    exact le_of_sq_le_sq hsq (by positivity)
  have hw₀_norm : ‖w₀‖ ≤ R_w := by
    rw [hw₀_eq]
    have htri := (norm_add_le r_vec (α • g_vec)).trans
      (add_le_add hr_norm (by rw [norm_smul, Real.norm_of_nonneg hα.le]))
    have hmul := mul_le_mul_of_nonneg_left hRw_bd hsqrt_pos.le
    have halg1 : √(n : ℝ) * (κ + α * (‖g_vec‖ / √(n : ℝ))) = √(n : ℝ) * κ + α * ‖g_vec‖ := by
      field_simp [hsqrt_pos.ne']
    have halg2 : √(n : ℝ) * (R_w / √(n : ℝ)) = R_w := by field_simp [hsqrt_pos.ne']
    exact htri.trans (by linarith)
  have hw₀_mem : w₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_w := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw₀_norm
  have hSx_comp : IsCompact S_x := isCompact_closedBall 0 R
  have hSy_comp : IsCompact S_y := isCompact_closedBall 0 (√(n : ℝ))⁻¹
  have hSy_ne : S_y.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hSx_ne : S_x.Nonempty := ⟨x₀, hx₀_mem⟩
  have : Nonempty S_x := hSx_ne.to_subtype
  have : Nonempty S_y := hSy_ne.to_subtype
  have hbdd_below : BddBelow (range fun x : S_x ↦
      ⨆ y : S_y, gordonAuxKernel (moreauGordonPsi ρ R_w δ) g h_p x.val y.val) := by
    have heq : Function.uncurry (gordonAuxKernel (moreauGordonPsi ρ R_w δ) g h_p) =
        (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
          ‖z.1‖ * ⟪z.2, g_vec⟫ + ‖z.2‖ * ⟪z.1, h_p_vec⟫) +
          Function.uncurry (moreauGordonPsi (p := p) ρ R_w δ) := by
      ext ⟨x, y⟩; rfl
    have hc : ContinuousOn (Function.uncurry (gordonAuxKernel (moreauGordonPsi ρ R_w δ) g h_p))
        (S_x ×ˢ S_y) := by
      rw [heq]
      exact (continuous_auxInner_eucl g h_p).continuousOn.add
        (continuousOn_moreauGordonPsi ρ hRw δ S_x S_y)
    obtain ⟨M, hM⟩ := (hSx_comp.prod hSy_comp).exists_bound_of_continuousOn hc
    obtain ⟨y₀, hy₀⟩ := hSy_ne
    refine ⟨-M, forall_mem_range.2 fun x ↦ ?_⟩
    have hba : BddAbove (range fun y : S_y ↦
        gordonAuxKernel (moreauGordonPsi ρ R_w δ) g h_p x.val y.val) :=
      ⟨M, forall_mem_range.2 fun y ↦ by
        simpa [Real.norm_eq_abs] using (abs_le.1 (hM (x.val, y.val) ⟨x.property, y.property⟩)).2⟩
    exact (abs_le.1 (by simpa [Real.norm_eq_abs] using hM (x.val, y₀) ⟨x.property, hy₀⟩)).1.trans
      (le_ciSup hba ⟨y₀, hy₀⟩)
  rw [gordonAuxVal_def, gordonMinMax_def]
  refine (ciInf_le hbdd_below ⟨x₀, hx₀_mem⟩).trans (ciSup_le fun y ↦ ?_)
  have hbdd_w := bddBelow_sub_inner_of_lip R_w hn hLip δ y.val
  have hpsi : moreauGordonPsi ρ R_w δ x₀ y.val ≤ shiftedEmpiricalLoss ρ δ w₀ - ⟪y.val, w₀⟫ := by
    rw [moreauGordonPsi_def]; exact ciInf_le hbdd_w ⟨w₀, hw₀_mem⟩
  have hy_norm : ‖y.val‖ ≤ (√(n : ℝ))⁻¹ := norm_le_of_mem_closedBall y.property
  have hker : gordonAuxKernel (moreauGordonPsi ρ R_w δ) g h_p x₀ y.val ≤
      shiftedEmpiricalLoss ρ δ w₀ + (⟪y.val, -r_vec⟫ - (α * ‖h_p_vec‖) * ‖y.val‖) := by
    rw [gordonAuxKernel_def, hx₀_norm, hx₀_inner]
    have hinner_eq : α * ⟪y.val, g_vec⟫ - ⟪y.val, w₀⟫ = ⟪y.val, -r_vec⟫ := by
      rw [hw₀_eq, inner_add_right, inner_smul_right, inner_neg_right]; ring
    change α * ⟪y.val, g_vec⟫ + ‖y.val‖ * (-α * ‖h_p_vec‖) + moreauGordonPsi ρ R_w δ x₀ y.val ≤ _
    linarith
  have hinner_bd : ⟪y.val, -r_vec⟫ - (α * ‖h_p_vec‖) * ‖y.val‖ ≤
      max (√((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((δ i - α * g i) - scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i)) ^ 2) -
        α * (‖h_p_vec‖ / √(n : ℝ))) 0 := by
    have hcs : ⟪y.val, -r_vec⟫ ≤ ‖y.val‖ * ‖r_vec‖ := by
      simpa [norm_neg] using (le_abs_self _).trans (abs_real_inner_le_norm y.val (-r_vec))
    have h1 : (‖r_vec‖ - α * ‖h_p_vec‖) * ‖y.val‖ ≤
        max (‖r_vec‖ - α * ‖h_p_vec‖) 0 * (√(n : ℝ))⁻¹ :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hy_norm (le_max_right _ _))
    have hr_norm_eq : ‖r_vec‖ * (√(n : ℝ))⁻¹ =
        √((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((δ i - α * g i) - scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i)) ^ 2) := by
      have hsq : ‖r_vec‖ ^ 2 = ∑ i : Fin n,
          ((δ i - α * g i) - scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i)) ^ 2 := by
        simp [r_vec, p_vec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [← Real.sqrt_sq (norm_nonneg r_vec), hsq, ← Real.sqrt_inv (n : ℝ),
        ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
    have halg : max (‖r_vec‖ - α * ‖h_p_vec‖) 0 * (√(n : ℝ))⁻¹ =
        max (√((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((δ i - α * g i) - scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i)) ^ 2) -
          α * (‖h_p_vec‖ / √(n : ℝ))) 0 := by
      rw [max_mul_of_nonneg _ _ (by positivity), zero_mul, sub_mul, hr_norm_eq]
      congr 2; ring
    linarith
  have hloss_eq : shiftedEmpiricalLoss ρ δ w₀ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (moreauEnvelope ρ κ (δ i - α * g i) - ρ (δ i)) -
        (2 * κ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((δ i - α * g i) - scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i)) ^ 2) := by
    rw [shiftedEmpiricalLoss_def]
    have hterm : ∀ i : Fin n, ρ (δ i - w₀ i) - ρ (δ i) =
        (moreauEnvelope ρ κ (δ i - α * g i) - ρ (δ i)) -
          (2 * κ)⁻¹ * ((δ i - α * g i) - scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i)) ^ 2 := by
      intro i
      rw [moreauEnvelope_def]
      have hw : δ i - w₀ i = scalarProx (fun u ↦ κ * ρ u) (δ i - α * g i) := by
        simp [w₀, p_vec]
      rw [hw]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]; ring
  linarith

end MoreauGordonBridge

end ProbabilityTheory

end

end
