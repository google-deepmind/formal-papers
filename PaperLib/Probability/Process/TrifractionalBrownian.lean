module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Trifractional Brownian Motion: Covariance Kernel, Laplace Representation, and Existence

This module develops trifractional Brownian motion (trifBm) for `(H, K) ∈ (0, ∞) × (0, 1)`:
1. **Covariance kernel (`ProbabilityTheory.trifbmCov`)**: symmetry, diagonal variances,
   boundary/`K = 1` vanishing, `(H * K)`-self-similarity, nonnegativity, increment variance.
2. **Laplace representation and positive semidefiniteness**: `trifbmLaplaceWeight`,
   `trifbmLaplaceFactor`, the product Laplace integral identity `integral_trifbmLaplaceFactor_mul`,
   `IsCovarianceKernel (trifbmCov H K)` (`0 < K ≤ 1`), and `not_isCovarianceKernel_trifbmCov_two`.
3. **Process predicate (`ProbabilityTheory.IsTrifractionalBrownianMotion`)**: centered Gaussian
   process with covariance `trifbmCov H K`, a.s. continuous paths, marginal/increment laws,
   modification stability, and `not_isTrifractionalBrownianMotion_zero`.
4. **Gaussian Kolmogorov criterion (`ProbabilityTheory.isAEKolmogorovProcess_of_gaussian_var_le`)**:
   general `(p, p * q / 2)` a.e. Kolmogorov bound for centered Gaussian processes on a
   `[PseudoMetricSpace T]` from `Var[X t - X s; P] ≤ C * dist s t ^ q`.
5. **Kolmogorov–Chentsov realization (`0 < H ≤ 1`, `0 < K < 1`)**: global increment variance
   bound and everywhere-continuous locally `γ`-Hölder (`0 < γ < H * K`) realization on `ℝ≥0 → ℝ`.

## Main declarations

* `ProbabilityTheory.trifbmCov`, `trifbmCov_def`, `trifbmCov_apply`, `trifbmCov_symm`,
  `trifbmCov_self`, `trifbmCov_zero_left`, `trifbmCov_zero_right`, `trifbmCov_one_right_apply`,
  `trifbmCov_one_right`, `trifbmCov_smul`, `trifbmCov_nonneg`, `trifbmCov_increment_var_eq`.
* `ProbabilityTheory.trifbmLaplaceWeight`, `trifbmLaplaceWeight_def`, `trifbmLaplaceWeight_pos`,
  `ProbabilityTheory.trifbmLaplaceFactor`, `trifbmLaplaceFactor_def`,
  `trifbmLaplaceFactor_apply`, `integrableOn_trifbmLaplaceFactor_mul`,
  `integral_trifbmLaplaceFactor_mul`, `isCovarianceKernel_trifbmCov`,
  `not_isCovarianceKernel_trifbmCov_two`.
* `ProbabilityTheory.IsTrifractionalBrownianMotion`, `.isProbabilityMeasure`, `.aemeasurable`,
  `.integrable_eval`, `.memLp_two_eval`, `.variance_eval`, `.hasLaw_eval`,
  `.eval_zero_ae_eq_zero`, `.hasLaw_sub`, `.integral_sub_sq`, `.congr`,
  `ProbabilityTheory.not_isTrifractionalBrownianMotion_zero`.
* `ProbabilityTheory.isAEKolmogorovProcess_of_gaussian_var_le`,
  `ProbabilityTheory.exists_continuous_isTrifractionalBrownianMotion`.

## References

* Xiyue Han, *A Gladyshev theorem for trifractional Brownian motion and $n$-th order fractional
  Brownian motion*, arXiv:2105.02385 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Trifractional Brownian covariance kernel -/

section TrifbmCovariance

/-- The **trifractional Brownian motion covariance kernel** with parameters `H K : ℝ`:
`trifbmCov H K s t = t ^ (2 * H * K) + s ^ (2 * H * K) - (t ^ (2 * H) + s ^ (2 * H)) ^ K`. -/
@[expose] noncomputable def trifbmCov (H K : ℝ) (s t : ℝ≥0) : ℝ :=
  (t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) - ((t : ℝ) ^ (2 * H) + (s : ℝ) ^ (2 * H)) ^ K

/-- Definitional expansion of `trifbmCov`. -/
theorem trifbmCov_def (H K : ℝ) : trifbmCov H K = fun s t : ℝ≥0 ↦ (t : ℝ) ^ (2 * H * K) +
    (s : ℝ) ^ (2 * H * K) - ((t : ℝ) ^ (2 * H) + (s : ℝ) ^ (2 * H)) ^ K := rfl

/-- Pointwise evaluation formula for `trifbmCov`. -/
@[grind =]
theorem trifbmCov_apply (H K : ℝ) (s t : ℝ≥0) : trifbmCov H K s t = (t : ℝ) ^ (2 * H * K) +
    (s : ℝ) ^ (2 * H * K) - ((t : ℝ) ^ (2 * H) + (s : ℝ) ^ (2 * H)) ^ K := rfl

/-- Symmetry of the trifractional Brownian covariance kernel. -/
theorem trifbmCov_symm (H K : ℝ) (s t : ℝ≥0) : trifbmCov H K s t = trifbmCov H K t s := by
  simp only [trifbmCov_apply, add_comm]

/-- Diagonal value of `trifbmCov H K` for `H ≠ 0` and `K ≠ 0`. -/
@[simp]
theorem trifbmCov_self {H K : ℝ} (hH : H ≠ 0) (hK : K ≠ 0) (t : ℝ≥0) :
    trifbmCov H K t t = (2 - (2 : ℝ) ^ K) * (t : ℝ) ^ (2 * H * K) := by
  rw [trifbmCov_apply]; rcases eq_or_ne t 0 with rfl | ht
  · simp [mul_ne_zero two_ne_zero hH, hK]
  · rw [← two_mul ((t : ℝ) ^ (2 * H)), Real.mul_rpow zero_le_two (Real.rpow_nonneg t.coe_nonneg _),
      ← Real.rpow_mul t.coe_nonneg (2 * H) K]; ring

/-- Left boundary value of `trifbmCov H K` for `H ≠ 0` and `K ≠ 0`. -/
@[simp]
theorem trifbmCov_zero_left {H K : ℝ} (hH : H ≠ 0) (hK : K ≠ 0) (t : ℝ≥0) :
    trifbmCov H K 0 t = 0 := by
  rw [trifbmCov_apply, NNReal.coe_zero, Real.zero_rpow (by simp [hH, hK]),
    Real.zero_rpow (by simp [hH]), add_zero, add_zero, ← Real.rpow_mul t.coe_nonneg (2 * H) K,
    sub_self]

/-- Right boundary value of `trifbmCov H K` for `H ≠ 0` and `K ≠ 0`. -/
@[simp]
theorem trifbmCov_zero_right {H K : ℝ} (hH : H ≠ 0) (hK : K ≠ 0) (s : ℝ≥0) :
    trifbmCov H K s 0 = 0 := by rw [trifbmCov_symm, trifbmCov_zero_left hH hK]

/-- Pointwise vanishing of `trifbmCov H 1`. -/
theorem trifbmCov_one_right_apply (H : ℝ) (s t : ℝ≥0) : trifbmCov H 1 s t = 0 := by
  rw [trifbmCov_apply, mul_one, Real.rpow_one, sub_self]

/-- Vanishing of `trifbmCov H 1`. -/
@[simp]
theorem trifbmCov_one_right (H : ℝ) : trifbmCov H 1 = 0 :=
  funext fun s ↦ funext fun t ↦ trifbmCov_one_right_apply H s t

/-- Self-similarity of `trifbmCov H K` for `0 < H`, `0 < K`. -/
theorem trifbmCov_smul {H K : ℝ} (hH : 0 < H) (hK : 0 < K) (a s t : ℝ≥0) :
    trifbmCov H K (a * s) (a * t) = (a : ℝ) ^ (2 * H * K) * trifbmCov H K s t := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul, trifbmCov_zero_left hH.ne' hK.ne', NNReal.coe_zero,
      Real.zero_rpow (by positivity), zero_mul]
  · have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
    simp only [trifbmCov_apply, NNReal.coe_mul, Real.mul_rpow ha_pos.le t.coe_nonneg,
      Real.mul_rpow ha_pos.le s.coe_nonneg, ← mul_add ((a : ℝ) ^ (2 * H))]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha_pos.le]; ring

private lemma rpow_add_le_add_rpow {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK1 : K ≤ 1) :
    (a + b) ^ K ≤ a ^ K + b ^ K := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · rw [show a = 0 by linarith, show b = 0 by linarith, add_zero]
    linarith [Real.rpow_nonneg le_rfl K]
  · have hdiv (x : ℝ) (hx0 : 0 ≤ x) (hxb : x ≤ a + b) : x / (a + b) ≤ x ^ K / (a + b) ^ K :=
      (Real.div_rpow hx0 hab_pos.le K).symm ▸ Real.self_le_rpow_of_le_one
        (div_nonneg hx0 hab_pos.le) (div_le_one_of_le₀ hxb hab_pos.le) hK1
    exact (one_le_div (Real.rpow_pos_of_pos hab_pos K)).mp (by
      linarith [hdiv a ha (by linarith), hdiv b hb (by linarith),
        (add_div a b (a + b)).symm.trans (div_self hab_pos.ne'),
        add_div (a ^ K) (b ^ K) ((a + b) ^ K)])

/-- Nonnegativity of `trifbmCov H K s t` for all `H : ℝ` and `K ≤ 1`. -/
theorem trifbmCov_nonneg (H : ℝ) {K : ℝ} (hK1 : K ≤ 1) (s t : ℝ≥0) : 0 ≤ trifbmCov H K s t := by
  have hsub := rpow_add_le_add_rpow (Real.rpow_nonneg t.coe_nonneg (2 * H))
    (Real.rpow_nonneg s.coe_nonneg (2 * H)) hK1
  rw [trifbmCov_apply, ← Real.rpow_mul t.coe_nonneg (2 * H) K,
    ← Real.rpow_mul s.coe_nonneg (2 * H) K] at *; linarith

/-- Exact algebraic form for the increment variance of `trifbmCov H K`. -/
theorem trifbmCov_increment_var_eq (H K : ℝ) (s t : ℝ≥0) :
    (2 - (2 : ℝ) ^ K) * ((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K)) -
        2 * trifbmCov H K s t = 2 * ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)) ^ K -
      (2 : ℝ) ^ K * (s : ℝ) ^ (2 * H * K) - (2 : ℝ) ^ K * (t : ℝ) ^ (2 * H * K) := by
  rw [trifbmCov_apply, add_comm ((t : ℝ) ^ (2 * H))]; ring

end TrifbmCovariance

/-! ### Laplace representation and positive semidefiniteness -/

section TrifbmPsd

private noncomputable def laplacePowerIntegrand (K x u : ℝ) : ℝ :=
  (1 - Real.exp (-x * u)) * u ^ (-(1 + K))

/-- The **Laplace fractional-power weight**
`∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-(1 + K))` appearing in the integral
representation of `trifbmCov H K`. -/
noncomputable def trifbmLaplaceWeight (K : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-(1 + K))

/-- Definitional expansion of `trifbmLaplaceWeight`. -/
theorem trifbmLaplaceWeight_def (K : ℝ) :
    trifbmLaplaceWeight K = ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-(1 + K)) := by
  unfold trifbmLaplaceWeight; rfl

private lemma laplacePowerWeight_eq (K : ℝ) :
    (∫ u in Ioi (0 : ℝ), laplacePowerIntegrand K 1 u) = trifbmLaplaceWeight K := by
  simp only [trifbmLaplaceWeight_def, laplacePowerIntegrand, neg_one_mul]

private lemma integrableOn_laplacePowerIntegrand {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1)
    {x : ℝ} (hx : 0 ≤ x) : IntegrableOn (laplacePowerIntegrand K x) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable (laplacePowerIntegrand K x) := by unfold laplacePowerIntegrand; fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Ioo (0 : ℝ) 1) ?_ Ioo_ae_eq_Ioc.symm
    refine (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -K) (t := 1) zero_lt_one).mpr
      (by linarith)).const_mul x).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; dsimp only [laplacePowerIntegrand]
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [hu.1]))) (Real.rpow_nonneg hu.1.le _))]
    have hrpow : u ^ (1 : ℝ) * u ^ (-(1 + K)) = u ^ (-K) := by
      rw [← Real.rpow_add hu.1]; congr 1; ring
    rw [Real.rpow_one] at hrpow
    exact (mul_le_mul_of_nonneg_right (show 1 - Real.exp (-x * u) ≤ x * u by
      linarith [Real.add_one_le_exp (-x * u)]) (Real.rpow_nonneg hu.1.le _)).trans_eq
      (by rw [mul_assoc, hrpow])
  · refine (integrableOn_Ioi_rpow_of_lt (a := -(1 + K)) (by linarith) zero_lt_one).mono'
        hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu; dsimp only [laplacePowerIntegrand]
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
      (Real.rpow_nonneg hu0.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) (by linarith [Real.exp_pos (-x * u)])

/-- Positivity of `trifbmLaplaceWeight K` for `0 < K < 1`. -/
theorem trifbmLaplaceWeight_pos {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    0 < trifbmLaplaceWeight K := by
  rw [← laplacePowerWeight_eq]
  have hint := integrableOn_laplacePowerIntegrand hK0 hK1 zero_le_one
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun _ hu ↦ zero_lt_one.trans_le hu.1
  have hconst_pos : 0 < (1 - Real.exp (-1)) * (2 : ℝ) ^ (-(1 + K)) :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (Real.rpow_pos_of_pos two_pos _)
  refine hconst_pos.trans_le (le_trans ?_ (setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ mul_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu]))) (Real.rpow_nonneg hu.le _))
    (.of_forall hsub)))
  rw [show (1 - Real.exp (-1)) * (2 : ℝ) ^ (-(1 + K)) =
      ∫ _ in Icc (1 : ℝ) 2, (1 - Real.exp (-1)) * (2 : ℝ) ^ (-(1 + K)) by simp; ring]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
    measurableSet_Icc fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans_le hu.1
  dsimp only [laplacePowerIntegrand]; rw [neg_one_mul]
  refine mul_le_mul (by linarith [Real.exp_le_exp.mpr (by linarith [hu.1] : -u ≤ -1)]) ?_
    (Real.rpow_nonneg zero_le_two _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  rw [Real.rpow_neg zero_le_two, Real.rpow_neg hu0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hu0 _) (Real.rpow_le_rpow hu0.le hu.2 (by linarith))

private lemma integral_rpow_mul_comp_mul_Ioi {p x : ℝ} (hx : 0 < x) (f : ℝ → ℝ) :
    (∫ u in Ioi (0 : ℝ), u ^ p * f (x * u)) =
      x ^ (-(p + 1)) * ∫ w in Ioi (0 : ℝ), w ^ p * f w := by
  have hc : EqOn (fun u : ℝ ↦ u ^ p * f (x * u))
      (fun u : ℝ ↦ x ^ (-p) * ((x * u) ^ p * f (x * u))) (Ioi (0 : ℝ)) := fun u hu ↦ by
    dsimp only; rw [Real.mul_rpow hx.le hu.le, ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
  have hg := MeasureTheory.integral_comp_mul_left_Ioi (fun w : ℝ ↦ w ^ p * f w) 0 hx
  rw [mul_zero, smul_eq_mul] at hg; rw [setIntegral_congr_fun measurableSet_Ioi hc,
    integral_const_mul, hg, ← mul_assoc, mul_comm (x ^ (-p)) x⁻¹, ← Real.rpow_neg_one x,
    ← Real.rpow_add hx, show -1 + -p = -(p + 1) by ring]

private lemma laplacePowerIntegrand_scaling {K : ℝ} (hK0 : 0 < K) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in Ioi (0 : ℝ), laplacePowerIntegrand K x u) =
      trifbmLaplaceWeight K * x ^ K := by
  rw [← laplacePowerWeight_eq]
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [laplacePowerIntegrand, Real.zero_rpow hK0.ne']
  · rw [show (fun u : ℝ ↦ laplacePowerIntegrand K x u) =
        fun u ↦ u ^ (-(1 + K)) * (1 - Real.exp (-(x * u))) from
        funext fun u ↦ by simp only [laplacePowerIntegrand, neg_mul]; ring,
      show (fun w : ℝ ↦ laplacePowerIntegrand K 1 w) =
        fun w ↦ w ^ (-(1 + K)) * (1 - Real.exp (-w)) from
        funext fun w ↦ by simp only [laplacePowerIntegrand, neg_one_mul]; ring,
      integral_rpow_mul_comp_mul_Ioi hx_pos (fun w ↦ 1 - Real.exp (-w)),
      show -(-(1 + K) + 1) = K by ring, mul_comm]

private lemma sum_mul_integral_eq {α : Type*} (S : Finset α) (w : α → ℝ) {K : ℝ} (φ : α → ℝ → ℝ)
    (hint : ∀ i j, IntegrableOn (fun u : ℝ ↦ φ i u * φ j u * u ^ (-(1 + K))) (Ioi (0 : ℝ))) :
    ∑ i ∈ S, ∑ j ∈ S, w i * w j * ∫ u in Ioi (0 : ℝ), φ i u * φ j u * u ^ (-(1 + K)) =
      ∫ u in Ioi (0 : ℝ), (∑ i ∈ S, w i * φ i u) ^ 2 * u ^ (-(1 + K)) := by
  have hf (i j : α) : IntegrableOn (fun u : ℝ ↦ w i * w j * (φ i u * φ j u * u ^ (-(1 + K))))
      (Ioi (0 : ℝ)) := (hint i j).const_mul _
  rw [show ∑ i ∈ S, ∑ j ∈ S, w i * w j * ∫ u in Ioi (0 : ℝ), φ i u * φ j u * u ^ (-(1 + K)) =
      ∫ u in Ioi (0 : ℝ), ∑ i ∈ S, ∑ j ∈ S, w i * w j * (φ i u * φ j u * u ^ (-(1 + K))) by
    rw [integral_finsetSum S fun i _ ↦ integrable_finsetSum S fun j _ ↦ hf i j]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun j _ ↦ by
      simp only [integral_const_mul]).trans (integral_finsetSum S fun j _ ↦ hf i j).symm]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma laplace_gram_quadForm_nonneg {α : Type*} {I : Finset α} (c : I → ℝ) {K : ℝ}
    (φ : α → ℝ → ℝ) (hint : ∀ i j : I,
      IntegrableOn (fun u : ℝ ↦ φ i.val u * φ j.val u * u ^ (-(1 + K))) (Ioi (0 : ℝ))) :
    0 ≤ ∑ i : I, ∑ j : I,
      c i * c j * ∫ u in Ioi (0 : ℝ), φ i.val u * φ j.val u * u ^ (-(1 + K)) := by
  rw [sum_mul_integral_eq Finset.univ c (fun i : I ↦ φ i.val) hint]
  exact setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg hu.le _)

/-- The **Laplace kernel factor** `φ₀(t, u) = 1 - exp (-u * t ^ (2 * H))` used in the integral
representation of `trifbmCov H K`. -/
noncomputable def trifbmLaplaceFactor (H t u : ℝ) : ℝ := 1 - Real.exp (-u * t ^ (2 * H))

/-- Definitional expansion of `trifbmLaplaceFactor`. -/
theorem trifbmLaplaceFactor_def (H t u : ℝ) :
    trifbmLaplaceFactor H t u = 1 - Real.exp (-u * t ^ (2 * H)) := by
  unfold trifbmLaplaceFactor; rfl

/-- Pointwise evaluation formula for `trifbmLaplaceFactor`. -/
@[grind =]
theorem trifbmLaplaceFactor_apply (H t u : ℝ) :
    trifbmLaplaceFactor H t u = 1 - Real.exp (-u * t ^ (2 * H)) := by
  unfold trifbmLaplaceFactor; rfl

private lemma trifbmPhi_mul_eq {K a b u : ℝ} :
    (1 - Real.exp (-u * a)) * (1 - Real.exp (-u * b)) * u ^ (-(1 + K)) =
      laplacePowerIntegrand K b u + laplacePowerIntegrand K a u -
        laplacePowerIntegrand K (b + a) u := by
  dsimp only [laplacePowerIntegrand]; rw [show Real.exp (-(b + a) * u) = Real.exp (-u * a) *
    Real.exp (-u * b) by rw [← Real.exp_add]; congr 1; ring, show -b * u = -u * b by ring,
    show -a * u = -u * a by ring]; ring

/-- Integrability of the product `u ↦ trifbmLaplaceFactor H s u * trifbmLaplaceFactor H t u *
u ^ (-(1 + K))` on `(0, ∞)` for `0 < K < 1` and `0 ≤ s`, `0 ≤ t`. -/
theorem integrableOn_trifbmLaplaceFactor_mul (H : ℝ) {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : IntegrableOn
      (fun u : ℝ ↦ trifbmLaplaceFactor H s u * trifbmLaplaceFactor H t u * u ^ (-(1 + K)))
      (Ioi (0 : ℝ)) := by
  simp only [trifbmLaplaceFactor_apply]
  simp_rw [trifbmPhi_mul_eq]
  exact ((integrableOn_laplacePowerIntegrand hK0 hK1 (Real.rpow_nonneg ht _)).add
    (integrableOn_laplacePowerIntegrand hK0 hK1 (Real.rpow_nonneg hs _))).sub
    (integrableOn_laplacePowerIntegrand hK0 hK1
      (add_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg hs _)))

/-- Laplace integral representation of `trifbmCov H K s t` for `0 < K < 1`. -/
theorem integral_trifbmLaplaceFactor_mul (H : ℝ) {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1)
    (s t : ℝ≥0) :
    ∫ u in Ioi (0 : ℝ), trifbmLaplaceFactor H (s : ℝ) u * trifbmLaplaceFactor H (t : ℝ) u *
        u ^ (-(1 + K)) =
      trifbmLaplaceWeight K * trifbmCov H K s t := by
  have ht := integrableOn_laplacePowerIntegrand hK0 hK1 (Real.rpow_nonneg t.coe_nonneg (2 * H))
  have hs := integrableOn_laplacePowerIntegrand hK0 hK1 (Real.rpow_nonneg s.coe_nonneg (2 * H))
  have hts := integrableOn_laplacePowerIntegrand hK0 hK1
    (add_nonneg (Real.rpow_nonneg t.coe_nonneg (2 * H)) (Real.rpow_nonneg s.coe_nonneg (2 * H)))
  simp only [trifbmLaplaceFactor_apply]; simp_rw [trifbmPhi_mul_eq]
  have hsub := (integral_sub (ht.add hs) hts).trans (congrArg (· - _) (integral_add ht hs))
  simp only [Pi.add_apply] at hsub
  rw [hsub, laplacePowerIntegrand_scaling hK0 (Real.rpow_nonneg t.coe_nonneg _),
    laplacePowerIntegrand_scaling hK0 (Real.rpow_nonneg s.coe_nonneg _),
    laplacePowerIntegrand_scaling hK0 (add_nonneg (Real.rpow_nonneg t.coe_nonneg _)
      (Real.rpow_nonneg s.coe_nonneg _)), ← Real.rpow_mul t.coe_nonneg (2 * H) K,
    ← Real.rpow_mul s.coe_nonneg (2 * H) K, trifbmCov_apply]; ring

/-- **Positive semidefiniteness of the trifractional Brownian covariance kernel**:
for `H : ℝ` and `0 < K ≤ 1`, `trifbmCov H K` is a covariance kernel on `ℝ≥0`. -/
theorem isCovarianceKernel_trifbmCov (H : ℝ) {K : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1) :
    IsCovarianceKernel (trifbmCov H K) := by
  rcases hK1.eq_or_lt with rfl | hK_lt
  · rw [trifbmCov_one_right]; exact isCovarianceKernel_zero
  · have hcK_pos := trifbmLaplaceWeight_pos hK0 hK_lt; intro I
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ by
      simpa only [Matrix.of_apply, star_trivial] using trifbmCov_symm H K j.val i.val) fun c ↦ ?_
    refine nonneg_of_mul_nonneg_right ((laplace_gram_quadForm_nonneg c
      (fun (s : ℝ≥0) u ↦ trifbmLaplaceFactor H (s : ℝ) u) fun i j ↦
        integrableOn_trifbmLaplaceFactor_mul H hK0 hK_lt i.val.coe_nonneg
          j.val.coe_nonneg).trans_eq ?_) hcK_pos
    simp_rw [integral_trifbmLaplaceFactor_mul H hK0 hK_lt]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Sharpness witness in `K`**: `trifbmCov 1 2` is not a covariance kernel. -/
theorem not_isCovarianceKernel_trifbmCov_two : ¬ IsCovarianceKernel (trifbmCov 1 2) := fun h ↦ by
  have hdiag := h.diag_nonneg (1 : ℝ≥0)
  have hval : trifbmCov 1 2 1 1 = -2 := by rw [trifbmCov_apply, NNReal.coe_one]; norm_num
  linarith

end TrifbmPsd

/-! ### Trifractional Brownian motion predicate and distributional properties -/

section IsTrifractionalBrownianMotionDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued stochastic process `Z : ℝ≥0 → Ω → ℝ` on `(Ω, P)` is a
**trifractional Brownian motion** with parameters `H K : ℝ` if it is a centered Gaussian process
with covariance kernel `trifbmCov H K` and `P`-almost surely continuous sample paths. -/
structure IsTrifractionalBrownianMotion (H K : ℝ) (Z : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- `Z` is a Gaussian stochastic process under `P`. -/
  isGaussianProcess : IsGaussianProcess Z P
  /-- `Z t` has zero expectation under `P` for every `t : ℝ≥0`. -/
  integral_eval : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0
  /-- The covariance of `Z s` and `Z t` under `P` equals `trifbmCov H K s t`. -/
  covariance_eval : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t
  /-- Sample paths `t ↦ Z t ω` are `P`-almost surely continuous on `ℝ≥0`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (Z · ω)

namespace IsTrifractionalBrownianMotion

variable {H K : ℝ} {Z V : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of a trifractional Brownian motion is a probability measure. -/
theorem isProbabilityMeasure (hZ : IsTrifractionalBrownianMotion H K Z P) :
    IsProbabilityMeasure P := hZ.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate `Z t` of a trifractional Brownian motion is `P`-a.e. measurable. -/
theorem aemeasurable (hZ : IsTrifractionalBrownianMotion H K Z P) (t : ℝ≥0) :
    AEMeasurable (Z t) P := hZ.isGaussianProcess.aemeasurable t

/-- Each coordinate `Z t` of a trifractional Brownian motion is integrable under `P`. -/
theorem integrable_eval (hZ : IsTrifractionalBrownianMotion H K Z P) (t : ℝ≥0) :
    Integrable (Z t) P := (hZ.isGaussianProcess.hasGaussianLaw_eval t).integrable

/-- Each coordinate `Z t` of a trifractional Brownian motion belongs to `L²(P)`. -/
theorem memLp_two_eval (hZ : IsTrifractionalBrownianMotion H K Z P) (t : ℝ≥0) :
    MemLp (Z t) 2 P := (hZ.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- Variance of `Z t` for `H ≠ 0`, `K ≠ 0`. -/
theorem variance_eval (hZ : IsTrifractionalBrownianMotion H K Z P) (hH : H ≠ 0) (hK : K ≠ 0)
    (t : ℝ≥0) : Var[Z t; P] = (2 - (2 : ℝ) ^ K) * (t : ℝ) ^ (2 * H * K) := by
  rw [← covariance_self (hZ.aemeasurable t), hZ.covariance_eval t t, trifbmCov_self hH hK]

/-- Marginal Gaussian law of `Z t` for `H ≠ 0`, `K ≠ 0`. -/
theorem hasLaw_eval (hZ : IsTrifractionalBrownianMotion H K Z P)
    (hH : H ≠ 0) (hK : K ≠ 0) (t : ℝ≥0) :
    HasLaw (Z t) (gaussianReal 0 (((2 - (2 : ℝ) ^ K) * (t : ℝ) ^ (2 * H * K)).toNNReal)) P where
  aemeasurable := hZ.aemeasurable t
  map_eq := by
    rw [(hZ.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal, hZ.integral_eval t,
      hZ.variance_eval hH hK t]

/-- For `0 < H` and `0 < K`, a trifractional Brownian motion starts at `0` `P`-almost surely. -/
theorem eval_zero_ae_eq_zero (hZ : IsTrifractionalBrownianMotion H K Z P)
    (hH : 0 < H) (hK : 0 < K) : ∀ᵐ ω ∂P, Z 0 ω = 0 := by
  have hlaw := hZ.hasLaw_eval hH.ne' hK.ne' 0
  rw [NNReal.coe_zero, Real.zero_rpow (by positivity), mul_zero, Real.toNNReal_zero,
    gaussianReal_zero_var] at hlaw; exact hlaw.ae_eq_of_dirac

private lemma integral_sub_eq_zero (hZ : IsTrifractionalBrownianMotion H K Z P) (s t : ℝ≥0) :
    ∫ ω, (Z t - Z s) ω ∂P = 0 := by
  change ∫ ω, (Z t ω - Z s ω) ∂P = 0
  rw [integral_sub (hZ.integrable_eval t) (hZ.integrable_eval s), hZ.integral_eval,
    hZ.integral_eval, sub_self]

private lemma variance_sub_eq (hZ : IsTrifractionalBrownianMotion H K Z P)
    (hH : H ≠ 0) (hK : K ≠ 0) (s t : ℝ≥0) :
    Var[Z t - Z s; P] = (2 - (2 : ℝ) ^ K) * ((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K)) -
      2 * trifbmCov H K s t := by
  have := hZ.isProbabilityMeasure
  rw [variance_sub (hZ.memLp_two_eval t) (hZ.memLp_two_eval s), hZ.variance_eval hH hK t,
    hZ.variance_eval hH hK s, hZ.covariance_eval t s, trifbmCov_symm]; ring

/-- Gaussian law of the increment `Z t - Z s` (`H ≠ 0`, `K ≠ 0`). -/
theorem hasLaw_sub (hZ : IsTrifractionalBrownianMotion H K Z P)
    (hH : H ≠ 0) (hK : K ≠ 0) (s t : ℝ≥0) :
    HasLaw (Z t - Z s) (gaussianReal 0 (((2 - (2 : ℝ) ^ K) *
      ((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K)) - 2 * trifbmCov H K s t).toNNReal)) P := by
  have := hZ.isProbabilityMeasure
  have hg := hZ.isGaussianProcess.hasGaussianLaw_sub (s := t) (t := s)
  exact ⟨hg.aemeasurable, by
    rw [hg.map_eq_gaussianReal, hZ.integral_sub_eq_zero s t, hZ.variance_sub_eq hH hK s t]⟩

/-- Exact increment second moment (`H ≠ 0`, `K ≠ 0`). -/
theorem integral_sub_sq (hZ : IsTrifractionalBrownianMotion H K Z P)
    (hH : H ≠ 0) (hK : K ≠ 0) (s t : ℝ≥0) :
    ∫ ω, (Z t ω - Z s ω) ^ 2 ∂P = (2 - (2 : ℝ) ^ K) *
      ((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K)) - 2 * trifbmCov H K s t := by
  have := hZ.isProbabilityMeasure
  have hv := variance_eq_sub (hZ.isGaussianProcess.hasGaussianLaw_sub (s := t) (t := s)).memLp_two
  rw [hZ.variance_sub_eq hH hK s t, hZ.integral_sub_eq_zero s t, zero_pow two_ne_zero, sub_zero]
    at hv
  simpa [Pi.pow_apply, Pi.sub_apply] using hv.symm

private lemma covariance_eq_of_ae_eq {P : Measure Ω} {f₁ f₂ g₁ g₂ : Ω → ℝ}
    (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) : cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  exact integral_congr_ae (hf.mp (hg.mono fun _ hωg hωf ↦ by dsimp; rw [hωf, hωg]))

/-- Any `P`-almost-surely continuous modification of a trifractional Brownian motion is again a
trifractional Brownian motion with the same parameters `(H, K)`. -/
theorem congr (hZ : IsTrifractionalBrownianMotion H K Z P) (hZV : IsModification P Z V)
    (hV_cont : ∀ᵐ ω ∂P, Continuous (V · ω)) : IsTrifractionalBrownianMotion H K V P where
  isGaussianProcess := hZ.isGaussianProcess.congr hZV
  integral_eval t := by rw [← integral_congr_ae (hZV t), hZ.integral_eval t]
  covariance_eval s t := by rw [← covariance_eq_of_ae_eq (hZV s) (hZV t), hZ.covariance_eval s t]
  ae_continuous := hV_cont

end IsTrifractionalBrownianMotion

/-- **Non-tautology witness on `ℝ≥0 → ℝ`**: for `0 < H` and `0 < K < 1`, the identically zero
process is not a trifractional Brownian motion. -/
theorem not_isTrifractionalBrownianMotion_zero {H K : ℝ} (hH : 0 < H) (hK0 : 0 < K)
    (hK1 : K < 1) (P : Measure (ℝ≥0 → ℝ)) :
    ¬ IsTrifractionalBrownianMotion H K (fun _ _ ↦ (0 : ℝ)) P := fun hZ ↦ by
  have hvar := hZ.variance_eval hH.ne' hK0.ne' 1
  change Var[(0 : (ℝ≥0 → ℝ) → ℝ); P] = (2 - (2 : ℝ) ^ K) * ((1 : ℝ≥0) : ℝ) ^ (2 * H * K) at hvar
  rw [variance_zero, NNReal.coe_one, Real.one_rpow, mul_one] at hvar
  linarith [show (2 : ℝ) ^ K < 2 by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hK1]

end IsTrifractionalBrownianMotionDef

/-! ### Shared Laplace-exponential integrability and Gaussian moment helpers -/

section SharedHelpers

private lemma integrableOn_rpow_mul_exp_neg_Ioi {p c : ℝ} (hp : -1 < p) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-c * u)) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable (fun u : ℝ ↦ u ^ p * Real.exp (-c * u)) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Ioo (0 : ℝ) 1) ?_ Ioo_ae_eq_Ioc.symm
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := p) (t := 1) zero_lt_one).mpr
      hp).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
  · obtain ⟨N, hN⟩ := exists_nat_ge (p + 2)
    refine ((integrableOn_Ioi_rpow_of_lt (a := p - N) (by linarith) zero_lt_one).const_mul
      ((N.factorial : ℝ) / c ^ N)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; have hu0 := zero_lt_one.trans hu
    have hexp : Real.exp (-c * u) ≤ (N.factorial : ℝ) / c ^ N * u ^ (-(N : ℝ)) :=
      (show Real.exp (-c * u) ≤ (N.factorial : ℝ) / (c * u) ^ N by
        rw [show -c * u = -(c * u) by ring, Real.exp_neg, ← one_div,
          div_le_div_iff₀ (Real.exp_pos _) (pow_pos (mul_pos hc hu0) N)]
        linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < N.factorial)).mp
          (Real.pow_div_factorial_le_exp (c * u) (mul_nonneg hc.le hu0.le) N)]).trans_eq
        (by rw [mul_pow, Real.rpow_neg hu0.le, Real.rpow_natCast]; ring)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu0.le _)).trans_eq (by
      rw [← mul_assoc, mul_comm (u ^ p), mul_assoc, ← Real.rpow_add hu0, sub_eq_add_neg])

private lemma rpow_nat_mul_rpow {u : ℝ} (hu : 0 < u) (k : ℕ) {r : ℝ} (s : ℝ)
    (h : (k : ℝ) + r = s := by push_cast; ring) : u ^ k * u ^ r = u ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hu, h]

private lemma mvt_abs_sub_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbd : ∀ x ∈ Ioo a b, |f' x| ≤ C) : |f b - f a| ≤ C * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hd
    have hpos : 0 < b - a := sub_pos.mpr hlt
    rw [← div_mul_cancel₀ (f b - f a) hpos.ne', ← hslope, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hbd ξ hξ) hpos.le

private lemma gaussian_integral_abs_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : HasGaussianLaw f P) (hmean : ∫ ω, f ω ∂P = 0)
    {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B) (hvar : Var[f; P] ≤ B) :
    ∫ ω, |f ω| ^ p ∂P ≤ stdGaussianAbsMoment p * B ^ (p / 2) := by
  have := hf.isProbabilityMeasure; set v : ℝ≥0 := Var[f; P].toNNReal
  have hv_le : (v : ℝ) ≤ B := by rwa [Real.coe_toNNReal _ (variance_nonneg f P)]
  rw [show (fun ω ↦ |f ω| ^ p) = (fun z : ℝ ↦ |z| ^ p) ∘ f from rfl,
    (⟨hf.aemeasurable, by rw [hf.map_eq_gaussianReal, hmean]⟩ :
      HasLaw f (gaussianReal 0 v) P).integral_comp (by fun_prop)]
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne']
    exact mul_nonneg (stdGaussianAbsMoment_nonneg p) (Real.rpow_nonneg hB _)
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1; · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop),
      show (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) = fun x : ℝ ↦ (v : ℝ) ^ (p / 2) * |x| ^ p from
        funext fun x ↦ by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg x), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (NNReal.coe_nonneg v), show (1 / 2 : ℝ) * p = p / 2 by ring],
      integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm ((v : ℝ) ^ (p / 2))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (NNReal.coe_nonneg v) hv_le
      (by positivity)) (stdGaussianAbsMoment_nonneg p)

/-- **Gaussian Kolmogorov–Chentsov criterion**: if `X : T → Ω → ℝ` is a measurable centered
Gaussian process on a pseudometric space `T` with `Var[X t - X s; P] ≤ C * dist s t ^ q`
(`q > 0`, `C ≥ 0`), then for every `p > 0`, `X` is an a.e. Kolmogorov process with parameters
`(p, p * (q / 2))` and constant `(stdGaussianAbsMoment p * C ^ (p / 2)).toNNReal`. -/
theorem isAEKolmogorovProcess_of_gaussian_var_le {T Ω : Type*}
    [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX_gp : IsGaussianProcess X P) (hX_meas : ∀ t, Measurable (X t))
    (hmean : ∀ t, ∫ ω, X t ω ∂P = 0) {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (hvar : ∀ s t : T, Var[X t - X s; P] ≤ C * dist s t ^ q) :
    IsAEKolmogorovProcess X P p (p * (q / 2)) (stdGaussianAbsMoment p * C ^ (p / 2)).toNNReal := by
  have := hX_gp.isProbabilityMeasure
  refine ⟨X, IsKolmogorovProcess.mk_of_secondCountableTopology hX_meas (fun s t ↦ ?_) hp
    (mul_pos hp (half_pos hq)), fun _ ↦ EventuallyEq.rfl⟩
  have hgauss := hX_gp.hasGaussianLaw_sub (s := t) (t := s)
  have hmean_sub : ∫ ω, (X t - X s) ω ∂P = 0 := (integral_sub
    (hX_gp.hasGaussianLaw_eval t).integrable (hX_gp.hasGaussianLaw_eval s).integrable).trans
    (by simp [hmean])
  have hv_law : HasLaw (X t - X s) (gaussianReal 0 Var[X t - X s; P].toNNReal) P :=
    ⟨hgauss.aemeasurable, by rw [hgauss.map_eq_gaussianReal, hmean_sub]⟩
  have hint_X' : Integrable (fun ω : Ω ↦ |X t ω - X s ω| ^ p) P :=
    (integrable_map_measure (by fun_prop : Measurable fun z : ℝ ↦ |z| ^ p).aestronglyMeasurable
      hv_law.aemeasurable).mp (hv_law.map_eq ▸ integrable_abs_rpow_gaussianReal _ hp.le)
  refine (le_of_eq (by
    change ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P = ENNReal.ofReal (∫ ω, |X t ω - X s ω| ^ p ∂P)
    rw [ofReal_integral_eq_lintegral_ofReal hint_X' (.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun ω ↦ by rw [edist_dist, Real.dist_eq, abs_sub_comm,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le])).trans ((ENNReal.ofReal_le_ofReal
      ((gaussian_integral_abs_rpow_le hgauss hmean_sub hp (mul_nonneg hC
        (Real.rpow_nonneg dist_nonneg q)) (hvar s t)).trans_eq (by
          rw [Real.mul_rpow hC (Real.rpow_nonneg dist_nonneg _), ← Real.rpow_mul dist_nonneg,
            ← mul_assoc, show q * (p / 2) = p * (q / 2) by ring]))).trans_eq (by
      rw [ENNReal.ofReal_mul (mul_nonneg (stdGaussianAbsMoment_nonneg p) (Real.rpow_nonneg hC _)),
        ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]; rfl))

private lemma exp_neg_mul_sq (c u : ℝ) : Real.exp (-c * u) ^ 2 = Real.exp (-2 * c * u) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

end SharedHelpers

/-! ### Kolmogorov–Chentsov realization (`0 < H ≤ 1`, `0 < K < 1`) -/

section CanonicalTrifbmExistence

private lemma rpow_nonpos_mul_rpow_le {s d a b : ℝ} (hd : 0 < d) (hds : d ≤ s) (ha : a ≤ 0) :
    s ^ a * d ^ b ≤ d ^ (a + b) :=
  (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd hds ha)
    (Real.rpow_nonneg hd.le _)).trans_eq (Real.rpow_add hd a b).symm

private lemma trifbmPhi_sub_sq_integral (H : ℝ) {K : ℝ} (hH0 : H ≠ 0) (hK0 : 0 < K) (hK1 : K < 1)
    (s t : ℝ≥0) :
    IntegrableOn
        (fun u : ℝ ↦
          (trifbmLaplaceFactor H (t : ℝ) u - trifbmLaplaceFactor H (s : ℝ) u) ^ 2 *
            u ^ (-(1 + K))) (Ioi (0 : ℝ)) ∧
      trifbmLaplaceWeight K *
        ((2 - (2 : ℝ) ^ K) * ((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K)) -
          2 * trifbmCov H K s t) =
        ∫ u in Ioi (0 : ℝ),
          (trifbmLaplaceFactor H (t : ℝ) u - trifbmLaplaceFactor H (s : ℝ) u) ^ 2 *
            u ^ (-(1 + K)) := by
  have hi (a b : ℝ≥0) := integrableOn_trifbmLaplaceFactor_mul H hK0 hK1 a.coe_nonneg b.coe_nonneg
  have him := integral_trifbmLaplaceFactor_mul H hK0 hK1
  have heq :
      (fun u : ℝ ↦
        (trifbmLaplaceFactor H (t : ℝ) u - trifbmLaplaceFactor H (s : ℝ) u) ^ 2 *
          u ^ (-(1 + K))) =
      (fun u ↦ trifbmLaplaceFactor H (t : ℝ) u * trifbmLaplaceFactor H (t : ℝ) u *
          u ^ (-(1 + K))) +
        (fun u ↦ trifbmLaplaceFactor H (s : ℝ) u * trifbmLaplaceFactor H (s : ℝ) u *
          u ^ (-(1 + K))) -
        (fun u ↦ 2 * (trifbmLaplaceFactor H (s : ℝ) u * trifbmLaplaceFactor H (t : ℝ) u *
          u ^ (-(1 + K)))) := by
    ext u; dsimp; ring
  refine ⟨heq ▸ ((hi t t).add (hi s s)).sub ((hi s t).const_mul 2), ?_⟩
  have hsub := ((congrArg (fun f ↦ ∫ u in Ioi (0 : ℝ), f u) heq).trans
    (integral_sub ((hi t t).add (hi s s)) ((hi s t).const_mul 2))).trans
    (by simp only [Pi.add_apply]; rw [integral_add (hi t t) (hi s s), integral_const_mul])
  rw [hsub, him t t, him s s, him s t, trifbmCov_self hH0 hK0.ne' t,
    trifbmCov_self hH0 hK0.ne' s]; ring

private lemma trifbm_increment_var_le_of_le {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K < 1) :
    ∃ C > 0, ∀ s t : ℝ≥0, (s : ℝ) ≤ (t : ℝ) →
      (2 - (2 : ℝ) ^ K) * ((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K)) -
          2 * trifbmCov H K s t ≤ C * ((t : ℝ) - (s : ℝ)) ^ (2 * H * K) := by
  set cK : ℝ := trifbmLaplaceWeight K
  have hcK_pos := trifbmLaplaceWeight_pos hK0 hK1
  set AK : ℝ := ∫ u in Ioi (0 : ℝ), u ^ (1 - K) * Real.exp (-2 * u)
  have hAK_nn : 0 ≤ AK := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  have h2K_pos : 0 < 2 - (2 : ℝ) ^ K := sub_pos.mpr
    (by simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hK1)
  let C1 := (2 - (2 : ℝ) ^ K) * ((2 : ℝ) ^ (2 * H * K) + 1); let C2 := AK / cK
  let C3 := C2 * (2 * H * (2 : ℝ) ^ (2 * H - 1)) ^ 2; let C := max C1 (max C2 C3)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left C1 _), fun s t hst ↦ ?_⟩
  rcases hst.eq_or_lt with heq | hs_lt_t
  · obtain rfl := NNReal.coe_inj.mp heq
    rw [trifbmCov_self hH0.ne' hK0.ne', sub_self, Real.zero_rpow (by positivity), mul_zero]
    linarith
  · by_cases h2s : 2 * (s : ℝ) < (t : ℝ)
    · have ht_le : (t : ℝ) ^ (2 * H * K) ≤ (2 : ℝ) ^ (2 * H * K) * ((t : ℝ) - (s : ℝ)) ^
          (2 * H * K) := (Real.mul_rpow zero_le_two (by linarith : 0 ≤ (t : ℝ) - s)) ▸
        Real.rpow_le_rpow t.coe_nonneg (by linarith) (by positivity)
      have hs_le : (s : ℝ) ^ (2 * H * K) ≤ ((t : ℝ) - (s : ℝ)) ^ (2 * H * K) :=
        Real.rpow_le_rpow s.coe_nonneg (by linarith : (s : ℝ) ≤ (t : ℝ) - s) (by positivity)
      exact (le_trans (by linarith [trifbmCov_nonneg H hK1.le s t]) ((mul_le_mul_of_nonneg_left
        (add_le_add ht_le hs_le) h2K_pos.le).trans_eq (by dsimp only [C1]; ring))).trans
        (mul_le_mul_of_nonneg_right (le_max_left C1 _) (Real.rpow_nonneg (by linarith) _))
    · have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
      set x : ℝ := (s : ℝ) ^ (2 * H); have hx_pos : 0 < x := Real.rpow_pos_of_pos hs_pos _
      have hst_2H : x ≤ (t : ℝ) ^ (2 * H) := Real.rpow_le_rpow hs_pos.le hst (by positivity)
      obtain ⟨hint_sq, hvar_laplace⟩ := trifbmPhi_sub_sq_integral H hH0.ne' hK0 hK1 s t
      have hdiff_exp_le : IntegrableOn (fun u : ℝ ↦ ((t : ℝ) ^ (2 * H) - x) ^ 2 *
          (u ^ (1 - K) * Real.exp (-2 * (x * u)))) (Ioi (0 : ℝ)) := by
        rw [show (fun u : ℝ ↦ ((t : ℝ) ^ (2 * H) - x) ^ 2 *
            (u ^ (1 - K) * Real.exp (-2 * (x * u)))) = fun u ↦ ((t : ℝ) ^ (2 * H) - x) ^ 2 *
            (u ^ (1 - K) * Real.exp (-(2 * x) * u)) from funext fun u ↦ by ring_nf]
        exact (integrableOn_rpow_mul_exp_neg_Ioi (p := 1 - K) (c := 2 * x) (by linarith)
          (mul_pos two_pos hx_pos)).const_mul _
      have hvar_le_AK : (2 - (2 : ℝ) ^ K) * ((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K)) -
          2 * trifbmCov H K s t ≤
          C2 * ((s : ℝ) ^ (2 * H * (K - 2)) * ((t : ℝ) ^ (2 * H) - x) ^ 2) :=
        le_of_mul_le_mul_left (by
          rw [show cK * _ = trifbmLaplaceWeight K * _ by rfl, hvar_laplace]
          refine (setIntegral_mono_on hint_sq hdiff_exp_le measurableSet_Ioi fun u hu ↦ ?_).trans_eq
            ?_
          · set d : ℝ := u * ((t : ℝ) ^ (2 * H) - x)
            have hd0 : 0 ≤ d := mul_nonneg hu.le (sub_nonneg.mpr hst_2H)
            have hle : 1 - Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
            rw [show trifbmLaplaceFactor H (t : ℝ) u - trifbmLaplaceFactor H (s : ℝ) u =
              Real.exp (-x * u) * (1 - Real.exp (-d)) by
              simp only [trifbmLaplaceFactor_apply]
              rw [show -u * (t : ℝ) ^ (2 * H) = -x * u + -d by dsimp only [d, x]; ring,
                Real.exp_add, show -u * (s : ℝ) ^ (2 * H) = -x * u by dsimp only [x]; ring]
              ring]
            refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
              (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))))
              (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le) 2)
              (Real.rpow_nonneg hu.le _)).trans_eq ?_
            rw [show (Real.exp (-x * u) * d) ^ 2 * u ^ (-(1 + K)) = ((t : ℝ) ^ (2 * H) - x) ^ 2 *
                (u ^ 2 * u ^ (-(1 + K)) * Real.exp (-x * u) ^ 2) by dsimp only [d]; ring,
              rpow_nat_mul_rpow hu 2 (1 - K), exp_neg_mul_sq,
              show -2 * x * u = -2 * (x * u) by ring]
          · rw [integral_const_mul,
              integral_rpow_mul_comp_mul_Ioi hx_pos (fun w ↦ Real.exp (-2 * w)),
              ← Real.rpow_mul hs_pos.le (2 * H), show -((1 - K) + 1) = K - 2 by ring]
            dsimp only [C2, AK, cK]; simp_rw [neg_mul]; field_simp [hcK_pos.ne']) hcK_pos
      have hdiff_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hs_lt_t
      have hdiff_le_s : (t : ℝ) - (s : ℝ) ≤ (s : ℝ) := by linarith
      have hC2_nn : 0 ≤ C2 := div_nonneg hAK_nn hcK_pos.le
      refine hvar_le_AK.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C1 _)
        (Real.rpow_nonneg hdiff_pos.le _)))
      rcases le_or_gt H (1 / 2) with hH_half | hH_gt
      · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (sub_nonneg.mpr hst_2H) (sub_le_iff_le_add.mpr (by
            simpa [sub_add_cancel] using rpow_add_le_add_rpow (K := 2 * H) hdiff_pos.le
              hs_pos.le (by linarith))) 2).trans_eq (by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hdiff_pos.le]; congr 1; ring))
          (Real.rpow_nonneg hs_pos.le _)) hC2_nn).trans ((mul_le_mul_of_nonneg_left
          ((rpow_nonpos_mul_rpow_le (a := 2 * H * (K - 2)) (b := 4 * H) hdiff_pos hdiff_le_s
            (by nlinarith)).trans_eq (by congr 1; ring)) hC2_nn).trans
          (mul_le_mul_of_nonneg_right (le_max_left C2 C3) (Real.rpow_nonneg hdiff_pos.le _)))
      · have hmvt := mvt_abs_sub_le (f := fun r : ℝ ↦ r ^ (2 * H))
          (f' := fun r : ℝ ↦ 2 * H * r ^ (2 * H - 1))
          (C := 2 * H * (2 : ℝ) ^ (2 * H - 1) * (s : ℝ) ^ (2 * H - 1)) hst
          (fun r hr ↦ (Real.continuousAt_rpow_const r (2 * H)
            (Or.inl (hs_pos.trans_le hr.1).ne')).continuousWithinAt)
          (fun r hr ↦ Real.hasDerivAt_rpow_const (Or.inl (hs_pos.trans hr.1).ne')) fun ξ hξ ↦ by
            have hξ_p : ξ ^ (2 * H - 1) ≤ (2 : ℝ) ^ (2 * H - 1) * (s : ℝ) ^ (2 * H - 1) :=
              (Real.mul_rpow zero_le_two hs_pos.le) ▸ Real.rpow_le_rpow (hs_pos.trans hξ.1).le
                (hξ.2.le.trans (not_lt.mp h2s)) (by linarith)
            rw [abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (hs_pos.trans hξ.1) _))]
            nlinarith [hξ_p]
        rw [abs_of_nonneg (sub_nonneg.mpr hst_2H)] at hmvt
        have hsq : ((t : ℝ) ^ (2 * H) - x) ^ 2 ≤ (2 * H * (2 : ℝ) ^ (2 * H - 1)) ^ 2 *
            (s : ℝ) ^ (4 * H - 2) * ((t : ℝ) - s) ^ (2 : ℝ) :=
          (pow_le_pow_left₀ (sub_nonneg.mpr hst_2H) hmvt 2).trans_eq (by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ (2 * H - 1)) 2,
              ← Real.rpow_mul hs_pos.le, show (2 * H - 1) * (2 : ℕ) = 4 * H - 2 by ring,
              Real.rpow_two])
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
          (Real.rpow_nonneg hs_pos.le _)) hC2_nn).trans ((le_of_eq (by
          rw [Real.rpow_add hs_pos]; dsimp only [C3]; ring)).trans ((mul_le_mul_of_nonneg_left
          ((rpow_nonpos_mul_rpow_le (a := 2 * H * (K - 2) + (4 * H - 2)) (b := (2 : ℝ)) hdiff_pos
            hdiff_le_s (by nlinarith)).trans_eq (by congr 1; ring)) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (le_max_right C2 C3) (Real.rpow_nonneg hdiff_pos.le _))))

private lemma trifbm_increment_var_le {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K < 1) :
    ∃ C > 0, ∀ s t : ℝ≥0, (2 - (2 : ℝ) ^ K) * ((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K)) -
        2 * trifbmCov H K s t ≤ C * |(t : ℝ) - (s : ℝ)| ^ (2 * H * K) := by
  obtain ⟨C, hC, hbound⟩ := trifbm_increment_var_le_of_le hH0 hH1 hK0 hK1
  refine ⟨C, hC, fun s t ↦ ?_⟩; rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hbound s t hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts), add_comm ((t : ℝ) ^ (2 * H * K)),
      trifbmCov_symm]; exact hbound t s hts

/-- **Existence of everywhere-continuous locally Hölder trifractional Brownian motion**:
for `0 < H ≤ 1` and `0 < K < 1`, there exist a probability measure `P` on `ℝ≥0 → ℝ` and a
trifractional Brownian motion `Z` under `P` with everywhere-continuous sample paths that are
`γ`-Hölder on `Set.Icc 0 T` (hence locally `γ`-Hölder on `ℝ≥0`) for all `0 < γ < H * K`. -/
theorem exists_continuous_isTrifractionalBrownianMotion {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K < 1) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsTrifractionalBrownianMotion H K Z P ∧ (∀ ω, Continuous (Z · ω)) ∧
      (∀ (ω : ℝ≥0 → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H * K →
        ∀ T : ℝ≥0, MemHolderOn γ (Z · ω) (Icc 0 T)) ∧
      (∀ (ω : ℝ≥0 → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H * K →
        MemHolderLocally γ (Z · ω)) := by
  classical
  set hK_cov := isCovarianceKernel_trifbmCov H hK0 hK1.le
  set P : Measure (ℝ≥0 → ℝ) := gaussianProcessLaw 0 (trifbmCov H K) hK_cov
  let coord : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
  have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (trifbmCov H K) hK_cov
  obtain ⟨C, hC_pos, hvar_le⟩ := trifbm_increment_var_le hH0 hH1 hK0 hK1
  have hvar_eq (s t : ℝ≥0) : Var[coord t - coord s; P] ≤ C * dist s t ^ (2 * H * K) := by
    rw [variance_sub (hgp.hasGaussianLaw_eval t).memLp_two (hgp.hasGaussianLaw_eval s).memLp_two,
      variance_eval_gaussianProcessLaw, variance_eval_gaussianProcessLaw,
      covariance_eval_gaussianProcessLaw, trifbmCov_self hH0.ne' hK0.ne' t,
      trifbmCov_self hH0.ne' hK0.ne' s, trifbmCov_symm, NNReal.dist_eq, abs_sub_comm]
    exact (le_of_eq (by ring)).trans (hvar_le s t)
  have hHK_pos : 0 < H * K := mul_pos hH0 hK0
  have hseq (m : ℕ) : ∃ Zm : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      IsModification P coord Zm ∧ (∀ ω, Continuous (Zm · ω)) ∧
      (∀ (ω : ℝ≥0 → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H * K - (H * K) / ((m : ℝ) + 2) →
        ∀ T : ℝ≥0, MemHolderOn γ (Zm · ω) (Icc 0 T)) := by
    have hexp : ((m : ℝ) + 2) / (H * K) * (2 * H * K / 2) = (m : ℝ) + 2 := by
      field_simp [hHK_pos.ne']
    obtain ⟨Zm, hZm_mod, hZm_cont, hZm_hold, _, _⟩ :=
      (isAEKolmogorovProcess_of_gaussian_var_le hgp (fun t ↦ measurable_pi_apply t)
        (fun t ↦ by rw [integral_eval_gaussianProcessLaw]; rfl) (p := ((m : ℝ) + 2) / (H * K))
        (q := 2 * H * K) (by positivity) (by positivity) hC_pos.le
        hvar_eq).exists_locallyHolder_modification_nnreal (by rw [hexp]; linarith)
    refine ⟨Zm, hZm_mod, hZm_cont, fun ω γ hγ₀ hγ T ↦ hZm_hold ω γ hγ₀ ?_ T⟩
    rwa [show (((m : ℝ) + 2) / (H * K) * (2 * H * K / 2) - 1) / (((m : ℝ) + 2) / (H * K)) =
        H * K - (H * K) / ((m : ℝ) + 2) by
      rw [hexp]; field_simp [hHK_pos.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']]
  choose Zm hZm_mod hZm_cont hZm_hold using hseq
  let Good (ω : ℝ≥0 → ℝ) : Prop := ∀ m : ℕ, ∀ t : ℝ≥0, Zm 0 t ω = Zm m t ω
  have hind_all : ∀ᵐ ω ∂P, Good ω := ae_all_iff.mpr fun m ↦ ((hZm_mod 0).symm.trans
    (hZm_mod m)).indistinguishable_of_continuous (.of_forall (hZm_cont 0)) (.of_forall (hZm_cont m))
  let Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ if Good ω then Zm 0 t ω else 0
  have hZ_mod : IsModification P coord Z := isModification_iff.mpr fun t ↦ (hZm_mod 0 t).mp
    (hind_all.mono fun ω hgood hω0 ↦ by simpa only [Z, ite_eq_left hgood] using hω0)
  have hZ_cont (ω : ℝ≥0 → ℝ) : Continuous (Z · ω) := by
    by_cases hgood : Good ω; · simpa only [Z, ite_eq_left hgood] using hZm_cont 0 ω
    · simpa only [Z, ite_eq_right hgood] using continuous_const
  have hZ_hold (ω : ℝ≥0 → ℝ) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < H * K) (T : ℝ≥0) :
      MemHolderOn γ (Z · ω) (Icc 0 T) := by
    by_cases hgood : Good ω
    · obtain ⟨m, hm⟩ := exists_nat_gt ((H * K) / (H * K - (γ : ℝ)))
      rw [show (Z · ω) = (Zm m · ω) by ext t; simp only [Z, ite_eq_left hgood]; exact hgood m t]
      have hm' : (H * K) / ((m : ℝ) + 2) < H * K - (γ : ℝ) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)).mpr
          (by nlinarith [(div_lt_iff₀ (sub_pos.mpr hγ)).mp hm])
      exact hZm_hold m ω γ hγ₀ (by linarith) T
    · rw [show (Z · ω) = fun _ ↦ 0 by ext; simp [Z, ite_eq_right hgood]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith (Icc 0 T)⟩
  exact ⟨P, inferInstance, Z,
    { isGaussianProcess := hgp.congr hZ_mod
      integral_eval := fun t ↦ by rw [← integral_congr_ae (hZ_mod t),
        integral_eval_gaussianProcessLaw 0 (trifbmCov H K) hK_cov t]; rfl
      covariance_eval := fun s t ↦ by rw [← IsTrifractionalBrownianMotion.covariance_eq_of_ae_eq
        (hZ_mod s) (hZ_mod t), covariance_eval_gaussianProcessLaw 0 (trifbmCov H K) hK_cov s t]
      ae_continuous := .of_forall hZ_cont },
    hZ_cont, hZ_hold, fun ω γ hγ₀ hγ ↦ memHolderLocally_nnreal_iff.mpr (hZ_hold ω γ hγ₀ hγ)⟩

end CanonicalTrifbmExistence

end ProbabilityTheory
