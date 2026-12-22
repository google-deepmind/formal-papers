module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.MultivariateBernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multivariate Polynomial and `C²` Itô Formulas for Multi-Brownian Itô Processes

This module proves the full finite-dimensional multivariate $C^2$ Itô formula for multi-Brownian
Itô processes on `MultiWienerSpace κ` (`[Fintype κ]`, `[Fintype ι] [DecidableEq ι]`):

1. **Multivariate polynomial Itô formula**
   (`ProbabilityTheory.IsBoundedMultiItoProcess.comp_mvPolynomial`): proved by `MvPolynomial`
   induction from constants, addition, and the multi-Brownian Itô product rule
   `IsBoundedMultiItoProcess.mul`.
2. **Global $C^2$ multivariate Itô formula and expectation corollaries**
   (`ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff_pi`,
   `ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff_pi_ae_eq`,
   `ProbabilityTheory.IsBoundedMultiItoProcess.integral_comp_contDiff_pi_eq`): $L^1$ / Itô-isometry
   passage to the limit from `comp_mvPolynomial` via `exists_mvPolynomial_approx_contDiff_two`
   (`PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.MultivariateBernstein`).
3. **Domain-authentic nonlinear bivariate witnesses on `MultiWienerSpace (Fin 2)`**
   (`ProbabilityTheory.isBoundedMultiItoProcess_sin_multiWienerCoord`,
   `ProbabilityTheory.isBoundedMultiItoProcess_cos_multiWienerCoord`,
   `ProbabilityTheory.exists_isBoundedMultiItoProcess_bivariate_comp`,
   `ProbabilityTheory.exists_not_isBoundedMultiItoProcess_bivariate_no_hessian`,
   `ProbabilityTheory.exists_not_isBoundedMultiItoProcess_bivariate_no_mixed`): concrete
   non-degenerate bivariate applications and sharpness witnesses showing that neither the full
   second-order Itô correction nor its off-diagonal mixed partial terms can be dropped.

## Main declarations

* `ProbabilityTheory.IsBoundedMultiItoProcess.comp_mvPolynomial`.
* `ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff_pi`,
  `ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff_pi_ae_eq`,
  `ProbabilityTheory.IsBoundedMultiItoProcess.integral_comp_contDiff_pi_eq`.
* `ProbabilityTheory.isBoundedMultiItoProcess_sin_multiWienerCoord`,
  `ProbabilityTheory.isBoundedMultiItoProcess_cos_multiWienerCoord`,
  `ProbabilityTheory.exists_isBoundedMultiItoProcess_bivariate_comp`,
  `ProbabilityTheory.exists_not_isBoundedMultiItoProcess_bivariate_no_hessian`,
  `ProbabilityTheory.exists_not_isBoundedMultiItoProcess_bivariate_no_mixed`.

## References

* Gabriel Stoltz, *Error estimates and variance reduction for nonequilibrium stochastic
  dynamics*, arXiv:2211.10717 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open PaperLib.ProbabilityTheory (isBoundedMultiItoProcess_congr_drift_diff)
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multivariate polynomial Itô formula (`comp_mvPolynomial`) -/

section MultivariatePolyIto

private lemma mvPoly_mul_X_sum_pderiv1 {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (m : ι) (v w : ι → ℝ) :
    ∑ i : ι, MvPolynomial.eval v (MvPolynomial.pderiv i (p * MvPolynomial.X m)) * w i =
      v m * (∑ i : ι, MvPolynomial.eval v (MvPolynomial.pderiv i p) * w i) +
        MvPolynomial.eval v p * w m := by
  classical
  have hp1 (i : ι) : MvPolynomial.eval v (MvPolynomial.pderiv i (p * MvPolynomial.X m)) =
      MvPolynomial.eval v (MvPolynomial.pderiv i p) * v m +
        MvPolynomial.eval v p * (if m = i then 1 else 0) := by
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
      MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    by_cases hmi : m = i <;> simp [hmi]
  simp only [hp1, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  exact congrArg (· + MvPolynomial.eval v p * w m) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma mvPoly_mul_X_sum_pderiv2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : MvPolynomial ι ℝ) (m : ι) (v : ι → ℝ) (σv : ι → κ → ℝ) :
    ∑ i : ι, ∑ j : ι, MvPolynomial.eval v
        (MvPolynomial.pderiv i (MvPolynomial.pderiv j (p * MvPolynomial.X m))) *
          ∑ k : κ, σv i k * σv j k =
      v m * (∑ i : ι, ∑ j : ι,
          MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) *
            ∑ k : κ, σv i k * σv j k) +
        2 * ∑ k : κ,
          (∑ i : ι, MvPolynomial.eval v (MvPolynomial.pderiv i p) * σv i k) * σv m k := by
  classical
  have hp2 (i j : ι) : MvPolynomial.eval v
      (MvPolynomial.pderiv i (MvPolynomial.pderiv j (p * MvPolynomial.X m))) =
      MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) * v m +
        MvPolynomial.eval v (MvPolynomial.pderiv j p) * (if m = i then 1 else 0) +
        MvPolynomial.eval v (MvPolynomial.pderiv i p) * (if m = j then 1 else 0) := by
    simp only [MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_X, Pi.single_apply,
      MvPolynomial.eval_mul, MvPolynomial.eval_X]
    by_cases hmi : m = i <;> by_cases hmj : m = j
    · subst hmi hmj; simp
    · subst hmi; simp [hmj]
    · subst hmj; simp [hmi]
    · simp [hmi, hmj]
  have hdiag : ∑ i : ι, ∑ j : ι, (MvPolynomial.eval v
        (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) * v m) * ∑ k : κ, σv i k * σv j k =
      v m * ∑ i : ι, ∑ j : ι, MvPolynomial.eval v
        (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) * ∑ k : κ, σv i k * σv j k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hc1_in (j : ι) : ∑ i : ι, (MvPolynomial.eval v (MvPolynomial.pderiv j p) *
        (if m = i then (1 : ℝ) else 0)) * ∑ k : κ, σv i k * σv j k =
      MvPolynomial.eval v (MvPolynomial.pderiv j p) * ∑ k : κ, σv m k * σv j k := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hc1 : ∑ i : ι, ∑ j : ι, (MvPolynomial.eval v (MvPolynomial.pderiv j p) *
        (if m = i then (1 : ℝ) else 0)) * ∑ k : κ, σv i k * σv j k =
      ∑ k : κ, (∑ j : ι, MvPolynomial.eval v (MvPolynomial.pderiv j p) * σv j k) * σv m k := by
    rw [Finset.sum_comm]; simp_rw [hc1_in, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc2_in (i : ι) : ∑ j : ι, (MvPolynomial.eval v (MvPolynomial.pderiv i p) *
        (if m = j then (1 : ℝ) else 0)) * ∑ k : κ, σv i k * σv j k =
      MvPolynomial.eval v (MvPolynomial.pderiv i p) * ∑ k : κ, σv i k * σv m k := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hc2 : ∑ i : ι, ∑ j : ι, (MvPolynomial.eval v (MvPolynomial.pderiv i p) *
        (if m = j then (1 : ℝ) else 0)) * ∑ k : κ, σv i k * σv j k =
      ∑ k : κ, (∑ i : ι, MvPolynomial.eval v (MvPolynomial.pderiv i p) * σv i k) * σv m k := by
    simp_rw [hc2_in, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hp2, add_mul, Finset.sum_add_distrib]; rw [hdiag, hc1, hc2]; ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Multivariate polynomial Itô formula** for locally bounded multi-Brownian Itô processes:
evaluating any multivariate polynomial `P : MvPolynomial ι ℝ` along a finite family `X : ι → ...`
of locally bounded multi-Brownian Itô processes yields a locally bounded multi-Brownian Itô
process with the canonical first-order and Hessian-covariation drift and gradient diffusion. -/
theorem IsBoundedMultiItoProcess.comp_mvPolynomial
    {X : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : ι → MultiWienerSpace κ → ℝ}
    {b : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {σ : ι → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : ι, IsBoundedMultiItoProcess (X i) (X₀ i) (b i) (σ i)) (P : MvPolynomial ι ℝ) :
    IsBoundedMultiItoProcess (fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) P)
      (fun ω ↦ MvPolynomial.eval (fun i ↦ X₀ i ω) P)
      (fun s ω ↦ ∑ i : ι, MvPolynomial.eval (fun r ↦ X r s ω) (MvPolynomial.pderiv i P) * b i s ω +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          MvPolynomial.eval (fun r ↦ X r s ω) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) *
            ∑ k : κ, σ i k s ω * σ j k s ω)
      (fun k s ω ↦
        ∑ i : ι, MvPolynomial.eval (fun r ↦ X r s ω) (MvPolynomial.pderiv i P) * σ i k s ω) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hconst := isBoundedMultiItoProcess_const (κ := κ) a
    rw [show (fun (_ : ℝ≥0) (_ : MultiWienerSpace κ) ↦ a) =
        fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) (MvPolynomial.C a) by ext; simp,
      show (fun (_ : MultiWienerSpace κ) ↦ a) =
        fun ω ↦ MvPolynomial.eval (fun i ↦ X₀ i ω) (MvPolynomial.C a) by ext; simp] at hconst
    exact isBoundedMultiItoProcess_congr_drift_diff hconst (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  | add p q hp hq =>
    have hadd := hp.add hq
    rw [show (fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) p +
          MvPolynomial.eval (fun i ↦ X i t ω) q) =
        fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) (p + q) by ext; simp [MvPolynomial.eval_add],
      show (fun ω ↦ MvPolynomial.eval (fun i ↦ X₀ i ω) p +
          MvPolynomial.eval (fun i ↦ X₀ i ω) q) =
        fun ω ↦ MvPolynomial.eval (fun i ↦ X₀ i ω) (p + q) by
          ext; simp [MvPolynomial.eval_add]] at hadd
    refine isBoundedMultiItoProcess_congr_drift_diff hadd (fun s ω ↦ ?_) (fun k s ω ↦ ?_)
    · simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    · simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p m hp =>
    have hmul := hp.mul (hX m)
    rw [show (fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) p * X m t ω) =
        fun t ω ↦ MvPolynomial.eval (fun i ↦ X i t ω) (p * MvPolynomial.X m) by
          ext; simp [MvPolynomial.eval_mul],
      show (fun ω ↦ MvPolynomial.eval (fun i ↦ X₀ i ω) p * X₀ m ω) =
        fun ω ↦ MvPolynomial.eval (fun i ↦ X₀ i ω) (p * MvPolynomial.X m) by
          ext; simp [MvPolynomial.eval_mul]] at hmul
    refine isBoundedMultiItoProcess_congr_drift_diff hmul (fun s ω ↦ ?_) (fun k s ω ↦ ?_)
    · rw [mvPoly_mul_X_sum_pderiv1 p m (fun r ↦ X r s ω) (fun r ↦ b r s ω),
        mvPoly_mul_X_sum_pderiv2 p m (fun r ↦ X r s ω) (fun r k ↦ σ r k s ω)]; ring
    · rw [mvPoly_mul_X_sum_pderiv1 p m (fun r ↦ X r s ω) (fun r ↦ σ r k s ω)]; ring

end MultivariatePolyIto

/-! ### 2. Global `C²` multivariate Itô formula and expectation corollaries -/

section MultivariateContDiffIto

private lemma contDiff_one_coordPartial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (j : ι) : ContDiff ℝ 1 (coordPartial j f) := by
  rw [show coordPartial j f = fun x ↦ fderiv ℝ f x (Pi.single j 1) from
    funext fun x ↦ (hf.differentiable two_ne_zero x).lineDeriv_eq_fderiv]
  exact (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private lemma continuous_coordPartial_of_contDiff_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (j : ι) : Continuous (coordPartial j f) := by
  rw [show coordPartial j f = fun x ↦ fderiv ℝ f x (Pi.single j 1) from
    funext fun x ↦ (hf.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  exact ((hf.fderiv_right (m := 0) le_rfl).continuous).clm_apply continuous_const

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, |Z ω| ∂P ≤ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := P) (p := 2) (f := Z)
    (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top hZ.aestronglyMeasurable
  have h2 : ∫⁻ x, ‖Z x‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ x, (Z x) ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZ.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have hsq : (eLpNorm Z 2 P).toReal = Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
    rw [show ∫ x, (Z x) ^ 2 ∂P = (eLpNorm Z 2 P).toReal ^ 2 by
        rw [show (eLpNorm Z 2 P).toReal = (∫ x, (Z x) ^ 2 ∂P) ^ (1 / 2 : ℝ) by
            rw [h1, ENNReal.toReal_ofNat, h2, ← ENNReal.toReal_rpow,
              ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)],
          ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
          one_div_mul_cancel two_ne_zero, Real.rpow_one],
      Real.sqrt_sq ENNReal.toReal_nonneg]
  have hcs := ENNReal.toReal_mono hZ.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two (μ := P) (f := Z))
  rw [eLpNorm_one_eq_lintegral_eNorm hZ.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hZ.aestronglyMeasurable] at hcs
  simpa only [Real.norm_eq_abs, hsq] using hcs

private lemma abs_drift_diff_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {g1 g1' : ι → ℝ} {g2 g2' : ι → ι → ℝ} {bv : ι → ℝ} {σv : ι → κ → ℝ}
    {E1 E2 Ma Mb : ℝ} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hMb : 0 ≤ Mb)
    (hg1 : ∀ i, |g1 i - g1' i| ≤ E1) (hg2 : ∀ i j, |g2 i j - g2' i j| ≤ E2)
    (hb : ∀ i, |bv i| ≤ Ma) (hσ : ∀ i k, |σv i k| ≤ Mb) :
    |(∑ i : ι, g1 i * bv i +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, g2 i j * ∑ k : κ, σv i k * σv j k) -
      (∑ i : ι, g1' i * bv i +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, g2' i j * ∑ k : κ, σv i k * σv j k)| ≤
      (Fintype.card ι : ℝ) * E1 * Ma +
        (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * E2 * Mb ^ 2 := by
  have hrew : (∑ i : ι, g1 i * bv i +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, g2 i j * ∑ k : κ, σv i k * σv j k) -
      (∑ i : ι, g1' i * bv i +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, g2' i j * ∑ k : κ, σv i k * σv j k) =
      (∑ i : ι, (g1 i - g1' i) * bv i) +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (g2 i j - g2' i j) * ∑ k : κ, σv i k * σv j k := by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have ht1 : |∑ i : ι, (g1 i - g1' i) * bv i| ≤ (Fintype.card ι : ℝ) * E1 * Ma := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : ι, |(g1 i - g1' i) * bv i|
        ≤ ∑ _i : ι, E1 * Ma := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hg1 i) (hb i) (abs_nonneg _) hE1
      _ = (Fintype.card ι : ℝ) * E1 * Ma := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hcov (i j : ι) : |∑ k : κ, σv i k * σv j k| ≤ (Fintype.card κ : ℝ) * Mb ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : κ, |σv i k * σv j k|
        ≤ ∑ _k : κ, Mb ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hσ i k) (hσ j k) (abs_nonneg _) hMb).trans_eq (sq Mb).symm
      _ = (Fintype.card κ : ℝ) * Mb ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ht2 : |(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (g2 i j - g2' i j) * ∑ k : κ, σv i k * σv j k| ≤
      (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * E2 * Mb ^ 2 := by
    have hsum2 : |∑ i : ι, ∑ j : ι, (g2 i j - g2' i j) * ∑ k : κ, σv i k * σv j k| ≤
        (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * E2 * Mb ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : ι, |∑ j : ι, (g2 i j - g2' i j) * ∑ k : κ, σv i k * σv j k|
          ≤ ∑ i : ι, ∑ j : ι, |(g2 i j - g2' i j) * ∑ k : κ, σv i k * σv j k| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, ∑ _j : ι, E2 * ((Fintype.card κ : ℝ) * Mb ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hg2 i j) (hcov i j) (abs_nonneg _) hE2
        _ = (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * E2 * Mb ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq (by ring)
  rw [hrew]; exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma isStronglyPredictable_comp_pi {ι κ : Type*} [Finite ι] [Fintype κ]
    {X : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : ι → MultiWienerSpace κ → ℝ}
    {b : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {σ : ι → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : ι, IsBoundedMultiItoProcess (X i) (X₀ i) (b i) (σ i))
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) :
    IsStronglyPredictable (multiWienerFiltration κ) (fun t ω ↦ φ (fun r ↦ X r t ω)) := by
  let : MeasurableSpace (ℝ≥0 × MultiWienerSpace κ) := (multiWienerFiltration κ).predictable
  exact (hφ.measurable.comp (measurable_pi_iff.mpr fun r ↦
    (hX r).isStronglyPredictable_X.measurable)).stronglyMeasurable

private lemma le_sum_max_zero {α : Type*} [Fintype α] (f : α → ℝ) {i : α} {x : ℝ}
    (hx : x ≤ f i) : x ≤ ∑ r : α, max 0 (f r) :=
  hx.trans ((le_max_right 0 (f i)).trans
    (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i)))

private lemma local_bound_comp_pi {ι κ : Type*} [Finite ι] [Fintype κ]
    {X : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : ι → MultiWienerSpace κ → ℝ}
    {b : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {σ : ι → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : ι, IsBoundedMultiItoProcess (X i) (X₀ i) (b i) (σ i))
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) (T : ℝ≥0) :
    ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |φ (fun r ↦ X r t ω)| ≤ M := by
  let := Fintype.ofFinite ι
  choose MX hMX using fun i : ι ↦ (hX i).local_bound_X T
  let R : ℝ := 1 + ∑ i : ι, max 0 (MX i)
  let KR : Set (ι → ℝ) := {x : ι → ℝ | ∀ r, x r ∈ Set.Icc (-R) R}
  have hKR_cpt : IsCompact KR := by
    rw [show KR = Set.pi Set.univ fun _ : ι ↦ Set.Icc (-R) R by
      ext x; exact ⟨fun h r _ ↦ h r, fun h r ↦ h r trivial⟩]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨M, hM⟩ := hKR_cpt.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨M, fun t ht ω ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hM (fun r ↦ X r t ω) fun r ↦ abs_le.mp <|
    (le_sum_max_zero MX (hMX r t ht ω)).trans (le_add_of_nonneg_left zero_le_one)

private lemma integrable_integral_Ioc_of_local_bound {κ : Type*} [Fintype κ]
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hp : IsStronglyPredictable (multiWienerFiltration κ) a) (t : ℝ≥0)
    (ha : ∃ M : ℝ, ∀ s ≤ t, ∀ ω, |a s ω| ≤ M) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) (multiWienerMeasure κ) := by
  obtain ⟨M, hM⟩ := ha
  have hprod : Integrable (Function.uncurry a) ((timeMeasure t).prod (multiWienerMeasure κ)) :=
    (integrable_const (max 0 M)).mono'
      (hp.mono (multiWienerFiltration κ).predictable_le_prod).aestronglyMeasurable
      ((ae_fst_mem_Ioc_timeMeasure_prod (P := multiWienerMeasure κ) t).mono fun p hp' ↦ by
        rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
        exact (hM p.1 hp'.2 p.2).trans (le_max_right _ _))
  simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
    hprod.integral_prod_right

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Global `C²` multivariate Itô formula** for locally bounded multi-Brownian Itô processes:
composing a finite family `X : ι → ...` of `IsBoundedMultiItoProcess`es with any `F : (ι → ℝ) → ℝ`
satisfying `ContDiff ℝ 2 F` yields an `IsBoundedMultiItoProcess` with drift
`∑ i, ∂_i F(X) b_i + (1/2) ∑_{i, j} ∂_i ∂_j F(X) ∑_k σ_{i,k} σ_{j,k}` and diffusions
`k ↦ ∑ i, ∂_i F(X) σ_{i,k}`. -/
theorem IsBoundedMultiItoProcess.comp_contDiff_pi
    {X : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : ι → MultiWienerSpace κ → ℝ}
    {b : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {σ : ι → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : ι, IsBoundedMultiItoProcess (X i) (X₀ i) (b i) (σ i))
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) :
    IsBoundedMultiItoProcess (fun t ω ↦ F (fun i ↦ X i t ω)) (fun ω ↦ F (fun i ↦ X₀ i ω))
      (fun s ω ↦ ∑ i : ι, coordPartial i F (fun r ↦ X r s ω) * b i s ω +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, coordPartial i (coordPartial j F) (fun r ↦ X r s ω) *
          ∑ k : κ, σ i k s ω * σ j k s ω)
      (fun k s ω ↦ ∑ i : ι, coordPartial i F (fun r ↦ X r s ω) * σ i k s ω) := by
  classical
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcW (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  have hF_cont : Continuous F := hF.continuous
  have hFi_cont (i : ι) : Continuous (coordPartial i F) :=
    (contDiff_one_coordPartial hF i).continuous
  have hFij_cont (i j : ι) : Continuous (coordPartial i (coordPartial j F)) :=
    continuous_coordPartial_of_contDiff_one (contDiff_one_coordPartial hF j) i
  let aF : ℝ≥0 → MultiWienerSpace κ → ℝ := fun s ω ↦
    ∑ i : ι, coordPartial i F (fun r ↦ X r s ω) * b i s ω +
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        coordPartial i (coordPartial j F) (fun r ↦ X r s ω) * ∑ k : κ, σ i k s ω * σ j k s ω
  let bF : κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun k s ω ↦
    ∑ i : ι, coordPartial i F (fun r ↦ X r s ω) * σ i k s ω
  have hpred_aF : IsStronglyPredictable ℱ aF := by
    change StronglyMeasurable[ℱ.predictable] _
    have hs1 : IsStronglyPredictable ℱ
        (fun s ω ↦ ∑ i : ι, coordPartial i F (fun r ↦ X r s ω) * b i s ω) := by
      change StronglyMeasurable[ℱ.predictable] _
      rw [show Function.uncurry (fun s ω ↦ ∑ i : ι, coordPartial i F (fun r ↦ X r s ω) * b i s ω) =
          ∑ i : ι, Function.uncurry (fun s ω ↦ coordPartial i F (fun r ↦ X r s ω) * b i s ω) by
        ext ⟨s, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        (isStronglyPredictable_comp_pi hX (hFi_cont i)).mul (hX i).isStronglyPredictable_drift
    have hs2 : IsStronglyPredictable ℱ (fun s ω ↦ ∑ i : ι, ∑ j : ι,
        coordPartial i (coordPartial j F) (fun r ↦ X r s ω) * ∑ k : κ, σ i k s ω * σ j k s ω) := by
      change StronglyMeasurable[ℱ.predictable] _
      rw [show Function.uncurry (fun s ω ↦ ∑ i : ι, ∑ j : ι,
            coordPartial i (coordPartial j F) (fun r ↦ X r s ω) *
              ∑ k : κ, σ i k s ω * σ j k s ω) =
          ∑ i : ι, ∑ j : ι, Function.uncurry (fun s ω ↦
            coordPartial i (coordPartial j F) (fun r ↦ X r s ω) *
              ∑ k : κ, σ i k s ω * σ j k s ω) by ext ⟨s, ω⟩; simp]
      refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
          (isStronglyPredictable_comp_pi hX (hFij_cont i j)).mul ?_
      change StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × MultiWienerSpace κ ↦ ∑ k : κ, σ i k p.1 p.2 * σ j k p.1 p.2)
      rw [show (fun p : ℝ≥0 × MultiWienerSpace κ ↦ ∑ k : κ, σ i k p.1 p.2 * σ j k p.1 p.2) =
          ∑ k : κ, fun p : ℝ≥0 × MultiWienerSpace κ ↦ σ i k p.1 p.2 * σ j k p.1 p.2 by ext; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
        ((hX i).isStronglyPredictable_diff k).mul ((hX j).isStronglyPredictable_diff k)
    exact hs1.add (hs2.const_mul (1 / 2 : ℝ))
  have hbdd_aF (T : ℝ≥0) : ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |aF t ω| ≤ M := by
    choose Mg1 hMg1 using fun i : ι ↦ local_bound_comp_pi hX (hFi_cont i) T
    choose Mg2 hMg2 using fun i j : ι ↦ local_bound_comp_pi hX (hFij_cont i j) T
    choose Ma0 hMa0 using fun i : ι ↦ (hX i).local_bound_drift T
    choose Mb0 hMb0 using fun i : ι ↦ (hX i).local_bound_diff T
    let M1 := ∑ i : ι, max 0 (Mg1 i); let M2 := ∑ i : ι, ∑ j : ι, max 0 (Mg2 i j)
    let Ma := ∑ i : ι, max 0 (Ma0 i); let Mb := ∑ i : ι, max 0 (Mb0 i)
    refine ⟨(Fintype.card ι : ℝ) * M1 * Ma +
        (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * M2 * Mb ^ 2,
      fun t ht ω ↦ ?_⟩
    simpa [aF] using abs_drift_diff_le (g1' := 0) (g2' := 0)
      (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
      (fun i ↦ by rw [Pi.zero_apply, sub_zero]; exact le_sum_max_zero Mg1 (hMg1 i t ht ω))
      (fun i j ↦ by
        rw [Pi.zero_apply, Pi.zero_apply, sub_zero]
        exact (le_sum_max_zero (Mg2 i) (hMg2 i j t ht ω)).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
            (Finset.mem_univ i)))
      (fun i ↦ le_sum_max_zero Ma0 (hMa0 i t ht ω))
      (fun i k ↦ le_sum_max_zero Mb0 (hMb0 i k t ht ω))
  have hpred_bF (k : κ) : IsStronglyPredictable ℱ (bF k) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (bF k) =
        ∑ i : ι, Function.uncurry (fun s ω ↦ coordPartial i F (fun r ↦ X r s ω) * σ i k s ω) by
      ext ⟨s, ω⟩; simp [bF]]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      (isStronglyPredictable_comp_pi hX (hFi_cont i)).mul ((hX i).isStronglyPredictable_diff k)
  have hbdd_bF (T : ℝ≥0) : ∃ M : ℝ, ∀ k : κ, ∀ t ≤ T, ∀ ω, |bF k t ω| ≤ M := by
    choose Mg1 hMg1 using fun i : ι ↦ local_bound_comp_pi hX (hFi_cont i) T
    choose Mb0 hMb0 using fun i : ι ↦ (hX i).local_bound_diff T
    let M1 := ∑ i : ι, max 0 (Mg1 i); let Mb := ∑ i : ι, max 0 (Mb0 i)
    refine ⟨(Fintype.card ι : ℝ) * (M1 * Mb), fun k t ht ω ↦ ?_⟩
    calc |bF k t ω| ≤ ∑ i : ι, |coordPartial i F (fun r ↦ X r t ω) * σ i k t ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, M1 * Mb := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (le_sum_max_zero Mg1 (hMg1 i t ht ω))
            (le_sum_max_zero Mb0 (hMb0 i k t ht ω)) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
      _ = (Fintype.card ι : ℝ) * (M1 * Mb) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbi_bF (k : κ) : BrownianIntegrable ℱ P (bF k) :=
    brownianIntegrable_of_local_bound (hpred_bF k) fun T ↦ let ⟨M, hM⟩ := hbdd_bF T; ⟨M, hM k⟩
  refine ⟨isStronglyPredictable_comp_pi hX hF_cont,
    (ae_all_iff.mpr fun i ↦ (hX i).ae_continuous_X).mono fun ω hω ↦
      hF_cont.comp (continuous_pi_iff.mpr hω),
    local_bound_comp_pi hX hF_cont, hpred_aF, hbdd_aF, hpred_bF, hbdd_bF, fun t ↦ ?_⟩
  choose MX hMX using fun i : ι ↦ (hX i).local_bound_X t
  choose Ma0 hMa0 using fun i : ι ↦ (hX i).local_bound_drift t
  choose Mb0 hMb0 using fun i : ι ↦ (hX i).local_bound_diff t
  let R : ℝ := 1 + ∑ i : ι, max 0 (MX i)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _))
  let KR : Set (ι → ℝ) := {x : ι → ℝ | ∀ r, x r ∈ Set.Icc (-R) R}
  have hX_R (s : ℝ≥0) (hs : s ≤ t) (ω : MultiWienerSpace κ) : (fun r ↦ X r s ω) ∈ KR := fun r ↦
    abs_le.mp <| (le_sum_max_zero MX (hMX r s hs ω)).trans (le_add_of_nonneg_left zero_le_one)
  let Ma : ℝ := ∑ i : ι, max 0 (Ma0 i); let Mb : ℝ := ∑ i : ι, max 0 (Mb0 i)
  have hMb_nn : 0 ≤ Mb := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hMa_le (i : ι) (s : ℝ≥0) (hs : s ≤ t) (ω : MultiWienerSpace κ) : |b i s ω| ≤ Ma :=
    le_sum_max_zero Ma0 (hMa0 i s hs ω)
  have hMb_le (i : ι) (k : κ) (s : ℝ≥0) (hs : s ≤ t) (ω : MultiWienerSpace κ) : |σ i k s ω| ≤ Mb :=
    le_sum_max_zero Mb0 (hMb0 i k s hs ω)
  let LHS : MultiWienerSpace κ → ℝ := fun ω ↦
    F (fun i ↦ X i t ω) -
      (F (fun i ↦ X₀ i ω) + (∫ s in Set.Ioc 0 t, aF s ω ∂nnvolume) + multiItoIntegral bF t ω)
  have hLHS_int : Integrable LHS P := by
    obtain ⟨Mg, hMg⟩ := local_bound_comp_pi hX hF_cont t
    refine ((integrable_const (max 0 Mg)).mono'
      (((isStronglyPredictable_comp_pi hX hF_cont).stronglyAdapted t).mono
        (ℱ.le t)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hMg t le_rfl ω).trans (le_max_right _ _))).sub
      ((((integrable_const (max 0 Mg)).mono'
        (((isStronglyPredictable_comp_pi hX hF_cont).stronglyAdapted 0).mono
          (ℱ.le 0)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (hMg 0 zero_le ω).trans (le_max_right _ _))).congr
        ((ae_all_iff.mpr fun i ↦ (hX i).zero_ae_eq).mono fun ω hω ↦ by simp [hω])).add
        (integrable_integral_Ioc_of_local_bound hpred_aF t (hbdd_aF t)) |>.add
        (integrable_finsetSum Finset.univ fun k _ ↦
          ((hW k).memLp_itoIntegral (hcW k) (hbi_bF k) t).integrable one_le_two))
  obtain ⟨Pn, h0_lim, h1_lim, h2_lim⟩ := exists_mvPolynomial_approx_contDiff_two hF hR_pos
  let Ctot : ℝ := 2 + (t : ℝ) * ((Fintype.card ι : ℝ) * Ma +
      (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * Mb ^ 2) +
    (Fintype.card κ : ℝ) * Real.sqrt (t : ℝ) * ((Fintype.card ι : ℝ) * Mb)
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ∫ ω, |LHS ω| ∂P ≤ Ctot * ε := by
    intro ε hε
    obtain ⟨N, hN0, hN1, hN2⟩ := ((Metric.tendstoUniformlyOn_iff.mp h0_lim) ε hε |>.and
      ((eventually_all.mpr fun i ↦ (Metric.tendstoUniformlyOn_iff.mp (h1_lim i)) ε hε).and
      (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
        (Metric.tendstoUniformlyOn_iff.mp (h2_lim i j)) ε hε))).exists
    let Q := Pn N
    have hdiff0 {x : ι → ℝ} (hx : x ∈ KR) : |F x - MvPolynomial.eval x Q| ≤ ε :=
      (by simpa [Real.dist_eq] using hN0 x hx : |F x - MvPolynomial.eval x Q| < ε).le
    have hdiff1 (i : ι) {x : ι → ℝ} (hx : x ∈ KR) :
        |coordPartial i F x - MvPolynomial.eval x (MvPolynomial.pderiv i Q)| ≤ ε :=
      (by simpa [Real.dist_eq] using hN1 i x hx :
        |coordPartial i F x - MvPolynomial.eval x (MvPolynomial.pderiv i Q)| < ε).le
    have hdiff2 (i j : ι) {x : ι → ℝ} (hx : x ∈ KR) :
        |coordPartial i (coordPartial j F) x -
          MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q))| ≤ ε :=
      (by simpa [Real.dist_eq] using hN2 i j x hx :
        |coordPartial i (coordPartial j F) x -
          MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q))| < ε).le
    let aQ : ℝ≥0 → MultiWienerSpace κ → ℝ := fun s ω ↦
      ∑ i : ι, MvPolynomial.eval (fun r ↦ X r s ω) (MvPolynomial.pderiv i Q) * b i s ω +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          MvPolynomial.eval (fun r ↦ X r s ω) (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q)) *
            ∑ k : κ, σ i k s ω * σ j k s ω
    let bQ : κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun k s ω ↦
      ∑ i : ι, MvPolynomial.eval (fun r ↦ X r s ω) (MvPolynomial.pderiv i Q) * σ i k s ω
    have hQ_ito := IsBoundedMultiItoProcess.comp_mvPolynomial hX Q
    let Δb (k : κ) : ℝ≥0 → MultiWienerSpace κ → ℝ := fun s ω ↦ bF k s ω - bQ k s ω
    have hbi_Δb (k : κ) : BrownianIntegrable ℱ P (Δb k) :=
      brownianIntegrable_of_local_bound ((hpred_bF k).sub (hQ_ito.isStronglyPredictable_diff k))
        fun T ↦ by
          obtain ⟨M1, hM1⟩ := hbdd_bF T; obtain ⟨M2, hM2⟩ := hQ_ito.local_bound_diff T
          exact ⟨M1 + M2, fun s hs ω ↦
            (abs_sub _ _).trans (add_le_add (hM1 k s hs ω) (hM2 k s hs ω))⟩
    have hito_L1 (k : κ) : ∫ ω, |(hW k).itoIntegral (Δb k) t ω| ∂P ≤
        Real.sqrt (t : ℝ) * ((Fintype.card ι : ℝ) * Mb) * ε := by
      have hsq_le : ∫ p, (Δb k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
          (t : ℝ) * (((Fintype.card ι : ℝ) * Mb) * ε) ^ 2 := by
        have hvol : ((timeMeasure t).prod P).real Set.univ = (t : ℝ) := by
          rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := P), mul_one,
            timeMeasure_eq_nnvolume_restrict, Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal]
        refine (integral_mono_ae ((hbi_Δb k).memLp_timeMeasure t).integrable_sq (integrable_const _)
          ((ae_fst_mem_Ioc_timeMeasure_prod (P := P) t).mono fun p hp ↦ ?_)).trans_eq
          (by rw [integral_const, hvol, smul_eq_mul])
        change (Δb k p.1 p.2) ^ 2 ≤ (((Fintype.card ι : ℝ) * Mb) * ε) ^ 2; rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [show Δb k p.1 p.2 = ∑ i : ι, (coordPartial i F (fun r ↦ X r p.1 p.2) -
            MvPolynomial.eval (fun r ↦ X r p.1 p.2) (MvPolynomial.pderiv i Q)) * σ i k p.1 p.2 by
          dsimp [Δb, bF, bQ]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : ι, |(coordPartial i F (fun r ↦ X r p.1 p.2) -
              MvPolynomial.eval (fun r ↦ X r p.1 p.2) (MvPolynomial.pderiv i Q)) *
              σ i k p.1 p.2|
            ≤ ∑ _i : ι, ε * Mb := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hdiff1 i (hX_R p.1 hp.2 p.2))
                (hMb_le i k p.1 hp.2 p.2) (abs_nonneg _) hε.le
          _ = (Fintype.card ι : ℝ) * Mb * ε := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      calc ∫ ω, |(hW k).itoIntegral (Δb k) t ω| ∂P
          ≤ Real.sqrt (∫ ω, ((hW k).itoIntegral (Δb k) t ω) ^ 2 ∂P) :=
            integral_abs_le_sqrt_integral_sq ((hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t)
        _ ≤ Real.sqrt ((t : ℝ) * (((Fintype.card ι : ℝ) * Mb) * ε) ^ 2) := by
            rw [(hW k).integral_sq_itoIntegral (hcW k) (hbi_Δb k) t]; exact Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (t : ℝ) * ((Fintype.card ι : ℝ) * Mb) * ε := by
            rw [Real.sqrt_mul t.coe_nonneg,
              Real.sqrt_sq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMb_nn) hε.le)]; ring
    let cDet : ℝ := 2 * ε + (t : ℝ) * ((Fintype.card ι : ℝ) * Ma +
      (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * Mb ^ 2) * ε
    have hpt : (fun ω ↦ |LHS ω|) ≤ᵐ[P] fun ω ↦ cDet + ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω| := by
      filter_upwards [hQ_ito.ae_eq t, ae_all_iff.mpr fun i ↦ (hX i).zero_ae_eq,
        ae_integrableOn_and_continuous_integral_Ioc
          (brownianIntegrable_of_local_bound hpred_aF hbdd_aF),
        ae_integrableOn_and_continuous_integral_Ioc
          (brownianIntegrable_of_local_bound hQ_ito.isStronglyPredictable_drift
            hQ_ito.local_bound_drift),
        ae_all_iff.mpr fun k ↦ ((hW k).itoIntegral_sub_indist (hcW k) (hbi_bF k)
          (hQ_ito.brownianIntegrable_diff k)).ae_eq_eval t] with ω hQeq hX0 haF_i haQ_i hsub
      have hLHS_rew : LHS ω = (F (fun i ↦ X i t ω) - MvPolynomial.eval (fun i ↦ X i t ω) Q) -
          (F (fun i ↦ X₀ i ω) - MvPolynomial.eval (fun i ↦ X₀ i ω) Q) -
          (∫ s in Set.Ioc 0 t, (aF s ω - aQ s ω) ∂nnvolume) -
          ∑ k : κ, (hW k).itoIntegral (Δb k) t ω := by
        have hmi_sub : multiItoIntegral bF t ω - multiItoIntegral bQ t ω =
            ∑ k : κ, (hW k).itoIntegral (Δb k) t ω := by
          simp only [multiItoIntegral_apply, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (hsub k).symm
        have hint_sub := (integral_sub (haF_i.1 t) (haQ_i.1 t)).symm; dsimp only [LHS]; linarith
      have hdrift_bd : |∫ s in Set.Ioc 0 t, (aF s ω - aQ s ω) ∂nnvolume| ≤
          (t : ℝ) * ((Fintype.card ι : ℝ) * Ma +
            (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * Mb ^ 2) * ε := by
        have hbd := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Set.Ioc 0 t)
          (C := ((Fintype.card ι : ℝ) * Ma +
            (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * Mb ^ 2) * ε)
          (by simp [nnvolume_Ioc]) (f := fun s ↦ aF s ω - aQ s ω) fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_drift_diff_le hε.le hε.le hMb_nn (fun i ↦ hdiff1 i (hX_R s hs.2 ω))
            (fun i j ↦ hdiff2 i j (hX_R s hs.2 ω)) (fun i ↦ hMa_le i s hs.2 ω)
            (fun i k ↦ hMb_le i k s hs.2 ω)).trans_eq (by ring)
        rw [Real.norm_eq_abs, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hbd
        linarith
      have h1 := hdiff0 (hX_R t le_rfl ω)
      have h2 := hdiff0 (by simpa only [funext hX0] using hX_R 0 zero_le ω)
      have hsum_abs := Finset.abs_sum_le_sum_abs (fun k ↦ (hW k).itoIntegral (Δb k) t ω) Finset.univ
      rw [hLHS_rew]; dsimp only [cDet]
      linarith [abs_sub ((F (fun i ↦ X i t ω) - MvPolynomial.eval (fun i ↦ X i t ω) Q) -
          (F (fun i ↦ X₀ i ω) - MvPolynomial.eval (fun i ↦ X₀ i ω) Q) -
          (∫ s in Set.Ioc 0 t, (aF s ω - aQ s ω) ∂nnvolume))
          (∑ k : κ, (hW k).itoIntegral (Δb k) t ω),
        abs_sub ((F (fun i ↦ X i t ω) - MvPolynomial.eval (fun i ↦ X i t ω) Q) -
          (F (fun i ↦ X₀ i ω) - MvPolynomial.eval (fun i ↦ X₀ i ω) Q))
          (∫ s in Set.Ioc 0 t, (aF s ω - aQ s ω) ∂nnvolume),
        abs_sub (F (fun i ↦ X i t ω) - MvPolynomial.eval (fun i ↦ X i t ω) Q)
          (F (fun i ↦ X₀ i ω) - MvPolynomial.eval (fun i ↦ X₀ i ω) Q)]
    have hsum_int : Integrable (fun ω ↦ ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω|) P :=
      integrable_finsetSum Finset.univ fun k _ ↦
        (((hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t).integrable one_le_two).abs
    calc ∫ ω, |LHS ω| ∂P ≤ ∫ ω, (cDet + ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω|) ∂P :=
          integral_mono_ae hLHS_int.abs ((integrable_const cDet).add hsum_int) hpt
      _ = cDet + ∑ k : κ, ∫ ω, |(hW k).itoIntegral (Δb k) t ω| ∂P := by
          rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul, integral_finsetSum Finset.univ fun k _ ↦
              (((hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t).integrable one_le_two).abs]
      _ ≤ cDet + ∑ _k : κ, (Real.sqrt (t : ℝ) * ((Fintype.card ι : ℝ) * Mb) * ε) :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hito_L1 k)
      _ = Ctot * ε := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cDet, Ctot]; ring
  have hint_zero : ∫ ω, |LHS ω| ∂P = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
      (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [zero_add]
    calc ∫ ω, |LHS ω| ∂P ≤ Ctot * (δ / (Ctot + 1)) := hbound_eps _ (div_pos hδ (by positivity))
      _ = (Ctot / (Ctot + 1)) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hδ.le
      _ = δ := one_mul δ
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hLHS_int.abs).mp
    hint_zero] with ω hω
  have h0 : LHS ω = 0 := abs_eq_zero.mp hω; dsimp only [LHS] at h0; linarith

/-- Almost-sure integral representation corollary of `IsBoundedMultiItoProcess.comp_contDiff_pi`
at any time `t : ℝ≥0`. -/
theorem IsBoundedMultiItoProcess.comp_contDiff_pi_ae_eq
    {X : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : ι → MultiWienerSpace κ → ℝ}
    {b : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {σ : ι → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : ι, IsBoundedMultiItoProcess (X i) (X₀ i) (b i) (σ i))
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0) :
    (fun ω ↦ F (fun i ↦ X i t ω)) =ᵐ[multiWienerMeasure κ] fun ω ↦
      F (fun i ↦ X₀ i ω) + (∫ s in Set.Ioc 0 t,
          (∑ i : ι, coordPartial i F (fun r ↦ X r s ω) * b i s ω +
            (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
              coordPartial i (coordPartial j F) (fun r ↦ X r s ω) *
                ∑ k : κ, σ i k s ω * σ j k s ω) ∂nnvolume) +
        multiItoIntegral
          (fun k s ω' ↦ ∑ i : ι, coordPartial i F (fun r ↦ X r s ω') * σ i k s ω') t ω :=
  (IsBoundedMultiItoProcess.comp_contDiff_pi hX hF).ae_eq t

/-- Multivariate Dynkin expectation identity: the stochastic integral vanishes in expectation,
expressing `E[F(X_t)]` as `E[F(X_0)]` plus the expected integrated generator action. -/
theorem IsBoundedMultiItoProcess.integral_comp_contDiff_pi_eq
    {X : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : ι → MultiWienerSpace κ → ℝ}
    {b : ι → ℝ≥0 → MultiWienerSpace κ → ℝ} {σ : ι → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : ι, IsBoundedMultiItoProcess (X i) (X₀ i) (b i) (σ i))
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0) :
    ∫ ω, F (fun i ↦ X i t ω) ∂(multiWienerMeasure κ) =
      (∫ ω, F (fun i ↦ X₀ i ω) ∂(multiWienerMeasure κ)) +
      ∫ ω, (∫ s in Set.Ioc 0 t,
        (∑ i : ι, coordPartial i F (fun r ↦ X r s ω) * b i s ω +
          (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, coordPartial i (coordPartial j F) (fun r ↦ X r s ω) *
            ∑ k : κ, σ i k s ω * σ j k s ω) ∂nnvolume) ∂(multiWienerMeasure κ) :=
  (IsBoundedMultiItoProcess.comp_contDiff_pi hX hF).integral_eq t

end MultivariateContDiffIto

/-! ### 3. Domain-authentic nonlinear bivariate witnesses on `MultiWienerSpace (Fin 2)` -/

section Witnesses

private lemma isBoundedMultiItoProcess_of_isMultiLocalItoProcess_of_bounds {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b)
    (hX_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |X t ω| ≤ M)
    (ha_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |a t ω| ≤ M)
    (hb_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ k : κ, ∀ t ≤ T, ∀ ω, |b k t ω| ≤ M) :
    IsBoundedMultiItoProcess X X₀ a b := by
  have hbi (k : κ) : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k) :=
    brownianIntegrable_of_local_bound (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable
      fun T ↦ let ⟨M, hM⟩ := hb_bdd T; ⟨M, hM k⟩
  refine ⟨hX.isStronglyPredictable_X, hX.ae_continuous_X, hX_bdd, hX.isStronglyPredictable_drift,
    ha_bdd, fun k ↦ (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable, hb_bdd, fun t ↦ ?_⟩
  filter_upwards [hX.eq_indist.ae_eq_eval t,
    (multiWienerLocalItoIntegral_eq_multiItoIntegral hbi).ae_eq_eval t] with ω h1 h2; rwa [h2] at h1

private lemma isBoundedMultiItoProcess_trig_aux {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc1 : Continuous φ') (hc2 : Continuous φ'')
    (hd1 : deriv φ = φ') (hd2 : deriv φ' = φ'')
    (h0 : ∀ x, |φ x| ≤ 1) (h1 : ∀ x, |φ' x| ≤ 1) (h2 : ∀ x, |φ'' x| ≤ 1) :
    IsBoundedMultiItoProcess (fun t ω ↦ φ (multiWienerCoord k t ω)) (fun _ ↦ φ 0)
      (fun t ω ↦ (1 / 2 : ℝ) * φ'' (multiWienerCoord k t ω))
      (fun j t ω ↦ if j = k then φ' (multiWienerCoord k t ω) else 0) := by
  have hloc := (IsMultiLocalItoProcess.of_multiWienerCoord (κ := κ) k).comp_contDiff hφ
  have hWp := (IsMultiLocalItoProcess.of_multiWienerCoord (κ := κ) k).isStronglyPredictable_X
  have hloc' : IsMultiLocalItoProcess (fun t ω ↦ φ (multiWienerCoord k t ω)) (fun _ ↦ φ 0)
      (fun t ω ↦ (1 / 2 : ℝ) * φ'' (multiWienerCoord k t ω))
      (fun j t ω ↦ if j = k then φ' (multiWienerCoord k t ω) else 0) := by
    refine hloc.congr_ae hloc.isStronglyPredictable_X
      ((hc2.comp_stronglyMeasurable hWp).const_mul (1 / 2 : ℝ)) (fun j ↦ by
        by_cases hj : j = k
        · simp only [hj, ↓reduceIte]; exact hc1.comp_stronglyMeasurable hWp
        · simp only [hj, ↓reduceIte]; exact stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1, hd2]; simp [Finset.sum_ite_eq'])
      (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by by_cases hj : j = k <;> simp [hd1, hj])
  exact isBoundedMultiItoProcess_of_isMultiLocalItoProcess_of_bounds hloc'
    (fun _ ↦ ⟨1, fun _ _ _ ↦ h0 _⟩)
    (fun _ ↦ ⟨1 / 2, fun t _ ω ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_of_le_one_right (by positivity) (h2 _)⟩)
    (fun _ ↦ ⟨1, fun j t _ ω ↦ by split_ifs <;> [exact h1 _; simp]⟩)

/-- Globally bounded multi-Brownian Itô process representation of `sin(W^{(k)}_t)` on
`MultiWienerSpace κ`. -/
theorem isBoundedMultiItoProcess_sin_multiWienerCoord {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) :
    IsBoundedMultiItoProcess (fun t ω ↦ Real.sin (multiWienerCoord k t ω)) (fun _ ↦ 0)
      (fun t ω ↦ -(1 / 2 : ℝ) * Real.sin (multiWienerCoord k t ω))
      (fun j t ω ↦ if j = k then Real.cos (multiWienerCoord k t ω) else 0) := by
  have h := isBoundedMultiItoProcess_trig_aux k Real.contDiff_sin Real.continuous_cos
    Real.continuous_sin.neg (funext fun x ↦ (Real.hasDerivAt_sin x).deriv)
    (funext fun x ↦ (Real.hasDerivAt_cos x).deriv) Real.abs_sin_le_one Real.abs_cos_le_one
    (fun x ↦ by simpa using Real.abs_sin_le_one x)
  rw [Real.sin_zero] at h
  exact isBoundedMultiItoProcess_congr_drift_diff h
    (fun _ _ ↦ by simp only [Pi.neg_apply]; ring) (fun _ _ _ ↦ rfl)

/-- Globally bounded multi-Brownian Itô process representation of `cos(W^{(k)}_t)` on
`MultiWienerSpace κ`. -/
theorem isBoundedMultiItoProcess_cos_multiWienerCoord {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) :
    IsBoundedMultiItoProcess (fun t ω ↦ Real.cos (multiWienerCoord k t ω)) (fun _ ↦ 1)
      (fun t ω ↦ -(1 / 2 : ℝ) * Real.cos (multiWienerCoord k t ω))
      (fun j t ω ↦ if j = k then -Real.sin (multiWienerCoord k t ω) else 0) := by
  have h := isBoundedMultiItoProcess_trig_aux k Real.contDiff_cos Real.continuous_sin.neg
    Real.continuous_cos.neg (funext fun x ↦ (Real.hasDerivAt_cos x).deriv)
    (funext fun x ↦ (Real.hasDerivAt_sin x).neg.deriv) Real.abs_cos_le_one
    (fun x ↦ by simpa using Real.abs_sin_le_one x) (fun x ↦ by simpa using Real.abs_cos_le_one x)
  rw [Real.cos_zero] at h
  exact isBoundedMultiItoProcess_congr_drift_diff h
    (fun _ _ ↦ by simp only [Pi.neg_apply]; ring) (fun _ _ _ ↦ rfl)

private lemma pos_integral_Ioc_zero_one_of_continuous {f : ℝ≥0 → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ s : ℝ≥0, 0 ≤ f s) (hf0 : 0 < f 0) :
    0 < ∫ s in Set.Ioc (0 : ℝ≥0) 1, f s ∂nnvolume := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := (0 : ℝ≥0)))
    (f 0 / 2) (half_pos hf0)
  let u : ℝ≥0 := min 1 ⟨δ / 2, by positivity⟩
  have hu_pos : 0 < u := lt_min zero_lt_one (by change (0 : ℝ) < δ / 2; positivity)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.continuousOn (s := Set.Icc (0 : ℝ≥0) 1))
  have hint1 : IntegrableOn f (Set.Ioc 0 1) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      hf_cont.aestronglyMeasurable M (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        hM s ⟨zero_le, hs.2⟩)
  have hsub : Set.Ioc 0 u ⊆ Set.Ioc (0 : ℝ≥0) 1 := Set.Ioc_subset_Ioc_right (min_le_left _ _)
  have hpos_u : 0 < ∫ _s in Set.Ioc 0 u, (f 0 / 2) ∂nnvolume := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
    exact mul_pos hu_pos (half_pos hf0)
  have hle_u : ∫ _s in Set.Ioc 0 u, (f 0 / 2) ∂nnvolume ≤ ∫ s in Set.Ioc 0 u, f s ∂nnvolume := by
    refine setIntegral_mono_on
      ((integrableOn_const_iff (C := f 0 / 2)).mpr
        (Or.inr (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)))
      (hint1.mono_set hsub) measurableSet_Ioc fun s hs ↦ ?_
    have hlt := hδ (x := s) (by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
      have hsu : (s : ℝ) ≤ (u : ℝ) := hs.2
      have huδ : (u : ℝ) ≤ δ / 2 := min_le_right _ _
      linarith)
    rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
  exact hpos_u.trans_le (hle_u.trans (setIntegral_mono_set hint1 (.of_forall hf_nn)
    (Eventually.of_forall hsub)))

private lemma not_isBoundedMultiItoProcess_of_drift_strict_lt {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a_good a_bad : ℝ≥0 → MultiWienerSpace κ → ℝ} {d_good d_bad : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hgood : IsBoundedMultiItoProcess X X₀ a_good d_good)
    (hbad : IsBoundedMultiItoProcess X X₀ a_bad d_bad)
    (hcont : ∀ ω, Continuous fun s ↦ a_good s ω - a_bad s ω)
    (hnn : ∀ ω s, 0 ≤ a_good s ω - a_bad s ω) (h0 : ∀ ω, 0 < a_good 0 ω - a_bad 0 ω) : False := by
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  obtain ⟨Mg, hMg⟩ := hgood.local_bound_drift 1; obtain ⟨Mb, hMb⟩ := hbad.local_bound_drift 1
  have hint_on (a : ℝ≥0 → MultiWienerSpace κ → ℝ) (hp : IsStronglyPredictable ℱ a) (Ma : ℝ)
      (hMa : ∀ s ≤ (1 : ℝ≥0), ∀ ω, |a s ω| ≤ Ma) (ω : MultiWienerSpace κ) :
      IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 1) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      (((hp.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable) Ma
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hMa s hs.2 ω)
  have hig := integrable_integral_Ioc_of_local_bound hgood.isStronglyPredictable_drift 1 ⟨Mg, hMg⟩
  have hib := integrable_integral_Ioc_of_local_bound hbad.isStronglyPredictable_drift 1 ⟨Mb, hMb⟩
  have hsub_fn (ω : MultiWienerSpace κ) :
      (∫ s in Set.Ioc 0 1, (a_good s ω - a_bad s ω) ∂nnvolume) =
        (∫ s in Set.Ioc 0 1, a_good s ω ∂nnvolume) - ∫ s in Set.Ioc 0 1, a_bad s ω ∂nnvolume :=
    integral_sub (hint_on a_good hgood.isStronglyPredictable_drift Mg hMg ω)
      (hint_on a_bad hbad.isStronglyPredictable_drift Mb hMb ω)
  have heq : ∫ ω, (∫ s in Set.Ioc 0 1, (a_good s ω - a_bad s ω) ∂nnvolume) ∂P = 0 := by
    simp_rw [hsub_fn]; rw [integral_sub hig hib]; linarith [hgood.integral_eq 1, hbad.integral_eq 1]
  have hpos_pt (ω : MultiWienerSpace κ) :
      0 < ∫ s in Set.Ioc 0 1, (a_good s ω - a_bad s ω) ∂nnvolume :=
    pos_integral_Ioc_zero_one_of_continuous (hcont ω) (hnn ω) (h0 ω)
  obtain ⟨ω, hω⟩ := ((integral_eq_zero_iff_of_nonneg (fun ω ↦ (hpos_pt ω).le)
    ((hig.sub hib).congr (.of_forall fun ω ↦ (hsub_fn ω).symm))).mp heq).exists
  exact (hpos_pt ω).ne' hω

/-- **Positive bivariate witness on `MultiWienerSpace (Fin 2)`**: composing
`(sin(W^{(0)}_t), cos(W^{(1)}_t))` with `F(x) = x_0 x_1 + exp(x_0)` yields an explicit
`IsBoundedMultiItoProcess` on `MultiWienerSpace (Fin 2)`. -/
theorem exists_isBoundedMultiItoProcess_bivariate_comp :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    IsBoundedMultiItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        Real.sin (multiWienerCoord 0 t ω) * Real.cos (multiWienerCoord 1 t ω) +
          Real.exp (Real.sin (multiWienerCoord 0 t ω))) (fun _ ↦ 1)
      (fun s ω ↦
        (Real.cos (multiWienerCoord 1 s ω) + Real.exp (Real.sin (multiWienerCoord 0 s ω))) *
            (-(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 s ω)) +
          Real.sin (multiWienerCoord 0 s ω) * (-(1 / 2 : ℝ) * Real.cos (multiWienerCoord 1 s ω)) +
          (1 / 2 : ℝ) * Real.exp (Real.sin (multiWienerCoord 0 s ω)) *
            (Real.cos (multiWienerCoord 0 s ω)) ^ 2)
      (fun k s ω ↦
        (Real.cos (multiWienerCoord 1 s ω) + Real.exp (Real.sin (multiWienerCoord 0 s ω))) *
            (if k = 0 then Real.cos (multiWienerCoord 0 s ω) else 0) +
          Real.sin (multiWienerCoord 0 s ω) *
            (if k = 1 then -Real.sin (multiWienerCoord 1 s ω) else 0)) := by
  refine ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin 2) ↦ f 0 0 0) h)⟩, ?_⟩
  let X : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun i t ω ↦
    if i = 0 then Real.sin (multiWienerCoord 0 t ω) else Real.cos (multiWienerCoord 1 t ω)
  let X₀ : Fin 2 → MultiWienerSpace (Fin 2) → ℝ := fun i _ ↦ if i = 0 then 0 else 1
  let b : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun i s ω ↦
    if i = 0 then -(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 s ω)
    else -(1 / 2 : ℝ) * Real.cos (multiWienerCoord 1 s ω)
  let σ : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun i k s ω ↦
    if i = 0 then (if k = 0 then Real.cos (multiWienerCoord 0 s ω) else 0)
    else (if k = 1 then -Real.sin (multiWienerCoord 1 s ω) else 0)
  have hX : ∀ i : Fin 2, IsBoundedMultiItoProcess (X i) (X₀ i) (b i) (σ i) := fun i ↦ by
    fin_cases i
    · simpa [X, X₀, b, σ] using isBoundedMultiItoProcess_sin_multiWienerCoord (κ := Fin 2) 0
    · simpa [X, X₀, b, σ] using isBoundedMultiItoProcess_cos_multiWienerCoord (κ := Fin 2) 1
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1 + Real.exp (x 0)
  have hcomp := IsBoundedMultiItoProcess.comp_contDiff_pi (F := F) hX
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).add
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.exp)
  have hp0 (x : Fin 2 → ℝ) : coordPartial 0 F x = x 1 + Real.exp (x 0) := by
    rw [coordPartial_eq_deriv_update,
      show (fun t : ℝ ↦ F (Function.update x 0 t)) = fun t ↦ t * x 1 + Real.exp t by
        ext t; simp [F]]
    exact (((hasDerivAt_id (x 0)).mul_const (x 1)).add (Real.hasDerivAt_exp (x 0))).deriv |>.trans
      (by ring)
  have hp1 (x : Fin 2 → ℝ) : coordPartial 1 F x = x 0 := by
    rw [coordPartial_eq_deriv_update,
      show (fun t : ℝ ↦ F (Function.update x 1 t)) = fun t ↦ x 0 * t + Real.exp (x 0) by
        ext t; simp [F]]
    exact (((hasDerivAt_id (x 1)).const_mul (x 0)).add_const _).deriv.trans (by ring)
  have hp00 (x : Fin 2 → ℝ) : coordPartial 0 (coordPartial 0 F) x = Real.exp (x 0) := by
    rw [show coordPartial 0 F = fun y ↦ y 1 + Real.exp (y 0) from funext hp0,
      coordPartial_eq_deriv_update,
      show (fun t : ℝ ↦ Function.update x 0 t 1 + Real.exp (Function.update x 0 t 0)) =
        fun t ↦ x 1 + Real.exp t by ext t; simp]
    exact ((Real.hasDerivAt_exp (x 0)).const_add (x 1)).deriv
  have hp01 (x : Fin 2 → ℝ) : coordPartial 0 (coordPartial 1 F) x = 1 := by
    rw [show coordPartial 1 F = fun y ↦ y 0 from funext hp1, coordPartial_eq_deriv_update]; simp
  have hp10 (x : Fin 2 → ℝ) : coordPartial 1 (coordPartial 0 F) x = 1 := by
    rw [show coordPartial 0 F = fun y ↦ y 1 + Real.exp (y 0) from funext hp0,
      coordPartial_eq_deriv_update]; simp
  have hp11 (x : Fin 2 → ℝ) : coordPartial 1 (coordPartial 1 F) x = 0 := by
    rw [show coordPartial 1 F = fun y ↦ y 0 from funext hp1, coordPartial_eq_deriv_update]; simp
  rw [show (fun t (ω : MultiWienerSpace (Fin 2)) ↦ F (fun i ↦ X i t ω)) =
      fun t ω ↦ Real.sin (multiWienerCoord 0 t ω) * Real.cos (multiWienerCoord 1 t ω) +
        Real.exp (Real.sin (multiWienerCoord 0 t ω)) by ext t ω; simp [F, X],
    show (fun (ω : MultiWienerSpace (Fin 2)) ↦ F (fun i ↦ X₀ i ω)) = fun _ ↦ 1 by
      ext ω; simp [F, X₀]] at hcomp
  refine isBoundedMultiItoProcess_congr_drift_diff hcomp (fun s ω ↦ ?_) (fun k s ω ↦ ?_)
  · simp only [Fin.sum_univ_two, hp0, hp1, hp00, hp01, hp10, hp11, X, b, σ]; norm_num; ring
  · simp only [Fin.sum_univ_two, hp0, hp1, X, σ]; norm_num

/-- **Sharpness witness on `MultiWienerSpace (Fin 2)` (dropping the Hessian term)**:
omitting the second-order Itô correction from the bivariate Itô formula on
`F(x) = x_0 x_1 + exp(x_0)` fails `IsBoundedMultiItoProcess` for any diffusion coefficients. -/
theorem exists_not_isBoundedMultiItoProcess_bivariate_no_hessian :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    ∀ d : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ,
    ¬ IsBoundedMultiItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        Real.sin (multiWienerCoord 0 t ω) * Real.cos (multiWienerCoord 1 t ω) +
          Real.exp (Real.sin (multiWienerCoord 0 t ω))) (fun _ ↦ 1)
      (fun s ω ↦
        (Real.cos (multiWienerCoord 1 s ω) + Real.exp (Real.sin (multiWienerCoord 0 s ω))) *
            (-(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 s ω)) +
          Real.sin (multiWienerCoord 0 s ω) * (-(1 / 2 : ℝ) * Real.cos (multiWienerCoord 1 s ω)))
      d := by
  refine ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin 2) ↦ f 0 0 0) h)⟩,
    fun d hbad ↦ not_isBoundedMultiItoProcess_of_drift_strict_lt
      exists_isBoundedMultiItoProcess_bivariate_comp.2 hbad ?_ (fun _ _ ↦ by ring_nf; positivity)
      (fun _ ↦ by simp [multiWienerCoord_zero])⟩
  intro ω
  rw [show (fun s ↦
      ((Real.cos (multiWienerCoord 1 s ω) + Real.exp (Real.sin (multiWienerCoord 0 s ω))) *
          (-(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 s ω)) +
        Real.sin (multiWienerCoord 0 s ω) * (-(1 / 2 : ℝ) * Real.cos (multiWienerCoord 1 s ω)) +
        (1 / 2 : ℝ) * Real.exp (Real.sin (multiWienerCoord 0 s ω)) *
          (Real.cos (multiWienerCoord 0 s ω)) ^ 2) -
      ((Real.cos (multiWienerCoord 1 s ω) + Real.exp (Real.sin (multiWienerCoord 0 s ω))) *
          (-(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 s ω)) +
        Real.sin (multiWienerCoord 0 s ω) * (-(1 / 2 : ℝ) * Real.cos (multiWienerCoord 1 s ω)))) =
      fun s ↦ (1 / 2 : ℝ) * Real.exp (Real.sin (multiWienerCoord 0 s ω)) *
        (Real.cos (multiWienerCoord 0 s ω)) ^ 2 from funext fun s ↦ by ring]
  have hc := continuous_multiWienerCoord (κ := Fin 2) 0 ω
  exact ((continuous_const.mul (Real.continuous_exp.comp (Real.continuous_sin.comp hc))).mul
    ((Real.continuous_cos.comp hc).pow 2))

/-- **Sharpness witness on `MultiWienerSpace (Fin 2)` (dropping off-diagonal mixed partials)**:
keeping only the diagonal second-order Itô terms on `F(x) = x_0 x_1` along
`(sin(W^{(0)}_t), sin(W^{(0)}_t))` fails `IsBoundedMultiItoProcess` for any diffusion
coefficients. -/
theorem exists_not_isBoundedMultiItoProcess_bivariate_no_mixed :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    ∀ d : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ,
    ¬ IsBoundedMultiItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        Real.sin (multiWienerCoord 0 t ω) * Real.sin (multiWienerCoord 0 t ω)) (fun _ ↦ 0)
      (fun s ω ↦
        2 * Real.sin (multiWienerCoord 0 s ω) * (-(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 s ω)))
      d := by
  refine ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin 2) ↦ f 0 0 0) h)⟩,
    fun d hbad ↦ ?_⟩
  have hsq := (isBoundedMultiItoProcess_sin_multiWienerCoord (κ := Fin 2) 0).mul
    (isBoundedMultiItoProcess_sin_multiWienerCoord (κ := Fin 2) 0)
  have hgood : IsBoundedMultiItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        Real.sin (multiWienerCoord 0 t ω) * Real.sin (multiWienerCoord 0 t ω)) (fun _ ↦ 0)
      (fun s ω ↦ 2 * Real.sin (multiWienerCoord 0 s ω) *
          (-(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 s ω)) +
        (Real.cos (multiWienerCoord 0 s ω)) ^ 2)
      (fun k t ω ↦
        Real.sin (multiWienerCoord 0 t ω) *
            (if k = 0 then Real.cos (multiWienerCoord 0 t ω) else 0) +
          Real.sin (multiWienerCoord 0 t ω) *
            (if k = 0 then Real.cos (multiWienerCoord 0 t ω) else 0)) := by
    rw [show (fun (_ : MultiWienerSpace (Fin 2)) ↦ (0 : ℝ) * 0) = fun _ ↦ 0 by ext; simp] at hsq
    refine isBoundedMultiItoProcess_congr_drift_diff hsq (fun s ω ↦ ?_) (fun k s ω ↦ rfl)
    simp only [Fin.sum_univ_two]; norm_num; ring
  refine not_isBoundedMultiItoProcess_of_drift_strict_lt hgood hbad ?_
    (fun _ _ ↦ by ring_nf; positivity) (fun _ ↦ by simp [multiWienerCoord_zero])
  intro ω
  rw [show (fun s ↦ (2 * Real.sin (multiWienerCoord 0 s ω) *
        (-(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 s ω)) +
      (Real.cos (multiWienerCoord 0 s ω)) ^ 2) -
      2 * Real.sin (multiWienerCoord 0 s ω) * (-(1 / 2 : ℝ) * Real.sin (multiWienerCoord 0 s ω))) =
      fun s ↦ (Real.cos (multiWienerCoord 0 s ω)) ^ 2 from funext fun s ↦ by ring]
  exact (Real.continuous_cos.comp (continuous_multiWienerCoord 0 ω)).pow 2

end Witnesses

end ProbabilityTheory

end
