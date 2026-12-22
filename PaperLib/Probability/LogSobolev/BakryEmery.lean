module

public import PaperLib.Probability.LogSobolev.HolleyStroock
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Probability.LogSobolev.Herbst
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Bakry–Émery Logarithmic Sobolev Theorems for Strongly Convex and Exterior-Convex Potentials

Global and exterior-ball Bakry–Émery logarithmic Sobolev theorems for Gibbs measures
`volume.tilted (fun x ↦ -U x)` on finite-dimensional real inner product spaces `E` in Lean with
standard axioms,
using `TauCeti.hasPrekopaLeindler_volume` and `MeasureTheory.Measure.LogSobolevInequality.tilted`:

1. **Hessian criteria and coercivity**: `C²` potentials with `lam * ‖v‖ ^ 2 ≤ D²U(x)(v, v)` are
   `StrongConvexOn univ lam U`; positive strong convexity yields a quadratic lower bound,
   integrability of `exp (-U)`, and probability normalization of `volume.tilted (fun x ↦ -U x)`.
2. **Global Bakry–Émery theorem**: `TauCeti.hasPrekopaLeindler_volume` at weight `θ ∈ (0, 1)` on
   `g * exp (-U)` and `exp (-U)`, a second-order Taylor bound on `log g`, and differentiation at
   `θ = 0+` give the Fisher-information entropy bound and `LogSobolevInequality (1 / lam)`.
3. **Exterior-ball Bakry–Émery theorem**: if `U` is `C²` and strongly convex outside `‖x‖ > R`,
   a bounded smooth radial perturbation `b x = f (‖x‖ ^ 2 / 2)` built from `Real.smoothTransition`
   makes `U + b` globally `(lam / 2)`-strongly convex, transferring LSI via Holley–Stroock.
4. **Domain-authentic `[Nontrivial]` witnesses**: `‖x‖ ^ 2` satisfies `LSI (1 / 2)`; the quartic
   double-well `(1 - ‖x‖ ^ 2) ^ 2` fails global convexity on `[Nontrivial E]` yet satisfies LSI;
   `√(1 + x ^ 2)` on `ℝ` is `C^∞` and strictly convex yet fails `LSI C` for every `C : ℝ`.

## Main declarations

* Hessian & coercivity: `strongConvexOn_univ_of_fderiv2_ge`, `strongConvexOn_univ_of_deriv2_ge`,
  `exists_quadratic_le_of_strongConvexOn`, `integrable_exp_neg_of_strongConvexOn`,
  `isProbabilityMeasure_tilted_neg_of_strongConvexOn` (in `MeasureTheory.Measure`).
* Global Bakry–Émery: `entropy_le_div_fisher_of_strongConvexOn`,
  `logSobolevInequality_tilted_of_strongConvexOn`, `logSobolevConstant_tilted_le_of_strongConvexOn`,
  `poincareInequality_tilted_of_strongConvexOn`, `logSobolevInequality_tilted_of_fderiv2_ge`,
  `logSobolevConstant_tilted_le_of_fderiv2_ge`, `logSobolevInequality_tilted_of_deriv2_ge`,
  `logSobolevInequality_tilted_of_strongConvexOn_add_bounded`.
* Exterior-ball Bakry–Émery:
  `exists_bounded_perturbation_strongConvexOn_of_fderiv2_ge_exterior`,
  `integrable_exp_neg_of_fderiv2_ge_exterior`,
  `isProbabilityMeasure_tilted_neg_of_fderiv2_ge_exterior`,
  `logSobolevInequality_tilted_of_fderiv2_ge_exterior`,
  `logSobolevConstant_tilted_lt_top_of_fderiv2_ge_exterior`,
  `poincareInequality_tilted_of_fderiv2_ge_exterior`,
  `logSobolevInequality_tilted_of_deriv2_ge_exterior`.
* Witnesses: `logSobolevInequality_tilted_norm_sq`, `not_convexOn_doubleWell`,
  `logSobolevInequality_tilted_doubleWell`, `isProbabilityMeasure_tilted_sqrt_one_add_sq`,
  `not_logSobolevInequality_tilted_sqrt_one_add_sq`,
  `exists_nontrivial_bakryEmery_doubleWell_and_not`.

## References

* Patrick Chao, Edgar Dobriban, *Minimax Statistical Estimation under Wasserstein
  Contamination*, arXiv:2308.01853 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory.Measure

/-! ### Part 1: Hessian criteria for strong convexity and Gibbs integrability -/

section StrongConvexityAndIntegrability

private lemma fderiv2_real_apply {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (x v : ℝ) :
    fderiv ℝ (fderiv ℝ U) x v v = deriv (deriv U) x * v ^ 2 := by
  have hU2 : Differentiable ℝ (deriv U) := (hU.deriv' (n := 1)).differentiable one_ne_zero
  have hfd : fderiv ℝ U = fun z ↦ deriv U z • ContinuousLinearMap.id ℝ ℝ := by
    ext z; simp [smul_eq_mul, mul_comm]
  rw [hfd, ((hU2 x).hasDerivAt.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring

private lemma continuous_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : E → ℝ} {lam : ℝ}
    (hU : StrongConvexOn univ lam U) : Continuous U := by
  by_cases hlam : 0 ≤ lam
  · exact continuousOn_univ.mp ((hU.convexOn fun _ ↦ by positivity).continuousOn isOpen_univ)
  · rw [strongConvexOn_iff_convex] at hU
    exact (continuousOn_univ.mp (hU.continuousOn isOpen_univ) |>.add
      (by fun_prop : Continuous fun x : E ↦ lam / 2 * ‖x‖ ^ 2)).congr fun x ↦ by
        dsimp only [Pi.add_apply]; ring

/-- **Second-order Hessian criterion for global strong convexity**: on any real inner product space
`E`, if `U : E → ℝ` is `C²` and `lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v` for all `x, v : E`,
then `StrongConvexOn univ lam U`. -/
theorem strongConvexOn_univ_of_fderiv2_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : E → ℝ} {lam : ℝ} (hU : ContDiff ℝ 2 U)
    (hhess : ∀ x v : E, lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    StrongConvexOn univ lam U := by
  rw [strongConvexOn_iff_convex]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let v : E := y - x; let γ : ℝ → E := fun t ↦ x + t • v
  let ψ : ℝ → ℝ := fun t ↦ U (γ t) - (lam / 2) * ‖γ t‖ ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ U (γ t) v - lam * (⟪x, v⟫_ℝ + ‖v‖ ^ 2 * t)
  have hγ (t : ℝ) : HasDerivAt γ v t :=
    (((hasDerivAt_id' t).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hU1 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hU2 : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hnorm_sq (t : ℝ) : ‖γ t‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * t + ‖v‖ ^ 2 * t ^ 2 := by
    dsimp only [γ]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (ψ' t) t := by
    have h2 : HasDerivAt (fun s ↦ (lam / 2) * ‖γ s‖ ^ 2) (lam * (⟪x, v⟫_ℝ + ‖v‖ ^ 2 * t)) t := by
      rw [show (fun s ↦ (lam / 2) * ‖γ s‖ ^ 2) =
          fun s ↦ (lam / 2) * (‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * s + ‖v‖ ^ 2 * s ^ 2) from
        funext fun s ↦ by rw [hnorm_sq s]]
      exact ((((hasDerivAt_id t).const_mul (2 * ⟪x, v⟫_ℝ)).const_add (‖x‖ ^ 2)).add
        (((hasDerivAt_id t).pow 2).const_mul (‖v‖ ^ 2)) |>.const_mul (lam / 2)).congr_deriv
        (by simp; ring)
    exact ((hU1 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)).sub h2
  have hψ'_deriv (t : ℝ) : HasDerivAt ψ' (fderiv ℝ (fderiv ℝ U) (γ t) v v - lam * ‖v‖ ^ 2) t :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((hU2 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t))).sub
      (((((hasDerivAt_id t).const_mul (‖v‖ ^ 2)).const_add ⟪x, v⟫_ℝ).const_mul lam).congr_deriv
        (by simp))
  have hψ_conv : ConvexOn ℝ univ ψ := convexOn_of_hasDerivWithinAt2_nonneg (f' := ψ')
    (f'' := fun t ↦ fderiv ℝ (fderiv ℝ U) (γ t) v v - lam * ‖v‖ ^ 2) convex_univ
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt) (fun t _ ↦ (hψ'_deriv t).hasDerivWithinAt)
    fun t _ ↦ sub_nonneg.mpr (hhess (γ t) v)
  have hγb : γ (a * 0 + b * 1) = a • x + b • y := by
    dsimp only [γ, v]; have : a = 1 - b := by linarith
    simp only [mul_zero, zero_add, mul_one]; rw [this]; module
  simpa only [ψ, show γ 0 = x by simp [γ], show γ 1 = y by simp [γ, v], hγb, smul_eq_mul]
    using hψ_conv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab

/-- **One-dimensional second-derivative criterion for global strong convexity**: if `U : ℝ → ℝ` is
`C²` and `∀ x, lam ≤ deriv (deriv U) x`, then `StrongConvexOn univ lam U`. -/
theorem strongConvexOn_univ_of_deriv2_ge {U : ℝ → ℝ} {lam : ℝ} (hU : ContDiff ℝ 2 U)
    (hhess : ∀ x : ℝ, lam ≤ deriv (deriv U) x) : StrongConvexOn univ lam U := by
  refine strongConvexOn_univ_of_fderiv2_ge hU fun x v ↦ ?_
  rw [fderiv2_real_apply hU x v, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hhess x) (sq_nonneg v)

/-- **Quadratic coercivity lower bound**: on finite-dimensional `E`, `StrongConvexOn univ lam U`
admits `A, B : ℝ` with `(lam / 2) * ‖x‖ ^ 2 - A * ‖x‖ - B ≤ U x` for all `x : E`. -/
theorem exists_quadratic_le_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : E → ℝ} {lam : ℝ}
    (hU : StrongConvexOn univ lam U) :
    ∃ A B : ℝ, ∀ x : E, (lam / 2) * ‖x‖ ^ 2 - A * ‖x‖ - B ≤ U x := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (continuous_of_strongConvexOn hU).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (U 0)).trans (hM 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨M + |U 0| + |lam| / 2, M + |U 0| + |lam| / 2, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have hx_b : x ∈ Metric.closedBall (0 : E) 1 :=
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx)
    have hUx : -M ≤ U x := (abs_le.mp (by simpa [Real.norm_eq_abs] using hM x hx_b)).1
    have hlam_bound : (lam / 2) * ‖x‖ ^ 2 ≤ |lam| / 2 :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self lam) zero_le_two)
        (sq_nonneg _)).trans ((mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x])
        (by positivity)).trans_eq (mul_one _))
    have hAn : 0 ≤ (M + |U 0| + |lam| / 2) * ‖x‖ := by positivity
    linarith [abs_nonneg (U 0)]
  · let t : ℝ := ‖x‖⁻¹; have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx
    have hconv := hU.2 (mem_univ x) (mem_univ (0 : E)) (inv_nonneg.mpr hx0.le)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le)) (add_sub_cancel t 1)
    simp only [smul_zero, add_zero, sub_zero, smul_eq_mul] at hconv
    have hpt_norm : ‖t • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx0.le),
        inv_mul_cancel₀ hx0.ne']
    have hpt_ball : t • x ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hpt_norm]
    have hpt_lb : -M ≤ U (t • x) :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using hM (t • x) hpt_ball)).1
    have hmul := mul_le_mul_of_nonneg_left (hpt_lb.trans hconv) hx0.le
    have ht_mul : ‖x‖ * t = 1 := mul_inv_cancel₀ hx0.ne'
    have hrew : ‖x‖ * (t * U x + (1 - ‖x‖⁻¹) * U 0 - t * (1 - ‖x‖⁻¹) * (lam / 2 * ‖x‖ ^ 2)) =
        U x + (‖x‖ - 1) * U 0 - (lam / 2) * ‖x‖ ^ 2 + (lam / 2) * ‖x‖ := by
      change ‖x‖ * (t * U x + (1 - t) * U 0 - t * (1 - t) * (lam / 2 * ‖x‖ ^ 2)) = _
      calc ‖x‖ * (t * U x + (1 - t) * U 0 - t * (1 - t) * (lam / 2 * ‖x‖ ^ 2))
          = (‖x‖ * t) * U x + (‖x‖ - ‖x‖ * t) * U 0 -
              (lam / 2) * ((‖x‖ * t) * (‖x‖ - ‖x‖ * t) * ‖x‖) := by ring
        _ = U x + (‖x‖ - 1) * U 0 - (lam / 2) * ‖x‖ ^ 2 + (lam / 2) * ‖x‖ := by rw [ht_mul]; ring
    rw [hrew, mul_neg, mul_comm ‖x‖ M] at hmul
    have hu0 : (‖x‖ - 1) * U 0 ≤ |U 0| * ‖x‖ + |U 0| := by
      linarith [mul_le_mul_of_nonneg_left (le_abs_self (U 0)) (sub_nonneg.mpr hx.le),
        abs_nonneg (U 0)]
    have hlam1 : (lam / 2) * ‖x‖ ≤ (|lam| / 2) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self lam) zero_le_two)
        (norm_nonneg x)
    rw [add_mul, add_mul]; linarith [hmul, hu0, hlam1, hM0, (by positivity : 0 ≤ |lam| / 2)]

/-- **Integrability of strongly log-concave Gibbs densities**: if `U : E → ℝ` is `StrongConvexOn`
on `univ` with `0 < lam`, then `fun x ↦ Real.exp (-U x)` is integrable against `volume` on `E`. -/
theorem integrable_exp_neg_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : StrongConvexOn univ lam U) (hlam : 0 < lam) :
    Integrable (fun x : E ↦ Real.exp (-U x)) volume := by
  obtain ⟨A, B, hquad⟩ := exists_quadratic_le_of_strongConvexOn hU
  let C : ℝ := (A + 1) ^ 2 / (2 * lam) + B
  have hlin (x : E) : ‖x‖ - C ≤ U x := by
    have hsq : 0 ≤ (lam / 2) * (‖x‖ - (A + 1) / lam) ^ 2 := by positivity
    have heq : (lam / 2) * (‖x‖ - (A + 1) / lam) ^ 2 =
        (lam / 2) * ‖x‖ ^ 2 - (A + 1) * ‖x‖ + (A + 1) ^ 2 / (2 * lam) := by
      field_simp [hlam.ne']; ring
    linarith [hquad x]
  refine ((TauCeti.integrable_exp_neg_mul_norm (volume : Measure E) one_pos).const_mul
    (Real.exp C)).mono'
    (Real.continuous_exp.comp (continuous_of_strongConvexOn hU).neg).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hlin x])

/-- **Probability normalization for strongly log-concave Gibbs measures**: if `U : E → ℝ` is
`StrongConvexOn` on `univ` with `0 < lam`, then `volume.tilted (fun x ↦ -U x)` is a probability
measure. -/
theorem isProbabilityMeasure_tilted_neg_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : StrongConvexOn univ lam U) (hlam : 0 < lam) :
    IsProbabilityMeasure ((volume : Measure E).tilted (fun x ↦ -U x)) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_of_strongConvexOn hU hlam)

end StrongConvexityAndIntegrability

/-! ### Part 2: Global Bakry–Émery theorem via Prékopa–Leindler -/

section GlobalBakryEmery

private lemma taylor_second_order_upper_of_fderiv2_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₂ : ∀ y : E, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M₂) (z w : E) {s : ℝ} (hs : 0 ≤ s) :
    φ (z + s • w) ≤ φ z + s * fderiv ℝ φ z w + (M₂ / 2) * s ^ 2 * ‖w‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ z + t • w
  let F : ℝ → ℝ := fun t ↦ φ z + t * fderiv ℝ φ z w + (M₂ / 2) * t ^ 2 * ‖w‖ ^ 2 - φ (γ t)
  let F' : ℝ → ℝ := fun t ↦ fderiv ℝ φ z w + M₂ * t * ‖w‖ ^ 2 - fderiv ℝ φ (γ t) w
  let F'' : ℝ → ℝ := fun t ↦ M₂ * ‖w‖ ^ 2 - fderiv ℝ (fderiv ℝ φ) (γ t) w w
  have hγ (t : ℝ) : HasDerivAt γ w t :=
    (((hasDerivAt_id' t).smul_const w).const_add z).congr_deriv (one_smul ℝ w)
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hF_deriv (t : ℝ) : HasDerivAt F (F' t) t :=
    ((((((hasDerivAt_id t).mul_const (fderiv ℝ φ z w)).const_add (φ z)).add
      ((((hasDerivAt_id t).pow 2).const_mul (M₂ / 2)).mul_const (‖w‖ ^ 2))).sub
      ((hφ1 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t))).congr_deriv
      (by dsimp [F']; simp only [pow_one, mul_one]; ring))
  have hF'_deriv (t : ℝ) : HasDerivAt F' (F'' t) t :=
    (((((hasDerivAt_id t).const_mul M₂).mul_const (‖w‖ ^ 2)).const_add (fderiv ℝ φ z w)).sub
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t
        ((hφ2 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)))).congr_deriv
      (by dsimp [F'']; simp only [mul_one])
  have hF'_mono : MonotoneOn F' (Icc 0 s) := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
    (fun t _ ↦ (hF'_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hF'_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
      rw [(hF'_deriv t).deriv]
      have hb : fderiv ℝ (fderiv ℝ φ) (γ t) w w ≤ M₂ * ‖w‖ ^ 2 :=
        ((Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ w)).trans
          ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg w)).trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM₂ (γ t)) (norm_nonneg w))
              (norm_nonneg w)).trans_eq (by ring)))
      dsimp [F'']; linarith
  have hF_mono : MonotoneOn F (Icc 0 s) := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
    (fun t _ ↦ (hF_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hF_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hF_deriv t).deriv]
      simpa [F', γ] using hF'_mono (left_mem_Icc.mpr hs) (interior_subset ht) (interior_subset ht).1
  have hFs := hF_mono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  dsimp [F, γ] at hFs
  simp only [zero_mul, zero_pow two_ne_zero, mul_zero, add_zero, zero_smul, sub_self] at hFs
  linarith

/-- **Fisher-information inequality for strongly log-concave Gibbs measures**: if `U : E → ℝ` is
`lam`-strongly convex on `univ` (`0 < lam`), then for any strictly positive `C²` function `g`
bounded above and away from zero whose logarithm has uniformly bounded first and second Fréchet
derivatives, `μ.entropy g ≤ (1 / (2 * lam)) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂μ` where
`μ = volume.tilted (fun x ↦ -U x)`. -/
theorem entropy_le_div_fisher_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : StrongConvexOn univ lam U) (hlam : 0 < lam)
    {g : E → ℝ} {ε M₀ M₁ M₂ : ℝ} (hε : 0 < ε) (hg_low : ∀ x, ε ^ 2 ≤ g x)
    (hg_upp : ∀ x, g x ≤ M₀) (hφ_c2 : ContDiff ℝ 2 (fun x ↦ Real.log (g x)))
    (hM₁ : ∀ x, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x‖ ≤ M₂) :
    ((volume : Measure E).tilted (fun x ↦ -U x)).entropy g ≤ (1 / (2 * lam)) *
      ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂((volume : Measure E).tilted (fun x ↦ -U x)) := by
  let μ : Measure E := (volume : Measure E).tilted (fun x ↦ -U x)
  have hexpU := integrable_exp_neg_of_strongConvexOn hU hlam
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hexpU
  let Z : ℝ := ∫ x, Real.exp (-U x) ∂volume
  have hZ_pos : 0 < Z := integral_exp_pos hexpU
  have hUc := continuous_of_strongConvexOn hU
  let φ : E → ℝ := fun x ↦ Real.log (g x)
  have hg_pos (x : E) : 0 < g x := lt_of_lt_of_le (sq_pos_of_pos hε) (hg_low x)
  have hφ_exp (x : E) : Real.exp (φ x) = g x := Real.exp_log (hg_pos x)
  have hg_cont : Continuous g := by
    rw [show g = fun x ↦ Real.exp (φ x) from funext fun x ↦ (hφ_exp x).symm]
    exact Real.continuous_exp.comp hφ_c2.continuous
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hM₂ 0)
  have hM₀_pos : 0 < M₀ := (hg_pos 0).trans_le (hg_upp 0)
  let L₀ : ℝ := max |Real.log (ε ^ 2)| |Real.log M₀|
  have hφ_bdd (x : E) : |φ x| ≤ L₀ := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (Real.log_le_log (sq_pos_of_pos hε) (hg_low x))),
      (Real.log_le_log (hg_pos x) (hg_upp x)).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let θ₁ : ℝ := min (1 / 2 : ℝ) (lam / (2 * (M₂ + 1)))
  have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hlam_sub {θ : ℝ} (hθ : θ ∈ Metric.ball (0 : ℝ) θ₁) : lam / 2 < lam - M₂ * θ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ
    have h2 : M₂ * |θ| < lam / 2 := (mul_le_mul_of_nonneg_left
      (hθ.trans_le (min_le_right _ _)).le hM₂_nn).trans_lt (by
        calc M₂ * (lam / (2 * (M₂ + 1))) < (M₂ + 1) * (lam / (2 * (M₂ + 1))) := by gcongr; linarith
          _ = lam / 2 := by field_simp [(by positivity : M₂ + 1 ≠ 0)])
    linarith [neg_le_abs θ, mul_le_mul_of_nonneg_left (le_abs_self θ) hM₂_nn, le_abs_self (M₂ * θ)]
  let A : ℝ → ℝ := fun θ ↦ θ / (2 * (lam - M₂ * θ))
  let F : ℝ → E → ℝ := fun θ z ↦ Real.exp ((1 - θ) * (φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2))
  have hgrad_cont : Continuous (fun z ↦ ‖fderiv ℝ φ z‖ ^ 2) :=
    ((hφ_c2.continuous_fderiv (by simp)).norm).pow 2
  have hg_tilted_int : Integrable g μ := Integrable.of_bound hg_cont.aestronglyMeasurable M₀
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_pos (hg_pos x)]; exact hg_upp x)
  have hg_int_pos : 0 < ∫ x, g x ∂μ := (sq_pos_of_pos hε).trans_le
    ((by simp : ∫ _, ε ^ 2 ∂μ = ε ^ 2).symm.trans_le (integral_mono (integrable_const _)
      hg_tilted_int hg_low))
  have hPL_bound {θ : ℝ} (hθ_pos : 0 < θ) (hθ_ball : θ ∈ Metric.ball (0 : ℝ) θ₁) :
      (∫ x, g x ∂μ) ^ (1 - θ) ≤ ∫ z, F θ z ∂μ := by
    have hθ_lt1 : θ < 1 := by
      have := Metric.mem_ball.mp hθ_ball; rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self θ).trans_lt (this.trans_le ((min_le_left _ _).trans (by norm_num)))
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
    have hlamθ : 0 < lam - M₂ * θ := (by positivity : 0 < lam / 2).trans (hlam_sub hθ_ball)
    let f₁ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x * Real.exp (-U x))
    let f₂ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-U y))
    let h_θ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-U z) * F θ z)
    have hf₁_meas : Measurable f₁ :=
      (hg_cont.mul (Real.continuous_exp.comp hUc.neg)).measurable.ennreal_ofReal
    have hf₂_meas : Measurable f₂ := (Real.continuous_exp.comp hUc.neg).measurable.ennreal_ofReal
    have hh_meas : Measurable h_θ := ((Real.continuous_exp.comp hUc.neg).mul
      (Real.continuous_exp.comp (continuous_const.mul (hφ_c2.continuous.add
        (continuous_const.mul hgrad_cont))))).measurable.ennreal_ofReal
    have hpt (x y : E) : f₁ x ^ (1 - θ) * f₂ y ^ θ ≤ h_θ ((1 - θ) • x + θ • y) := by
      let z : E := (1 - θ) • x + θ • y; let w : E := x - y
      have hxz : x = z + θ • w := by dsimp [z, w]; module
      have hU_sc := hU.2 (mem_univ x) (mem_univ y) h1θ_pos.le hθ_pos.le (sub_add_cancel 1 θ)
      dsimp only [smul_eq_mul] at hU_sc
      have hφ_tay := taylor_second_order_upper_of_fderiv2_le hφ_c2 hM₂ z w hθ_pos.le
      rw [← hxz] at hφ_tay
      have hlin : fderiv ℝ φ z w ≤ ‖fderiv ℝ φ z‖ * ‖w‖ :=
        (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ w)
      have hcomp_sq : ‖fderiv ℝ φ z‖ * ‖w‖ - ((lam - M₂ * θ) / 2) * ‖w‖ ^ 2 ≤
          ‖fderiv ℝ φ z‖ ^ 2 / (2 * (lam - M₂ * θ)) := by
        have hsq : 0 ≤ ((lam - M₂ * θ) / 2) * (‖w‖ - ‖fderiv ℝ φ z‖ / (lam - M₂ * θ)) ^ 2 := by
          positivity
        have heq : ((lam - M₂ * θ) / 2) * (‖w‖ - ‖fderiv ℝ φ z‖ / (lam - M₂ * θ)) ^ 2 =
            ‖fderiv ℝ φ z‖ ^ 2 / (2 * (lam - M₂ * θ)) -
              (‖fderiv ℝ φ z‖ * ‖w‖ - ((lam - M₂ * θ) / 2) * ‖w‖ ^ 2) := by
          field_simp [hlamθ.ne']; ring
        linarith
      have h1 : (1 - θ) * φ x ≤ (1 - θ) *
          (φ z + θ * (‖fderiv ℝ φ z‖ * ‖w‖) + (M₂ / 2) * θ ^ 2 * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hφ_tay, hlin]) h1θ_pos.le
      have h2 : -((1 - θ) * U x + θ * U y) ≤ -U z - (lam / 2) * (1 - θ) * θ * ‖w‖ ^ 2 := by
        dsimp [z, w]; linarith [hU_sc]
      have h3 : (1 - θ) * (θ * (‖fderiv ℝ φ z‖ * ‖w‖) + (M₂ / 2) * θ ^ 2 * ‖w‖ ^ 2) -
          (lam / 2) * (1 - θ) * θ * ‖w‖ ^ 2 =
          ((1 - θ) * θ) * (‖fderiv ℝ φ z‖ * ‖w‖ - ((lam - M₂ * θ) / 2) * ‖w‖ ^ 2) := by ring
      have h4 : ((1 - θ) * θ) * (‖fderiv ℝ φ z‖ ^ 2 / (2 * (lam - M₂ * θ))) =
          (1 - θ) * (A θ * ‖fderiv ℝ φ z‖ ^ 2) := by dsimp [A]; ring
      have h5 := mul_le_mul_of_nonneg_left hcomp_sq (mul_nonneg h1θ_pos.le hθ_pos.le)
      have hf₁_eq : f₁ x = ENNReal.ofReal (Real.exp (φ x - U x)) := by
        simp only [f₁, Real.exp_sub, hφ_exp, div_eq_mul_inv, Real.exp_neg]
      have hh_eq : h_θ z = ENNReal.ofReal
          (Real.exp (-U z + (1 - θ) * (φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2))) := by
        simp only [h_θ, F, Real.exp_add]
      rw [hf₁_eq, hh_eq, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le h1θ_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hθ_pos.le,
        ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    have hPL := (hasPrekopaLeindler_def (volume : Measure E) θ).mp
      (TauCeti.hasPrekopaLeindler_volume E hθ_pos.le hθ_lt1.le) hf₁_meas hf₂_meas hh_meas hpt
    have hf₁_int : Integrable (fun x ↦ g x * Real.exp (-U x)) volume :=
      (hexpU.const_mul M₀).mono'
        (hg_cont.mul (Real.continuous_exp.comp hUc.neg)).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_pos x).le (Real.exp_pos _).le)]
          exact mul_le_mul_of_nonneg_right (hg_upp x) (Real.exp_pos _).le)
    obtain ⟨Cθ, hCθ⟩ : ∃ Cθ, ∀ z, F θ z ≤ Cθ := by
      refine ⟨Real.exp (L₀ + (θ₁ / lam) * M₁ ^ 2), fun z ↦ Real.exp_le_exp.mpr ?_⟩
      have h0 : |θ| < θ₁ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hθ_ball
      have hA_le : |A θ| ≤ θ₁ / lam := by
        dsimp [A]
        rw [abs_div, abs_of_pos (by linarith [hlam_sub hθ_ball] : 0 < 2 * (lam - M₂ * θ))]
        exact div_le_div₀ hθ₁_pos.le h0.le hlam (by linarith [hlam_sub hθ_ball])
      have hinner : φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2 ≤ L₀ + (θ₁ / lam) * M₁ ^ 2 := by
        linarith [(le_abs_self _).trans (hφ_bdd z), mul_le_mul ((le_abs_self _).trans hA_le)
          (pow_le_pow_left₀ (norm_nonneg _) (hM₁ z) 2) (sq_nonneg _) (by positivity)]
      exact (mul_le_mul_of_nonneg_left hinner h1θ_pos.le).trans
        ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (one_mul _))
    have hh_int : Integrable (fun z ↦ Real.exp (-U z) * F θ z) volume :=
      (hexpU.const_mul Cθ).mono'
        ((Real.continuous_exp.comp hUc.neg).mul (Real.continuous_exp.comp (continuous_const.mul
          (hφ_c2.continuous.add (continuous_const.mul hgrad_cont))))).aestronglyMeasurable
        (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), mul_comm Cθ]
          exact mul_le_mul_of_nonneg_left (hCθ z) (Real.exp_pos _).le)
    have h_tilt (w : E → ℝ) (hw_pos : ∀ z, 0 ≤ w z)
        (hw_int : Integrable (fun z ↦ w z * Real.exp (-U z)) volume) :
        ∫⁻ z, ENNReal.ofReal (w z * Real.exp (-U z)) ∂volume =
          ENNReal.ofReal (Z * ∫ z, w z ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hw_int
        (.of_forall fun z ↦ mul_nonneg (hw_pos z) (Real.exp_pos _).le)]
      congr 1; have hit := integral_tilted (μ := (volume : Measure E)) (fun x ↦ -U x) w
      simp only [smul_eq_mul] at hit
      have heq : (fun z ↦ (Real.exp (-U z) / Z) * w z) =
          fun z ↦ Z⁻¹ * (w z * Real.exp (-U z)) := funext fun z ↦ by ring
      rw [hit, heq, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]
    rw [show ∫⁻ x, f₁ x ∂volume = ENNReal.ofReal (Z * ∫ z, g z ∂μ) from
        h_tilt g (fun x ↦ (hg_pos x).le) hf₁_int,
      show ∫⁻ y, f₂ y ∂volume = ENNReal.ofReal Z from
        (ofReal_integral_eq_lintegral_ofReal hexpU (.of_forall fun _ ↦ (Real.exp_pos _).le)).symm,
      show ∫⁻ z, h_θ z ∂volume = ENNReal.ofReal (Z * ∫ z, F θ z ∂μ) by
        simpa only [h_θ, mul_comm (Real.exp _)] using h_tilt (F θ)
          (fun z ↦ (Real.exp_pos _).le) (hh_int.congr (.of_forall fun z ↦ mul_comm _ _))] at hPL
    change ENNReal.ofReal (Z * ∫ z, g z ∂μ) ^ (1 - θ) * ENNReal.ofReal Z ^ θ ≤
      ENNReal.ofReal (Z * ∫ z, F θ z ∂μ) at hPL
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_pos hZ_pos hg_int_pos).le h1θ_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hZ_pos.le hθ_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hZ_pos hg_int_pos).le _)] at hPL
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hZ_pos.le (integral_nonneg fun _ ↦
      (Real.exp_pos _).le))).mp hPL
    rw [Real.mul_rpow hZ_pos.le hg_int_pos.le, mul_assoc, mul_comm ((∫ x, g x ∂μ) ^ (1 - θ)),
      ← mul_assoc, ← Real.rpow_add hZ_pos, sub_add_cancel, Real.rpow_one] at hreal
    exact le_of_mul_le_mul_left hreal hZ_pos
  let L : ℝ → ℝ := fun θ ↦ (∫ x, g x ∂μ) ^ (1 - θ)
  have hL_deriv : HasDerivAt L (-(∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ)) 0 := by
    rw [show L = fun θ ↦ Real.exp ((1 - θ) * Real.log (∫ x, g x ∂μ)) by
      ext θ; dsimp only [L]; rw [Real.rpow_def_of_pos hg_int_pos, mul_comm]]
    refine ((((hasDerivAt_id 0).const_sub (1 : ℝ)).mul_const
      (Real.log (∫ x, g x ∂μ))).exp).congr_deriv ?_
    simp only [sub_zero, one_mul, Real.exp_log hg_int_pos, id_eq]; ring
  let A' : ℝ → ℝ := fun θ ↦ lam / (2 * (lam - M₂ * θ) ^ 2)
  have hA_deriv {θ : ℝ} (hθ : θ ∈ Metric.ball (0 : ℝ) θ₁) : HasDerivAt A (A' θ) θ := by
    have hlamθ : lam - M₂ * θ ≠ 0 := ((by positivity : 0 < lam / 2).trans (hlam_sub hθ)).ne'
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (lam - M₂ * t)) (-2 * M₂) θ :=
      (((hasDerivAt_const θ lam).sub ((hasDerivAt_id θ).const_mul M₂)).const_mul 2).congr_deriv
        (by ring)
    refine ((hasDerivAt_id θ).div hden (by positivity : 2 * (lam - M₂ * θ) ≠ 0)).congr_deriv ?_
    dsimp [A']; field_simp [hlamθ]; ring
  let F' : ℝ → E → ℝ := fun θ z ↦
    F θ z * (-(φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2) + (1 - θ) * A' θ * ‖fderiv ℝ φ z‖ ^ 2)
  let B₀ : ℝ := Real.exp ((1 + θ₁) * (L₀ + (θ₁ / lam) * M₁ ^ 2)) *
    ((L₀ + (θ₁ / lam) * M₁ ^ 2) + (1 + θ₁) * (2 / lam) * M₁ ^ 2)
  have hR_deriv : HasDerivAt (fun θ ↦ ∫ z, F θ z ∂μ) (∫ z, F' 0 z ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := F) (F' := F') (x₀ := 0) (bound := fun _ ↦ B₀) (s := Metric.ball (0 : ℝ) θ₁)
      (Metric.ball_mem_nhds 0 hθ₁_pos) ?_ ?_ ?_ ?_ (integrable_const B₀) ?_).2
    · filter_upwards with θ
      exact (Real.continuous_exp.comp (continuous_const.mul
        (hφ_c2.continuous.add (continuous_const.mul hgrad_cont)))).aestronglyMeasurable
    · refine Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul
        (hφ_c2.continuous.add (continuous_const.mul hgrad_cont)))).aestronglyMeasurable M₀
        (.of_forall fun z ↦ by
          simp only [F, A, sub_zero, one_mul, zero_div, zero_mul, add_zero, hφ_exp,
            Real.norm_eq_abs, abs_of_pos (hg_pos z)]; exact hg_upp z)
    · exact ((Real.continuous_exp.comp (continuous_const.mul
        (hφ_c2.continuous.add (continuous_const.mul hgrad_cont)))).mul
        (((hφ_c2.continuous.add (continuous_const.mul hgrad_cont)).neg).add
          (continuous_const.mul hgrad_cont))).aestronglyMeasurable
    · filter_upwards with z θ hθ
      have hθ_abs : |θ| < θ₁ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hθ
      have h1θ_abs : |1 - θ| ≤ 1 + θ₁ := (abs_sub (1 : ℝ) θ).trans (by simp; linarith)
      have hlam_low := hlam_sub hθ
      have hA_abs : |A θ| ≤ θ₁ / lam := by
        dsimp [A]; rw [abs_div, abs_of_pos (by linarith : 0 < 2 * (lam - M₂ * θ))]
        exact div_le_div₀ hθ₁_pos.le hθ_abs.le hlam (by linarith)
      have hA'_abs : |A' θ| ≤ 2 / lam := by
        dsimp [A']; rw [abs_of_nonneg (by positivity)]
        have hsq : lam ^ 2 / 4 ≤ (lam - M₂ * θ) ^ 2 := by nlinarith
        calc lam / (2 * (lam - M₂ * θ) ^ 2)
            ≤ lam / (2 * (lam ^ 2 / 4)) :=
              div_le_div_of_nonneg_left hlam.le (by positivity) (by linarith)
          _ = 2 / lam := by field_simp [hlam.ne']; ring
      have harg1 : |φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2| ≤ L₀ + (θ₁ / lam) * M₁ ^ 2 :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ φ z‖)]
          exact add_le_add (hφ_bdd z) (mul_le_mul hA_abs
            (pow_le_pow_left₀ (norm_nonneg _) (hM₁ z) 2) (sq_nonneg _) (by positivity)))
      have hF_abs : F θ z ≤ Real.exp ((1 + θ₁) * (L₀ + (θ₁ / lam) * M₁ ^ 2)) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul h1θ_abs harg1 (abs_nonneg _) (by positivity))))
      have hder_abs : |-(φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2) + (1 - θ) * A' θ * ‖fderiv ℝ φ z‖ ^ 2|
            ≤ (L₀ + (θ₁ / lam) * M₁ ^ 2) + (1 + θ₁) * (2 / lam) * M₁ ^ 2 :=
        (abs_add_le _ _).trans (by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ φ z‖)]
          exact add_le_add harg1 (mul_le_mul (mul_le_mul h1θ_abs hA'_abs (abs_nonneg _)
            (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) (hM₁ z) 2) (sq_nonneg _)
            (by positivity)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hF_abs hder_abs (abs_nonneg _) (Real.exp_pos _).le
    · filter_upwards with z θ hθ
      refine ((((hasDerivAt_id θ).const_sub (1 : ℝ)).mul
        (((hA_deriv hθ).mul_const (‖fderiv ℝ φ z‖ ^ 2)).const_add (φ z))).exp).congr_deriv ?_
      dsimp only [F, F']; simp only [Pi.mul_apply, id_eq]; ring
  have hzero_val : ∫ z, F 0 z ∂μ - L 0 = 0 := by
    have hF0 : F 0 = g := by ext z; simp [F, A, hφ_exp]
    simp only [hF0, L, sub_zero, Real.rpow_one, sub_self]
  have hderiv_nn := ge_of_tendsto (hR_deriv.sub hL_deriv).tendsto_slope_zero_right
    (((Filter.eventually_of_mem (Ioo_mem_nhdsGT hθ₁_pos) fun θ hθ ↦ sub_nonneg.mpr
      (hPL_bound hθ.1 (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]; exact
        hθ.2))).and self_mem_nhdsWithin).mono fun θ ⟨h1, h2⟩ ↦ by
      simp only [Pi.sub_apply, zero_add, hzero_val, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr h2.le) h1)
  have hfderiv_φ_eq (z : E) : fderiv ℝ φ z = (g z)⁻¹ • fderiv ℝ g z := by
    have hg_at : DifferentiableAt ℝ g z := by
      rw [show g = fun y ↦ Real.exp (φ y) from funext fun y ↦ (hφ_exp y).symm]
      exact (hφ_c2.differentiable (by norm_num) z).exp
    simpa [φ, div_eq_inv_mul] using (hg_at.hasFDerivAt.log (hg_pos z).ne').fderiv
  have hfisher_pt (z : E) : g z * ‖fderiv ℝ φ z‖ ^ 2 = ‖fderiv ℝ g z‖ ^ 2 / g z := by
    rw [hfderiv_φ_eq z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hg_pos z)),
      mul_pow, inv_pow]; have hgz := (hg_pos z).ne'; field_simp [hgz]
  have hF'0_eq : ∀ z, F' 0 z =
      -(g z * Real.log (g z)) + (1 / (2 * lam)) * (‖fderiv ℝ g z‖ ^ 2 / g z) := fun z ↦ by
    dsimp only [F', F, A, A', φ]
    rw [sub_zero, one_mul, zero_div, zero_mul, add_zero, mul_zero, sub_zero,
      Real.exp_log (hg_pos z), mul_add, ← hfisher_pt z,
      show lam / (2 * lam ^ 2) = 1 / (2 * lam) by field_simp [hlam.ne']]; ring
  have hint_glog : Integrable (fun z ↦ g z * Real.log (g z)) μ := Integrable.of_bound
    (hg_cont.mul (hg_cont.log fun z ↦ (hg_pos z).ne')).aestronglyMeasurable (M₀ * L₀)
    (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg_pos z)]
      exact mul_le_mul (hg_upp z) (hφ_bdd z) (abs_nonneg _) hM₀_pos.le)
  have hint_fish : Integrable (fun z ↦ ‖fderiv ℝ g z‖ ^ 2 / g z) μ := by
    rw [show (fun z ↦ ‖fderiv ℝ g z‖ ^ 2 / g z) = fun z ↦ g z * ‖fderiv ℝ φ z‖ ^ 2 from
      funext fun z ↦ (hfisher_pt z).symm]
    exact Integrable.of_bound (hg_cont.mul hgrad_cont).aestronglyMeasurable (M₀ * M₁ ^ 2)
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_pos z).le (sq_nonneg _))]
        exact mul_le_mul (hg_upp z) (pow_le_pow_left₀ (norm_nonneg _) (hM₁ z) 2)
          (sq_nonneg _) hM₀_pos.le)
  simp_rw [hF'0_eq] at hderiv_nn
  rw [integral_add (f := fun z ↦ -(g z * Real.log (g z)))
      (g := fun z ↦ (1 / (2 * lam)) * (‖fderiv ℝ g z‖ ^ 2 / g z))
      hint_glog.neg (hint_fish.const_mul _), integral_neg, integral_const_mul] at hderiv_nn
  rw [Measure.entropy_def]; linarith

private lemma tendsto_entropy_of_dominated_bakry {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : ℕ → E → ℝ} {f b₁ b₂ : E → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (g n) μ) (hb₁ : Integrable b₁ μ) (hb₂ : Integrable b₂ μ)
    (h1 : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ b₁ x) (h2 : ∀ n, ∀ᵐ x ∂μ, ‖g n x * Real.log (g n x)‖ ≤ b₂ x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ μ.entropy (g n)) atTop (𝓝 (μ.entropy f)) := by
  simp_rw [Measure.entropy_def]
  exact (tendsto_integral_of_dominated_convergence b₂
      (fun n ↦ continuous_mul_log.comp_aestronglyMeasurable (hm n)) hb₂ h2
      (ht.mono fun _ hx ↦ continuous_mul_log.continuousAt.tendsto.comp hx)).sub
    (continuous_mul_log.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence b₁ hm hb₁ h1 ht))

private lemma exists_bump_cutoff_BE (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (χ : E → ℝ) (D₀ : ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ 0 ≤ D₀ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ Metric.ball (0 : E) 1, χ x = 1) ∧
      (∀ x, ‖fderiv ℝ χ x‖ ≤ D₀) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbc : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (hbc.continuous_fderiv (by simp)).continuousOn
  refine ⟨b, max D 0, hbc, b.hasCompactSupport, le_max_right _ _,
    fun x ↦ ⟨b.nonneg' x, b.le_one⟩,
    fun x hx ↦ b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ 2 with hx | hx
  · exact (hD x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
      (le_max_left _ _)
  · have hev : (b : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        (show x ∈ (Metric.closedBall (0 : E) 2)ᶜ by simpa [dist_zero_right] using hx))
        fun y hy ↦ b.zero_of_le_dist (by
          have hy' : 2 < ‖y‖ := by simpa [dist_zero_right] using hy
          simpa [dist_zero_right] using hy'.le)
    rw [hev.fderiv_eq]; simp

private lemma exists_fderiv_bounds_of_const_outside {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {R c : ℝ}
    (hf : ContDiff ℝ 2 f) (hout : ∀ x, R < ‖x‖ → f x = c) :
    (∃ M₁, ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) ∧ (∃ M₂, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂) := by
  let R₀ : ℝ := max R 0
  have hfev {x : E} (hx : R₀ < ‖x‖) : f =ᶠ[𝓝 x] fun _ ↦ c :=
    Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
      (show x ∈ (Metric.closedBall (0 : E) R₀)ᶜ by simpa [dist_zero_right] using hx))
      fun y hy ↦ hout y (by
        have hy' : R₀ < ‖y‖ := by simpa [dist_zero_right] using hy
        exact (le_max_left R 0).trans_lt hy')
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) (R₀ + 1)).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) (R₀ + 1)).exists_bound_of_continuousOn
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨⟨max M₁ 0, fun x ↦ ?_⟩, ⟨max M₂ 0, fun x ↦ ?_⟩⟩
  · rcases le_or_gt ‖x‖ (R₀ + 1) with hx | hx
    · exact (hM₁ x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
        (le_max_left _ _)
    · rw [(hfev (by linarith)).fderiv_eq]; simp
  · rcases le_or_gt ‖x‖ (R₀ + 1) with hx | hx
    · exact (hM₂ x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
        (le_max_left _ _)
    · have hfd1_ev : fderiv ℝ f =ᶠ[𝓝 x] fun _ ↦ (0 : E →L[ℝ] ℝ) := Filter.eventually_of_mem
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          (show x ∈ (Metric.closedBall (0 : E) R₀)ᶜ by
            simpa [dist_zero_right] using (by linarith : R₀ < ‖x‖)))
        fun y hy ↦ by
          have hy' : R₀ < ‖y‖ := by simpa [dist_zero_right] using hy
          rw [(hfev hy').fderiv_eq]; simp
      rw [hfd1_ev.fderiv_eq, (hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).fderiv]
      exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).le.trans (le_max_right M₂ 0)

private lemma entropy_sq_le_of_hasCompactSupport_of_strongConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {lam : ℝ}
    (hU : StrongConvexOn univ lam U) (hlam : 0 < lam) {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) :
    ((volume : Measure E).tilted (fun x ↦ -U x)).entropy (fun x ↦ u x ^ 2) ≤
      2 * (1 / lam) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -U x)) := by
  let μ : Measure E := (volume : Measure E).tilted (fun x ↦ -U x)
  have hprob := isProbabilityMeasure_tilted_neg_of_strongConvexOn hU hlam
  obtain ⟨A, hA⟩ := huc.exists_bound_of_continuous hu.continuous
  have hA' (x : E) : |u x| ≤ A := by simpa [Real.norm_eq_abs] using hA x
  obtain ⟨R, hR⟩ := huc.isCompact.isBounded.subset_closedBall (0 : E)
  have hzero_out (x : E) (hx : R < ‖x‖) : u x = 0 := by
    by_contra hne
    have hmem := hR (subset_tsupport u hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hsq_le (n : ℕ) (x : E) : u x ^ 2 + ε n ^ 2 ≤ A ^ 2 + 1 := by
    have hε1 : ε n ≤ 1 := by
      dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : u x ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA' x) 2
    nlinarith [hε_pos n]
  have hud_cont : Continuous (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) :=
    ((hu.continuous_fderiv (by simp)).norm).pow 2
  obtain ⟨B, hB⟩ := (exists_fderiv_bounds_of_const_outside (hu.of_le (by simp)) hzero_out).1
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ u x ^ 2 + ε n ^ 2) ≤ 2 * (1 / lam) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
    let g : E → ℝ := fun x ↦ u x ^ 2 + ε n ^ 2
    let φ : E → ℝ := fun x ↦ Real.log (g x)
    have hg_cinf : ContDiff ℝ ∞ g := (hu.pow 2).add contDiff_const
    have hφ_c2 : ContDiff ℝ 2 φ := (hg_cinf.of_le (by simp)).log fun x ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne'
    obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := exists_fderiv_bounds_of_const_outside hφ_c2
      (R := R) (c := Real.log (ε n ^ 2)) fun x hx ↦ by simp [φ, g, hzero_out x hx]
    have hfish := entropy_le_div_fisher_of_strongConvexOn hU hlam (hε_pos n)
      (fun x ↦ le_add_of_nonneg_left (sq_nonneg _)) (hsq_le n) hφ_c2 hM₁ hM₂
    have hfd_g (x : E) : fderiv ℝ g x = (2 * u x) • fderiv ℝ u x := by
      simpa [g, smul_smul] using (((hu.differentiable (by simp) x).hasFDerivAt.pow 2).add_const
        (ε n ^ 2)).fderiv
    have hnorm_g (x : E) : ‖fderiv ℝ g x‖ ^ 2 / g x ≤ 4 * ‖fderiv ℝ u x‖ ^ 2 := by
      rw [hfd_g x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_right_comm]
      have hratio : (2 * u x) ^ 2 / g x ≤ 4 := by
        rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n)))]
        nlinarith [sq_nonneg (u x), sq_nonneg (ε n)]
      exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    have hint1 : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 / g x) μ := Integrable.of_bound
      (((hg_cinf.continuous_fderiv (by simp)).norm.pow 2).div hg_cinf.continuous fun x ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_pos (hε_pos n))).ne').aestronglyMeasurable
      (4 * B ^ 2) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
        exact (hnorm_g x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) zero_le_four))
    have hint2 : Integrable (fun x ↦ 4 * ‖fderiv ℝ u x‖ ^ 2) μ :=
      (Integrable.of_bound hud_cont.aestronglyMeasurable (B ^ 2) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)).const_mul 4
    calc μ.entropy g ≤ (1 / (2 * lam)) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂μ := hfish
      _ ≤ (1 / (2 * lam)) * ∫ x, 4 * ‖fderiv ℝ u x‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono hint1 hint2 hnorm_g) (by positivity)
      _ = 2 * (1 / lam) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by rw [integral_const_mul]; ring
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A ^ 2 + 1)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  refine le_of_tendsto (tendsto_entropy_of_dominated_bakry
    (show ∀ n, AEStronglyMeasurable (fun x ↦ u x ^ 2 + ε n ^ 2) μ from
      fun _ ↦ ((hu.continuous.pow 2).add continuous_const).aestronglyMeasurable)
    (integrable_const (A ^ 2 + 1)) (integrable_const K)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hsq_le n x)
    (fun n ↦ .of_forall fun x ↦ hK _ ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), hsq_le n x⟩)
    (.of_forall fun x ↦ by
      simpa [ε] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2))) (.of_forall hstep)

private lemma tendsto_energy_cutoff_BE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {g χ : E → ℝ} {M D₀ : ℝ} (hg : ContDiff ℝ ∞ g) (hM : ∀ x, |g x| ≤ M)
    (hχc : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχball : ∀ x ∈ Metric.ball (0 : E) 1, χ x = 1) (hD' : ∀ x, ‖fderiv ℝ χ x‖ ≤ D₀)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, ‖fderiv ℝ (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * g y) x‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hdu_eq (n : ℕ) (x : E) : fderiv ℝ (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * g y) x =
      g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) +
        χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x := by
    have h1 : HasFDerivAt (fun z : E ↦ χ (((n : ℝ) + 1)⁻¹ • z))
        (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) x :=
      ((hχc.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹)).congr_fderiv (by ext v; simp)
    change fderiv ℝ ((fun z ↦ χ (((n : ℝ) + 1)⁻¹ • z)) * g) x = _
    rw [(h1.mul (hg.differentiable (by simp) x).hasFDerivAt).fderiv, add_comm]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ 2 * (D₀ * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2)
    (fun n ↦ ((((hχc.comp (contDiff_const.smul contDiff_id)).mul hg).continuous_fderiv
      (by simp)).norm.pow 2).aestronglyMeasurable)
    ((integrable_const _).add (hdg.integrable_sq.const_mul 2)) (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdu_eq n x]
      have hinv : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
        rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have ha : ‖g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x))‖ ≤ D₀ * M := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |g x| * (|((n : ℝ) + 1)⁻¹| * ‖fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)‖)
            ≤ M * (1 * D₀) := mul_le_mul (hM x)
              (mul_le_mul hinv (hD' _) (norm_nonneg _) zero_le_one) (by positivity) hM_nn
          _ = D₀ * M := by ring
      have hb : ‖χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x‖ ≤ ‖fderiv ℝ g x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 _).1]
        exact (mul_le_mul_of_nonneg_right (hχ01 _).2 (norm_nonneg _)).trans_eq (one_mul _)
      calc ‖g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) +
            χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x‖ ^ 2
          ≤ (D₀ * M + ‖fderiv ℝ g x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ha hb)) 2
        _ ≤ 2 * (D₀ * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2 := by
            nlinarith [sq_nonneg (D₀ * M - ‖fderiv ℝ g x‖)])
    (.of_forall fun x ↦ by
      refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
      filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) one_pos)] with n hn
      have h1' : fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x) = 0 := by
        have hev : χ =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹ • x)] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hn) fun y hy ↦ hχball y hy
        rw [hev.fderiv_eq]; simp
      simp [hdu_eq n x, hχball _ hn, h1'])

private lemma entropy_sq_le_of_bdd_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : StrongConvexOn univ lam U) (hlam : 0 < lam)
    {g χ : E → ℝ} {M D₀ : ℝ} (hg : ContDiff ℝ ∞ g) (hM : ∀ x, |g x| ≤ M)
    (hχc : ContDiff ℝ ∞ χ) (hχcs : HasCompactSupport χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχball : ∀ x ∈ Metric.ball (0 : E) 1, χ x = 1)
    (hD' : ∀ x, ‖fderiv ℝ χ x‖ ≤ D₀)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 ((volume : Measure E).tilted (fun x ↦ -U x))) :
    ((volume : Measure E).tilted (fun x ↦ -U x)).entropy (fun x ↦ g x ^ 2) ≤
      2 * (1 / lam) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -U x)) := by
  have hprob := isProbabilityMeasure_tilted_neg_of_strongConvexOn hU hlam
  let u : ℕ → E → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) * g x
  have hu_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (hχc.comp (contDiff_const.smul contDiff_id)).mul hg
  have hu_cs (n : ℕ) : HasCompactSupport (u n) :=
    (hχcs.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).mul_right
  have hu_bdd (n : ℕ) (x : E) : |u n x| ≤ M := by
    rw [abs_mul, abs_of_nonneg (hχ01 _).1]
    exact (mul_le_mul (hχ01 _).2 (hM x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun n ↦ ((volume : Measure E).tilted (fun x ↦ -U x)).entropy
      (fun x ↦ u n x ^ 2)) atTop
      (𝓝 (((volume : Measure E).tilted (fun x ↦ -U x)).entropy (fun x ↦ g x ^ 2))) :=
    tendsto_entropy_of_dominated_bakry
      (fun n ↦ ((hu_smooth n).continuous.pow 2).aestronglyMeasurable)
      (integrable_const (M ^ 2)) (integrable_const K)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n x) 2)
      (fun n ↦ .of_forall fun x ↦ hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n x) 2⟩)
      (.of_forall fun x ↦ by
        refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
        have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
        filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) one_pos)] with n hn
        simp [u, hχball _ hn])
  have hlim_en := (tendsto_energy_cutoff_BE ((volume : Measure E).tilted (fun x ↦ -U x))
    hg hM hχc hχ01 hχball hD' hdg).const_mul (2 * (1 / lam))
  exact le_of_tendsto_of_tendsto' hlim_ent hlim_en
    fun n ↦ entropy_sq_le_of_hasCompactSupport_of_strongConvexOn hU hlam (hu_smooth n) (hu_cs n)

private def satBumpBE (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private def smoothSatBE (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBumpBE u

private lemma contDiff_satBumpBE : ContDiff ℝ ∞ satBumpBE :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma hasDerivAt_smoothSatBE (t : ℝ) : HasDerivAt smoothSatBE (satBumpBE t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_satBumpBE.continuous.intervalIntegrable 0 t)
    (contDiff_satBumpBE.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBumpBE.continuous.continuousAt

private lemma contDiff_smoothSatBE : ContDiff ℝ ∞ smoothSatBE :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSatBE t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSatBE t).deriv] using contDiff_satBumpBE⟩

private lemma satBumpBE_nonneg (u : ℝ) : 0 ≤ satBumpBE u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBumpBE_le_one (u : ℝ) : satBumpBE u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma smoothSatBE_odd (t : ℝ) : smoothSatBE (-t) = -smoothSatBE t := by
  have hev (u : ℝ) : satBumpBE (-u) = satBumpBE u := by
    simp only [satBumpBE, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBumpBE) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, hev] at hcomp
  rw [smoothSatBE, hcomp, intervalIntegral.integral_symm]; rfl

private lemma abs_smoothSatBE_le (t : ℝ) : |smoothSatBE t| ≤ min |t| 2 := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothSatBE s ∧ smoothSatBE s ≤ min s 2 := by
    have hle {a : ℝ} (ha : 0 ≤ a) : smoothSatBE a ≤ a :=
      (intervalIntegral.integral_mono_on ha (contDiff_satBumpBE.continuous.intervalIntegrable 0 a)
        intervalIntegrable_const fun u _ ↦ satBumpBE_le_one u).trans_eq (by simp)
    refine ⟨intervalIntegral.integral_nonneg hs fun u _ ↦ satBumpBE_nonneg u, le_min (hle hs) ?_⟩
    rcases le_or_gt s 2 with hs2 | hs2
    · exact (hle hs).trans hs2
    · have hzero : ∫ u in (2 : ℝ)..s, satBumpBE u = 0 := by
        rw [intervalIntegral.integral_of_le hs2.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          simp [satBumpBE, Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
      rw [smoothSatBE, ← intervalIntegral.integral_add_adjacent_intervals
          (contDiff_satBumpBE.continuous.intervalIntegrable (μ := volume) 0 2)
          (contDiff_satBumpBE.continuous.intervalIntegrable (μ := volume) 2 s),
        hzero, add_zero]
      exact hle zero_le_two
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hpos ht).1, abs_of_nonneg ht]; exact (hpos ht).2
  · rw [show smoothSatBE t = -smoothSatBE (-t) by rw [smoothSatBE_odd, neg_neg], abs_neg,
      abs_of_nonneg (hpos (neg_nonneg.mpr ht)).1, abs_of_nonpos ht]
    exact (hpos (neg_nonneg.mpr ht)).2

private lemma smoothSatBE_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : smoothSatBE t = t := by
  have hpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : |s| ≤ 1) : smoothSatBE s = s := by
    rw [smoothSatBE, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro u hu; rw [uIcc_of_le hs0] at hu
      simp [satBumpBE, Real.smoothTransition.one_of_one_le
          (by linarith [hu.2.trans (abs_le.mp hs1).2] : 1 ≤ 2 - u),
        Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 + u)]
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 ht
  · linarith [smoothSatBE_odd t, hpos (neg_nonneg.mpr ht0) (by simpa using ht)]

private lemma abs_mul_log_le_of_le_BE {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr ⟨by linarith [Real.self_sub_one_le_mul_log ha],
      (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    linarith [mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)]

/-- **Global Bakry–Émery theorem (strong-convexity form)**: if `StrongConvexOn univ lam U` with
`0 < lam`, then `volume.tilted (fun x ↦ -U x)` satisfies `LogSobolevInequality (1 / lam)`. -/
theorem logSobolevInequality_tilted_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : StrongConvexOn univ lam U) (hlam : 0 < lam) :
    ((volume : Measure E).tilted (fun x ↦ -U x)).LogSobolevInequality (1 / lam) := by
  let μ : Measure E := (volume : Measure E).tilted (fun x ↦ -U x)
  have hprob := isProbabilityMeasure_tilted_neg_of_strongConvexOn hU hlam
  obtain ⟨χ, D₀, hχc, hχcs, _, hχ01, hχball, hD'⟩ := exists_bump_cutoff_BE E
  rw [LogSobolevInequality_def]; intro f hf hdf hf2 hf2log
  let g : ℕ → E → ℝ := fun n x ↦ ((n : ℝ) + 1) * smoothSatBE (f x / ((n : ℝ) + 1))
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    contDiff_const.mul (contDiff_smoothSatBE.comp (hf.div_const _))
  have hg_bdd (n : ℕ) (x : E) : |g n x| ≤ 2 * ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_smoothSatBE_le _).trans (min_le_right _ _)) hn.le
  have hg_abs_le (n : ℕ) (x : E) : |g n x| ≤ |f x| := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left ((abs_smoothSatBE_le _).trans (min_le_left _ _))
      hn.le).trans_eq (by rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne'])
  have hg_deriv_le (n : ℕ) (x : E) : ‖fderiv ℝ (g n) x‖ ≤ ‖fderiv ℝ f x‖ := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let α : E → ℝ := (((n : ℝ) + 1)⁻¹ : ℝ) • f
    have hf_at : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
    have hα_at : DifferentiableAt ℝ α x := hf_at.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
    have hsat_at : DifferentiableAt ℝ smoothSatBE (α x) :=
      contDiff_smoothSatBE.differentiable (by simp) (α x)
    have heq : g n = ((n : ℝ) + 1) • (smoothSatBE ∘ α) := by ext y; simp [g, α, div_eq_inv_mul]
    have hsat_fd : fderiv ℝ smoothSatBE (α x) = satBumpBE (α x) • ContinuousLinearMap.id ℝ ℝ := by
      rw [(hasDerivAt_smoothSatBE (α x)).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext_ring (by simp)
    rw [heq, fderiv_const_smul (hsat_at.comp x hα_at), fderiv_comp x hsat_at hα_at, hsat_fd,
      show α = (((n : ℝ) + 1)⁻¹ : ℝ) • f from rfl, fderiv_const_smul hf_at,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn,
      abs_of_pos (inv_pos.mpr hn), abs_of_nonneg (satBumpBE_nonneg _),
      show ((n : ℝ) + 1) * (satBumpBE (α x) * (((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ f x‖)) =
        satBumpBE (α x) * ‖fderiv ℝ f x‖ by field_simp [hn.ne']]
    exact (mul_le_mul_of_nonneg_right (satBumpBE_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  have hgn_tend (x : E) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have habs : |f x / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
      linarith [(Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn)]
    simp [g, smoothSatBE_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hnpos.ne']
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ g n x ^ 2) ≤ 2 * (1 / lam) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    have hdg_n : MemLp (fun x ↦ ‖fderiv ℝ (g n) x‖) 2 μ :=
      hdf.mono' ((hg_smooth n).continuous_fderiv (by simp)).norm.aestronglyMeasurable (.of_forall
        fun x ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hg_deriv_le n x)
    calc μ.entropy (fun x ↦ g n x ^ 2)
        ≤ 2 * (1 / lam) * ∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂μ := entropy_sq_le_of_bdd_cutoff hU
            hlam (hg_smooth n) (hg_bdd n) hχc hχcs hχ01 hχball hD' hdg_n
      _ ≤ 2 * (1 / lam) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono hdg_n.integrable_sq hdf.integrable_sq fun x ↦
            pow_le_pow_left₀ (norm_nonneg _) (hg_deriv_le n x) 2) (by positivity)
  refine le_of_tendsto (tendsto_entropy_of_dominated_bakry
    (show ∀ n, AEStronglyMeasurable (fun x ↦ g n x ^ 2) μ from
      fun n ↦ ((hg_smooth n).continuous.pow 2).aestronglyMeasurable)
    hf2 (hf2log.abs.add (integrable_const 1))
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_log_le_of_le_BE (sq_nonneg _) (by
        rw [← sq_abs, ← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2))
    (.of_forall fun x ↦ (hgn_tend x).pow 2)) (.of_forall hstep)

/-- **Optimal log-Sobolev constant upper bound under strong convexity**. -/
theorem logSobolevConstant_tilted_le_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : StrongConvexOn univ lam U) (hlam : 0 < lam) :
    logSobolevConstant ((volume : Measure E).tilted (fun x ↦ -U x)) ≤ ENNReal.ofReal (1 / lam) := by
  exact (logSobolevInequality_tilted_of_strongConvexOn hU hlam :
    ((volume : Measure E).tilted (fun x ↦ -U x)).LogSobolevInequality
      (⟨1 / lam, by positivity⟩ : ℝ≥0)).logSobolevConstant_le.trans_eq
    (ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ 1 / lam)).symm

/-- **Global Bakry–Émery Poincaré inequality**. -/
theorem poincareInequality_tilted_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : StrongConvexOn univ lam U) (hlam : 0 < lam) :
    ((volume : Measure E).tilted (fun x ↦ -U x)).PoincareInequality (1 / lam) := by
  have _ := isProbabilityMeasure_tilted_neg_of_strongConvexOn hU hlam
  exact (logSobolevInequality_tilted_of_strongConvexOn hU hlam).toPoincareInequality

/-- **Global Bakry–Émery theorem (`C²` Hessian form)**: if `U : E → ℝ` is `C²` with
`lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v` (`0 < lam`), then
`volume.tilted (fun x ↦ -U x)` satisfies `LogSobolevInequality (1 / lam)`. -/
theorem logSobolevInequality_tilted_of_fderiv2_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : ContDiff ℝ 2 U) (hlam : 0 < lam)
    (hhess : ∀ x v : E, lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    ((volume : Measure E).tilted (fun x ↦ -U x)).LogSobolevInequality (1 / lam) :=
  logSobolevInequality_tilted_of_strongConvexOn (strongConvexOn_univ_of_fderiv2_ge hU hhess) hlam

/-- **Optimal log-Sobolev constant upper bound (`C²` Hessian form)**. -/
theorem logSobolevConstant_tilted_le_of_fderiv2_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : ContDiff ℝ 2 U) (hlam : 0 < lam)
    (hhess : ∀ x v : E, lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    logSobolevConstant ((volume : Measure E).tilted (fun x ↦ -U x)) ≤ ENNReal.ofReal (1 / lam) :=
  logSobolevConstant_tilted_le_of_strongConvexOn (strongConvexOn_univ_of_fderiv2_ge hU hhess) hlam

/-- **One-dimensional global Bakry–Émery theorem** (`lam ≤ U'' x` for `0 < lam`). -/
theorem logSobolevInequality_tilted_of_deriv2_ge {U : ℝ → ℝ} {lam : ℝ} (hU : ContDiff ℝ 2 U)
    (hlam : 0 < lam) (hhess : ∀ x : ℝ, lam ≤ deriv (deriv U) x) :
    ((volume : Measure ℝ).tilted (fun x ↦ -U x)).LogSobolevInequality (1 / lam) :=
  logSobolevInequality_tilted_of_strongConvexOn (strongConvexOn_univ_of_deriv2_ge hU hhess) hlam

/-- **Bakry–Émery with bounded Holley–Stroock perturbation**: if `StrongConvexOn univ lam (U + b)`
(`0 < lam`) and `b x ∈ Icc a₀ b₀`, then `volume.tilted (-U)` satisfies
`LogSobolevInequality (Real.exp (b₀ - a₀) * (1 / lam))`. -/
theorem logSobolevInequality_tilted_of_strongConvexOn_add_bounded {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {U b : E → ℝ} {lam a₀ b₀ : ℝ} (hlam : 0 < lam)
    (hUb : StrongConvexOn univ lam (U + b))
    (hbm : AEStronglyMeasurable b ((volume : Measure E).tilted (fun x ↦ -(U + b) x)))
    (hb : ∀ x : E, b x ∈ Icc a₀ b₀) :
    ((volume : Measure E).tilted (fun x ↦ -U x)).LogSobolevInequality
      (Real.exp (b₀ - a₀) * (1 / lam)) := by
  have hexp := integrable_exp_neg_of_strongConvexOn hUb hlam
  have _ := isProbabilityMeasure_tilted hexp
  have heq : (volume : Measure E).tilted (fun x ↦ -U x) =
      ((volume : Measure E).tilted (fun x ↦ -(U + b) x)).tilted b := by
    rw [tilted_tilted hexp b]; congr 1; ext x; simp [Pi.add_apply]
  rw [heq]
  exact (logSobolevInequality_tilted_of_strongConvexOn hUb hlam).tilted (by positivity) hbm
    (.of_forall hb)

end GlobalBakryEmery

/-! ### Part 3: Exterior-ball Bakry–Émery theorem -/

section ExteriorBakryEmery

private lemma smoothTransition_deriv_bound :
    ∃ C_ψ : ℝ, 0 ≤ C_ψ ∧ ∀ t : ℝ,
      0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ C_ψ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ↦ ⟨Real.smoothTransition.monotone.deriv_nonneg, ?_⟩⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht0) fun _ hs ↦
        Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq]; simp
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC t ⟨ht0, ht1⟩)).trans
        (le_max_left _ _)
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun _ hs ↦
          Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq]; simp

private def radProfBE (s₀ M W t : ℝ) : ℝ :=
  if t ≤ 0 then M else M * Real.smoothTransition ((Real.log s₀ + W - Real.log t) / W)

private def radPotBE (s₀ M W t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, radProfBE s₀ M W u

private lemma radProfBE_eq_of_le {s₀ M W t : ℝ} (hW : 0 < W) (ht : t ≤ s₀) :
    radProfBE s₀ M W t = M := by
  dsimp only [radProfBE]; split_ifs with ht0
  · rfl
  · rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hW).mpr (by
      linarith [Real.log_le_log (lt_of_not_ge ht0) ht])), mul_one]

private lemma radProfBE_eq_zero_of_ge {s₀ M W t : ℝ} (hs₀ : 0 < s₀) (hW : 0 < W)
    (ht : s₀ * Real.exp W ≤ t) : radProfBE s₀ M W t = 0 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hs₀ (Real.exp_pos W)) ht
  dsimp only [radProfBE]; split_ifs with h
  · exact absurd ht_pos h.not_gt
  · have hlog : Real.log s₀ + W ≤ Real.log t := by
      rw [← Real.log_exp W, ← Real.log_mul hs₀.ne' (Real.exp_pos W).ne']
      exact Real.log_le_log (mul_pos hs₀ (Real.exp_pos W)) ht
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le),
      mul_zero]

private lemma radProfBE_bounds {s₀ M W t : ℝ} (hM : 0 ≤ M) :
    0 ≤ radProfBE s₀ M W t ∧ radProfBE s₀ M W t ≤ M := by
  dsimp only [radProfBE]; split_ifs
  · exact ⟨hM, le_rfl⟩
  · exact ⟨mul_nonneg hM (Real.smoothTransition.nonneg _),
      (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hM).trans_eq (mul_one M)⟩

private lemma contDiff_radProfBE {s₀ M W : ℝ} (hs₀ : 0 < s₀) (hW : 0 < W) :
    ContDiff ℝ ∞ (radProfBE s₀ M W) := by
  rw [contDiff_iff_contDiffAt]; intro t
  rcases lt_or_ge t s₀ with hlt | hge
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hu ↦ radProfBE_eq_of_le hW hu.le)
  · have ht_pos : 0 < t := hs₀.trans_le hge
    have hev : radProfBE s₀ M W =ᶠ[𝓝 t]
        fun u ↦ M * Real.smoothTransition ((Real.log s₀ + W - Real.log u) / W) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun u hu ↦ by
        dsimp only [radProfBE]
        split_ifs with h
        · exact absurd hu h.not_gt
        · rfl
    exact (contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp t
      ((contDiffAt_const.sub (Real.contDiffAt_log.2 ht_pos.ne')).div_const
        W))).congr_of_eventuallyEq hev

private lemma deriv_radProfBE_of_le {s₀ M W t : ℝ} (hs₀ : 0 < s₀) (hW : 0 < W) (ht : t ≤ s₀) :
    deriv (radProfBE s₀ M W) t = 0 := by
  rcases ht.eq_or_lt with h_eq | hlt
  · have hcont : Continuous (deriv (radProfBE s₀ M W)) :=
      (contDiff_radProfBE hs₀ hW).continuous_deriv (by simp)
    refine tendsto_nhds_unique ((hcont.tendsto t).mono_left (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t))
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_iff.mpr (.of_forall fun u (hu : u < t) ↦ ?_)))
    have hev : radProfBE s₀ M W =ᶠ[𝓝 u] fun _ ↦ M :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun _ hv ↦ radProfBE_eq_of_le hW (hv.le.trans ht)
    rw [hev.deriv_eq]; simp
  · have hev : radProfBE s₀ M W =ᶠ[𝓝 t] fun _ ↦ M :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hu ↦ radProfBE_eq_of_le hW hu.le
    rw [hev.deriv_eq]; simp

private lemma deriv_radProfBE_of_gt {s₀ M W C_ψ t : ℝ} (hs₀ : 0 < s₀) (hM : 0 ≤ M) (hW : 0 < W)
    (hCψ : ∀ u, 0 ≤ deriv Real.smoothTransition u ∧ deriv Real.smoothTransition u ≤ C_ψ)
    (ht : s₀ < t) :
    -(2 * M * C_ψ / W) ≤ 2 * t * deriv (radProfBE s₀ M W) t ∧ deriv (radProfBE s₀ M W) t ≤ 0 := by
  have ht_pos : 0 < t := hs₀.trans ht
  let arg : ℝ → ℝ := fun u ↦ (Real.log s₀ + W - Real.log u) / W
  have hev : radProfBE s₀ M W =ᶠ[𝓝 t] fun u ↦ M * Real.smoothTransition (arg u) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun u hu ↦ by
      dsimp only [radProfBE, arg]
      split_ifs with h
      · exact absurd hu h.not_gt
      · rfl
  have harg_d : HasDerivAt arg (-t⁻¹ / W) t := by
    simpa [arg] using ((hasDerivAt_const t (Real.log s₀ + W)).sub
      (Real.hasDerivAt_log ht_pos.ne')).div_const W
  have hsm_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (arg t)) (arg t) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (arg t)).hasDerivAt
  have hd_eq : deriv (radProfBE s₀ M W) t =
      M * (deriv Real.smoothTransition (arg t) * (-t⁻¹ / W)) := by
    rw [hev.deriv_eq]; change deriv (fun u ↦ M * (Real.smoothTransition ∘ arg) u) t = _
    rw [((hsm_d.comp t harg_d).const_mul M).deriv]
  refine ⟨?_, ?_⟩
  · rw [hd_eq, show 2 * t * (M * (deriv Real.smoothTransition (arg t) * (-t⁻¹ / W))) =
        -(2 * M / W * deriv Real.smoothTransition (arg t)) by field_simp [ht_pos.ne'],
      show -(2 * M * C_ψ / W) = -(2 * M / W * C_ψ) by ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hCψ (arg t)).2 (by positivity : 0 ≤ 2 * M / W))
  · rw [hd_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hM (mul_nonpos_of_nonneg_of_nonpos (hCψ (arg t)).1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr ht_pos.le)) hW.le))

private lemma hasDerivAt_radPotBE {s₀ M W : ℝ} (hs₀ : 0 < s₀) (hW : 0 < W) (t : ℝ) :
    HasDerivAt (radPotBE s₀ M W) (radProfBE s₀ M W t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_radProfBE hs₀ hW).continuous.intervalIntegrable 0 t)
    ((contDiff_radProfBE hs₀ hW).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_radProfBE hs₀ hW).continuous.continuousAt

private lemma contDiff_radPotBE {s₀ M W : ℝ} (hs₀ : 0 < s₀) (hW : 0 < W) :
    ContDiff ℝ ∞ (radPotBE s₀ M W) :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_radPotBE hs₀ hW t).differentiableAt, by
    rw [show deriv (radPotBE s₀ M W) = radProfBE s₀ M W from
      funext fun t ↦ (hasDerivAt_radPotBE hs₀ hW t).deriv]
    exact contDiff_radProfBE hs₀ hW⟩

private lemma radPotBE_mem_Icc {s₀ M W t : ℝ} (hs₀ : 0 < s₀) (hM : 0 ≤ M) (hW : 0 < W)
    (ht : 0 ≤ t) : radPotBE s₀ M W t ∈ Icc 0 (M * (s₀ * Real.exp W)) := by
  have hcont : Continuous (radProfBE s₀ M W) := (contDiff_radProfBE hs₀ hW).continuous
  refine ⟨intervalIntegral.integral_nonneg ht fun u _ ↦ (radProfBE_bounds hM).1, ?_⟩
  let s₁ : ℝ := s₀ * Real.exp W; have hs₁ : 0 ≤ s₁ := mul_nonneg hs₀.le (Real.exp_pos W).le
  have hint_le {a : ℝ} (ha : 0 ≤ a) : radPotBE s₀ M W a ≤ M * a :=
    ((intervalIntegral.integral_mono_on ha (hcont.intervalIntegrable 0 a) intervalIntegrable_const
      fun _ _ ↦ (radProfBE_bounds hM).2).trans_eq (by simp [mul_comm])).trans_eq (mul_comm _ _)
  rcases le_or_gt t s₁ with hle | hgt
  · exact (hint_le ht).trans (mul_le_mul_of_nonneg_left hle hM)
  · have hzero : ∫ u in s₁..t, radProfBE s₀ M W u = 0 := by
      rw [intervalIntegral.integral_of_le hgt.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ radProfBE_eq_zero_of_ge hs₀ hW hu.1.le
    rw [radPotBE, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 s₁) (hcont.intervalIntegrable (μ := volume) s₁ t),
      hzero, add_zero]
    exact hint_le hs₁

private lemma fderiv2_radPot_norm_sq_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (x v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ F (‖y‖ ^ 2 / 2))) x v v =
      deriv F (‖x‖ ^ 2 / 2) * ‖v‖ ^ 2 + deriv (deriv F) (‖x‖ ^ 2 / 2) * ⟪x, v⟫_ℝ ^ 2 := by
  let q : E → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  have hq (y : E) : HasFDerivAt q (innerSL ℝ y) y := by
    rw [show q = fun z ↦ (2 : ℝ)⁻¹ * ‖z‖ ^ 2 from funext fun z ↦ by simp [q, div_eq_inv_mul]]
    exact ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (2 : ℝ)⁻¹).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp)
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF2 : Differentiable ℝ (deriv F) := (hF.deriv' (n := 1)).differentiable one_ne_zero
  have hb1 : fderiv ℝ (fun y ↦ F (q y)) = fun y ↦ deriv F (q y) • innerSL ℝ y := by
    ext y w; rw [show (fun y ↦ F (q y)) = F ∘ q from rfl,
      ((hF1 (q y)).hasDerivAt.comp_hasFDerivAt y (hq y)).fderiv]
  have hd1 := (hF2 (q x)).hasDerivAt.comp_hasFDerivAt x (hq x)
  have hd2 : HasFDerivAt (fun y : E ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y)
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
  have hinner_val (a b : E) : ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a) b = ⟪a, b⟫_ℝ := rfl
  rw [hb1]
  change ((fderiv ℝ (fun y ↦ deriv F (q y) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y) x) v) v = _
  rw [show (fun y ↦ deriv F (q y) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y) =
      (deriv F ∘ q) • (fun y : E ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y) from rfl,
    (hd1.smul hd2).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    Function.comp_apply, hinner_val, real_inner_self_eq_norm_sq, q]; ring

/-- **Exterior-ball convexification by bounded smooth radial perturbation**: if `U : E → ℝ` is `C²`
on a finite-dimensional real inner product space `E` and satisfies
`lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v` for `R < ‖x‖` (`0 < lam`), then there exists a smooth
bounded nonnegative perturbation `b : E → ℝ` such that `U + b` is `(lam / 2)`-strongly convex on
`univ`. -/
theorem exists_bounded_perturbation_strongConvexOn_of_fderiv2_ge_exterior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : E → ℝ} {R lam : ℝ} (hU : ContDiff ℝ 2 U) (hlam : 0 < lam)
    (hhess : ∀ x v : E, R < ‖x‖ → lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    ∃ (b : E → ℝ) (M_b : ℝ), 0 ≤ M_b ∧ ContDiff ℝ ∞ b ∧ (∀ x, b x ∈ Icc 0 M_b) ∧
      StrongConvexOn univ (lam / 2) (U + b) := by
  let R₁ : ℝ := max R 1; have hR₁_nn : 0 ≤ R₁ := zero_le_one.trans (le_max_right R 1)
  let s₀ : ℝ := R₁ ^ 2 / 2
  have hs₀ : 0 < s₀ := by have : 1 ≤ R₁ := le_max_right _ _; dsimp [s₀]; positivity
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : E) R₁).exists_bound_of_continuousOn
    ((hU.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  let B_U : ℝ := max B₀ 0
  have hU_in {x : E} (hx : ‖x‖ ≤ R₁) (v : E) : -B_U * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v := by
    have hnorm : ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ B_U :=
      (hB₀ x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
        (le_max_left B₀ 0)
    have habs : |fderiv ℝ (fderiv ℝ U) x v v| ≤ B_U * ‖v‖ ^ 2 :=
      (ContinuousLinearMap.le_opNorm _ v).trans ((mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)) (norm_nonneg v)).trans_eq (by ring)))
    linarith [(abs_le.mp habs).1]
  let M : ℝ := B_U + lam; have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨C_ψ, _, hCψ⟩ := smoothTransition_deriv_bound
  let W : ℝ := (4 * M * C_ψ) / lam + 1; have hW : 0 < W := by dsimp [W]; positivity
  have hW_bound : 2 * M * C_ψ / W ≤ lam / 2 := by
    rw [div_le_iff₀ hW]
    have heq : (lam / 2) * W = 2 * M * C_ψ + lam / 2 := by dsimp [W]; field_simp [hlam.ne']; ring
    linarith
  let F : ℝ → ℝ := radPotBE s₀ M W; let b : E → ℝ := fun x ↦ F (‖x‖ ^ 2 / 2)
  have hF_cinf : ContDiff ℝ ∞ F := contDiff_radPotBE hs₀ hW
  have hb_cinf : ContDiff ℝ ∞ b := hF_cinf.comp ((contDiff_norm_sq ℝ).div_const 2)
  refine ⟨b, M * (s₀ * Real.exp W), mul_nonneg hM.le (mul_nonneg hs₀.le (Real.exp_pos W).le),
    hb_cinf, fun x ↦ radPotBE_mem_Icc hs₀ hM.le hW (by positivity), ?_⟩
  refine strongConvexOn_univ_of_fderiv2_ge (hU.add (hb_cinf.of_le (by simp))) fun x v ↦ ?_
  have hfd_add : fderiv ℝ (U + b) = fun y ↦ fderiv ℝ U y + fderiv ℝ b y := by
    ext y w
    rw [fderiv_add (hU.differentiable (by norm_num) y) (hb_cinf.differentiable (by simp) y)]
  have hfd2_add : fderiv ℝ (fderiv ℝ (U + b)) x v v =
      fderiv ℝ (fderiv ℝ U) x v v + fderiv ℝ (fderiv ℝ b) x v v := by
    rw [hfd_add]; change ((fderiv ℝ (fderiv ℝ U + fderiv ℝ b) x) v) v = _
    rw [fderiv_add ((hU.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      ((hb_cinf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]; rfl
  have hF_d (t : ℝ) : deriv F t = radProfBE s₀ M W t := (hasDerivAt_radPotBE hs₀ hW t).deriv
  rw [hfd2_add, fderiv2_radPot_norm_sq_half (hF_cinf.of_le (by simp)) x v,
    show deriv F = radProfBE s₀ M W from funext hF_d]
  rcases le_or_gt ‖x‖ R₁ with hx | hx
  · have hq : ‖x‖ ^ 2 / 2 ≤ s₀ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hx 2) zero_le_two
    rw [radProfBE_eq_of_le hW hq, deriv_radProfBE_of_le hs₀ hW hq, zero_mul, add_zero]
    have := hU_in hx v; have hv : 0 ≤ (lam / 2) * ‖v‖ ^ 2 := by positivity
    dsimp only [M]; linarith
  · have hU_out := hhess x v ((le_max_left R 1).trans_lt hx)
    have hq_gt : s₀ < ‖x‖ ^ 2 / 2 :=
      div_lt_div_of_pos_right (sq_lt_sq' (by linarith [norm_nonneg x, hR₁_nn]) hx) zero_lt_two
    have hF1_nn : 0 ≤ radProfBE s₀ M W (‖x‖ ^ 2 / 2) * ‖v‖ ^ 2 :=
      mul_nonneg (radProfBE_bounds hM.le).1 (sq_nonneg ‖v‖)
    obtain ⟨hd_lb, hd_np⟩ := deriv_radProfBE_of_gt hs₀ hM.le hW hCψ hq_gt
    have hcs : ⟪x, v⟫_ℝ ^ 2 ≤ 2 * (‖x‖ ^ 2 / 2) * ‖v‖ ^ 2 :=
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm x v) 2)).trans_eq (by ring)
    have hF2_lb : -(lam / 2) * ‖v‖ ^ 2 ≤ deriv (radProfBE s₀ M W) (‖x‖ ^ 2 / 2) * ⟪x, v⟫_ℝ ^ 2 :=
      calc -(lam / 2) * ‖v‖ ^ 2 ≤ -(2 * M * C_ψ / W) * ‖v‖ ^ 2 := by gcongr
        _ ≤ (2 * (‖x‖ ^ 2 / 2) * deriv (radProfBE s₀ M W) (‖x‖ ^ 2 / 2)) * ‖v‖ ^ 2 := by gcongr
        _ = deriv (radProfBE s₀ M W) (‖x‖ ^ 2 / 2) * (2 * (‖x‖ ^ 2 / 2) * ‖v‖ ^ 2) := by ring
        _ ≤ deriv (radProfBE s₀ M W) (‖x‖ ^ 2 / 2) * ⟪x, v⟫_ℝ ^ 2 :=
            mul_le_mul_of_nonpos_left hcs hd_np
    linarith

/-- **Integrability under exterior-ball strong convexity**. -/
theorem integrable_exp_neg_of_fderiv2_ge_exterior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {R lam : ℝ} (hU : ContDiff ℝ 2 U) (hlam : 0 < lam)
    (hhess : ∀ x v : E, R < ‖x‖ → lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    Integrable (fun x : E ↦ Real.exp (-U x)) volume := by
  obtain ⟨b, M_b, _, _, hb_icc, hUb⟩ :=
    exists_bounded_perturbation_strongConvexOn_of_fderiv2_ge_exterior hU hlam hhess
  refine ((integrable_exp_neg_of_strongConvexOn hUb (half_pos hlam)).const_mul
    (Real.exp M_b)).mono' (Real.continuous_exp.comp hU.continuous.neg).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by simp only [Pi.add_apply]; linarith [(hb_icc x).2])

/-- **Probability normalization under exterior-ball strong convexity**. -/
theorem isProbabilityMeasure_tilted_neg_of_fderiv2_ge_exterior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {R lam : ℝ} (hU : ContDiff ℝ 2 U) (hlam : 0 < lam)
    (hhess : ∀ x v : E, R < ‖x‖ → lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    IsProbabilityMeasure ((volume : Measure E).tilted (fun x ↦ -U x)) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_of_fderiv2_ge_exterior hU hlam hhess)

/-- **Exterior-ball Bakry–Émery logarithmic Sobolev theorem**: if `U : E → ℝ` is `C²` and
`lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v` for `R < ‖x‖` (`0 < lam`), then
`volume.tilted (fun x ↦ -U x)` satisfies `LogSobolevInequality C` for some `C > 0`. -/
theorem logSobolevInequality_tilted_of_fderiv2_ge_exterior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {R lam : ℝ} (hU : ContDiff ℝ 2 U) (hlam : 0 < lam)
    (hhess : ∀ x v : E, R < ‖x‖ → lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    ∃ C : ℝ, 0 < C ∧ ((volume : Measure E).tilted (fun x ↦ -U x)).LogSobolevInequality C := by
  obtain ⟨b, M_b, _, hb_cinf, hb_icc, hUb⟩ :=
    exists_bounded_perturbation_strongConvexOn_of_fderiv2_ge_exterior hU hlam hhess
  refine ⟨Real.exp (M_b - 0) * (1 / (lam / 2)), by positivity,
    logSobolevInequality_tilted_of_strongConvexOn_add_bounded (half_pos hlam) hUb
      hb_cinf.continuous.aestronglyMeasurable hb_icc⟩

/-- **Finiteness of optimal log-Sobolev constant under exterior-ball strong convexity**. -/
theorem logSobolevConstant_tilted_lt_top_of_fderiv2_ge_exterior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {R lam : ℝ} (hU : ContDiff ℝ 2 U) (hlam : 0 < lam)
    (hhess : ∀ x v : E, R < ‖x‖ → lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    logSobolevConstant ((volume : Measure E).tilted (fun x ↦ -U x)) < ⊤ := by
  obtain ⟨C, hC, hLSI⟩ := logSobolevInequality_tilted_of_fderiv2_ge_exterior hU hlam hhess
  let C' : ℝ≥0 := ⟨C, hC.le⟩
  have hLSI' : ((volume : Measure E).tilted (fun x ↦ -U x)).LogSobolevInequality C' := hLSI
  exact hLSI'.logSobolevConstant_le.trans_lt ENNReal.coe_lt_top

/-- **Exterior-ball Bakry–Émery Poincaré inequality**. -/
theorem poincareInequality_tilted_of_fderiv2_ge_exterior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {R lam : ℝ} (hU : ContDiff ℝ 2 U) (hlam : 0 < lam)
    (hhess : ∀ x v : E, R < ‖x‖ → lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    ∃ C : ℝ, 0 < C ∧ ((volume : Measure E).tilted (fun x ↦ -U x)).PoincareInequality C := by
  have _ := isProbabilityMeasure_tilted_neg_of_fderiv2_ge_exterior hU hlam hhess
  obtain ⟨C, hC, hLSI⟩ := logSobolevInequality_tilted_of_fderiv2_ge_exterior hU hlam hhess
  exact ⟨C, hC, hLSI.toPoincareInequality⟩

/-- **One-dimensional exterior-ball Bakry–Émery theorem** (`lam ≤ U'' x` for `R < |x|`). -/
theorem logSobolevInequality_tilted_of_deriv2_ge_exterior {U : ℝ → ℝ} {R lam : ℝ}
    (hU : ContDiff ℝ 2 U) (hlam : 0 < lam) (hhess : ∀ x : ℝ, R < |x| → lam ≤ deriv (deriv U) x) :
    ∃ C : ℝ, 0 < C ∧ ((volume : Measure ℝ).tilted (fun x ↦ -U x)).LogSobolevInequality C := by
  refine logSobolevInequality_tilted_of_fderiv2_ge_exterior (R := R) hU hlam fun x v hx ↦ ?_
  rw [fderiv2_real_apply hU x v, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hhess x (by simpa [Real.norm_eq_abs] using hx)) (sq_nonneg v)

end ExteriorBakryEmery

/-! ### Part 4: Domain-authentic `[Nontrivial]` witnesses -/

section BakryEmeryWitnesses

/-- **Isotropic Gaussian Gibbs potential witness**: `volume.tilted (-‖x‖ ^ 2)` has `LSI (1/2)`. -/
theorem logSobolevInequality_tilted_norm_sq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ((volume : Measure E).tilted (fun x ↦ -‖x‖ ^ 2)).LogSobolevInequality (1 / 2) := by
  refine logSobolevInequality_tilted_of_fderiv2_ge (contDiff_norm_sq ℝ) two_pos fun x v ↦ ?_
  have hinner_val (a b : E) : ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a) b = ⟪a, b⟫_ℝ := rfl
  have hfd : fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) = fun y ↦ (2 : ℝ) • innerSL ℝ y := by
    ext y w; rw [fderiv_norm_sq]; simp [two_smul]
  rw [hfd]
  change 2 * ‖v‖ ^ 2 ≤
    ((fderiv ℝ (fun y : E ↦ (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y) x) v) v
  have hd : HasFDerivAt (fun y : E ↦ (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y)
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.const_smul (2 : ℝ)
  rw [hd.fderiv]; simp [hinner_val]

/-- **Non-convexity of the quartic double-well potential** on any `[Nontrivial E]`. -/
theorem not_convexOn_doubleWell (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] : ¬ ConvexOn ℝ univ (fun x : E ↦ (1 - ‖x‖ ^ 2) ^ 2) := by
  intro hconv
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  let e : E := ‖y‖⁻¹ • y
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have h0 := hconv.2 (mem_univ e) (mem_univ (-e)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 by module] at h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    one_pow, norm_neg, he, sub_self, mul_zero, add_zero, smul_eq_mul] at h0
  linarith

private lemma doubleWell_fderiv2_ge (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ 2 (fun x : E ↦ (1 - ‖x‖ ^ 2) ^ 2) ∧ ∀ x v : E, √2 < ‖x‖ →
      4 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 - ‖y‖ ^ 2) ^ 2)) x v v := by
  refine ⟨((contDiff_const.sub (contDiff_norm_sq ℝ)).pow 2 : ContDiff ℝ 2 _), fun x v hx ↦ ?_⟩
  have hfd1 : fderiv ℝ (fun y : E ↦ (1 - ‖y‖ ^ 2) ^ 2) =
      fun y ↦ (4 * ‖y‖ ^ 2 - 4) • innerSL ℝ y := by
    ext y w
    have hφ : HasFDerivAt (fun z : E ↦ 1 - ‖z‖ ^ 2) (-((2 : ℝ) • innerSL ℝ y)) y :=
      ((hasFDerivAt_const (1 : ℝ) y).sub (hasStrictFDerivAt_norm_sq y).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ by simp [two_smul])
    rw [show (fun y : E ↦ (1 - ‖y‖ ^ 2) ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ (fun z : E ↦ 1 - ‖z‖ ^ 2)
      from rfl, ((hasDerivAt_pow 2 (1 - ‖y‖ ^ 2)).comp_hasFDerivAt y hφ).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; norm_num; ring
  have hd1 : HasFDerivAt (fun y : E ↦ 4 * ‖y‖ ^ 2 - 4) ((8 : ℝ) • innerSL ℝ x) x :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (4 : ℝ)).sub_const 4).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [two_smul]; ring)
  have hd2 : HasFDerivAt (fun y : E ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y)
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
  have hinner_val (a b : E) : ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a) b = ⟪a, b⟫_ℝ := rfl
  rw [hfd1]
  change 4 * ‖v‖ ^ 2 ≤
    ((fderiv ℝ (fun y : E ↦ (4 * ‖y‖ ^ 2 - 4) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y) x) v) v
  rw [show (fun y : E ↦ (4 * ‖y‖ ^ 2 - 4) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y) =
      (fun y : E ↦ 4 * ‖y‖ ^ 2 - 4) • (fun y : E ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y) from rfl,
    (hd1.smul hd2).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    hinner_val, real_inner_self_eq_norm_sq]
  have hx2 : 2 < ‖x‖ ^ 2 := by
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      sq_lt_sq' (by linarith [Real.sqrt_nonneg 2, norm_nonneg x]) hx
  nlinarith [sq_nonneg ⟪x, v⟫_ℝ, sq_nonneg ‖v‖]

/-- **Quartic double-well Bakry–Émery witness**: `volume.tilted (-(1 - ‖x‖ ^ 2) ^ 2)` satisfies
`LogSobolevInequality C` for some `C > 0`. -/
theorem logSobolevInequality_tilted_doubleWell (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧
      ((volume : Measure E).tilted (fun x ↦ -(1 - ‖x‖ ^ 2) ^ 2)).LogSobolevInequality C :=
  let ⟨hU, hhess⟩ := doubleWell_fderiv2_ge E
  logSobolevInequality_tilted_of_fderiv2_ge_exterior (R := √2) (lam := 4) hU (by norm_num) hhess

private lemma integrable_exp_neg_sqrt_one_add_sq :
    Integrable (fun x : ℝ ↦ Real.exp (-√(1 + x ^ 2))) volume := by
  refine (TauCeti.integrable_exp_neg_mul_norm (volume : Measure ℝ) one_pos).mono'
    (Real.continuous_exp.comp
      (by fun_prop : Continuous fun x : ℝ ↦ -√(1 + x ^ 2))).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg
    ((Real.sqrt_sq_eq_abs x).symm.trans_le (Real.sqrt_le_sqrt (by linarith))))

/-- **Probability normalization for the sub-quadratic strictly convex witness `√(1 + x ^ 2)`**. -/
theorem isProbabilityMeasure_tilted_sqrt_one_add_sq :
    IsProbabilityMeasure ((volume : Measure ℝ).tilted (fun x : ℝ ↦ -√(1 + x ^ 2))) :=
  isProbabilityMeasure_tilted integrable_exp_neg_sqrt_one_add_sq

/-- **Strictly convex smooth Gibbs measure failing LSI**: `volume.tilted (-√(1 + x ^ 2))` fails
`LogSobolevInequality C` for every `C : ℝ`. -/
theorem not_logSobolevInequality_tilted_sqrt_one_add_sq (C : ℝ) :
    ¬ ((volume : Measure ℝ).tilted (fun x : ℝ ↦ -√(1 + x ^ 2))).LogSobolevInequality C := by
  intro hLSI
  let μ := (volume : Measure ℝ).tilted (fun x : ℝ ↦ -√(1 + x ^ 2))
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted_sqrt_one_add_sq
  let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (2 * x)) μ :=
    (hLSI.mono (le_max_left C 0) : μ.LogSobolevInequality C').integrable_exp_mul_of_lipschitzWith
      (K := 1) LipschitzWith.id 2
  have hvol_int : Integrable (fun x ↦ Real.exp (-√(1 + x ^ 2)) * Real.exp (2 * x)) volume :=
    (integrable_tilted_iff integrable_exp_neg_sqrt_one_add_sq (fun x ↦ Real.exp (2 * x))).mp
      hexp_int
  have hge1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 1) volume := by
    refine hvol_int.integrableOn.mono' measurable_const.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : 1 ≤ x) ↦ ?_)
    simp only [Real.norm_eq_abs, abs_one, ← Real.exp_add]
    have hsqrt : √(1 + x ^ 2) ≤ 1 + x :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    exact Real.one_le_exp (by linarith)
  exact (by simpa [HasFiniteIntegral] using hge1.2 : volume (Ici (1 : ℝ)) < ⊤).ne Real.volume_Ici

/-- **Domain-authentic `[Nontrivial]` separation witness**: on `[Nontrivial E]`,
the non-convex quartic double-well `(1 - ‖x‖ ^ 2) ^ 2` satisfies LSI, whereas on `ℝ` the `C^∞`
strictly convex potential `√(1 + x ^ 2)` fails `LogSobolevInequality C` for every `C : ℝ`. -/
theorem exists_nontrivial_bakryEmery_doubleWell_and_not (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    (¬ ConvexOn ℝ univ (fun x : E ↦ (1 - ‖x‖ ^ 2) ^ 2) ∧
      IsProbabilityMeasure ((volume : Measure E).tilted (fun x ↦ -(1 - ‖x‖ ^ 2) ^ 2)) ∧
      ∃ C : ℝ, 0 < C ∧
        ((volume : Measure E).tilted (fun x ↦ -(1 - ‖x‖ ^ 2) ^ 2)).LogSobolevInequality C) ∧
    ((ContDiff ℝ ∞ (fun x : ℝ ↦ √(1 + x ^ 2)) ∧
        ∀ x : ℝ, 0 < deriv (deriv (fun t : ℝ ↦ √(1 + t ^ 2))) x) ∧
      IsProbabilityMeasure ((volume : Measure ℝ).tilted (fun x : ℝ ↦ -√(1 + x ^ 2))) ∧
      ∀ C : ℝ,
        ¬ ((volume : Measure ℝ).tilted (fun x : ℝ ↦ -√(1 + x ^ 2))).LogSobolevInequality C) := by
  have hU_cinf : ContDiff ℝ ∞ (fun x : ℝ ↦ √(1 + x ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity
  have hU_d2 (x : ℝ) : 0 < deriv (deriv (fun t : ℝ ↦ √(1 + t ^ 2))) x := by
    have hsqrt_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ √(1 + s ^ 2)) (t / √(1 + t ^ 2)) t :=
      ((((hasDerivAt_id t).pow 2).const_add (1 : ℝ)).sqrt (by dsimp; positivity)).congr_deriv
        (by dsimp; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2)).ne'])
    have hd2 : HasDerivAt (fun t : ℝ ↦ t / √(1 + t ^ 2))
        ((1 * √(1 + x ^ 2) - x * (x / √(1 + x ^ 2))) / √(1 + x ^ 2) ^ 2) x :=
      (hasDerivAt_id x).div (hsqrt_d x) (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [show deriv (fun t ↦ √(1 + t ^ 2)) = fun t ↦ t / √(1 + t ^ 2) from
        funext fun t ↦ (hsqrt_d t).deriv, hd2.deriv]
    have hpos : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hnum : 0 < 1 * √(1 + x ^ 2) - x * (x / √(1 + x ^ 2)) := by
      rw [one_mul, sub_pos, mul_div_assoc', ← sq, div_lt_iff₀ hpos, ← sq,
        Real.sq_sqrt (by positivity)]
      linarith
    exact div_pos hnum (sq_pos_of_pos hpos)
  obtain ⟨hU_dw, hhess_dw⟩ := doubleWell_fderiv2_ge E
  exact ⟨⟨not_convexOn_doubleWell E, isProbabilityMeasure_tilted_neg_of_fderiv2_ge_exterior
      (R := √2) (lam := 4) hU_dw (by norm_num) hhess_dw, logSobolevInequality_tilted_doubleWell E⟩,
    ⟨⟨hU_cinf, hU_d2⟩, isProbabilityMeasure_tilted_sqrt_one_add_sq,
      not_logSobolevInequality_tilted_sqrt_one_add_sq⟩⟩

end BakryEmeryWitnesses

end MeasureTheory.Measure
