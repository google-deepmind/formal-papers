module

public import PaperLib.Analysis.Fourier.MaternSobolev
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import PaperLib.Analysis.SpecialFunctions.MaternHalfInteger
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Fixed-Prior Matérn-5/2 Expected Improvement Convergence Rate

This module formalizes Adam D. Bull's $O(n^{-1/d})$ convergence-rate theorem (Bull, 2011,
*Convergence Rates of Efficient Global Optimization Algorithms*, J. Mach. Learn. Res. 12,
2879--2904, Theorem 2) for fixed-prior Gaussian process Expected Improvement with an anisotropic
Matérn-$5/2$ kernel over a compact domain $R_0 \subseteq \mathbb{R}^d$ with nonempty interior,
entirely under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.scaleByLengthScale`, `ProbabilityTheory.maternFiveHalvesKernel`,
  `ProbabilityTheory.maternFiveHalvesKernel_eq_exp_mul`,
  `ProbabilityTheory.isStrictlyPosDefKernel_maternFiveHalvesKernel`,
  `ProbabilityTheory.one_sub_maternFiveHalvesKernel_le`,
  `ProbabilityTheory.MaternFiveHalvesRKHS`, `ProbabilityTheory.kernel_maternFiveHalvesRKHS_one`:
  anisotropic Matérn-$5/2$ correlation kernel, strict positive definiteness, quadratic
  near-diagonal decay bound, and pullback reproducing kernel Hilbert space on $R_0$.
* `ProbabilityTheory.rkhsGPPosteriorMean`, `ProbabilityTheory.rkhsGPPosteriorStd`,
  `ProbabilityTheory.gpExpectedImprovement`, `ProbabilityTheory.abs_sub_rkhsGPPosteriorMean_le`,
  `ProbabilityTheory.rkhsGPPosteriorStd_sq_eq`, `ProbabilityTheory.IsFixedPriorEITrajectory`,
  `ProbabilityTheory.IsFixedPriorEITrajectory.injective_prefix`,
  `ProbabilityTheory.exists_isFixedPriorEITrajectory`: universe-polymorphic RKHS posterior mean,
  posterior standard deviation, Expected Improvement acquisition, fixed-prior EI trajectories,
  node injectivity, and existence on compact domains with nonempty interior.
* `ProbabilityTheory.unitExpectedImprovement_add_le`,
  `ProbabilityTheory.expectedImprovement_ge_of_abs_sub_le`,
  `ProbabilityTheory.expectedImprovement_le_of_abs_sub_le`,
  `ProbabilityTheory.card_separated_le_of_subset_closedBall`: Bull's two-sided Expected Improvement
  comparison inequalities and Euclidean ball packing bound.
* `ProbabilityTheory.fixedPriorEI_regret_le`,
  `ProbabilityTheory.fixedPriorEI_expected_regret_le`,
  `ProbabilityTheory.exists_fixedPriorEI_maternFiveHalves_witness`: uniform $O(n^{-1/d})$
  deterministic and expected simple-regret rates for fixed-prior Matérn-$5/2$ EI and a concrete
  one-dimensional non-vacuity witness.

## References

* Luo Long, Coralia Cartis, Paz Fink Shustin, *Nonlinear Dimensionality Reduction Techniques for
  Bayesian Optimization*, arXiv:2510.15435 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Real Topology ENNReal

/-! ### 1. Anisotropic Matérn-5/2 Correlation Kernel and RKHS -/

section MaternFiveHalves

/-- Coordinatewise rescaling linear map $z \mapsto (z_j / \ell_j)_{j=1}^d$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scaleByLengthScale {d : ℕ} (ℓ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (fun j ↦ z j / ℓ j)
  map_add' x y := by
    ext j
    simp [add_div]
  map_smul' c x := by
    ext j
    simp [mul_div_assoc]

/-- Definitional formula for `ProbabilityTheory.scaleByLengthScale`. -/
theorem scaleByLengthScale_def {d : ℕ} (ℓ : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    scaleByLengthScale ℓ z = WithLp.toLp 2 (fun j ↦ z j / ℓ j) := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.scaleByLengthScale`. -/
@[simp, grind =]
theorem scaleByLengthScale_apply {d : ℕ} (ℓ : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    scaleByLengthScale ℓ z j = z j / ℓ j := by rfl

/-- `ProbabilityTheory.scaleByLengthScale` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_scaleByLengthScale {d : ℕ} (ℓ : Fin d → ℝ) :
    Continuous (scaleByLengthScale ℓ) :=
  (scaleByLengthScale ℓ).continuous_of_finiteDimensional

/-- When every length scale is strictly positive, `ProbabilityTheory.scaleByLengthScale` is
injective. -/
theorem scaleByLengthScale_injective {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j) :
    Function.Injective (scaleByLengthScale ℓ) := by
  intro x y hxy
  ext j
  have hj : x j / ℓ j = y j / ℓ j := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hxy
  exact (div_left_inj₀ (hℓ j).ne').mp hj

/-- Operator-norm bound for `ProbabilityTheory.scaleByLengthScale` under a positive lower bound
`ℓMin ≤ ℓ j` on all coordinate length scales. -/
theorem norm_scaleByLengthScale_le {d : ℕ} {ℓ : Fin d → ℝ} {ℓMin : ℝ} (hℓMin : 0 < ℓMin)
    (hℓ : ∀ j, ℓMin ≤ ℓ j) (z : EuclideanSpace ℝ (Fin d)) :
    ‖scaleByLengthScale ℓ z‖ ≤ ℓMin⁻¹ * ‖z‖ := by
  have hsq : ‖scaleByLengthScale ℓ z‖ ^ 2 ≤ (ℓMin⁻¹ * ‖z‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [scaleByLengthScale_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow,
      inv_pow, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact inv_anti₀ (sq_pos_of_pos hℓMin) (pow_le_pow_left₀ hℓMin.le (hℓ j) 2)
  exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr hℓMin.le) (norm_nonneg z))

/-- The anisotropic Matérn-$5/2$ correlation kernel
$K_{5/2, \ell}(x, y) = M_{5/2, \sqrt{5}}(D_\ell^{-1}(x - y))$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def maternFiveHalvesKernel {d : ℕ} (ℓ : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.maternCorrelation (5 / 2) √5 (scaleByLengthScale ℓ (x - y))

/-- Definitional formula for `ProbabilityTheory.maternFiveHalvesKernel`. -/
theorem maternFiveHalvesKernel_def {d : ℕ} (ℓ : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesKernel ℓ x y =
      Real.maternCorrelation (5 / 2) √5 (scaleByLengthScale ℓ (x - y)) := by rfl

/-- Closed-form polynomial-exponential expression for `ProbabilityTheory.maternFiveHalvesKernel`:
$K_{5/2, \ell}(x, y) = e^{-\sqrt{5}\,r} (1 + \sqrt{5}\,r + \tfrac{5}{3} r^2)$ with
$r = \|D_\ell^{-1}(x - y)\|_2$. -/
theorem maternFiveHalvesKernel_eq_exp_mul {d : ℕ} (ℓ : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesKernel ℓ x y =
      Real.exp (-√5 * ‖scaleByLengthScale ℓ (x - y)‖) *
        (1 + √5 * ‖scaleByLengthScale ℓ (x - y)‖ +
          5 * ‖scaleByLengthScale ℓ (x - y)‖ ^ 2 / 3) := by
  set h := scaleByLengthScale ℓ (x - y)
  have hprof : Real.maternCorrelation (5 / 2) √5 h = Real.maternProfile (5 / 2) ‖h‖ := by
    rw [Real.maternCorrelation_def, Real.maternProfile_def, abs_of_nonneg (norm_nonneg h),
      show (2 : ℝ) * (5 / 2) = 5 by norm_num]
  rw [maternFiveHalvesKernel_def, hprof, Real.maternProfile_five_halves,
    abs_of_nonneg (norm_nonneg h)]

/-- Diagonal normalization $K_{5/2, \ell}(x, x) = 1$. -/
@[simp, grind =]
theorem maternFiveHalvesKernel_self {d : ℕ} (ℓ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesKernel ℓ x x = 1 := by
  simp [maternFiveHalvesKernel_def]

/-- Symmetry of `ProbabilityTheory.maternFiveHalvesKernel`. -/
theorem maternFiveHalvesKernel_symm {d : ℕ} (ℓ : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesKernel ℓ x y = maternFiveHalvesKernel ℓ y x := by
  rw [maternFiveHalvesKernel_def, maternFiveHalvesKernel_def, ← neg_sub, map_neg,
    Real.maternCorrelation_neg]

/-- Joint continuity of `ProbabilityTheory.maternFiveHalvesKernel` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_maternFiveHalvesKernel {d : ℕ} (ℓ : Fin d → ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      maternFiveHalvesKernel ℓ p.1 p.2) := by
  have hν : (0 : ℝ) < 5 / 2 := by norm_num
  have ha : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  exact (Real.continuous_maternCorrelation hν ha).comp
    ((continuous_scaleByLengthScale ℓ).comp (continuous_fst.sub continuous_snd))

/-- Strict positive definiteness of `ProbabilityTheory.maternFiveHalvesKernel` whenever every
coordinate length scale is strictly positive. -/
theorem isStrictlyPosDefKernel_maternFiveHalvesKernel {d : ℕ} {ℓ : Fin d → ℝ}
    (hℓ : ∀ j, 0 < ℓ j) :
    Matrix.IsStrictlyPosDefKernel (maternFiveHalvesKernel ℓ) := by
  have hν : (0 : ℝ) < 5 / 2 := by norm_num
  have ha : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hpd : TauCeti.IsPositiveDefiniteSub
      (fun h : EuclideanSpace ℝ (Fin d) ↦ (Real.maternCorrelation (5 / 2) √5 h : ℂ)) :=
    Real.isPositiveDefiniteSub_maternCorrelation hν ha
  have hspdC : TauCeti.IsStrictlyPositiveDefiniteSub
      (fun h : EuclideanSpace ℝ (Fin d) ↦ (Real.maternCorrelation (5 / 2) √5 h : ℂ)) :=
    hpd.isStrictlyPositiveDefiniteSub_of_integrable
      (Complex.continuous_ofReal.comp (Real.continuous_maternCorrelation hν ha))
      (Real.integrable_maternCorrelation hν ha).ofReal
      ⟨0, by simp⟩
  have hspdR : Matrix.IsStrictlyPosDef
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ Real.maternCorrelation (5 / 2) √5 (x - y)) :=
    (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp
      (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hspdC)
  have hspdScaled : Matrix.IsStrictlyPosDef (maternFiveHalvesKernel ℓ) := by
    have heq : maternFiveHalvesKernel ℓ =
        fun x y : EuclideanSpace ℝ (Fin d) ↦
          Real.maternCorrelation (5 / 2) √5 (scaleByLengthScale ℓ x - scaleByLengthScale ℓ y) := by
      ext x y
      rw [maternFiveHalvesKernel_def, map_sub]
    exact heq ▸ hspdR.comp_injective (scaleByLengthScale_injective hℓ)
  exact Matrix.isStrictlyPosDefKernel_iff_forall_posDef.mpr
    (Matrix.isStrictlyPosDef_iff.mp hspdScaled).2

private lemma one_sub_exp_mul_quad_le {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t) * (1 + t + t ^ 2 / 3) ≤ t ^ 2 / 6 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-u) * (1 + u + u ^ 2 / 3) - (1 - u ^ 2 / 6)
  have hderiv : ∀ u : ℝ, HasDerivAt f ((u / 3) * (1 - (1 + u) * Real.exp (-u))) u := by
    intro u
    have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).fun_neg.exp
    have hpoly : HasDerivAt (fun v : ℝ ↦ 1 + v + v ^ 2 / 3) (1 + 2 * u / 3) u := by
      have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 3) (2 * u / 3) u := by
        simpa using (hasDerivAt_pow 2 u).div_const 3
      simpa using ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)).fun_add hsq
    have hquad : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / 6) (-(u / 3)) u := by
      have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 6) (u / 3) u :=
        ((hasDerivAt_pow 2 u).div_const 6).congr_deriv (by ring)
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub hsq
    exact ((hexp.fun_mul hpoly).fun_sub hquad).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [(hderiv u).deriv]
    have hle : (1 + u) * Real.exp (-u) ≤ 1 := by
      calc (1 + u) * Real.exp (-u)
          ≤ Real.exp u * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact mul_nonneg (by linarith [mem_Ioi.mp hu]) (sub_nonneg.mpr hle)
  have hf0 : f 0 ≤ f t := hmono Set.self_mem_Ici ht ht
  simp only [f, neg_zero, Real.exp_zero, zero_pow two_ne_zero, zero_div, add_zero, mul_one,
    sub_zero, sub_self] at hf0
  linarith

/-- Quadratic near-diagonal bound for the anisotropic Matérn-$5/2$ kernel: if $0 < \ell_{\min}$
satisfies $\ell_{\min} \le \ell_j$ for every $j$, then
$1 - K_{5/2, \ell}(x, y) \le \frac{5}{6 \ell_{\min}^2} \|x - y\|_2^2$. -/
theorem one_sub_maternFiveHalvesKernel_le {d : ℕ} {ℓ : Fin d → ℝ} {ℓMin : ℝ}
    (hℓMin : 0 < ℓMin) (hℓ : ∀ j, ℓMin ≤ ℓ j) (x y : EuclideanSpace ℝ (Fin d)) :
    1 - maternFiveHalvesKernel ℓ x y ≤ 5 / (6 * ℓMin ^ 2) * ‖x - y‖ ^ 2 := by
  set r := ‖scaleByLengthScale ℓ (x - y)‖
  set t := √5 * r
  have ht : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg _)
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht2 : t ^ 2 = 5 * r ^ 2 := by
    dsimp only [t]
    rw [mul_pow, h5]
  have hker : maternFiveHalvesKernel ℓ x y = Real.exp (-t) * (1 + t + t ^ 2 / 3) := by
    rw [maternFiveHalvesKernel_eq_exp_mul, ht2]
    congr 2
    dsimp only [t, r]
    ring
  have hr_le : r ≤ ℓMin⁻¹ * ‖x - y‖ := norm_scaleByLengthScale_le hℓMin hℓ (x - y)
  have hr2_le : r ^ 2 ≤ ℓMin⁻¹ ^ 2 * ‖x - y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hr_le 2
  calc 1 - maternFiveHalvesKernel ℓ x y
      = 1 - Real.exp (-t) * (1 + t + t ^ 2 / 3) := by rw [hker]
    _ ≤ t ^ 2 / 6 := one_sub_exp_mul_quad_le ht
    _ = 5 / 6 * r ^ 2 := by rw [ht2]; ring
    _ ≤ 5 / 6 * (ℓMin⁻¹ ^ 2 * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hr2_le (by norm_num)
    _ = 5 / (6 * ℓMin ^ 2) * ‖x - y‖ ^ 2 := by rw [inv_pow]; ring

/-- The anisotropic Matérn-$5/2$ reproducing kernel Hilbert space on a subset
$R_0 \subseteq \mathbb{R}^d$, constructed as the RKHS pullback of the canonical isotropic
Matérn-$5/2$ Sobolev RKHS along the coordinate rescaling map $z \mapsto D_\ell^{-1} z$. -/
abbrev MaternFiveHalvesRKHS {d : ℕ} (R₀ : Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin d → ℝ) :=
  RKHS.PullbackSpace
    (Real.MaternRKHS (EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < 5 / 2)
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)))
    (fun z : ↥R₀ ↦ scaleByLengthScale ℓ z.val)

/-- The scalar reproducing kernel of `ProbabilityTheory.MaternFiveHalvesRKHS R₀ ℓ` coincides with
`ProbabilityTheory.maternFiveHalvesKernel ℓ` restricted to $R_0$. -/
theorem kernel_maternFiveHalvesRKHS_one {d : ℕ} (R₀ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : Fin d → ℝ) (x y : ↥R₀) :
    RKHS.kernel (MaternFiveHalvesRKHS R₀ ℓ) x y 1 = maternFiveHalvesKernel ℓ x.val y.val := by
  rw [RKHS.kernel_pullbackSpace, Real.kernel_maternRKHS_one, maternFiveHalvesKernel_def, map_sub]

end MaternFiveHalves

/-! ### 2. General RKHS Gaussian Process Posterior and Fixed-Prior EI Trajectories -/

section GPPosteriorAndEI

variable {Ω : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Gaussian process posterior mean with prior mean $m_0 \in \mathcal{H}$ and noiseless
observations $(x_i, y_i)_{i=1}^k$:
$\mu_k(z) = m_0(z) + s_{X, y - m_0|_X}(z)$. -/
noncomputable def rkhsGPPosteriorMean (m₀ : H) {k : ℕ} (x : Fin k → Ω) (y : Fin k → ℝ)
    (z : Ω) : ℝ :=
  m₀ z + RKHS.kernelInterpolant H x (fun i ↦ y i - m₀ (x i)) z

/-- Definitional formula for `ProbabilityTheory.rkhsGPPosteriorMean`. -/
theorem rkhsGPPosteriorMean_def (m₀ : H) {k : ℕ} (x : Fin k → Ω) (y : Fin k → ℝ) (z : Ω) :
    rkhsGPPosteriorMean H m₀ x y z =
      m₀ z + RKHS.kernelInterpolant H x (fun i ↦ y i - m₀ (x i)) z := by rfl

/-- Under a zero prior mean, `ProbabilityTheory.rkhsGPPosteriorMean` reduces to the native-space
kernel interpolant `RKHS.kernelInterpolant`. -/
theorem rkhsGPPosteriorMean_zero_prior {k : ℕ} (x : Fin k → Ω) (y : Fin k → ℝ) (z : Ω) :
    rkhsGPPosteriorMean H 0 x y z = RKHS.kernelInterpolant H x y z := by
  simp [rkhsGPPosteriorMean_def]

/-- Exact nodal interpolation of `ProbabilityTheory.rkhsGPPosteriorMean` when the collocation
matrix is positive definite. -/
theorem rkhsGPPosteriorMean_node (m₀ : H) {k : ℕ} {x : Fin k → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) (y : Fin k → ℝ) (j : Fin k) :
    rkhsGPPosteriorMean H m₀ x y (x j) = y j := by
  rw [rkhsGPPosteriorMean_def, RKHS.kernelInterpolant_apply_node hK]
  ring

/-- Pointwise RKHS posterior error bound: for noiseless evaluations $y_i = g(x_i)$ of $g \in H$
at nodes with positive-definite collocation matrix,
$|g(z) - \mu_k(z)| \le \|g - m_0\|_{\mathcal{H}} P_X(z)$. -/
theorem abs_sub_rkhsGPPosteriorMean_le (m₀ g : H) {k : ℕ} {x : Fin k → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) (z : Ω) :
    |g z - rkhsGPPosteriorMean H m₀ x (fun i ↦ g (x i)) z| ≤
      ‖g - m₀‖ * RKHS.powerFunction H x z := by
  let s : H := RKHS.kernelInterpolant H x (fun i ↦ (g - m₀) (x i))
  have hs_mem : s ∈ RKHS.nodalSubspace H x := RKHS.kernelInterpolant_mem_nodalSubspace H x _
  have hs_int : ∀ j, s (x j) = (g - m₀) (x j) := RKHS.kernelInterpolant_apply_node hK _
  have hdiff : g z - rkhsGPPosteriorMean H m₀ x (fun i ↦ g (x i)) z = (g - m₀) z - s z := by
    rw [rkhsGPPosteriorMean_def]
    simp only [s, RKHS.coe_sub, Pi.sub_apply]
    ring
  rw [hdiff, mul_comm]
  exact RKHS.abs_sub_apply_le_powerFunction_mul_norm hs_mem hs_int z

/-- Gaussian process posterior standard deviation $\sigma_k(z) = \sigma P_X(z)$ with amplitude
parameter $\sigma \in \mathbb{R}$. -/
noncomputable def rkhsGPPosteriorStd (σ : ℝ) {k : ℕ} (x : Fin k → Ω) (z : Ω) : ℝ :=
  σ * RKHS.powerFunction H x z

/-- Definitional formula for `ProbabilityTheory.rkhsGPPosteriorStd`. -/
theorem rkhsGPPosteriorStd_def (σ : ℝ) {k : ℕ} (x : Fin k → Ω) (z : Ω) :
    rkhsGPPosteriorStd H σ x z = σ * RKHS.powerFunction H x z := by rfl

/-- Nonnegativity of `ProbabilityTheory.rkhsGPPosteriorStd` for $\sigma \ge 0$. -/
theorem rkhsGPPosteriorStd_nonneg {σ : ℝ} (hσ : 0 ≤ σ) {k : ℕ} (x : Fin k → Ω) (z : Ω) :
    0 ≤ rkhsGPPosteriorStd H σ x z :=
  mul_nonneg hσ (RKHS.powerFunction_nonneg x z)

/-- The posterior standard deviation vanishes at every observed node $x_j$. -/
@[simp]
theorem rkhsGPPosteriorStd_node_eq_zero (σ : ℝ) {k : ℕ} (x : Fin k → Ω) (j : Fin k) :
    rkhsGPPosteriorStd H σ x (x j) = 0 := by
  simp [rkhsGPPosteriorStd_def]

/-- Strict positivity of `ProbabilityTheory.rkhsGPPosteriorStd` off the observed nodes for a
strictly positive-definite kernel, injective node tuple, and $\sigma > 0$. -/
theorem rkhsGPPosteriorStd_pos_of_notMem_range
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1))
    {σ : ℝ} (hσ : 0 < σ) {k : ℕ} {x : Fin k → Ω} (hx : Function.Injective x)
    {z : Ω} (hz : z ∉ Set.range x) :
    0 < rkhsGPPosteriorStd H σ x z :=
  mul_pos hσ (RKHS.powerFunction_pos_of_notMem_range H hK hx hz)

/-- Exact Schur-complement variance identity
$\sigma_k(z)^2 = \sigma^2 (K(z, z) - k_X(z)^\top K_X^{-1} k_X(z))$ whenever the collocation
matrix is positive definite. -/
theorem rkhsGPPosteriorStd_sq_eq (σ : ℝ) {k : ℕ} {x : Fin k → Ω}
    (hK : (RKHS.collocationMatrix H x).PosDef) (z : Ω) :
    rkhsGPPosteriorStd H σ x z ^ 2 =
      σ ^ 2 * (RKHS.kernel H z z 1 -
        dotProduct (fun i ↦ RKHS.kernel H (x i) z 1)
          ((RKHS.collocationMatrix H x)⁻¹ *ᵥ fun i ↦ RKHS.kernel H (x i) z 1)) := by
  rw [rkhsGPPosteriorStd_def, mul_pow, RKHS.powerFunction_eq_norm_sub_kernelInterpolant hK z]
  have hnorm : ‖RKHS.kerFun H z 1‖ ^ 2 = RKHS.kernel H z z 1 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, RKHS.kerFun_apply]
    simp
  have hsub := RKHS.norm_sub_kernelInterpolant_sq hK (RKHS.kerFun H z 1)
  simp only [RKHS.kerFun_apply] at hsub
  rw [hsub, hnorm]

/-- Gaussian process Expected Improvement acquisition function at candidate point $z \in \Omega$
given observations $(x_i, y_i)_{i=1}^k$ ($k \ge 1$). -/
noncomputable def gpExpectedImprovement (m₀ : H) (σ : ℝ) {k : ℕ} [NeZero k]
    (x : Fin k → Ω) (y : Fin k → ℝ) (z : Ω) : ℝ :=
  expectedImprovement (Finset.univ.inf' Finset.univ_nonempty y)
    (rkhsGPPosteriorMean H m₀ x y z) (rkhsGPPosteriorStd H σ x z)

/-- Definitional formula for `ProbabilityTheory.gpExpectedImprovement`. -/
theorem gpExpectedImprovement_def (m₀ : H) (σ : ℝ) {k : ℕ} [NeZero k]
    (x : Fin k → Ω) (y : Fin k → ℝ) (z : Ω) :
    gpExpectedImprovement H m₀ σ x y z =
      expectedImprovement (Finset.univ.inf' Finset.univ_nonempty y)
        (rkhsGPPosteriorMean H m₀ x y z) (rkhsGPPosteriorStd H σ x z) := by rfl

/-- Nonnegativity of `ProbabilityTheory.gpExpectedImprovement`. -/
theorem gpExpectedImprovement_nonneg (m₀ : H) (σ : ℝ) {k : ℕ} [NeZero k]
    (x : Fin k → Ω) (y : Fin k → ℝ) (z : Ω) :
    0 ≤ gpExpectedImprovement H m₀ σ x y z :=
  expectedImprovement_nonneg _ _ _

/-- `ProbabilityTheory.gpExpectedImprovement` vanishes at every observed node $x_j$ whenever the
collocation matrix is positive definite. -/
theorem gpExpectedImprovement_node_eq_zero (m₀ : H) (σ : ℝ) {k : ℕ} [NeZero k]
    {x : Fin k → Ω} (hK : (RKHS.collocationMatrix H x).PosDef) (y : Fin k → ℝ) (j : Fin k) :
    gpExpectedImprovement H m₀ σ x y (x j) = 0 := by
  rw [gpExpectedImprovement_def, rkhsGPPosteriorMean_node H m₀ hK y j,
    rkhsGPPosteriorStd_node_eq_zero, expectedImprovement_zero, max_eq_right]
  have hle : Finset.univ.inf' Finset.univ_nonempty y ≤ y j :=
    Finset.inf'_le y (Finset.mem_univ j)
  linarith

/-- Strict positivity of `ProbabilityTheory.gpExpectedImprovement` at every unobserved point
$z \notin \mathrm{range}(x)$ for a strictly positive-definite kernel, injective nodes, and
$\sigma > 0$. -/
theorem gpExpectedImprovement_pos_of_notMem_range
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1))
    (m₀ : H) {σ : ℝ} (hσ : 0 < σ) {k : ℕ} [NeZero k]
    {x : Fin k → Ω} (hx : Function.Injective x) (y : Fin k → ℝ)
    {z : Ω} (hz : z ∉ Set.range x) :
    0 < gpExpectedImprovement H m₀ σ x y z := by
  rw [gpExpectedImprovement_def]
  exact expectedImprovement_pos _ _ (rkhsGPPosteriorStd_pos_of_notMem_range H hK hσ hx hz)

/-- Predicate stating that a sequence $z : \mathbb{N} \to \Omega$ is a fixed-prior Expected
Improvement trajectory initialized with $k_0 \ge 1$ pairwise distinct points and greedily
maximizing `ProbabilityTheory.gpExpectedImprovement` over all of $\Omega$ at every step
$t \ge k_0$. -/
def IsFixedPriorEITrajectory (m₀ : H) (σ : ℝ) (g : H) (k₀ : ℕ) (z : ℕ → Ω) : Prop :=
  1 ≤ k₀ ∧ Function.Injective (fun i : Fin k₀ ↦ z i.val) ∧
    ∀ (t : ℕ) [NeZero t], k₀ ≤ t →
      IsMaxOn (gpExpectedImprovement H m₀ σ (fun i : Fin t ↦ z i.val) (fun i : Fin t ↦ g (z i.val)))
        Set.univ (z t)

/-- Definitional characterization of `ProbabilityTheory.IsFixedPriorEITrajectory`. -/
theorem isFixedPriorEITrajectory_def (m₀ : H) (σ : ℝ) (g : H) (k₀ : ℕ) (z : ℕ → Ω) :
    IsFixedPriorEITrajectory H m₀ σ g k₀ z ↔
      1 ≤ k₀ ∧ Function.Injective (fun i : Fin k₀ ↦ z i.val) ∧
        ∀ (t : ℕ) [NeZero t], k₀ ≤ t →
          IsMaxOn (gpExpectedImprovement H m₀ σ (fun i : Fin t ↦ z i.val)
            (fun i : Fin t ↦ g (z i.val))) Set.univ (z t) := by rfl

end GPPosteriorAndEI

section EITrajectoryInjective

/-- Every finite prefix of a fixed-prior Expected Improvement trajectory over an infinite domain
with a strictly positive-definite kernel and $\sigma > 0$ is pairwise distinct. -/
theorem IsFixedPriorEITrajectory.injective_prefix {Ω : Type*} [Infinite Ω] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1))
    {m₀ : H} {σ : ℝ} (hσ : 0 < σ) {g : H} {k₀ : ℕ} {z : ℕ → Ω}
    (hz : IsFixedPriorEITrajectory H m₀ σ g k₀ z) (t : ℕ) :
    Function.Injective (fun i : Fin t ↦ z i.val) := by
  have hshift : ∀ n : ℕ, Function.Injective (fun i : Fin (k₀ + n) ↦ z i.val) := by
    intro n
    induction n with
    | zero => simpa using hz.2.1
    | succ m ih =>
      have hk₀ : 1 ≤ k₀ := hz.1
      set s := k₀ + m
      have hs_ge : k₀ ≤ s := Nat.le_add_right k₀ m
      have : NeZero s := ⟨by omega⟩
      have hnotmem : z s ∉ Set.range (fun i : Fin s ↦ z i.val) := by
        rintro ⟨i₀, hi₀⟩
        have hposdef : (RKHS.collocationMatrix H (fun i : Fin s ↦ z i.val)).PosDef :=
          RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H hK ih
        have hzero : gpExpectedImprovement H m₀ σ (fun i : Fin s ↦ z i.val)
            (fun i : Fin s ↦ g (z i.val)) (z s) = 0 := by
          rw [← hi₀]
          exact gpExpectedImprovement_node_eq_zero H m₀ σ hposdef _ i₀
        obtain ⟨w, _, hw⟩ := (Set.infinite_univ.sdiff (Set.finite_range
          (fun i : Fin s ↦ z i.val))).nonempty
        have hpos : 0 < gpExpectedImprovement H m₀ σ (fun i : Fin s ↦ z i.val)
            (fun i : Fin s ↦ g (z i.val)) w :=
          gpExpectedImprovement_pos_of_notMem_range H hK m₀ hσ ih _ hw
        exact hpos.not_ge (hzero ▸ hz.2.2 s hs_ge (Set.mem_univ w))
      intro a b
      refine a.lastCases ?_ fun a' ↦ ?_
      · refine b.lastCases (fun _ ↦ rfl) fun b' hab ↦ ?_
        exfalso
        exact hnotmem ⟨b', hab.symm⟩
      · refine b.lastCases (fun hab ↦ ?_) fun b' hab ↦ ?_
        · exfalso
          exact hnotmem ⟨a', hab⟩
        · exact congrArg Fin.castSucc (ih hab)
  intro a b hab
  have h := hshift t (a₁ := Fin.castLE (Nat.le_add_left t k₀) a)
    (a₂ := Fin.castLE (Nat.le_add_left t k₀) b) hab
  exact Fin.ext (by simpa using congrArg Fin.val h)

end EITrajectoryInjective

/-! ### 3. Bull's Expected Improvement Inequalities and Euclidean Packing -/

section BullElementaryBounds

private lemma monotone_unitExpectedImprovement : Monotone unitExpectedImprovement := by
  refine monotone_of_deriv_nonneg (fun z ↦ (hasDerivAt_unitExpectedImprovement z).differentiableAt)
    fun z ↦ ?_
  rw [(hasDerivAt_unitExpectedImprovement z).deriv]
  exact (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le

private lemma unitExpectedImprovement_le_one_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    unitExpectedImprovement z ≤ 1 := by
  calc unitExpectedImprovement z
      ≤ unitExpectedImprovement 0 := monotone_unitExpectedImprovement hz
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := unitExpectedImprovement_zero
    _ ≤ 1 := by
      have hge1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
      exact inv_le_one_of_one_le₀ hge1

/-- Sublinear growth of `ProbabilityTheory.unitExpectedImprovement`: for every $b \in \mathbb{R}$
and $a \ge 0$, $\psi_{\mathrm{EI}}(b + a) \le \psi_{\mathrm{EI}}(b) + a$. -/
theorem unitExpectedImprovement_add_le (b : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    unitExpectedImprovement (b + a) ≤ unitExpectedImprovement b + a := by
  have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ unitExpectedImprovement t - t)
      (cdf (gaussianReal 0 1) u - 1) u := fun u ↦ by
    simpa using (hasDerivAt_unitExpectedImprovement u).fun_sub (hasDerivAt_id u)
  have hanti : Antitone (fun u : ℝ ↦ unitExpectedImprovement u - u) :=
    antitone_of_deriv_nonpos (fun u ↦ (hd u).differentiableAt) fun u ↦ by
      rw [(hd u).deriv]
      linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero u]
  have h : unitExpectedImprovement (b + a) - (b + a) ≤ unitExpectedImprovement b - b :=
    hanti (le_add_of_nonneg_right ha)
  linarith

/-- Lower bound on `ProbabilityTheory.expectedImprovement` in terms of the regret gap
$\Delta = \tau - g^\star \ge 0$ under an RKHS error envelope $|g^\star - m| \le R s$ ($s > 0$,
$R \ge 0$):
$\frac{\psi_{\mathrm{EI}}(-R)}{R + 1} \Delta \le \mathrm{EI}(\tau, m, s)$. -/
theorem expectedImprovement_ge_of_abs_sub_le {τ m s R Δ gStar : ℝ}
    (hs : 0 < s) (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) (herr : |gStar - m| ≤ R * s)
    (hgap : Δ = τ - gStar) :
    unitExpectedImprovement (-R) / (R + 1) * Δ ≤ expectedImprovement τ m s := by
  have hR1 : 0 < R + 1 := by linarith
  have hsub : Δ - R * s ≤ τ - m := by
    have h1 : -(R * s) ≤ gStar - m := neg_le_of_abs_le herr
    linarith
  have hu : Δ / s - R ≤ standardizedImprovement τ m s := by
    rw [standardizedImprovement_def, le_div_iff₀ hs]
    have halg : (Δ / s - R) * s = Δ - R * s := by field_simp [hs.ne']
    linarith
  rw [expectedImprovement_eq_mul_unitExpectedImprovement hs]
  rcases le_or_gt Δ ((R + 1) * s) with hsmall | hlarge
  · have hstep : unitExpectedImprovement (-R) ≤
        unitExpectedImprovement (standardizedImprovement τ m s) :=
      monotone_unitExpectedImprovement (by linarith [div_nonneg hΔ hs.le])
    have hs_ge : Δ / (R + 1) ≤ s := (div_le_iff₀ hR1).mpr (by linarith)
    calc unitExpectedImprovement (-R) / (R + 1) * Δ
        = Δ / (R + 1) * unitExpectedImprovement (-R) := by ring
      _ ≤ s * unitExpectedImprovement (-R) :=
          mul_le_mul_of_nonneg_right hs_ge (unitExpectedImprovement_pos (-R)).le
      _ ≤ s * unitExpectedImprovement (standardizedImprovement τ m s) :=
          mul_le_mul_of_nonneg_left hstep hs.le
  · have hpsi_ge : standardizedImprovement τ m s ≤
        unitExpectedImprovement (standardizedImprovement τ m s) :=
      (le_max_left _ _).trans (max_zero_lt_unitExpectedImprovement _).le
    have hEI_ge : τ - m ≤ s * unitExpectedImprovement (standardizedImprovement τ m s) := by
      calc τ - m = s * standardizedImprovement τ m s := by
            rw [standardizedImprovement_def, mul_div_cancel₀ _ hs.ne']
        _ ≤ s * unitExpectedImprovement (standardizedImprovement τ m s) :=
            mul_le_mul_of_nonneg_left hpsi_ge hs.le
    have hs_lt : s < Δ / (R + 1) := (lt_div_iff₀ hR1).mpr (by linarith)
    have hlin : Δ / (R + 1) ≤ Δ - R * s := by
      have hRs : R * s ≤ R * (Δ / (R + 1)) := mul_le_mul_of_nonneg_left hs_lt.le hR
      have halg : Δ - R * (Δ / (R + 1)) = Δ / (R + 1) := by field_simp [hR1.ne']; ring
      linarith
    have hpsi_le : unitExpectedImprovement (-R) ≤ 1 :=
      unitExpectedImprovement_le_one_of_nonpos (neg_nonpos.mpr hR)
    calc unitExpectedImprovement (-R) / (R + 1) * Δ
        ≤ 1 / (R + 1) * Δ := by
          gcongr
      _ = Δ / (R + 1) := by ring
      _ ≤ Δ - R * s := hlin
      _ ≤ τ - m := hsub
      _ ≤ s * unitExpectedImprovement (standardizedImprovement τ m s) := hEI_ge

/-- Upper bound on `ProbabilityTheory.expectedImprovement` under an RKHS error envelope
$|g_{\mathrm{val}} - m| \le R s$ ($s \ge 0$):
$\mathrm{EI}(\tau, m, s) \le \max(\tau - g_{\mathrm{val}}, 0) + \psi_{\mathrm{EI}}(R) s$. -/
theorem expectedImprovement_le_of_abs_sub_le {τ m s R gVal : ℝ}
    (hs : 0 ≤ s) (herr : |gVal - m| ≤ R * s) :
    expectedImprovement τ m s ≤ max (τ - gVal) 0 + unitExpectedImprovement R * s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · have hgm : gVal = m := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using herr))
    simp [hgm]
  · have hsub : τ - m ≤ max (τ - gVal) 0 + R * s := by
      have h1 : gVal - m ≤ R * s := (le_abs_self _).trans herr
      linarith [le_max_left (τ - gVal) 0]
    have hu : standardizedImprovement τ m s ≤ R + max (τ - gVal) 0 / s := by
      rw [standardizedImprovement_def, div_le_iff₀ hs_pos]
      have halg : (R + max (τ - gVal) 0 / s) * s = max (τ - gVal) 0 + R * s := by
        field_simp [hs_pos.ne']
        ring
      linarith
    rw [expectedImprovement_eq_mul_unitExpectedImprovement hs_pos]
    have ha : 0 ≤ max (τ - gVal) 0 / s := div_nonneg (le_max_right _ _) hs_pos.le
    calc s * unitExpectedImprovement (standardizedImprovement τ m s)
        ≤ s * unitExpectedImprovement (R + max (τ - gVal) 0 / s) :=
          mul_le_mul_of_nonneg_left (monotone_unitExpectedImprovement hu) hs_pos.le
      _ ≤ s * (unitExpectedImprovement R + max (τ - gVal) 0 / s) :=
          mul_le_mul_of_nonneg_left (unitExpectedImprovement_add_le R ha) hs_pos.le
      _ = max (τ - gVal) 0 + unitExpectedImprovement R * s := by
          field_simp [hs_pos.ne']
          ring

/-- Euclidean packing bound: if $S \subseteq \overline{B}(x_0, R)$ is a finite $\delta$-separated
subset of `EuclideanSpace ℝ (Fin d)` ($\delta > 0$, $R \ge 0$), then
$|S| \le (2 R / \delta + 1)^d$. -/
theorem card_separated_le_of_subset_closedBall {d : ℕ} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (x₀ : EuclideanSpace ℝ (Fin d))
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hsub : ∀ x ∈ S, x ∈ Metric.closedBall x₀ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    (S.card : ℝ) ≤ (2 * R / δ + 1) ^ d := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hRδ : 0 < R + δ / 2 := by linarith
  have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ Metric.ball x (δ / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 : dist x z < δ / 2 := by simpa [dist_comm] using Metric.mem_ball.mp hzx
    have h2 : dist z y < δ / 2 := Metric.mem_ball.mp hzy
    linarith [dist_triangle x z y, hsep x hx y hy hxy]
  have hunion : (⋃ x ∈ S, Metric.ball x (δ / 2)) ⊆ Metric.ball x₀ (R + δ / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [Metric.mem_ball] at hzx ⊢
    have hxR : dist x x₀ ≤ R := Metric.mem_closedBall.mp (hsub x hx)
    linarith [dist_triangle z x x₀]
  have hmeas_le : ∑ x ∈ S, volume (Metric.ball x (δ / 2)) ≤
      volume (Metric.ball x₀ (R + δ / 2)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact measure_mono hunion
  have hball_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      volume (Metric.ball x (δ / 2)) =
        ENNReal.ofReal ((δ / 2) ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro x
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x hδ2
  have hbig_eq : volume (Metric.ball x₀ (R + δ / 2)) =
      ENNReal.ofReal ((R + δ / 2) ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x₀ hRδ
  rw [Finset.sum_congr rfl (fun x _ ↦ hball_eq x), Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    hbig_eq] at hmeas_le
  have hvol_pos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have hvol_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    (MeasureTheory.measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := 1)).ne
  have hcancel : (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ d) ≤
      ENNReal.ofReal ((R + δ / 2) ^ d) :=
    (ENNReal.mul_le_mul_iff_left hvol_pos hvol_top).mp hmeas_le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (pow_nonneg hRδ.le d)] at hcancel
  have hdiv : (S.card : ℝ) ≤ (R + δ / 2) ^ d / (δ / 2) ^ d :=
    (le_div_iff₀ (pow_pos hδ2 d)).mpr hcancel
  calc (S.card : ℝ) ≤ (R + δ / 2) ^ d / (δ / 2) ^ d := hdiv
    _ = ((R + δ / 2) / (δ / 2)) ^ d := (div_pow _ _ d).symm
    _ = (2 * R / δ + 1) ^ d := by
        congr 1
        field_simp [hδ.ne']

end BullElementaryBounds

/-! ### 4. Continuity, Trajectory Existence, and Bull's $O(n^{-1/d})$ Convergence Rate -/

section BullTheorem

private lemma infinite_of_interior_nonempty {d : ℕ} (hd : 0 < d)
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} (hR₀_int : (interior R₀).Nonempty) :
    Infinite ↥R₀ := by
  obtain ⟨c, hc⟩ := hR₀_int
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  let φ : ℕ → ↥R₀ := fun n ↦
    ⟨c + (r / ((n : ℝ) + 2)) • e₀, interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
        Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity))]
      exact div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])))⟩
  have hφ : Function.Injective φ := by
    intro m n hmn
    have hval : c + (r / ((m : ℝ) + 2)) • e₀ = c + (r / ((n : ℝ) + 2)) • e₀ :=
      congrArg Subtype.val hmn
    have hsmul : (r / ((m : ℝ) + 2)) • e₀ = (r / ((n : ℝ) + 2)) • e₀ := add_left_cancel hval
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) hsmul
    simp [e₀] at hcoord
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm, hn, hr.ne'] at hcoord
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)
  exact Infinite.of_injective φ hφ

private lemma norm_kerFun_sub_le_of_maternFiveHalves {d : ℕ}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} {ℓ : Fin d → ℝ} {ℓMin : ℝ}
    (hℓMin : 0 < ℓMin) (hℓ : ∀ j, ℓMin ≤ ℓ j)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥R₀ ℝ]
    (hker : ∀ x y : ↥R₀, RKHS.kernel H x y 1 = maternFiveHalvesKernel ℓ x.val y.val)
    (x y : ↥R₀) :
    ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ≤ √(5 / 3) / ℓMin * dist x y := by
  have hsq : ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2 ≤
      (√(5 / 3) / ℓMin * dist x y) ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      RKHS.kerFun_inner, RKHS.kerFun_inner, RKHS.kerFun_inner,
      RKHS.kerFun_apply, RKHS.kerFun_apply, RKHS.kerFun_apply,
      hker, hker, hker, maternFiveHalvesKernel_self, maternFiveHalvesKernel_self]
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    have hbound := one_sub_maternFiveHalvesKernel_le hℓMin hℓ y.val x.val
    rw [maternFiveHalvesKernel_symm ℓ y.val x.val] at hbound
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3), Subtype.dist_eq,
      dist_eq_norm, norm_sub_rev]
    calc 1 - 2 * maternFiveHalvesKernel ℓ x.val y.val + 1
        = 2 * (1 - maternFiveHalvesKernel ℓ x.val y.val) := by ring
      _ ≤ 2 * (5 / (6 * ℓMin ^ 2) * ‖y.val - x.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hbound zero_le_two
      _ = 5 / 3 / ℓMin ^ 2 * ‖y.val - x.val‖ ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma continuous_rkhs_of_maternFiveHalves {d : ℕ}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} {ℓ : Fin d → ℝ} {ℓMin : ℝ}
    (hℓMin : 0 < ℓMin) (hℓ : ∀ j, ℓMin ≤ ℓ j)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥R₀ ℝ]
    (hker : ∀ x y : ↥R₀, RKHS.kernel H x y 1 = maternFiveHalvesKernel ℓ x.val y.val)
    (f : H) : Continuous (f : ↥R₀ → ℝ) := by
  have hlip : LipschitzWith ⟨‖f‖ * (√(5 / 3) / ℓMin), by positivity⟩ (f : ↥R₀ → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    have hrepr : f x - f y = ⟪f, RKHS.kerFun H x 1 - RKHS.kerFun H y 1⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm (RKHS.kerFun H x 1) f,
        real_inner_comm (RKHS.kerFun H y 1) f, RKHS.kerFun_inner, RKHS.kerFun_inner]
      simp
    calc |f x - f y| = |⟪f, RKHS.kerFun H x 1 - RKHS.kerFun H y 1⟫_ℝ| := by rw [hrepr]
      _ ≤ ‖f‖ * ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f‖ * (√(5 / 3) / ℓMin * dist x y) :=
          mul_le_mul_of_nonneg_left (norm_kerFun_sub_le_of_maternFiveHalves hℓMin hℓ hker x y)
            (norm_nonneg f)
      _ = ‖f‖ * (√(5 / 3) / ℓMin) * dist x y := by ring
  exact hlip.continuous

private lemma continuous_powerFunction_of_maternFiveHalves {d : ℕ}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} {ℓ : Fin d → ℝ} {ℓMin : ℝ}
    (hℓMin : 0 < ℓMin) (hℓ : ∀ j, ℓMin ≤ ℓ j)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥R₀ ℝ]
    (hker : ∀ x y : ↥R₀, RKHS.kernel H x y 1 = maternFiveHalvesKernel ℓ x.val y.val)
    {k : ℕ} (x : Fin k → ↥R₀) : Continuous (RKHS.powerFunction H x) := by
  let V := RKHS.nodalSubspace H x
  have hlip : LipschitzWith ⟨√(5 / 3) / ℓMin, by positivity⟩ (RKHS.powerFunction H x) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.dist_eq, RKHS.powerFunction_eq_norm_sub_starProjection H x z₁,
      RKHS.powerFunction_eq_norm_sub_starProjection H x z₂]
    set w := RKHS.kerFun H z₁ 1 - RKHS.kerFun H z₂ 1
    have hdiff :
        (RKHS.kerFun H z₁ 1 - V.starProjection (RKHS.kerFun H z₁ 1)) -
          (RKHS.kerFun H z₂ 1 - V.starProjection (RKHS.kerFun H z₂ 1)) =
        w - V.starProjection w := by
      simp only [w, map_sub]
      abel
    have hproj : ‖w - V.starProjection w‖ ≤ ‖w‖ := by
      have horth : ⟪V.starProjection w, w - V.starProjection w⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact V.starProjection_inner_eq_zero w _ (V.starProjection_apply_mem w)
      have hsq : ‖w‖ ^ 2 = ‖V.starProjection w‖ ^ 2 + ‖w - V.starProjection w‖ ^ 2 := by
        calc ‖w‖ ^ 2 = ‖V.starProjection w + (w - V.starProjection w)‖ ^ 2 := by
              rw [add_sub_cancel]
          _ = ‖V.starProjection w‖ ^ 2 + 2 * ⟪V.starProjection w, w - V.starProjection w⟫_ℝ +
                ‖w - V.starProjection w‖ ^ 2 := norm_add_sq_real _ _
          _ = ‖V.starProjection w‖ ^ 2 + ‖w - V.starProjection w‖ ^ 2 := by rw [horth]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by linarith [sq_nonneg ‖V.starProjection w‖])
    calc |‖RKHS.kerFun H z₁ 1 - V.starProjection (RKHS.kerFun H z₁ 1)‖ -
            ‖RKHS.kerFun H z₂ 1 - V.starProjection (RKHS.kerFun H z₂ 1)‖|
        ≤ ‖(RKHS.kerFun H z₁ 1 - V.starProjection (RKHS.kerFun H z₁ 1)) -
            (RKHS.kerFun H z₂ 1 - V.starProjection (RKHS.kerFun H z₂ 1))‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖w - V.starProjection w‖ := by rw [hdiff]
      _ ≤ ‖w‖ := hproj
      _ ≤ √(5 / 3) / ℓMin * dist z₁ z₂ :=
          norm_kerFun_sub_le_of_maternFiveHalves hℓMin hℓ hker z₁ z₂
  exact hlip.continuous

private lemma continuous_expectedImprovement_comp {X : Type*} [TopologicalSpace X]
    (τ : ℝ) {m s : X → ℝ} (hm : Continuous m) (hs : Continuous s) (hs_nn : ∀ x, 0 ≤ s x) :
    Continuous (fun x ↦ expectedImprovement τ (m x) (s x)) := by
  have hint_abs : Integrable (fun z : ℝ ↦ |z| * gaussianPDFReal 0 1 z) := by
    refine ((integrable_improvement_mul_gaussianPDFReal 0 0 (-1)).add
      (integrable_improvement_mul_gaussianPDFReal 0 0 1)).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← add_mul]
    congr 1
    rcases le_total z 0 with hz | hz
    · rw [abs_of_nonpos hz, show 0 - (0 + (-1 : ℝ) * z) = z by ring,
        show 0 - (0 + (1 : ℝ) * z) = -z by ring, max_eq_right hz,
        max_eq_left (neg_nonneg.mpr hz), zero_add]
    · rw [abs_of_nonneg hz, show 0 - (0 + (-1 : ℝ) * z) = z by ring,
        show 0 - (0 + (1 : ℝ) * z) = -z by ring, max_eq_left hz,
        max_eq_right (neg_nonpos.mpr hz), add_zero]
  set C : ℝ := ∫ z : ℝ, |z| * gaussianPDFReal 0 1 z
  have hC_nn : 0 ≤ C :=
    integral_nonneg fun z ↦ mul_nonneg (abs_nonneg z) (gaussianPDFReal_nonneg 0 1 z)
  have hbound : ∀ m₁ m₂ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ →
      |expectedImprovement τ m₁ s₁ - expectedImprovement τ m₂ s₂| ≤
        |m₁ - m₂| + C * |s₁ - s₂| := by
    intro m₁ m₂ s₁ s₂ hs₁ hs₂
    rw [expectedImprovement_eq_integral_of_nonneg τ m₁ hs₁,
      expectedImprovement_eq_integral_of_nonneg τ m₂ hs₂,
      ← integral_sub (integrable_improvement_mul_gaussianPDFReal τ m₁ s₁)
        (integrable_improvement_mul_gaussianPDFReal τ m₂ s₂)]
    have hdom : Integrable
        (fun z : ℝ ↦ |m₁ - m₂| * gaussianPDFReal 0 1 z +
          |s₁ - s₂| * (|z| * gaussianPDFReal 0 1 z)) :=
      ((integrable_gaussianPDFReal 0 1).const_mul _).add (hint_abs.const_mul _)
    have hle : ∫ z : ℝ, ‖max (τ - (m₁ + s₁ * z)) 0 * gaussianPDFReal 0 1 z -
          max (τ - (m₂ + s₂ * z)) 0 * gaussianPDFReal 0 1 z‖ ≤
        ∫ z : ℝ, (|m₁ - m₂| * gaussianPDFReal 0 1 z +
          |s₁ - s₂| * (|z| * gaussianPDFReal 0 1 z)) := by
      refine integral_mono
        ((integrable_improvement_mul_gaussianPDFReal τ m₁ s₁).sub
          (integrable_improvement_mul_gaussianPDFReal τ m₂ s₂)).norm hdom fun z ↦ ?_
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
      have hmax : |max (τ - (m₁ + s₁ * z)) 0 - max (τ - (m₂ + s₂ * z)) 0| ≤
          |m₁ - m₂| + |s₁ - s₂| * |z| := by
        calc |max (τ - (m₁ + s₁ * z)) 0 - max (τ - (m₂ + s₂ * z)) 0|
            ≤ |(τ - (m₁ + s₁ * z)) - (τ - (m₂ + s₂ * z))| := abs_max_sub_max_le_abs _ _ _
          _ = |(m₂ - m₁) + (s₂ - s₁) * z| := by congr 1; ring
          _ ≤ |m₂ - m₁| + |(s₂ - s₁) * z| := abs_add_le _ _
          _ = |m₁ - m₂| + |s₁ - s₂| * |z| := by rw [abs_sub_comm, abs_mul, abs_sub_comm s₂ s₁]
      calc |max (τ - (m₁ + s₁ * z)) 0 - max (τ - (m₂ + s₂ * z)) 0| * gaussianPDFReal 0 1 z
          ≤ (|m₁ - m₂| + |s₁ - s₂| * |z|) * gaussianPDFReal 0 1 z :=
            mul_le_mul_of_nonneg_right hmax (gaussianPDFReal_nonneg 0 1 z)
        _ = |m₁ - m₂| * gaussianPDFReal 0 1 z + |s₁ - s₂| * (|z| * gaussianPDFReal 0 1 z) := by
            ring
    have heval : ∫ z : ℝ, (|m₁ - m₂| * gaussianPDFReal 0 1 z +
          |s₁ - s₂| * (|z| * gaussianPDFReal 0 1 z)) = |m₁ - m₂| + C * |s₁ - s₂| := by
      rw [integral_add ((integrable_gaussianPDFReal 0 1).const_mul _) (hint_abs.const_mul _),
        integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
      dsimp only [C]
      ring
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (hle.trans_eq heval)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ x in 𝓝 x₀, |m x - m x₀| < ε / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hm.continuousAt.tendsto)
      (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ x in 𝓝 x₀, |s x - s x₀| < ε / (2 * (C + 1)) := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hs.continuousAt.tendsto)
      (ε / (2 * (C + 1))) (by positivity)
  filter_upwards [h1, h2] with x hmx hsx
  rw [Real.dist_eq]
  calc |expectedImprovement τ (m x) (s x) - expectedImprovement τ (m x₀) (s x₀)|
      ≤ |m x - m x₀| + C * |s x - s x₀| := hbound _ _ _ _ (hs_nn x) (hs_nn x₀)
    _ < ε / 2 + (C + 1) * (ε / (2 * (C + 1))) := by
        have hCmul : C * |s x - s x₀| ≤ (C + 1) * |s x - s x₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have hCmul2 : (C + 1) * |s x - s x₀| < (C + 1) * (ε / (2 * (C + 1))) :=
          mul_lt_mul_of_pos_left hsx (by linarith)
        linarith
    _ = ε := by
        field_simp [(by linarith : C + 1 ≠ 0)]
        ring

/-- Existence of a fixed-prior Expected Improvement trajectory in
`ProbabilityTheory.MaternFiveHalvesRKHS R₀ ℓ` on every compact domain
$R_0 \subseteq \mathbb{R}^d$ ($d \ge 1$) with nonempty interior. -/
theorem exists_isFixedPriorEITrajectory {d : ℕ} (hd : 0 < d)
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hR₀_compact : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    (m₀ : MaternFiveHalvesRKHS R₀ ℓ) {σ : ℝ} (hσ : 0 ≤ σ)
    (g : MaternFiveHalvesRKHS R₀ ℓ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ z : ℕ → ↥R₀, IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ g k₀ z := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set ℓMin := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hℓMin : 0 < ℓMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hℓ j
  have hℓ_le : ∀ j, ℓMin ≤ ℓ j := fun j ↦ Finset.inf'_le ℓ (Finset.mem_univ j)
  have : Infinite ↥R₀ := infinite_of_interior_nonempty hd hR₀_int
  have : CompactSpace ↥R₀ := isCompact_iff_compactSpace.mp hR₀_compact
  have hker := kernel_maternFiveHalvesRKHS_one R₀ ℓ
  have hex_max : ∀ (t : ℕ) [NeZero t] (x : Fin t → ↥R₀),
      ∃ w : ↥R₀, IsMaxOn (gpExpectedImprovement (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ x
        (fun i ↦ g (x i))) Set.univ w := by
    intro t _ x
    have hcont_m : Continuous (rkhsGPPosteriorMean (MaternFiveHalvesRKHS R₀ ℓ) m₀ x
        (fun i ↦ g (x i))) := by
      have heq : rkhsGPPosteriorMean (MaternFiveHalvesRKHS R₀ ℓ) m₀ x (fun i ↦ g (x i)) =
          ⇑(m₀ + RKHS.kernelInterpolant (MaternFiveHalvesRKHS R₀ ℓ) x
            (fun i ↦ g (x i) - m₀ (x i))) := by
        ext z
        simp [rkhsGPPosteriorMean_def]
      rw [heq]
      exact continuous_rkhs_of_maternFiveHalves hℓMin hℓ_le hker _
    have hcont_s : Continuous (rkhsGPPosteriorStd (MaternFiveHalvesRKHS R₀ ℓ) σ x) :=
      continuous_const.mul (continuous_powerFunction_of_maternFiveHalves hℓMin hℓ_le hker x)
    have hcont_ei : Continuous (gpExpectedImprovement (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ x
        (fun i ↦ g (x i))) :=
      continuous_expectedImprovement_comp _ hcont_m hcont_s
        (rkhsGPPosteriorStd_nonneg _ hσ x)
    obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_ei.continuousOn
    exact ⟨w, hw⟩
  let init : Fin k₀ → ↥R₀ := fun i ↦ Infinite.natEmbedding ↥R₀ i.val
  let nextPt : ∀ (t : ℕ) [NeZero t], (Fin t → ↥R₀) → ↥R₀ := fun t _ x ↦
    Classical.choose (hex_max t x)
  let step : ∀ (t : ℕ), (∀ m < t, ↥R₀) → ↥R₀ := fun t rec ↦
    if ht : t < k₀ then init ⟨t, ht⟩
    else
      have : NeZero t := ⟨by omega⟩
      nextPt t (fun i : Fin t ↦ rec i.val i.isLt)
  let seq : ℕ → ↥R₀ := fun t ↦ WellFounded.fix Nat.lt_wfRel.wf step t
  have hseq_lt : ∀ {t : ℕ} (ht : t < k₀), seq t = init ⟨t, ht⟩ := by
    intro t ht
    change WellFounded.fix Nat.lt_wfRel.wf step t = init ⟨t, ht⟩
    rw [WellFounded.fix_eq]
    simp only [step, ht, ↓reduceDIte]
  have hseq_ge : ∀ {t : ℕ} [NeZero t], k₀ ≤ t →
      seq t = nextPt t (fun i : Fin t ↦ seq i.val) := by
    intro t _ ht
    change WellFounded.fix Nat.lt_wfRel.wf step t = _
    rw [WellFounded.fix_eq]
    simp only [step, not_lt.mpr ht, ↓reduceDIte]
    rfl
  refine ⟨seq, hk₀, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    rw [hseq_lt i.isLt, hseq_lt j.isLt] at hij
    exact Fin.ext ((Infinite.natEmbedding ↥R₀).injective hij)
  · intro t _ ht
    rw [hseq_ge ht]
    exact Classical.choose_spec (hex_max t (fun i : Fin t ↦ seq i.val))

private lemma abs_apply_le_norm_of_maternFiveHalves {d : ℕ}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} {ℓ : Fin d → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥R₀ ℝ]
    (hker : ∀ x y : ↥R₀, RKHS.kernel H x y 1 = maternFiveHalvesKernel ℓ x.val y.val)
    (g : H) (x : ↥R₀) : |g x| ≤ ‖g‖ := by
  have hnormk : ‖RKHS.kerFun H x 1‖ = 1 := by
    have hsq : ‖RKHS.kerFun H x 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, RKHS.kerFun_apply, hker,
        maternFiveHalvesKernel_self]
      simp
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (RKHS.kerFun H x 1)])
  have hrepr : g x = ⟪g, RKHS.kerFun H x 1⟫_ℝ := by
    rw [real_inner_comm, RKHS.kerFun_inner]
    simp
  calc |g x| = |⟪g, RKHS.kerFun H x 1⟫_ℝ| := by rw [hrepr]
    _ ≤ ‖g‖ * ‖RKHS.kerFun H x 1‖ := abs_real_inner_le_norm _ _
    _ = ‖g‖ := by rw [hnormk, mul_one]

private lemma powerFunction_le_dist_node {d : ℕ}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} {ℓ : Fin d → ℝ} {ℓMin : ℝ}
    (hℓMin : 0 < ℓMin) (hℓ : ∀ j, ℓMin ≤ ℓ j)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥R₀ ℝ]
    (hker : ∀ x y : ↥R₀, RKHS.kernel H x y 1 = maternFiveHalvesKernel ℓ x.val y.val)
    {k : ℕ} (x : Fin k → ↥R₀) (j : Fin k) (z : ↥R₀) :
    RKHS.powerFunction H x z ≤ √(5 / 3) / ℓMin * dist z.val (x j).val := by
  classical
  have hle : RKHS.powerFunction H x z ≤ ‖RKHS.kerFun H z 1 - RKHS.kerFun H (x j) 1‖ := by
    rw [RKHS.powerFunction_def]
    refine csInf_le ⟨0, ?_⟩ ⟨Pi.single j (1 : ℝ), ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact norm_nonneg _
    · simp [Pi.single_apply]
  exact hle.trans (by
    simpa [Subtype.dist_eq] using norm_kerFun_sub_le_of_maternFiveHalves hℓMin hℓ hker z (x j))

private lemma inf'_fin_succ_eq_min {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin (k + 1) ↦ f i.val) =
      min (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin k ↦ f i.val)) (f k) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      exact Finset.inf'_le (fun i : Fin (k + 1) ↦ f i.val) (Finset.mem_univ j.castSucc)
    · exact Finset.inf'_le (fun i : Fin (k + 1) ↦ f i.val) (Finset.mem_univ (Fin.last k))
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    refine i.lastCases ?_ (fun j ↦ ?_)
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans
        (Finset.inf'_le (fun j : Fin k ↦ f j.val) (Finset.mem_univ j))

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f t - f (t + 1)) = f a - f b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a m), ih (Nat.le_add_right a m)]
    ring

private lemma bull_caseA_regret_le {d k₀ n : ℕ} (hd : 0 < d) (hk₀n : k₀ ≤ n) (hn_pos : 1 ≤ n)
    {B_g c₁ : ℝ} (hBg : 0 ≤ B_g) (hc₁ : 0 < c₁) {Δ : ℕ → ℝ}
    (hΔn : 0 < Δ n) (hΔk₀ : Δ k₀ ≤ 2 * B_g)
    (hstep_nn : ∀ t ∈ Finset.Ico k₀ n, 0 ≤ Δ t - Δ (t + 1))
    {A : Finset ℕ} (hAsub : A ⊆ Finset.Ico k₀ n)
    (hAel : ∀ t ∈ A, c₁ / 2 * Δ n ≤ Δ t - Δ (t + 1))
    (hAbig : (n : ℝ) / 4 ≤ (A.card : ℝ)) :
    Δ n ≤ 16 * B_g / c₁ * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  have hsum_A : (A.card : ℝ) * (c₁ / 2 * Δ n) ≤ ∑ t ∈ A, (Δ t - Δ (t + 1)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hAel
  have hsum_le : ∑ t ∈ A, (Δ t - Δ (t + 1)) ≤ ∑ t ∈ Finset.Ico k₀ n, (Δ t - Δ (t + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hAsub fun t ht _ ↦ hstep_nn t ht
  have htelesc : ∑ t ∈ Finset.Ico k₀ n, (Δ t - Δ (t + 1)) = Δ k₀ - Δ n :=
    sum_Ico_sub_succ Δ hk₀n
  have hmul : (n : ℝ) * c₁ * Δ n ≤ 16 * B_g := by
    have h2 : (n : ℝ) / 4 * (c₁ / 2 * Δ n) ≤ (A.card : ℝ) * (c₁ / 2 * Δ n) :=
      mul_le_mul_of_nonneg_right hAbig (by positivity)
    linarith
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔn_inv : Δ n ≤ 16 * B_g / c₁ * (n : ℝ)⁻¹ := by
    calc Δ n = (n : ℝ) * c₁ * Δ n / ((n : ℝ) * c₁) := by field_simp [hn_pos_r.ne', hc₁.ne']
      _ ≤ 16 * B_g / ((n : ℝ) * c₁) :=
          div_le_div_of_nonneg_right hmul (mul_pos hn_pos_r hc₁).le
      _ = 16 * B_g / c₁ * (n : ℝ)⁻¹ := by field_simp [hn_pos_r.ne', hc₁.ne']
  have hpow_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) := by
    rw [← Real.rpow_neg_one (n : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) ?_
    have hdiv1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)
    linarith
  exact hΔn_inv.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))

private lemma bull_caseB_regret_le {d k₀ n : ℕ} (hd : 0 < d)
    (hn_2k : 2 * k₀ ≤ n) (hn_pow : k₀ + 2 ^ (d + 1) ≤ n)
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R_dom c₁ c₂ σ L_K Δn : ℝ} (hR_dom : 0 ≤ R_dom) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hσ : 0 < σ) (hLK : 0 < L_K) (hΔn : 0 < Δn)
    {z : ℕ → ↥R₀} (hz_inj : Function.Injective (fun i : Fin n ↦ z i.val))
    (hz_ball : ∀ x : ↥R₀, x.val ∈ Metric.closedBall x₀ R_dom)
    {B : Finset ℕ} (hBsub : B ⊆ Finset.Ico k₀ n)
    (hBbig : ((n - k₀ : ℕ) : ℝ) / 2 ≤ (B.card : ℝ))
    (hBpair : ∀ a ∈ B, ∀ b ∈ B, a < b → c₁ / 2 * Δn ≤ c₂ * σ * L_K * dist (z b).val (z a).val) :
    Δn ≤ 32 * R_dom * c₂ * σ * L_K / c₁ * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  classical
  set δ := c₁ / 2 * Δn / (c₂ * σ * L_K)
  have hδ_pos : 0 < δ := by positivity
  let S : Finset (EuclideanSpace ℝ (Fin d)) := B.image fun t ↦ (z t).val
  have hS_card : S.card = B.card := by
    refine Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_
    have h1 : t₁ < n := (Finset.mem_Ico.mp (hBsub ht₁)).2
    have h2 : t₂ < n := (Finset.mem_Ico.mp (hBsub ht₂)).2
    exact congrArg Fin.val (hz_inj (a₁ := ⟨t₁, h1⟩) (a₂ := ⟨t₂, h2⟩) (Subtype.ext hEq))
  have hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hy
    have hne : t₁ ≠ t₂ := fun h ↦ hxy (h ▸ rfl)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [dist_comm]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith [hBpair t₁ ht₁ t₂ ht₂ hlt])
    · exact (div_le_iff₀ (by positivity)).mpr (by linarith [hBpair t₂ ht₂ t₁ ht₁ hgt])
  have hpack : (B.card : ℝ) ≤ (2 * R_dom / δ + 1) ^ d := by
    rw [← hS_card]
    refine card_separated_le_of_subset_closedBall hδ_pos hR_dom x₀ S ?_ hS_sep
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact hz_ball (z t)
  have hM_ge_pow : (2 : ℝ) ^ d ≤ ((n - k₀ : ℕ) : ℝ) / 2 := by
    have h2 : 2 * 2 ^ d ≤ n - k₀ := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      omega
    have h2r : (2 : ℝ) * (2 : ℝ) ^ d ≤ ((n - k₀ : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hM_ge_half : (n : ℝ) / 2 ≤ ((n - k₀ : ℕ) : ℝ) := by
    have hnk_r : (2 : ℝ) * (k₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2k
    rw [Nat.cast_sub (by omega)]
    linarith
  have hhd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrpow_le : (((n - k₀ : ℕ) : ℝ) / 2) ^ (1 / (d : ℝ)) ≤ 2 * R_dom / δ + 1 := by
    have h1 := Real.rpow_le_rpow (by positivity) (hBbig.trans hpack)
      (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rwa [← Real.rpow_natCast (2 * R_dom / δ + 1) d,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hhd_pos.ne', Real.rpow_one] at h1
  have hrpow_ge2 : (2 : ℝ) ≤ (((n - k₀ : ℕ) : ℝ) / 2) ^ (1 / (d : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hM_ge_pow
      (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rwa [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul zero_le_two,
      mul_one_div_cancel hhd_pos.ne', Real.rpow_one] at h1
  have hn4_le : ((n : ℝ) / 4) ^ (1 / (d : ℝ)) ≤ (((n - k₀ : ℕ) : ℝ) / 2) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h4_le : (4 : ℝ) ^ (1 / (d : ℝ)) ≤ 4 := by
    have h1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hhd_pos.le
    calc (4 : ℝ) ^ (1 / (d : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 4 := Real.rpow_one 4
  have hstep_δ : (n : ℝ) ^ (1 / (d : ℝ)) / 8 ≤ 2 * R_dom / δ := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hdiv_ge : (n : ℝ) ^ (1 / (d : ℝ)) / 4 ≤ ((n : ℝ) / 4) ^ (1 / (d : ℝ)) := by
      rw [Real.div_rpow (Nat.cast_nonneg n) (by norm_num)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) h4pos h4_le
    linarith
  have hn_pos : 0 < n := by
    have hpow_pos : 0 < 2 ^ (d + 1) := pow_pos (by norm_num) _
    omega
  have hn_rpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / (d : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) _
  have hδ_le : δ ≤ 16 * R_dom * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
    have hmul : δ * (n : ℝ) ^ (1 / (d : ℝ)) ≤ 16 * R_dom := by
      linarith [(le_div_iff₀ hδ_pos).mp hstep_δ]
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    exact (le_div_iff₀ hn_rpow_pos).mpr hmul
  have hΔn_eq : Δn = 2 * c₂ * σ * L_K / c₁ * δ := by
    dsimp only [δ]
    field_simp [hc₁.ne', hc₂.ne', hσ.ne', hLK.ne']
  calc Δn = 2 * c₂ * σ * L_K / c₁ * δ := hΔn_eq
    _ ≤ 2 * c₂ * σ * L_K / c₁ * (16 * R_dom * (n : ℝ) ^ (-(1 / (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
    _ = 32 * R_dom * c₂ * σ * L_K / c₁ * (n : ℝ) ^ (-(1 / (d : ℝ))) := by ring

/-- **Bull (2011), Theorem 2 (Deterministic Convergence Rate for Fixed-Prior Matérn-$5/2$ EI)**:
over a compact domain $R_0 \subseteq \mathbb{R}^d$ ($d \ge 1$) with nonempty interior, for any
complete RKHS $H$ on $R_0$ with anisotropic Matérn-$5/2$ kernel $K_{5/2, \ell}$ ($\ell_j > 0$),
prior mean $m_0 \in H$, scale $\sigma > 0$, norm bound $B_g \ge 0$, and initial design size
$k_0 \ge 1$, there exist constants $C_{\mathrm{EI}} \ge 0$ and $n_0 \ge 1$ such that for every
$g \in H$ with $\|g\|_H \le B_g$, every fixed-prior EI trajectory $z$, and every $n \ge n_0$,
the simple regret satisfies
$\min_{0 \le i < n} g(z_i) - \inf_{x \in R_0} g(x) \le C_{\mathrm{EI}} n^{-1/d}$. -/
theorem fixedPriorEI_regret_le {d : ℕ} (hd : 0 < d)
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hR₀_compact : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥R₀ ℝ]
    (hker : ∀ x y : ↥R₀, RKHS.kernel H x y 1 = maternFiveHalvesKernel ℓ x.val y.val)
    (m₀ : H) {σ B_g : ℝ} (hσ : 0 < σ) (hBg : 0 ≤ B_g) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ C_EI ≥ 0, ∃ n₀ : ℕ, ∃ (hn₀ : 1 ≤ n₀),
      ∀ (g : H), ‖g‖ ≤ B_g →
      ∀ (z : ℕ → ↥R₀), IsFixedPriorEITrajectory H m₀ σ g k₀ z →
      ∀ n (hn : n₀ ≤ n),
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun i : Fin n ↦ g (z i.val)) -
          sInf (Set.range (g : ↥R₀ → ℝ)) ≤
          C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set ℓMin := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hℓMin : 0 < ℓMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hℓ j
  have hℓ_le : ∀ j, ℓMin ≤ ℓ j := fun j ↦ Finset.inf'_le ℓ (Finset.mem_univ j)
  have : Infinite ↥R₀ := infinite_of_interior_nonempty hd hR₀_int
  have : CompactSpace ↥R₀ := isCompact_iff_compactSpace.mp hR₀_compact
  have hK_spd : Matrix.IsStrictlyPosDefKernel (fun a b : ↥R₀ ↦ RKHS.kernel H a b 1) := by
    have heq : (fun a b : ↥R₀ ↦ RKHS.kernel H a b 1) =
        fun a b : ↥R₀ ↦ maternFiveHalvesKernel ℓ a.val b.val := by
      ext a b; exact hker a b
    exact heq ▸ (isStrictlyPosDefKernel_maternFiveHalvesKernel hℓ).comp_injective
      Subtype.val_injective
  obtain ⟨x₀, hx₀⟩ := hR₀_int
  obtain ⟨R_raw, hR_raw⟩ := hR₀_compact.isBounded.subset_closedBall x₀
  set R_dom := max R_raw 0
  have hR_dom_nn : 0 ≤ R_dom := le_max_right _ _
  have hR₀_ball : ∀ x : ↥R₀, x.val ∈ Metric.closedBall x₀ R_dom := fun x ↦
    Metric.closedBall_subset_closedBall (le_max_left _ _) (hR_raw x.property)
  set L_K := √(5 / 3) / ℓMin
  have hLK_pos : 0 < L_K := by positivity
  set R_env := (B_g + ‖m₀‖) / σ
  have hRenv_nn : 0 ≤ R_env := by positivity
  set c₁ := unitExpectedImprovement (-R_env) / (R_env + 1)
  have hc₁_pos : 0 < c₁ := div_pos (unitExpectedImprovement_pos _) (by linarith)
  set c₂ := unitExpectedImprovement R_env
  have hc₂_pos : 0 < c₂ := unitExpectedImprovement_pos _
  set C_EI := max (16 * B_g / c₁) (32 * R_dom * c₂ * σ * L_K / c₁)
  have hCEI_nn : 0 ≤ C_EI := le_trans (by positivity) (le_max_left _ _)
  set n₀ := max (2 * k₀) (k₀ + 2 ^ (d + 1))
  refine ⟨C_EI, hCEI_nn, n₀, by omega, fun g hg z hz n hn ↦ ?_⟩
  have hcont_g : Continuous (g : ↥R₀ → ℝ) := continuous_rkhs_of_maternFiveHalves hℓMin hℓ_le hker g
  obtain ⟨xStar, _, hxStar_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_g.continuousOn
  have hsInf_eq : sInf (Set.range (g : ↥R₀ → ℝ)) = g xStar := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨g xStar, by rintro _ ⟨x, rfl⟩; exact hxStar_min (Set.mem_univ x)⟩ ⟨xStar, rfl⟩
    · exact le_csInf ⟨g xStar, xStar, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hxStar_min (Set.mem_univ x))
  rw [hsInf_eq]
  let bestVal : ℕ → ℝ := fun t ↦
    if ht : 1 ≤ t then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i : Fin t ↦ g (z i.val))
    else g (z 0)
  have hbest_eq : ∀ {t : ℕ} (ht : 1 ≤ t),
      bestVal t = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin t ↦ g (z i.val)) := fun ht ↦ by simp only [bestVal, ht, ↓reduceDIte]
  have hn_pos : 1 ≤ n := by omega
  rw [← hbest_eq hn_pos]
  let Δ : ℕ → ℝ := fun t ↦ bestVal t - g xStar
  change Δ n ≤ C_EI * (n : ℝ) ^ (-(1 / (d : ℝ)))
  have hΔ_nn : ∀ {t : ℕ}, 1 ≤ t → 0 ≤ Δ t := fun ht ↦ by
    simp only [Δ, hbest_eq ht, sub_nonneg]
    exact Finset.le_inf' _ _ fun i _ ↦ hxStar_min (Set.mem_univ (z i.val))
  rcases (hΔ_nn hn_pos).eq_or_lt with hΔn_zero | hΔn_pos
  · rw [← hΔn_zero]
    exact mul_nonneg hCEI_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hΔ_step : ∀ {t : ℕ}, 1 ≤ t → max (bestVal t - g (z t)) 0 = Δ t - Δ (t + 1) := by
    intro t ht
    have hsucc : bestVal (t + 1) = min (bestVal t) (g (z t)) := by
      rw [hbest_eq (by omega : 1 ≤ t + 1), hbest_eq ht]
      exact inf'_fin_succ_eq_min ht (fun m ↦ g (z m))
    simp only [Δ, hsucc]
    rcases le_total (g (z t)) (bestVal t) with hle | hge
    · rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [min_eq_left hge, max_eq_right (sub_nonpos.mpr hge)]; ring
  have hΔ_anti : ∀ {t₁ t₂ : ℕ}, 1 ≤ t₁ → t₁ ≤ t₂ → Δ t₂ ≤ Δ t₁ := by
    intro t₁ t₂ ht₁ hle
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hnn : 0 ≤ Δ (t₁ + m) - Δ (t₁ + m + 1) :=
        (le_max_right (bestVal (t₁ + m) - g (z (t₁ + m))) 0).trans_eq (hΔ_step (by omega))
      rw [← Nat.add_assoc]
      linarith [ih (Nat.le_add_right t₁ m)]
  have hg_abs : ∀ x : ↥R₀, |g x| ≤ B_g := fun x ↦
    (abs_apply_le_norm_of_maternFiveHalves hker g x).trans hg
  have hΔk₀_le : Δ k₀ ≤ 2 * B_g := by
    have h1 : bestVal k₀ ≤ g (z 0) := by
      rw [hbest_eq hk₀]
      exact Finset.inf'_le (fun i : Fin k₀ ↦ g (z i.val)) (Finset.mem_univ ⟨0, by omega⟩)
    linarith [(le_abs_self _).trans (hg_abs (z 0)), neg_le_of_abs_le (hg_abs xStar)]
  have hgm₀_le : ‖g - m₀‖ ≤ R_env * σ := by
    have hRmul : R_env * σ = B_g + ‖m₀‖ := div_mul_cancel₀ _ hσ.ne'
    linarith [norm_sub_le g m₀]
  have hstep_ineq : ∀ t ∈ Finset.Ico k₀ n,
      c₁ * Δ n ≤ (Δ t - Δ (t + 1)) +
        c₂ * rkhsGPPosteriorStd H σ (fun i : Fin t ↦ z i.val) (z t) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have ht_pos : 1 ≤ t := by omega
    have : NeZero t := ⟨by omega⟩
    let x_t : Fin t → ↥R₀ := fun i ↦ z i.val
    let y_t : Fin t → ℝ := fun i ↦ g (z i.val)
    have hx_inj : Function.Injective x_t := hz.injective_prefix hK_spd hσ t
    have hx_pd : (RKHS.collocationMatrix H x_t).PosDef :=
      RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H hK_spd hx_inj
    have herr : ∀ w : ↥R₀, |g w - rkhsGPPosteriorMean H m₀ x_t y_t w| ≤
        R_env * rkhsGPPosteriorStd H σ x_t w := fun w ↦ by
      calc |g w - rkhsGPPosteriorMean H m₀ x_t y_t w|
          ≤ ‖g - m₀‖ * RKHS.powerFunction H x_t w :=
            abs_sub_rkhsGPPosteriorMean_le H m₀ g hx_pd w
        _ ≤ (R_env * σ) * RKHS.powerFunction H x_t w :=
            mul_le_mul_of_nonneg_right hgm₀_le (RKHS.powerFunction_nonneg x_t w)
        _ = R_env * rkhsGPPosteriorStd H σ x_t w := by rw [rkhsGPPosteriorStd_def]; ring
    have hxStar_notMem : xStar ∉ Set.range x_t := by
      rintro ⟨j, hj⟩
      have hle : bestVal t ≤ g xStar := by
        rw [hbest_eq ht_pos, ← hj]
        exact Finset.inf'_le y_t (Finset.mem_univ j)
      linarith [hΔ_anti ht_pos ht.2.le, sub_nonpos.mpr hle]
    have hlow : c₁ * Δ t ≤ gpExpectedImprovement H m₀ σ x_t y_t xStar := by
      rw [gpExpectedImprovement_def]
      exact expectedImprovement_ge_of_abs_sub_le
        (rkhsGPPosteriorStd_pos_of_notMem_range H hK_spd hσ hx_inj hxStar_notMem)
        hRenv_nn (hΔ_nn ht_pos) (herr xStar) (by simp [Δ, hbest_eq ht_pos, y_t])
    have hmax : gpExpectedImprovement H m₀ σ x_t y_t xStar ≤
        gpExpectedImprovement H m₀ σ x_t y_t (z t) := hz.2.2 t ht.1 (Set.mem_univ xStar)
    have hup : gpExpectedImprovement H m₀ σ x_t y_t (z t) ≤
        Δ t - Δ (t + 1) + c₂ * rkhsGPPosteriorStd H σ x_t (z t) := by
      rw [gpExpectedImprovement_def, ← hbest_eq ht_pos, ← hΔ_step ht_pos]
      exact expectedImprovement_le_of_abs_sub_le
        (rkhsGPPosteriorStd_nonneg H hσ.le x_t (z t)) (herr (z t))
    linarith [mul_le_mul_of_nonneg_left (hΔ_anti ht_pos ht.2.le) hc₁_pos.le]
  let I := Finset.Ico k₀ n
  let A := I.filter fun t ↦ c₁ / 2 * Δ n ≤ Δ t - Δ (t + 1)
  let B := I.filter fun t ↦ c₁ / 2 * Δ n ≤
    c₂ * rkhsGPPosteriorStd H σ (fun i : Fin t ↦ z i.val) (z t)
  have hcover : I ⊆ A ∪ B := by
    intro t ht
    rw [Finset.mem_union]
    by_contra hneither
    push Not at hneither
    have hA : Δ t - Δ (t + 1) < c₁ / 2 * Δ n := by
      have := hneither.1; simp only [A, Finset.mem_filter, ht, true_and, not_le] at this; exact this
    have hB : c₂ * rkhsGPPosteriorStd H σ (fun i : Fin t ↦ z i.val) (z t) < c₁ / 2 * Δ n := by
      have := hneither.2; simp only [B, Finset.mem_filter, ht, true_and, not_le] at this; exact this
    linarith [hstep_ineq t ht]
  have hcard_le : ((n - k₀ : ℕ) : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (Nat.card_Ico k₀ n ▸
      (Finset.card_le_card hcover).trans (Finset.card_union_le A B))
  have hnk_2k : 2 * k₀ ≤ n := (le_max_left _ _).trans hn
  have hM_ge_half : (n : ℝ) / 2 ≤ ((n - k₀ : ℕ) : ℝ) := by
    have hnk_r : (2 : ℝ) * (k₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk_2k
    rw [Nat.cast_sub (by omega)]
    linarith
  rcases le_or_gt (((n - k₀ : ℕ) : ℝ) / 2) (A.card : ℝ) with hA_big | hA_small
  · refine (bull_caseA_regret_le (A := A) hd (by omega) hn_pos hBg hc₁_pos hΔn_pos hΔk₀_le
      (fun t ht ↦ (le_max_right (bestVal t - g (z t)) 0).trans_eq
        (hΔ_step (by rw [Finset.mem_Ico] at ht; omega)))
      (Finset.filter_subset _ _) (fun t ht ↦ (Finset.mem_filter.mp ht).2)
      (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · refine (bull_caseB_regret_le (B := B) hd hnk_2k ((le_max_right _ _).trans hn)
      hR_dom_nn hc₁_pos hc₂_pos hσ hLK_pos hΔn_pos (hz.injective_prefix hK_spd hσ n) hR₀_ball
      (Finset.filter_subset _ _) (by linarith) fun a _ b hb hab ↦ ?_).trans ?_
    · have hstd := (Finset.mem_filter.mp hb).2
      have hpf := powerFunction_le_dist_node hℓMin hℓ_le hker
        (fun i : Fin b ↦ z i.val) ⟨a, hab⟩ (z b)
      calc c₁ / 2 * Δ n
          ≤ c₂ * rkhsGPPosteriorStd H σ (fun i : Fin b ↦ z i.val) (z b) := hstd
        _ = c₂ * (σ * RKHS.powerFunction H (fun i : Fin b ↦ z i.val) (z b)) := by
            rw [rkhsGPPosteriorStd_def]
        _ ≤ c₂ * (σ * (L_K * dist (z b).val (z a).val)) := by gcongr
        _ = c₂ * σ * L_K * dist (z b).val (z a).val := by ring
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- **Bull (2011), Theorem 2 (Expected-Regret Rate for Fixed-Prior Matérn-$5/2$ EI)**:
under the hypotheses of `ProbabilityTheory.fixedPriorEI_regret_le`, for any probability space
$(\Omega_{\mathrm{EI}}, P_{\mathrm{EI}})$ and any measurable random fixed-prior EI trajectory
$z : \Omega_{\mathrm{EI}} \to \mathbb{N} \to R_0$ (almost surely satisfying
`ProbabilityTheory.IsFixedPriorEITrajectory`), the expected simple regret decays at rate
$O(n^{-1/d})$ with the same uniform constants $C_{\mathrm{EI}} \ge 0$ and $n_0 \ge 1$. -/
theorem fixedPriorEI_expected_regret_le {d : ℕ} (hd : 0 < d)
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hR₀_compact : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥R₀ ℝ]
    (hker : ∀ x y : ↥R₀, RKHS.kernel H x y 1 = maternFiveHalvesKernel ℓ x.val y.val)
    (m₀ : H) {σ B_g : ℝ} (hσ : 0 < σ) (hBg : 0 ≤ B_g) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI) [IsProbabilityMeasure P_EI] :
    ∃ C_EI ≥ 0, ∃ n₀ : ℕ, ∃ (hn₀ : 1 ≤ n₀),
      ∀ (g : H), ‖g‖ ≤ B_g →
      ∀ (z : Ω_EI → ℕ → ↥R₀),
        (∀ᵐ ω ∂P_EI, IsFixedPriorEITrajectory H m₀ σ g k₀ (z ω)) →
        (∀ n (hn : 1 ≤ n), AEStronglyMeasurable
          (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun i : Fin n ↦ g (z ω i.val))) P_EI) →
        ∀ n (hn : n₀ ≤ n),
          ∫ ω, (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
              (fun i : Fin n ↦ g (z ω i.val)) -
            sInf (Set.range (g : ↥R₀ → ℝ))) ∂P_EI ≤
            C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  obtain ⟨C_EI, hCEI_nn, n₀, hn₀, hdet⟩ :=
    fixedPriorEI_regret_le hd hR₀_compact hR₀_int hℓ hker m₀ hσ hBg hk₀
  refine ⟨C_EI, hCEI_nn, n₀, hn₀, fun g hg z htraj hmeas n hn ↦ ?_⟩
  have hn_pos : 1 ≤ n := le_trans hn₀ hn
  have hg_abs : ∀ x : ↥R₀, |g x| ≤ B_g := fun x ↦
    (abs_apply_le_norm_of_maternFiveHalves hker g x).trans hg
  have hsInf_abs : |sInf (Set.range (g : ↥R₀ → ℝ))| ≤ B_g := by
    obtain ⟨x₀, hx₀⟩ := hR₀_int
    have hne : (Set.range (g : ↥R₀ → ℝ)).Nonempty := ⟨g ⟨x₀, interior_subset hx₀⟩, _, rfl⟩
    have hbdd : BddBelow (Set.range (g : ↥R₀ → ℝ)) :=
      ⟨-B_g, by rintro _ ⟨x, rfl⟩; exact neg_le_of_abs_le (hg_abs x)⟩
    have hge : -B_g ≤ sInf (Set.range (g : ↥R₀ → ℝ)) :=
      le_csInf hne (by rintro _ ⟨x, rfl⟩; exact neg_le_of_abs_le (hg_abs x))
    have hle : sInf (Set.range (g : ↥R₀ → ℝ)) ≤ B_g :=
      (csInf_le hbdd ⟨⟨x₀, interior_subset hx₀⟩, rfl⟩).trans ((le_abs_self _).trans (hg_abs _))
    exact abs_le.mpr ⟨hge, hle⟩
  have hint : Integrable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ g (z ω i.val)) -
        sInf (Set.range (g : ↥R₀ → ℝ))) P_EI := by
    refine (integrable_const (2 * B_g)).mono'
      ((hmeas n hn_pos).sub aestronglyMeasurable_const) (ae_of_all _ fun ω ↦ ?_)
    have hinf_abs : |Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ g (z ω i.val))| ≤ B_g := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · exact Finset.le_inf' _ _ fun i _ ↦ neg_le_of_abs_le (hg_abs (z ω i.val))
      · exact (Finset.inf'_le (fun i : Fin n ↦ g (z ω i.val))
          (Finset.mem_univ ⟨0, by omega⟩)).trans ((le_abs_self _).trans (hg_abs (z ω 0)))
    rw [Real.norm_eq_abs]
    calc |Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun i : Fin n ↦ g (z ω i.val)) - sInf (Set.range (g : ↥R₀ → ℝ))|
        ≤ |Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun i : Fin n ↦ g (z ω i.val))| + |sInf (Set.range (g : ↥R₀ → ℝ))| := abs_sub _ _
      _ ≤ B_g + B_g := add_le_add hinf_abs hsInf_abs
      _ = 2 * B_g := by ring
  have hle_int := integral_mono_ae hint (integrable_const (C_EI * (n : ℝ) ^ (-(1 / (d : ℝ)))))
    (htraj.mono fun ω hω ↦ hdet g hg (z ω) hω n hn)
  simpa using hle_int

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` with domain
$R_0 = \overline{B}(0, 1)$, unit length scale $\ell \equiv 1$, zero prior mean $m_0 = 0$, and
unit scale $\sigma = 1$: all hypotheses of `ProbabilityTheory.fixedPriorEI_regret_le` are jointly
satisfied, there exists a nontrivial unit-norm objective $g \ne 0$ in
`ProbabilityTheory.MaternFiveHalvesRKHS R₀ ℓ`, and there exists a genuine fixed-prior EI
trajectory achieving the $O(n^{-1})$ simple-regret rate. -/
theorem exists_fixedPriorEI_maternFiveHalves_witness :
    let R₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ℓ : Fin 1 → ℝ := fun _ ↦ 1
    IsCompact R₀ ∧ (interior R₀).Nonempty ∧ (∀ j, 0 < ℓ j) ∧
      ∃ (g : MaternFiveHalvesRKHS R₀ ℓ), g ≠ 0 ∧ ‖g‖ = 1 ∧
        ∃ (z : ℕ → ↥R₀), IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) 0 1 g 1 z ∧
          ∃ C_EI ≥ 0, ∃ n₀ : ℕ, ∃ (hn₀ : 1 ≤ n₀), ∀ n (hn : n₀ ≤ n),
            Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
                (fun i : Fin n ↦ g (z i.val)) -
              sInf (Set.range (g : ↥R₀ → ℝ)) ≤
              C_EI * (n : ℝ) ^ (-(1 / (1 : ℝ))) := by
  intro R₀ ℓ
  have hcomp : IsCompact R₀ := isCompact_closedBall 0 1
  have hint : (interior R₀).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  have hℓ : ∀ j, 0 < ℓ j := fun _ ↦ zero_lt_one
  let x₀ : ↥R₀ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let g : MaternFiveHalvesRKHS R₀ ℓ := RKHS.kerFun (MaternFiveHalvesRKHS R₀ ℓ) x₀ 1
  have hg_val : g x₀ = 1 := by
    simp only [g, RKHS.kerFun_apply, kernel_maternFiveHalvesRKHS_one, maternFiveHalvesKernel_self]
  have hg_ne : g ≠ 0 := by
    intro h0
    have := congrArg (fun f : MaternFiveHalvesRKHS R₀ ℓ ↦ f x₀) h0
    simp [hg_val] at this
  have hg_norm : ‖g‖ = 1 := by
    have hsq : ‖g‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, hg_val]
      simp
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg g])
  obtain ⟨z, hz⟩ := exists_isFixedPriorEITrajectory Nat.one_pos hcomp hint hℓ 0 zero_le_one g le_rfl
  obtain ⟨C_EI, hCEI_nn, n₀, hn₀, hrate⟩ :=
    fixedPriorEI_regret_le (d := 1) Nat.one_pos hcomp hint hℓ
      (kernel_maternFiveHalvesRKHS_one R₀ ℓ) 0 zero_lt_one zero_le_one le_rfl
  refine ⟨hcomp, hint, hℓ, g, hg_ne, hg_norm, z, hz, C_EI, hCEI_nn, n₀, hn₀, fun n hn ↦ ?_⟩
  simpa using hrate g (by rw [hg_norm]) z hz n hn

end BullTheorem

end ProbabilityTheory
