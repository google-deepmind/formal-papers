module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.Sqrt

/-!
# Inverse Secant, Complex Inverse Cosine, and Algebraic Branch Expansions

This module develops the real and complex analytic theory of the secant, principal inverse cosine,
and principal inverse secant functions, resolves the square-root branch singularity of the complex
inverse secant at $z = 1$ via an exact half-angle arctangent bridge on $|z - 1| < 1$ and a
regularized holomorphic factor on $\mathrm{Re}(z) > 1/2$, and establishes existence and uniqueness
of bi-infinite Puiseux--Laurent series expansions for order-$p$ algebraic branches on punctured
disks.

## Main declarations

* `Real.sec`, `Real.sec_def`, `Real.sec_zero`, `Real.sec_pi`, `Real.sec_neg`, `Real.cos_mul_sec`,
  `Real.arcsec`, `Real.arcsec_def`, `Real.arcsec_one`, `Real.arcsec_neg_one`, `Real.arcsec_zero`,
  `Real.arcsec_two`, `Real.arcsec_neg_two`, `Real.arcsec_inv`, `Real.arcsec_neg`,
  `Real.arcsec_nonneg`, `Real.arcsec_le_pi`, `Real.arcsec_mem_Icc`, `Real.cos_arcsec`,
  `Real.sec_arcsec`, `Real.arcsec_sec`: real secant and principal inverse secant, special values,
  symmetries, range $[0, \pi]$, and trigonometric inversions.
* `Real.continuousOn_arcsec_Ici`, `Real.continuousOn_arcsec_Iic`, `Real.strictMonoOn_arcsec_Ici`,
  `Real.strictMonoOn_arcsec_Iic`, `Real.tendsto_arcsec_atTop`, `Real.tendsto_arcsec_atBot`,
  `Real.hasDerivAt_arcsec`, `Real.hasDerivAt_arcsec_of_one_lt`,
  `Real.hasDerivAt_arcsec_of_lt_neg_one`, `Real.deriv_arcsec`,
  `Real.not_differentiableWithinAt_arcsec_Ici_one`, `Real.not_differentiableAt_arcsec_one`,
  `Real.not_differentiableWithinAt_arcsec_Iic_neg_one`,
  `Real.not_differentiableAt_arcsec_neg_one`: continuity, strict monotonicity, asymptotic limits at
  $\pm\infty$, derivative on $1 < |x|$, and sharp non-differentiability at $x = \pm 1$.
* `Complex.sec`, `Complex.sec_def`, `Complex.sec_zero`, `Complex.cos_mul_sec`, `Complex.arccos`,
  `Complex.arccos_def`, `Complex.arcsec`, `Complex.arcsec_def`, `Complex.arccos_one`,
  `Complex.arccos_zero`, `Complex.arcsec_one`, `Complex.mul_I_add_sqrt_one_sub_sq_mem_slitPlane`,
  `Complex.cos_arccos`, `Complex.cos_arcsec`, `Complex.sec_arcsec`, `Complex.arccos_ofReal`,
  `Complex.arcsec_ofReal`, `Complex.hasDerivAt_arccos`, `Complex.hasDerivAt_arcsec_of_re_pos`:
  principal complex secant, inverse cosine, and inverse secant, real compatibility, global cosine
  and secant inversions, and complex derivatives on slit domains.
* `Complex.arcsec_eq_two_mul_arctan_sqrt`, `Complex.arcsecReg`, `Complex.arcsecReg_def`,
  `Complex.arcsecReg_one`, `Complex.arcsec_eq_sqrt_two_mul_sqrt_mul_arcsecReg`,
  `Complex.arcsecReg_ofReal`, `Complex.differentiableOn_arcsecReg_halfPlane`,
  `Complex.exists_hasSum_arcsec_ball_one`: exact half-angle arctangent bridge on `Metric.ball 1 1`,
  holomorphy of `Complex.arcsecReg` on $\{z \in \mathbb{C} : 1 / 2 < \mathrm{Re}(z)\}$, and
  convergent fractional power series $\sum_{k=0}^\infty a_k (z - 1)^{k + 1/2}$ on `Metric.ball 1 1`.
* `Complex.IsAlgebraicBranchOnAnnulus`, `Complex.isAlgebraicBranchOnAnnulus_iff`,
  `Complex.cpow_one_div_zpow`, `Complex.IsAlgebraicBranchOnAnnulus.exists_hasSum`,
  `Complex.IsAlgebraicBranchOnAnnulus.coeff_unique`,
  `Complex.IsAlgebraicBranchOnAnnulus.existsUnique_hasSum`,
  `Complex.isAlgebraicBranchOnAnnulus_one_iff`,
  `Complex.isAlgebraicBranchOnAnnulus_arcsec_one`: order-$p$ algebraic branches on punctured disks,
  uniqueness and existence of convergent Puiseux--Laurent expansions, order-$1$ equivalence with
  holomorphy, and order-$2$ instantiation for `Complex.arcsec` at $z = 1$.

## References

* Andrey A. Shoom, *Computation of the Schläfli Function*, arXiv:2401.11517 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped ComplexOrder ENNReal NNReal Real Topology

/-! ### Real secant and principal inverse secant -/

namespace Real

/-- The real secant function $\mathrm{sec}(x) = (\cos x)^{-1}$. -/
@[expose, pp_nodot]
noncomputable def sec (x : ℝ) : ℝ := (Real.cos x)⁻¹

/-- Definitional unfolding of `Real.sec`. -/
theorem sec_def (x : ℝ) : sec x = (Real.cos x)⁻¹ := rfl

/-- Evaluation of `Real.sec` at $0$: $\mathrm{sec}(0) = 1$. -/
@[simp, grind =]
theorem sec_zero : sec 0 = 1 := by simp [sec]

/-- Evaluation of `Real.sec` at $\pi$: $\mathrm{sec}(\pi) = -1$. -/
@[simp, grind =]
theorem sec_pi : sec Real.pi = -1 := by simp [sec]

/-- `Real.sec` is an even function: $\mathrm{sec}(-x) = \mathrm{sec}(x)$. -/
theorem sec_neg (x : ℝ) : sec (-x) = sec x := by simp [sec]

/-- Whenever $\cos x \ne 0$, $\cos x \cdot \mathrm{sec}(x) = 1$. -/
theorem cos_mul_sec {x : ℝ} (hx : Real.cos x ≠ 0) : Real.cos x * sec x = 1 :=
  mul_inv_cancel₀ hx

/-- The principal real inverse secant $\mathrm{arcsec}(x) = \mathrm{arccos}(x^{-1})$, taking values
in $[0, \pi]$. -/
@[expose, pp_nodot]
noncomputable def arcsec (x : ℝ) : ℝ := Real.arccos x⁻¹

/-- Definitional unfolding of `Real.arcsec`. -/
theorem arcsec_def (x : ℝ) : arcsec x = Real.arccos x⁻¹ := rfl

/-- Evaluation of `Real.arcsec` at $1$: $\mathrm{arcsec}(1) = 0$. -/
@[simp, grind =]
theorem arcsec_one : arcsec 1 = 0 := by simp [arcsec]

/-- Evaluation of `Real.arcsec` at $-1$: $\mathrm{arcsec}(-1) = \pi$. -/
@[simp, grind =]
theorem arcsec_neg_one : arcsec (-1) = Real.pi := by simp [arcsec]

/-- Evaluation of `Real.arcsec` at $0$ under $0^{-1} = 0$: $\mathrm{arcsec}(0) = \pi / 2$. -/
@[simp, grind =]
theorem arcsec_zero : arcsec 0 = Real.pi / 2 := by simp [arcsec]

/-- Reciprocal identity $\mathrm{arcsec}(x^{-1}) = \mathrm{arccos}(x)$ for all
$x \in \mathbb{R}$. -/
theorem arcsec_inv (x : ℝ) : arcsec x⁻¹ = Real.arccos x := by simp [arcsec]

/-- Reflection identity $\mathrm{arcsec}(-x) = \pi - \mathrm{arcsec}(x)$ for all
$x \in \mathbb{R}$. -/
theorem arcsec_neg (x : ℝ) : arcsec (-x) = Real.pi - arcsec x := by
  rw [arcsec, inv_neg, arccos_neg, ← arcsec]

/-- Evaluation of `Real.arcsec` at $2$: $\mathrm{arcsec}(2) = \pi / 3$. -/
theorem arcsec_two : arcsec 2 = Real.pi / 3 := by
  rw [arcsec]
  refine arccos_eq_of_eq_cos (by positivity) (by linarith [pi_pos]) ?_
  rw [cos_pi_div_three]; norm_num

/-- Evaluation of `Real.arcsec` at $-2$: $\mathrm{arcsec}(-2) = 2\pi / 3$. -/
theorem arcsec_neg_two : arcsec (-2) = 2 * Real.pi / 3 := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by ring, arcsec_neg, arcsec_two]; ring

/-- `Real.arcsec` is nonnegative on all of $\mathbb{R}$. -/
theorem arcsec_nonneg (x : ℝ) : 0 ≤ arcsec x := arccos_nonneg x⁻¹

/-- `Real.arcsec` is bounded above by $\pi$ on all of $\mathbb{R}$. -/
theorem arcsec_le_pi (x : ℝ) : arcsec x ≤ Real.pi := arccos_le_pi x⁻¹

/-- Every value of `Real.arcsec` belongs to $[0, \pi]$. -/
theorem arcsec_mem_Icc (x : ℝ) : arcsec x ∈ Set.Icc 0 Real.pi :=
  ⟨arcsec_nonneg x, arcsec_le_pi x⟩

private lemma inv_mem_Icc_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    x⁻¹ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le, abs_inv]
  exact inv_le_one_of_one_le₀ hx

/-- For $1 \le |x|$, $\cos(\mathrm{arcsec}(x)) = x^{-1}$. -/
theorem cos_arcsec {x : ℝ} (hx : 1 ≤ |x|) : Real.cos (arcsec x) = x⁻¹ := by
  obtain ⟨h₁, h₂⟩ := inv_mem_Icc_of_one_le_abs hx
  exact cos_arccos h₁ h₂

/-- Right-inverse identity $\mathrm{sec}(\mathrm{arcsec}(x)) = x$ for $1 \le |x|$. -/
theorem sec_arcsec {x : ℝ} (hx : 1 ≤ |x|) : sec (arcsec x) = x := by
  rw [sec, cos_arcsec hx, inv_inv]

/-- Left-inverse identity $\mathrm{arcsec}(\mathrm{sec}(x)) = x$ for $x \in [0, \pi]$ with
$x \ne \pi / 2$. -/
theorem arcsec_sec {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ Real.pi) (hne : x ≠ Real.pi / 2) :
    arcsec (sec x) = x := by
  have hcos : Real.cos x ≠ 0 := by
    intro hc
    rcases lt_trichotomy x (Real.pi / 2) with hlt | heq | hgt
    · exact (cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne' hc
    · exact hne heq
    · have hpos := cos_pos_of_mem_Ioo (x := Real.pi - x) ⟨by linarith, by linarith⟩
      rw [cos_pi_sub, neg_pos] at hpos
      exact hpos.ne hc
  have hinv : (sec x)⁻¹ = Real.cos x := by
    have hsec_ne : sec x ≠ 0 := inv_ne_zero hcos
    apply mul_left_cancel₀ hsec_ne
    rw [mul_inv_cancel₀ hsec_ne, mul_comm, cos_mul_sec hcos]
  rw [arcsec, hinv, arccos_cos hx₀ hx₁]

/-- `Real.arcsec` is continuous on $[1, \infty)$. -/
theorem continuousOn_arcsec_Ici : ContinuousOn arcsec (Set.Ici 1) :=
  continuous_arccos.comp_continuousOn <|
    continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx)

/-- `Real.arcsec` is continuous on $(-\infty, -1]$. -/
theorem continuousOn_arcsec_Iic : ContinuousOn arcsec (Set.Iic (-1)) :=
  continuous_arccos.comp_continuousOn <|
    continuousOn_inv₀.mono fun _ hx ↦ ne_of_lt (lt_of_le_of_lt hx (by norm_num))

/-- `Real.arcsec` is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_arcsec_Ici : StrictMonoOn arcsec (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 ≤ y⁻¹ := inv_nonneg.mpr (zero_le_one.trans hy)
  exact arccos_lt_arccos (by linarith) (inv_strictAnti₀ hx0 hxy) (inv_le_one_of_one_le₀ hx)

/-- `Real.arcsec` is strictly increasing on $(-\infty, -1]$. -/
theorem strictMonoOn_arcsec_Iic : StrictMonoOn arcsec (Set.Iic (-1)) := by
  intro x _ y hy hxy
  have hy0 : y < 0 := lt_of_le_of_lt hy (by norm_num)
  have hx0 : x < 0 := hxy.trans hy0
  have hinv : y⁻¹ < x⁻¹ := by
    have hinv' : (-x)⁻¹ < (-y)⁻¹ := inv_strictAnti₀ (neg_pos.mpr hy0) (neg_lt_neg hxy)
    simpa only [inv_neg, neg_lt_neg_iff] using hinv'
  have hy_ge : -1 ≤ y⁻¹ := by
    have h1 : (-y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mem_Iic.mp hy])
    linarith [inv_neg (a := y)]
  exact arccos_lt_arccos hy_ge hinv ((inv_lt_zero.mpr hx0).le.trans zero_le_one)

/-- Asymptotic limit $\lim_{x \to +\infty} \mathrm{arcsec}(x) = \pi / 2$. -/
theorem tendsto_arcsec_atTop : Filter.Tendsto arcsec Filter.atTop (nhds (Real.pi / 2)) := by
  rw [← arccos_zero]
  exact (continuous_arccos.tendsto 0).comp tendsto_inv_atTop_zero

/-- Asymptotic limit $\lim_{x \to -\infty} \mathrm{arcsec}(x) = \pi / 2$. -/
theorem tendsto_arcsec_atBot : Filter.Tendsto arcsec Filter.atBot (nhds (Real.pi / 2)) := by
  rw [← arccos_zero]
  exact (continuous_arccos.tendsto 0).comp tendsto_inv_atBot_zero

/-- Derivative of `Real.arcsec` on $1 < |x|$:
$\frac{\mathrm{d}}{\mathrm{d}x}\mathrm{arcsec}(x) = \frac{1}{|x|\sqrt{x^2 - 1}}$. -/
theorem hasDerivAt_arcsec {x : ℝ} (hx : 1 < |x|) :
    HasDerivAt arcsec (1 / (|x| * Real.sqrt (x ^ 2 - 1))) x := by
  have hx_abs_pos : 0 < |x| := zero_lt_one.trans hx
  have hx0 : x ≠ 0 := abs_pos.mp hx_abs_pos
  have hinv_lt : |x⁻¹| < 1 := abs_inv x ▸ inv_lt_one_of_one_lt₀ hx
  have h1 : x⁻¹ ≠ -1 := fun h ↦ by norm_num [h] at hinv_lt
  have h2 : x⁻¹ ≠ 1 := fun h ↦ by norm_num [h] at hinv_lt
  have hsq : 0 < x ^ 2 - 1 := by
    have hsq1 : 1 < |x| ^ 2 := by nlinarith
    rw [sq_abs] at hsq1; linarith
  refine ((hasDerivAt_arccos h1 h2).comp x (hasDerivAt_inv hx0)).congr_deriv ?_
  have hrad : 1 - (x⁻¹) ^ 2 = (x ^ 2 - 1) / x ^ 2 := by field_simp [hx0]
  rw [hrad, Real.sqrt_div hsq.le, Real.sqrt_sq_eq_abs, ← sq_abs x]
  have hrt_ne : Real.sqrt (x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
  field_simp [hx_abs_pos.ne', hrt_ne]

/-- Derivative of `Real.arcsec` for $x > 1$:
$\frac{\mathrm{d}}{\mathrm{d}x}\mathrm{arcsec}(x) = \frac{1}{x\sqrt{x^2 - 1}}$. -/
theorem hasDerivAt_arcsec_of_one_lt {x : ℝ} (hx : 1 < x) :
    HasDerivAt arcsec (1 / (x * Real.sqrt (x ^ 2 - 1))) x := by
  have hpos : 0 < x := zero_lt_one.trans hx
  have habs : 1 < |x| := by rwa [abs_of_pos hpos]
  exact (hasDerivAt_arcsec habs).congr_deriv (by rw [abs_of_pos hpos])

/-- Derivative of `Real.arcsec` for $x < -1$:
$\frac{\mathrm{d}}{\mathrm{d}x}\mathrm{arcsec}(x) = \frac{1}{-x\sqrt{x^2 - 1}}$. -/
theorem hasDerivAt_arcsec_of_lt_neg_one {x : ℝ} (hx : x < -1) :
    HasDerivAt arcsec (1 / (-x * Real.sqrt (x ^ 2 - 1))) x := by
  have hneg : x < 0 := hx.trans (by norm_num)
  have habs : 1 < |x| := by rw [abs_of_neg hneg]; linarith
  simpa only [abs_of_neg hneg] using hasDerivAt_arcsec habs

/-- Formula for `deriv Real.arcsec x` when $1 < |x|$. -/
theorem deriv_arcsec {x : ℝ} (hx : 1 < |x|) :
    deriv arcsec x = 1 / (|x| * Real.sqrt (x ^ 2 - 1)) :=
  (hasDerivAt_arcsec hx).deriv

/-- `Real.arcsec` is not right-differentiable at the branch endpoint $x = 1$. -/
theorem not_differentiableWithinAt_arcsec_Ici_one :
    ¬ DifferentiableWithinAt ℝ arcsec (Set.Ici 1) 1 := by
  intro h
  have hcomp : DifferentiableWithinAt ℝ (arcsec ∘ Inv.inv) (Set.Ioc 0 1) 1 :=
    DifferentiableWithinAt.comp (t := Set.Ici 1) 1 (by simpa using h)
      (differentiableAt_inv one_ne_zero).differentiableWithinAt
      (fun _ hy ↦ (one_le_inv₀ hy.1).mpr hy.2)
  rw [show arcsec ∘ Inv.inv = arccos from funext arcsec_inv] at hcomp
  have hmem : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hy ↦ ⟨hy.1, hy.2⟩⟩
  exact differentiableWithinAt_arccos_Iic.mp (hcomp.mono_of_mem_nhdsWithin hmem) rfl

/-- `Real.arcsec` is not differentiable at $x = 1$. -/
theorem not_differentiableAt_arcsec_one : ¬ DifferentiableAt ℝ arcsec 1 :=
  fun h ↦ not_differentiableWithinAt_arcsec_Ici_one h.differentiableWithinAt

/-- `Real.arcsec` is not left-differentiable at the branch endpoint $x = -1$. -/
theorem not_differentiableWithinAt_arcsec_Iic_neg_one :
    ¬ DifferentiableWithinAt ℝ arcsec (Set.Iic (-1)) (-1) := by
  intro h
  have h' : DifferentiableWithinAt ℝ arcsec (Set.Iic (-1)) (-(1 : ℝ)) := h
  have hcomp : DifferentiableWithinAt ℝ (fun x : ℝ ↦ arcsec (-x)) (Set.Ici 1) 1 :=
    h'.comp 1 differentiableAt_id.neg.differentiableWithinAt
      (fun x (hx : 1 ≤ x) ↦ show -x ≤ -1 by linarith)
  have hsub : DifferentiableWithinAt ℝ (fun x : ℝ ↦ Real.pi - (Real.pi - arcsec x)) (Set.Ici 1) 1 :=
    (differentiableWithinAt_const Real.pi).sub
      (hcomp.congr (fun x _ ↦ (arcsec_neg x).symm) (arcsec_neg 1).symm)
  exact not_differentiableWithinAt_arcsec_Ici_one
    (hsub.congr (fun x _ ↦ (sub_sub_self Real.pi (arcsec x)).symm)
      (sub_sub_self Real.pi (arcsec 1)).symm)

/-- `Real.arcsec` is not differentiable at $x = -1$. -/
theorem not_differentiableAt_arcsec_neg_one : ¬ DifferentiableAt ℝ arcsec (-1) :=
  fun h ↦ not_differentiableWithinAt_arcsec_Iic_neg_one h.differentiableWithinAt

end Real

/-! ### Principal complex secant, inverse cosine, and inverse secant -/

namespace Complex

/-- The complex secant function $\mathrm{sec}(z) = (\cos z)^{-1}$. -/
@[expose, pp_nodot]
noncomputable def sec (z : ℂ) : ℂ := (Complex.cos z)⁻¹

/-- Definitional unfolding of `Complex.sec`. -/
theorem sec_def (z : ℂ) : sec z = (Complex.cos z)⁻¹ := rfl

/-- Evaluation of `Complex.sec` at $0$: $\mathrm{sec}(0) = 1$. -/
@[simp, grind =]
theorem sec_zero : sec 0 = 1 := by simp [sec]

/-- Whenever $\cos z \ne 0$, $\cos z \cdot \mathrm{sec}(z) = 1$. -/
theorem cos_mul_sec {z : ℂ} (hz : Complex.cos z ≠ 0) : Complex.cos z * sec z = 1 :=
  mul_inv_cancel₀ hz

/-- The principal complex inverse cosine
$\mathrm{arccos}(z) = \frac{\pi}{2} + i \log(i z + \sqrt{1 - z^2})$. -/
@[expose, pp_nodot]
noncomputable def arccos (z : ℂ) : ℂ :=
  Real.pi / 2 + I * Complex.log (I * z + Complex.sqrt (1 - z ^ 2))

/-- Definitional unfolding of `Complex.arccos`. -/
theorem arccos_def (z : ℂ) :
    arccos z = Real.pi / 2 + I * Complex.log (I * z + Complex.sqrt (1 - z ^ 2)) := rfl

/-- The principal complex inverse secant $\mathrm{arcsec}(z) = \mathrm{arccos}(z^{-1})$. -/
@[expose, pp_nodot]
noncomputable def arcsec (z : ℂ) : ℂ := arccos z⁻¹

/-- Definitional unfolding of `Complex.arcsec`. -/
theorem arcsec_def (z : ℂ) : arcsec z = arccos z⁻¹ := rfl

/-- Evaluation of `Complex.arccos` at $1$: $\mathrm{arccos}(1) = 0$. -/
@[simp, grind =]
theorem arccos_one : arccos 1 = 0 := by
  rw [arccos, one_pow, sub_self, sqrt_zero, add_zero, mul_one, log_I]
  linear_combination ((Real.pi : ℂ) / 2) * I_sq

/-- Evaluation of `Complex.arccos` at $0$: $\mathrm{arccos}(0) = \pi / 2$. -/
@[simp, grind =]
theorem arccos_zero : arccos 0 = Real.pi / 2 := by simp [arccos]

/-- Evaluation of `Complex.arcsec` at $1$: $\mathrm{arcsec}(1) = 0$. -/
@[simp, grind =]
theorem arcsec_one : arcsec 1 = 0 := by simp [arcsec]

private lemma mul_I_add_sqrt_mul_sub_eq_one (z : ℂ) :
    (I * z + Complex.sqrt (1 - z ^ 2)) * (Complex.sqrt (1 - z ^ 2) - I * z) = 1 := by
  calc
    (I * z + Complex.sqrt (1 - z ^ 2)) * (Complex.sqrt (1 - z ^ 2) - I * z)
      = Complex.sqrt (1 - z ^ 2) ^ 2 - I ^ 2 * z ^ 2 := by ring
    _ = 1 := by rw [sq_sqrt, I_sq]; ring

/-- For every $z \in \mathbb{C}$, $i z + \sqrt{1 - z^2}$ lies in `Complex.slitPlane`. -/
theorem mul_I_add_sqrt_one_sub_sq_mem_slitPlane (z : ℂ) :
    I * z + Complex.sqrt (1 - z ^ 2) ∈ Complex.slitPlane := by
  let w := I * z + Complex.sqrt (1 - z ^ 2)
  let w' := Complex.sqrt (1 - z ^ 2) - I * z
  have hprod : w * w' = 1 := mul_I_add_sqrt_mul_sub_eq_one z
  have hw_ne : w ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  rw [mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨hre_le, him0⟩ := hnot
  let t : ℝ := w.re
  have hw_eq : w = (t : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [ofReal_im]; exact him0
  have ht_ne : t ≠ 0 := fun h0 ↦ hw_ne (hw_eq.trans (by simp [h0]))
  have ht_neg : t < 0 := lt_of_le_of_ne hre_le ht_ne
  have hw'_eq : w' = ((t⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hw_ne
    rw [hprod, hw_eq, ← ofReal_mul, mul_inv_cancel₀ ht_ne, ofReal_one]
  have hre_sum : (w + w').re = 2 * (Complex.sqrt (1 - z ^ 2)).re := by
    have hsum : w + w' = 2 * Complex.sqrt (1 - z ^ 2) := by dsimp [w, w']; ring
    rw [hsum]; simp
  rw [hw_eq, hw'_eq] at hre_sum
  simp only [add_re, ofReal_re] at hre_sum
  linarith [inv_lt_zero.mpr ht_neg, sqrt_re_nonneg (1 - z ^ 2)]

/-- Global cosine inversion $\cos(\mathrm{arccos}(z)) = z$ for all $z \in \mathbb{C}$. -/
theorem cos_arccos (z : ℂ) : Complex.cos (arccos z) = z := by
  let w := I * z + Complex.sqrt (1 - z ^ 2)
  let w' := Complex.sqrt (1 - z ^ 2) - I * z
  have hprod : w * w' = 1 := mul_I_add_sqrt_mul_sub_eq_one z
  have hw_ne : w ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hw_inv : w⁻¹ = w' := inv_eq_of_mul_eq_one_right hprod
  have hcos : Complex.cos (Real.pi / 2 + I * Complex.log w) = -Complex.sin (I * Complex.log w) := by
    rw [add_comm, cos_add_pi_div_two]
  rw [arccos]
  change Complex.cos (Real.pi / 2 + I * Complex.log w) = z
  rw [hcos, Complex.sin]
  have hexp1 : Complex.exp (-(I * Complex.log w) * I) = w := by
    rw [show -(I * Complex.log w) * I = Complex.log w by linear_combination -Complex.log w * I_sq,
      exp_log hw_ne]
  have hexp2 : Complex.exp (I * Complex.log w * I) = w' := by
    rw [show I * Complex.log w * I = -Complex.log w by linear_combination Complex.log w * I_sq,
      exp_neg, exp_log hw_ne, hw_inv]
  rw [hexp1, hexp2]
  have hdiff : w - w' = 2 * I * z := by dsimp [w, w']; ring
  rw [hdiff]
  linear_combination -z * I_sq

/-- For every $z \in \mathbb{C}$, $\cos(\mathrm{arcsec}(z)) = z^{-1}$. -/
theorem cos_arcsec (z : ℂ) : Complex.cos (arcsec z) = z⁻¹ :=
  cos_arccos z⁻¹

/-- For every nonzero $z \in \mathbb{C}$, $\mathrm{sec}(\mathrm{arcsec}(z)) = z$. -/
theorem sec_arcsec {z : ℂ} (hz : z ≠ 0) : sec (arcsec z) = z := by
  have hcos_ne : Complex.cos (arcsec z) ≠ 0 := cos_arcsec z ▸ inv_ne_zero hz
  apply mul_left_cancel₀ hcos_ne
  rw [cos_mul_sec hcos_ne, cos_arcsec, inv_mul_cancel₀ hz]

private lemma ofReal_nonneg_of_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, (ofReal_im r).symm⟩

/-- On $[-1, 1]$, `Complex.arccos` agrees with `Real.arccos`. -/
theorem arccos_ofReal {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    arccos x = Real.arccos x := by
  let θ := Real.arccos x
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg x
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi x
  have hx_cos : x = Real.cos θ := (Real.cos_arccos hx.1 hx.2).symm
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : Complex.sqrt (1 - (x : ℂ) ^ 2) = (Real.sin θ : ℂ) := by
    have hcast : (1 : ℂ) - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.sqrt_of_nonneg (ofReal_nonneg_of_nonneg h1x), ofReal_re,
      ← Real.sin_arccos]
  have hexp : I * (x : ℂ) + (Real.sin θ : ℂ) =
      Complex.exp (((Real.pi / 2 - θ : ℝ) : ℂ) * I) := by
    rw [exp_ofReal_mul_I, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hx_cos]; ring
  have him_gt : -Real.pi < ((((Real.pi / 2 - θ : ℝ) : ℂ) * I)).im := by
    simp only [mul_I_im, ofReal_re]; linarith [Real.pi_pos]
  have him_le : ((((Real.pi / 2 - θ : ℝ) : ℂ) * I)).im ≤ Real.pi := by
    simp only [mul_I_im, ofReal_re]; linarith [Real.pi_pos]
  rw [arccos, hsqrt, hexp, log_exp him_gt him_le]
  push_cast
  linear_combination ((Real.pi : ℂ) / 2 - (θ : ℂ)) * I_sq

/-- For real $x$ with $1 \le |x|$, `Complex.arcsec` agrees with `Real.arcsec`. -/
theorem arcsec_ofReal {x : ℝ} (hx : 1 ≤ |x|) :
    arcsec x = Real.arcsec x := by
  have hmem : x⁻¹ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_inv]
    exact inv_le_one_of_one_le₀ hx
  rw [arcsec, ← ofReal_inv, arccos_ofReal hmem, Real.arcsec_def]

private lemma sqrt_ne_zero_of_ne_zero {w : ℂ} (hw : w ≠ 0) : Complex.sqrt w ≠ 0 := by
  intro h0
  have hsq := sq_sqrt w
  rw [h0, zero_pow two_ne_zero] at hsq
  exact hw hsq.symm

private lemma hasDerivAt_sqrt_of_mem_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt w)) w := by
  have hw_ne : w ≠ 0 := slitPlane_ne_zero hw
  have hs_ne : Complex.sqrt w ≠ 0 := sqrt_ne_zero_of_ne_zero hw_ne
  have hd : HasDerivAt Complex.sqrt ((2⁻¹ : ℂ) * w ^ ((2⁻¹ : ℂ) - 1) * 1) w :=
    (hasDerivAt_id' w).cpow_const hw
  refine hd.congr_deriv ?_
  rw [mul_one, cpow_sub _ _ hw_ne, cpow_one]
  change 2⁻¹ * (Complex.sqrt w / w) = 1 / (2 * Complex.sqrt w)
  field_simp [hw_ne, hs_ne]
  exact sq_sqrt w

/-- Complex derivative of `Complex.arccos` when $1 - z^2 \in \text{slitPlane}$:
$\frac{\mathrm{d}}{\mathrm{d}z}\mathrm{arccos}(z) = -\frac{1}{\sqrt{1 - z^2}}$. -/
theorem hasDerivAt_arccos {z : ℂ} (hz : 1 - z ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt arccos (-1 / Complex.sqrt (1 - z ^ 2)) z := by
  let s := Complex.sqrt (1 - z ^ 2)
  have hs_ne : s ≠ 0 := sqrt_ne_zero_of_ne_zero (slitPlane_ne_zero hz)
  have hd_poly : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub (1 : ℂ)
  have hd_sqrt : HasDerivAt (fun w : ℂ ↦ Complex.sqrt (1 - w ^ 2)) (-z / s) z := by
    refine ((hasDerivAt_sqrt_of_mem_slitPlane hz).comp z hd_poly).congr_deriv ?_
    change 1 / (2 * s) * -(2 * z) = -z / s
    field_simp [hs_ne]
  have hd_iz : HasDerivAt (fun w : ℂ ↦ I * w) I z := by
    simpa using (hasDerivAt_id' z).const_mul I
  have hd_inner : HasDerivAt (fun w : ℂ ↦ I * w + Complex.sqrt (1 - w ^ 2)) (I + -z / s) z :=
    hd_iz.add hd_sqrt
  have hslit : I * z + s ∈ Complex.slitPlane := mul_I_add_sqrt_one_sub_sq_mem_slitPlane z
  have hg_ne : I * z + s ≠ 0 := slitPlane_ne_zero hslit
  refine HasDerivAt.congr_deriv (f' := I * ((I + -z / s) / (I * z + s))) ?_ ?_
  · exact ((_root_.HasDerivAt.clog hd_inner hslit).const_mul I).const_add ((Real.pi : ℂ) / 2)
  · change I * ((I + -z / s) / (I * z + s)) = -1 / s
    have hnum : I * (I + -z / s) = -(I * z + s) / s := by
      field_simp [hs_ne]
      linear_combination s * I_sq
    rw [← mul_div_assoc, hnum, div_div]
    field_simp [hs_ne, hg_ne]

private lemma one_sub_inv_sq_mem_slitPlane {z : ℂ} (hre : 0 < z.re)
    (hz : z - 1 ∈ Complex.slitPlane) : 1 - (z⁻¹) ^ 2 ∈ Complex.slitPlane := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hre
  rw [mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨hre_le, him0⟩ := hnot
  let r : ℝ := (1 - (z⁻¹) ^ 2).re
  have hr_eq : (1 : ℂ) - (z⁻¹) ^ 2 = (r : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [ofReal_im]; exact him0
  let t : ℝ := 1 - r
  have ht_ge : 1 ≤ t := by dsimp [t]; linarith
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge
  have hinv_sq : (z⁻¹) ^ 2 = (t : ℂ) := by
    dsimp [t]; push_cast; linear_combination -hr_eq
  have hz_sq : (t : ℂ) * z ^ 2 = 1 := by
    rw [← hinv_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz_ne)]
  have him_prod := congr_arg Complex.im hz_sq
  have hre_prod := congr_arg Complex.re hz_sq
  simp only [one_re, one_im, sq, mul_im, mul_re, ofReal_re, ofReal_im, zero_mul, add_zero,
    sub_zero] at him_prod hre_prod
  have hzim : z.im = 0 := by
    have hmul0 : (2 * t * z.re) * z.im = 0 := by linear_combination him_prod
    exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)
  rw [hzim, mul_zero, sub_zero] at hre_prod
  have hzre_sq : z.re ^ 2 ≤ 1 := by
    have hle : 1 * (z.re * z.re) ≤ t * (z.re * z.re) :=
      mul_le_mul_of_nonneg_right ht_ge (mul_self_nonneg z.re)
    nlinarith
  have hzre_le : z.re ≤ 1 := by nlinarith
  rcases mem_slitPlane_iff.mp hz with hz1_re | hz1_im
  · simp only [sub_re, one_re] at hz1_re; linarith
  · simp only [sub_im, one_im, sub_zero] at hz1_im; exact hz1_im hzim

private lemma sq_sub_one_mem_slitPlane_of_re_pos {z : ℂ} (hre : 0 < z.re)
    (hz : z - 1 ∈ Complex.slitPlane) : z ^ 2 - 1 ∈ Complex.slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hzim : z.im = 0
  · left
    rcases mem_slitPlane_iff.mp hz with hz1_re | hz1_im
    · simp only [sub_re, one_re] at hz1_re
      simp only [sub_re, one_re, sq, mul_re, hzim, mul_zero, sub_zero]
      nlinarith
    · simp only [sub_im, one_im, sub_zero] at hz1_im
      exact absurd hzim hz1_im
  · right
    simp only [sub_im, one_im, sub_zero, sq, mul_im]
    rw [show z.re * z.im + z.im * z.re = 2 * z.re * z.im by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hre.ne') hzim

private lemma sqrt_one_sub_inv_sq_eq {z : ℂ} (hre : 0 < z.re)
    (hz : z - 1 ∈ Complex.slitPlane) :
    Complex.sqrt (1 - (z⁻¹) ^ 2) = Complex.sqrt (z ^ 2 - 1) / z := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hre
  let w₁ := Complex.sqrt (1 - (z⁻¹) ^ 2)
  let u := Complex.sqrt (z ^ 2 - 1)
  let w₂ := u / z
  have hu_pos : 0 < u.re :=
    (sqrt_re_pos_iff (z ^ 2 - 1)).mpr (sq_sub_one_mem_slitPlane_of_re_pos hre hz)
  have hu_sq : u ^ 2 = z ^ 2 - 1 := sq_sqrt (z ^ 2 - 1)
  have him_eq : 2 * u.re * u.im = 2 * z.re * z.im := by
    have h := congr_arg Complex.im hu_sq
    simp only [sq, mul_im, sub_im, one_im, sub_zero] at h
    linarith
  have huim_zim : 0 ≤ u.im * z.im := by
    have hprod : (2 * u.re) * (u.im * z.im) = 2 * z.re * z.im ^ 2 := by
      linear_combination z.im * him_eq
    exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * u.re)).mp
      (hprod.symm ▸ by positivity)
  have hw₂_re : 0 < w₂.re := by
    dsimp [w₂]
    rw [div_re]
    have hns : 0 < normSq z := normSq_pos.mpr hz_ne
    linarith [div_pos (mul_pos hu_pos hre) hns, div_nonneg huim_zim hns.le]
  have hsq_eq : w₁ ^ 2 = w₂ ^ 2 := by
    dsimp [w₁, w₂]; rw [sq_sqrt, div_pow, hu_sq]; field_simp [hz_ne]
  have hfac : (w₁ - w₂) * (w₁ + w₂) = 0 := by linear_combination hsq_eq
  have hsum_ne : w₁ + w₂ ≠ 0 := fun h0 ↦ by
    have hre0 := congr_arg Complex.re h0
    simp only [add_re, zero_re] at hre0
    linarith [sqrt_re_nonneg (1 - (z⁻¹) ^ 2)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)

/-- Complex derivative of `Complex.arcsec` on the slit right half-plane
($\mathrm{Re}(z) > 0$ and $z - 1 \in \text{slitPlane}$):
$\frac{\mathrm{d}}{\mathrm{d}z}\mathrm{arcsec}(z) = \frac{1}{z\sqrt{z^2 - 1}}$. -/
theorem hasDerivAt_arcsec_of_re_pos {z : ℂ} (hre : 0 < z.re) (hz : z - 1 ∈ Complex.slitPlane) :
    HasDerivAt arcsec (1 / (z * Complex.sqrt (z ^ 2 - 1))) z := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hre
  have hslit : 1 - (z⁻¹) ^ 2 ∈ Complex.slitPlane := one_sub_inv_sq_mem_slitPlane hre hz
  have hu_ne : Complex.sqrt (z ^ 2 - 1) ≠ 0 :=
    sqrt_ne_zero_of_ne_zero (slitPlane_ne_zero (sq_sub_one_mem_slitPlane_of_re_pos hre hz))
  refine ((hasDerivAt_arccos hslit).comp z (hasDerivAt_inv hz_ne)).congr_deriv ?_
  rw [sqrt_one_sub_inv_sq_eq hre hz]
  field_simp [hz_ne, hu_ne]

/-! ### Half-angle bridge, regularized `arcsecReg`, and fractional series at $z = 1$ -/

private lemma sqrt_mul_sqrt_eq_of_re_pos {z : ℂ} (hre : 0 < z.re)
    (hz : z - 1 ∈ Complex.slitPlane) :
    Complex.sqrt (z - 1) * Complex.sqrt (z + 1) = Complex.sqrt (z ^ 2 - 1) := by
  let a := Complex.sqrt (z - 1)
  let b := Complex.sqrt (z + 1)
  let u := Complex.sqrt (z ^ 2 - 1)
  have ha_re : 0 < a.re := (sqrt_re_pos_iff (z - 1)).mpr hz
  have hz1_slit : z + 1 ∈ Complex.slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by simp only [add_re, one_re]; linarith))
  have hb_re : 0 < b.re := (sqrt_re_pos_iff (z + 1)).mpr hz1_slit
  have hab_re : 0 < (a * b).re := by
    by_cases hzim : z.im = 0
    · rcases mem_slitPlane_iff.mp hz with hz_re | hz_im
      · simp only [sub_re, one_re] at hz_re
        have ha_eq : a = (Real.sqrt (z.re - 1) : ℂ) := by
          have hz_sub : z - 1 = ((z.re - 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hzim]
          dsimp [a]
          rw [hz_sub, Complex.sqrt_of_nonneg (ofReal_nonneg_of_nonneg hz_re.le), ofReal_re]
        have hb_eq : b = (Real.sqrt (z.re + 1) : ℂ) := by
          have hz_add : z + 1 = ((z.re + 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hzim]
          dsimp [b]
          rw [hz_add, Complex.sqrt_of_nonneg (ofReal_nonneg_of_nonneg (by linarith)), ofReal_re]
        rw [ha_eq, hb_eq, ← ofReal_mul, ofReal_re]
        exact mul_pos (Real.sqrt_pos.mpr hz_re) (Real.sqrt_pos.mpr (by linarith))
      · simp only [sub_im, one_im, sub_zero] at hz_im
        exact absurd hzim hz_im
    · have ha_im : 2 * a.re * a.im = z.im := by
        have h := congr_arg Complex.im (sq_sqrt (z - 1))
        simp only [sq, mul_im, sub_im, one_im, sub_zero] at h; linarith
      have hb_im : 2 * b.re * b.im = z.im := by
        have h := congr_arg Complex.im (sq_sqrt (z + 1))
        simp only [sq, mul_im, add_im, one_im, add_zero] at h; linarith
      have hzim_sq : 0 < z.im ^ 2 := sq_pos_of_ne_zero hzim
      have ha_prod : 0 < a.im * z.im :=
        (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * a.re)).mp
          ((by linear_combination z.im * ha_im : (2 * a.re) * (a.im * z.im) = z.im ^ 2).symm ▸
            hzim_sq)
      have hb_prod : 0 < b.im * z.im :=
        (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * b.re)).mp
          ((by linear_combination z.im * hb_im : (2 * b.re) * (b.im * z.im) = z.im ^ 2).symm ▸
            hzim_sq)
      have hab_im_prod : 0 < (a * b).im * z.im := by
        rw [show (a * b).im * z.im = a.re * (b.im * z.im) + b.re * (a.im * z.im) by
          simp only [mul_im]; ring]
        positivity
      have hab_sq_im : 2 * (a * b).re * (a * b).im = 2 * z.re * z.im := by
        have hsq : (a * b) ^ 2 = z ^ 2 - 1 := by
          dsimp [a, b]; rw [mul_pow, sq_sqrt, sq_sqrt]; ring
        have h := congr_arg Complex.im hsq
        rw [sq, mul_im (a * b) (a * b), sq, sub_im, one_im, sub_zero, mul_im z z] at h
        linarith
      have hprod2 : (2 * ((a * b).im * z.im)) * (a * b).re = 2 * z.re * z.im ^ 2 := by
        linear_combination z.im * hab_sq_im
      exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * ((a * b).im * z.im))).mp
        (hprod2.symm ▸ by positivity)
  have hsq : (a * b) ^ 2 = u ^ 2 := by
    dsimp [a, b, u]; rw [mul_pow, sq_sqrt, sq_sqrt, sq_sqrt]; ring
  have hfac : (a * b - u) * (a * b + u) = 0 := by linear_combination hsq
  have hsum_ne : a * b + u ≠ 0 := fun h0 ↦ by
    have hre0 := congr_arg Complex.re h0
    simp only [add_re, zero_re] at hre0
    linarith [sqrt_re_nonneg (z ^ 2 - 1)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)

private lemma sqrt_one_sub_inv_sq_eq_mul_div_of_re_pos {z : ℂ} (hre : 0 < z.re) :
    Complex.sqrt (1 - (z⁻¹) ^ 2) = Complex.sqrt (z - 1) * Complex.sqrt (z + 1) / z := by
  by_cases hz : z - 1 ∈ Complex.slitPlane
  · rw [sqrt_one_sub_inv_sq_eq hre hz, sqrt_mul_sqrt_eq_of_re_pos hre hz]
  · rw [mem_slitPlane_iff] at hz
    push Not at hz
    obtain ⟨hz_re, hz_im⟩ := hz
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hz_re hz_im
    let x : ℝ := z.re
    have hx_pos : 0 < x := hre
    have hx_le : x ≤ 1 := by dsimp [x]; linarith
    have hz_eq : z = (x : ℂ) := by apply Complex.ext <;> simp [x, hz_im]
    rw [hz_eq]
    have h1x_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx_le
    have h1x2_nonneg : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hq_nonneg : 0 ≤ (1 - x ^ 2) / x ^ 2 := div_nonneg h1x2_nonneg (sq_nonneg x)
    have hlhs : (1 : ℂ) - ((x : ℂ)⁻¹) ^ 2 = -(((1 - x ^ 2) / x ^ 2 : ℝ) : ℂ) := by
      rw [ofReal_div, ofReal_sub, ofReal_one, ofReal_pow]
      field_simp [ofReal_ne_zero.mpr hx_pos.ne']
      ring
    have hsub1 : (x : ℂ) - 1 = -((1 - x : ℝ) : ℂ) := by rw [ofReal_sub, ofReal_one]; ring
    have hadd1 : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by rw [ofReal_add, ofReal_one]
    rw [hlhs, Complex.sqrt_neg_of_nonneg (ofReal_nonneg_of_nonneg hq_nonneg),
      Complex.sqrt_of_nonneg (ofReal_nonneg_of_nonneg hq_nonneg), ofReal_re,
      Real.sqrt_div h1x2_nonneg, Real.sqrt_sq hx_pos.le,
      hsub1, Complex.sqrt_neg_of_nonneg (ofReal_nonneg_of_nonneg h1x_nonneg),
      Complex.sqrt_of_nonneg (ofReal_nonneg_of_nonneg h1x_nonneg), ofReal_re,
      hadd1, Complex.sqrt_of_nonneg (ofReal_nonneg_of_nonneg (by linarith)), ofReal_re]
    have hmul_sqrt : Real.sqrt (1 - x) * Real.sqrt (x + 1) = Real.sqrt (1 - x ^ 2) := by
      rw [← Real.sqrt_mul h1x_nonneg]; congr 1; ring
    rw [mul_assoc, ← ofReal_mul, hmul_sqrt, ofReal_div]
    ring

/-- **Exact half-angle arctangent bridge on `Metric.ball (1 : ℂ) 1`.** For every $z \in \mathbb{C}$
with $|z - 1| < 1$ (including the real segment $(0, 1]$),
$\mathrm{arcsec}(z) = 2 \arctan\bigl(\frac{\sqrt{z - 1}}{\sqrt{z + 1}}\bigr)$. -/
theorem arcsec_eq_two_mul_arctan_sqrt {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) 1) :
    arcsec z = 2 * Complex.arctan (Complex.sqrt (z - 1) / Complex.sqrt (z + 1)) := by
  have hdist : ‖z - 1‖ < 1 := by simpa [dist_eq_norm] using hz
  have hz_sub_re : -1 < (z - 1).re := (abs_lt.mp ((abs_re_le_norm (z - 1)).trans_lt hdist)).1
  have hz_re : 0 < z.re := by simp only [sub_re, one_re] at hz_sub_re; linarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
  have hz1_re : 1 < (z + 1).re := by simp only [sub_re, add_re, one_re] at hz_sub_re ⊢; linarith
  let a := Complex.sqrt (z - 1)
  let b := Complex.sqrt (z + 1)
  have ha_norm : ‖a‖ < 1 := by
    have hsq : ‖a‖ ^ 2 < 1 := norm_pow a 2 ▸ (sq_sqrt (z - 1)).symm ▸ hdist
    nlinarith [norm_nonneg a]
  have hb_norm : 1 < ‖b‖ := by
    have hsq : 1 < ‖b‖ ^ 2 := by
      rw [← norm_pow, sq_sqrt]
      exact hz1_re.trans_le ((le_abs_self _).trans (abs_re_le_norm (z + 1)))
    by_contra hle; push Not at hle; nlinarith [norm_nonneg b]
  have hb_ne : b ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hb_norm)
  let u := a / b
  have hu_norm : ‖u‖ < 1 := by
    dsimp [u]; rw [norm_div]
    exact (div_lt_one (zero_lt_one.trans hb_norm)).mpr (ha_norm.trans hb_norm)
  have huI_norm : ‖u * I‖ < 1 := by simpa using hu_norm
  have h1_sub_ne : 1 - u * I ≠ 0 := fun h0 ↦ by
    have hn := congr_arg norm (sub_eq_zero.mp h0)
    simp only [norm_one] at hn; linarith
  let q := (1 + u * I) / (1 - u * I)
  have hq_re : 0 < q.re := by
    dsimp [q]; rw [div_re, ← add_div]
    have hns : 0 < normSq (1 - u * I) := normSq_pos.mpr h1_sub_ne
    have hnum : (1 + u * I).re * (1 - u * I).re + (1 + u * I).im * (1 - u * I).im =
        1 - (u.re ^ 2 + u.im ^ 2) := by
      simp only [add_re, sub_re, one_re, mul_re, I_re, I_im, add_im, sub_im, one_im, mul_im,
        mul_zero, mul_one, zero_sub, zero_add]; ring
    have hu_sq : u.re ^ 2 + u.im ^ 2 < 1 := by
      have hn : normSq u < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
      simpa [normSq_apply, sq] using hn
    rw [hnum]; exact div_pos (by linarith) hns
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_re
  have hq_arg_ne_pi : q.arg ≠ Real.pi := fun hpi ↦ by
    have hq_arg := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re)
    rw [hpi, abs_of_pos Real.pi_pos] at hq_arg; linarith [Real.pi_pos]
  have hqinv_arg : |(q⁻¹).arg| < Real.pi / 2 := by
    refine abs_arg_lt_pi_div_two_iff.mpr (Or.inl ?_)
    rw [inv_re]; exact div_pos hq_re (normSq_pos.mpr hq_ne)
  have hqinv_eq : q⁻¹ = (1 - I * a * b) / z := by
    have ha2 : a ^ 2 = z - 1 := sq_sqrt (z - 1)
    have hb2 : b ^ 2 = z + 1 := sq_sqrt (z + 1)
    have hsum_sq : b ^ 2 + a ^ 2 = 2 * z := by linear_combination hb2 + ha2
    have hdiff_sq : b ^ 2 - a ^ 2 = 2 := by linear_combination hb2 - ha2
    have h1_add_ne : 1 + u * I ≠ 0 := fun h0 ↦ by
      have heq : (-1 : ℂ) = u * I := by linear_combination -h0
      have hn := congr_arg norm heq
      simp only [norm_neg, norm_one] at hn; linarith
    have hb_add_ne : b + a * I ≠ 0 := fun h0 ↦ h1_add_ne <| by
      rw [show 1 + u * I = (b + a * I) / b by dsimp [u]; field_simp [hb_ne], h0, zero_div]
    dsimp [q, u]; rw [inv_div]
    have hstep1 : (1 - a / b * I) / (1 + a / b * I) = (b - a * I) / (b + a * I) := by
      field_simp [hb_ne, hb_add_ne, h1_add_ne]
    rw [hstep1]
    apply (div_eq_div_iff hb_add_ne hz_ne).mpr
    linear_combination -((b - a * I) / 2) * hsum_sq + ((b + a * I) / 2) * hdiff_sq
      + a ^ 2 * b * I_sq
  have hw_eq : I * z⁻¹ + Complex.sqrt (1 - (z⁻¹) ^ 2) = I * q⁻¹ := by
    rw [sqrt_one_sub_inv_sq_eq_mul_div_of_re_pos hz_re, hqinv_eq]
    field_simp [hz_ne]
    linear_combination a * b * I_sq
  have hlog_mul : Complex.log (I * q⁻¹) = Complex.log I + Complex.log q⁻¹ := by
    refine (log_mul_eq_add_log_iff I_ne_zero (inv_ne_zero hq_ne)).mpr ?_
    rw [arg_I]
    obtain ⟨h1, h2⟩ := abs_lt.mp hqinv_arg
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [arcsec, arccos, hw_eq, hlog_mul, log_I, log_inv q hq_arg_ne_pi]
  change (Real.pi : ℂ) / 2 + I * ((Real.pi : ℂ) / 2 * I + -Complex.log q) =
    2 * (-I / 2 * Complex.log q)
  linear_combination ((Real.pi : ℂ) / 2) * I_sq

/-- The square-root-regularized inverse secant factor $\Phi_{\mathrm{sec}}(z)$, equal to $1$ at
$z = 1$ and $\frac{\mathrm{arcsec}(z)}{\sqrt{2}\sqrt{z - 1}}$ for $z \ne 1$. -/
@[expose]
noncomputable def arcsecReg (z : ℂ) : ℂ :=
  if z = 1 then 1 else arcsec z / (Complex.ofReal (Real.sqrt 2) * Complex.sqrt (z - 1))

/-- Definitional unfolding of `Complex.arcsecReg`. -/
theorem arcsecReg_def (z : ℂ) :
    arcsecReg z =
      if z = 1 then 1 else arcsec z / (Complex.ofReal (Real.sqrt 2) * Complex.sqrt (z - 1)) := rfl

/-- Evaluation of `Complex.arcsecReg` at $z = 1$: $\mathrm{arcsecReg}(1) = 1$. -/
@[simp, grind =]
theorem arcsecReg_one : arcsecReg 1 = 1 := by simp [arcsecReg]

/-- Global factorization $\mathrm{arcsec}(z) = \sqrt{2}\sqrt{z - 1}\,\mathrm{arcsecReg}(z)$ for
all $z \in \mathbb{C}$. -/
theorem arcsec_eq_sqrt_two_mul_sqrt_mul_arcsecReg (z : ℂ) :
    arcsec z = Complex.ofReal (Real.sqrt 2) * Complex.sqrt (z - 1) * arcsecReg z := by
  by_cases hz : z = 1
  · subst hz; simp
  · rw [arcsecReg, ite_eq_right hz]
    have hrt2 : Complex.ofReal (Real.sqrt 2) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    exact (mul_div_cancel₀ _ (mul_ne_zero hrt2 (sqrt_ne_zero_of_ne_zero (sub_ne_zero.mpr hz)))).symm

/-- Real compatibility of `Complex.arcsecReg` for $x > 1$. -/
theorem arcsecReg_ofReal {x : ℝ} (hx : 1 < x) :
    arcsecReg x = Real.arcsec x / (Real.sqrt 2 * Real.sqrt (x - 1)) := by
  have hx_ne : (x : ℂ) ≠ 1 := fun h ↦ by
    have hr := congr_arg Complex.re h
    simp only [ofReal_re, one_re] at hr; linarith
  have hx_abs : 1 ≤ |x| := by rw [abs_of_pos (zero_lt_one.trans hx)]; exact hx.le
  rw [arcsecReg, ite_eq_right hx_ne, arcsec_ofReal hx_abs]
  have hsqrt : Complex.sqrt ((x : ℂ) - 1) = (Real.sqrt (x - 1) : ℂ) := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by rw [ofReal_sub, ofReal_one],
      Complex.sqrt_of_nonneg (ofReal_nonneg_of_nonneg (sub_pos.mpr hx).le), ofReal_re]
  rw [hsqrt]

private noncomputable def arcsecOddAux (w : ℂ) : ℂ :=
  (Complex.ofReal (Real.sqrt 2))⁻¹ * (2 * Complex.arctan (w / Complex.sqrt (2 + w ^ 2)))

private lemma two_add_sq_re_gt_one {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 < (2 + w ^ 2).re := by
  have hw1 : ‖w‖ < 1 := by simpa using hw
  have hnorm : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
  have hre : -1 < (w ^ 2).re := (abs_lt.mp ((abs_re_le_norm (w ^ 2)).trans_lt hnorm)).1
  have h2 : (2 : ℂ).re = 2 := by norm_num
  rw [add_re, h2]; linarith

private lemma two_add_sq_mem_slitPlane_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    2 + w ^ 2 ∈ Complex.slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans (two_add_sq_re_gt_one hw)))

private lemma div_sqrt_two_add_sq_norm_lt_one {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖w / Complex.sqrt (2 + w ^ 2)‖ < 1 := by
  have hw1 : ‖w‖ < 1 := by simpa using hw
  have h2re : 1 < (2 + w ^ 2).re := two_add_sq_re_gt_one hw
  have hsq : 1 < ‖Complex.sqrt (2 + w ^ 2)‖ ^ 2 := by
    rw [← norm_pow, sq_sqrt]
    exact h2re.trans_le ((le_abs_self _).trans (abs_re_le_norm (2 + w ^ 2)))
  have hden : 1 < ‖Complex.sqrt (2 + w ^ 2)‖ := by
    by_contra hle; push Not at hle; nlinarith [norm_nonneg (Complex.sqrt (2 + w ^ 2))]
  rw [norm_div]
  exact (div_lt_one (zero_lt_one.trans hden)).mpr (hw1.trans hden)

private lemma arctan_eq_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.arctan z = -I / 2 * (Complex.log (1 + z * I) - Complex.log (1 - z * I)) := by
  rw [Complex.arctan, ← Complex.hasSum_arctan_aux hz, ← sub_eq_add_neg]

private lemma arctan_neg_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.arctan (-z) = -Complex.arctan z := by
  rw [arctan_eq_of_norm_lt_one (by simpa using hz), arctan_eq_of_norm_lt_one hz]
  simp only [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

private lemma hasDerivAt_arctan_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt Complex.arctan (1 / (1 + z ^ 2)) z := by
  have him : |z.im| < 1 := (abs_im_le_norm z).trans_lt hz
  have h1 : 1 + z * I ∈ Complex.slitPlane := Or.inl <| by
    simp only [add_re, one_re, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub]
    linarith [(abs_lt.mp him).2]
  have h2 : 1 - z * I ∈ Complex.slitPlane := Or.inl <| by
    simp only [sub_re, one_re, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub]
    linarith [(abs_lt.mp him).1]
  have hd1 : HasDerivAt (fun w : ℂ ↦ 1 + w * I) I z := by
    simpa using ((hasDerivAt_id z).mul_const I).const_add (1 : ℂ)
  have hd2 : HasDerivAt (fun w : ℂ ↦ 1 - w * I) (-I) z := by
    simpa using ((hasDerivAt_id z).mul_const I).const_sub (1 : ℂ)
  have hd : HasDerivAt
      (fun w : ℂ ↦ -I / 2 * (Complex.log (1 + w * I) - Complex.log (1 - w * I)))
      (-I / 2 * (I / (1 + z * I) - -I / (1 - z * I))) z :=
    ((hd1.clog h1).sub (hd2.clog h2)).const_mul (-I / 2)
  have hev : Complex.arctan =ᶠ[𝓝 z]
      fun w : ℂ ↦ -I / 2 * (Complex.log (1 + w * I) - Complex.log (1 - w * I)) := by
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)]
      with w hw
    exact arctan_eq_of_norm_lt_one (by simpa using hw)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have h1ne : 1 + z * I ≠ 0 := slitPlane_ne_zero h1
  have h2ne : 1 - z * I ≠ 0 := slitPlane_ne_zero h2
  have hsq : (1 + z * I) * (1 - z * I) = 1 + z ^ 2 := by linear_combination -z ^ 2 * I_sq
  have hsub : I / (1 + z * I) - -I / (1 - z * I) = 2 * I / (1 + z ^ 2) := by
    rw [← hsq, div_sub_div _ _ h1ne h2ne]; ring
  rw [hsub]
  have hsqne : 1 + z ^ 2 ≠ 0 := hsq ▸ mul_ne_zero h1ne h2ne
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero two_ne_zero hsqne) hsqne]
  linear_combination -2 * (1 + z ^ 2) * I_sq

private lemma differentiableOn_arcsecOddAux :
    DifferentiableOn ℂ arcsecOddAux (Metric.ball (0 : ℂ) 1) := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  have hslit : 2 + w ^ 2 ∈ Complex.slitPlane := two_add_sq_mem_slitPlane_of_mem_ball hw
  have hpoly : DifferentiableAt ℂ (fun z : ℂ ↦ 2 + z ^ 2) w :=
    (differentiableAt_id.pow 2).const_add 2
  have hsqrt_diff : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sqrt (2 + z ^ 2)) w := by
    have hc :=
      DifferentiableAt.comp w (hasDerivAt_sqrt_of_mem_slitPlane hslit).differentiableAt hpoly
    exact hc
  have hsqrt_ne : Complex.sqrt (2 + w ^ 2) ≠ 0 :=
    sqrt_ne_zero_of_ne_zero (slitPlane_ne_zero hslit)
  have hquot_diff : DifferentiableAt ℂ (fun z : ℂ ↦ z / Complex.sqrt (2 + z ^ 2)) w :=
    differentiableAt_id.div hsqrt_diff hsqrt_ne
  have hatan_diff : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.arctan (z / Complex.sqrt (2 + z ^ 2))) w := by
    have hc := DifferentiableAt.comp w
      (hasDerivAt_arctan_of_norm_lt_one (div_sqrt_two_add_sq_norm_lt_one hw)).differentiableAt
      hquot_diff
    exact hc
  exact (hatan_diff.const_mul 2).const_mul _

private lemma deriv_arcsecOddAux_zero : deriv arcsecOddAux 0 = 1 := by
  have hslit : (2 : ℂ) + (0 : ℂ) ^ 2 ∈ Complex.slitPlane :=
    two_add_sq_mem_slitPlane_of_mem_ball (mem_ball_self one_pos)
  have hsqrt0 : Complex.sqrt ((2 : ℂ) + (0 : ℂ) ^ 2) = Complex.ofReal (Real.sqrt 2) := by
    rw [zero_pow two_ne_zero, add_zero, show (2 : ℂ) = Complex.ofReal 2 by norm_num,
      Complex.sqrt_of_nonneg (ofReal_nonneg_of_nonneg two_pos.le), ofReal_re]
  have hrt2_ne : Complex.ofReal (Real.sqrt 2) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hd_poly : HasDerivAt (fun z : ℂ ↦ 2 + z ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_add (2 : ℂ)
  have hd_sqrt : HasDerivAt (fun z : ℂ ↦ Complex.sqrt (2 + z ^ 2)) 0 0 := by
    refine ((hasDerivAt_sqrt_of_mem_slitPlane hslit).comp (0 : ℂ) hd_poly).congr_deriv ?_
    ring
  have hd_quot : HasDerivAt (fun z : ℂ ↦ z / Complex.sqrt (2 + z ^ 2))
      ((Complex.ofReal (Real.sqrt 2))⁻¹) 0 := by
    refine ((hasDerivAt_id' (0 : ℂ)).div hd_sqrt (hsqrt0 ▸ hrt2_ne)).congr_deriv ?_
    rw [hsqrt0]; field_simp [hrt2_ne]; ring
  have h0_lt : ‖(0 : ℂ) / Complex.sqrt ((2 : ℂ) + (0 : ℂ) ^ 2)‖ < 1 := by
    rw [zero_div, norm_zero]; exact zero_lt_one
  have hd_atan0 := HasDerivAt.comp (0 : ℂ)
    (hasDerivAt_arctan_of_norm_lt_one h0_lt) hd_quot
  have hd_atan : HasDerivAt (fun z : ℂ ↦ Complex.arctan (z / Complex.sqrt (2 + z ^ 2)))
      (1 / (1 + ((0 : ℂ) / Complex.sqrt (2 + (0 : ℂ) ^ 2)) ^ 2) *
        (Complex.ofReal (Real.sqrt 2))⁻¹) 0 := hd_atan0
  have hd_aux : HasDerivAt arcsecOddAux
      ((Complex.ofReal (Real.sqrt 2))⁻¹ *
        (2 * (1 / (1 + ((0 : ℂ) / Complex.sqrt (2 + (0 : ℂ) ^ 2)) ^ 2) *
          (Complex.ofReal (Real.sqrt 2))⁻¹))) 0 :=
    (hd_atan.const_mul (2 : ℂ)).const_mul (Complex.ofReal (Real.sqrt 2))⁻¹
  refine (hd_aux.congr_deriv ?_).deriv
  have hsq : Complex.ofReal (Real.sqrt 2) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt two_pos.le]; norm_num
  simp only [zero_div, zero_pow two_ne_zero, add_zero, div_one, one_mul]
  field_simp [hrt2_ne]
  exact hsq.symm

private lemma arcsecOddAux_neg {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    arcsecOddAux (-w) = -arcsecOddAux w := by
  dsimp [arcsecOddAux]
  rw [neg_sq, neg_div, arctan_neg_of_norm_lt_one (div_sqrt_two_add_sq_norm_lt_one hw)]; ring

private lemma exists_hasFPowerSeriesOnBall_arcsecReg :
    ∃ q : FormalMultilinearSeries ℂ ℂ ℂ,
      q.coeff 0 = 1 ∧ HasFPowerSeriesOnBall arcsecReg q 1 1 := by
  let g : ℂ → ℂ := dslope arcsecOddAux 0
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    (differentiableOn_arcsecOddAux.analyticOnNhd isOpen_ball).dslope 0
  have hg0 : g 0 = 1 := by simp [g, deriv_arcsecOddAux_zero]
  have ha0 : arcsecOddAux 0 = 0 := by simp [arcsecOddAux, Complex.arctan]
  have hg_even : ∀ w ∈ Metric.ball (0 : ℂ) 1, g (-w) = g w := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp
    · simp only [g, dslope_of_ne _ hw_ne, dslope_of_ne _ (neg_ne_zero.mpr hw_ne), slope_def_field,
        sub_zero, ha0, arcsecOddAux_neg hw]
      field_simp [hw_ne]
  have hg_reg : ∀ z ∈ Metric.ball (1 : ℂ) 1, arcsecReg z = g (Complex.sqrt (z - 1)) := by
    intro z hz
    rcases eq_or_ne z 1 with rfl | hz_ne
    · simp [hg0]
    · have hw_ne : Complex.sqrt (z - 1) ≠ 0 := sqrt_ne_zero_of_ne_zero (sub_ne_zero.mpr hz_ne)
      have hrt2_ne : Complex.ofReal (Real.sqrt 2) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
      dsimp only [g]
      rw [arcsecReg, ite_eq_right hz_ne, dslope_of_ne _ hw_ne, slope_def_field, ha0, sub_zero,
        arcsec_eq_two_mul_arctan_sqrt hz]
      dsimp only [arcsecOddAux]
      rw [show (2 : ℂ) + Complex.sqrt (z - 1) ^ 2 = z + 1 by rw [sq_sqrt]; ring]
      field_simp [hw_ne, hrt2_ne]; ring
  let r₀ : ℝ≥0 := ⟨1 / 2, by positivity⟩
  have hr₀_pos : 0 < r₀ := by exact_mod_cast (by positivity : (0 : ℝ) < 1 / 2)
  have hcb₀ : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by change (1 / 2 : ℝ) < 1; norm_num)
  let p := cauchyPowerSeries g 0 r₀
  have hp₀ : HasFPowerSeriesOnBall g p 0 r₀ :=
    (hg_an.differentiableOn.mono hcb₀).hasFPowerSeriesOnBall hr₀_pos
  have hp_ball : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n : ℕ ↦ w ^ n * p.coeff n) (g w) := by
    intro w hw
    let r' : ℝ≥0 := ⟨(‖w‖ + 1) / 2, by positivity⟩
    have hr'_pos : 0 < r' := by
      exact_mod_cast (show (0 : ℝ) < (‖w‖ + 1) / 2 by linarith [norm_nonneg w])
    have hr'_lt : (r' : ℝ) < 1 := by change (‖w‖ + 1) / 2 < 1; linarith
    have hcb' : Metric.closedBall (0 : ℂ) r' ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball hr'_lt
    have hp' := hp₀.exchange_radius
      ((hg_an.differentiableOn.mono hcb').hasFPowerSeriesOnBall hr'_pos)
    have hw_mem : w ∈ Metric.eball (0 : ℂ) r' := by
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
      change ‖w‖ < (‖w‖ + 1) / 2
      linarith
    have hsum0 := hp'.hasSum hw_mem
    rw [zero_add] at hsum0
    refine hsum0.congr_fun fun n ↦ ?_
    rw [p.apply_eq_pow_smul_coeff, smul_eq_mul]
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    fun k ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (p.coeff (2 * k))
  have hp0 : p.coeff 0 = 1 := by
    rw [FormalMultilinearSeries.coeff, hp₀.coeff_zero 1, hg0]
  have hq0 : q.coeff 0 = 1 := by
    rw [FormalMultilinearSeries.coeff]
    dsimp [q]
    simp [hp0]
  have hq_apply : ∀ (k : ℕ) (y : ℂ), q k (fun _ ↦ y) = y ^ k * p.coeff (2 * k) := by
    intro k y; simp [q, mul_comm]
  have hq_hasSum : ∀ y : ℂ, ‖y‖ < 1 → HasSum (fun k : ℕ ↦ q k (fun _ ↦ y)) (arcsecReg (1 + y)) := by
    intro y hy
    have hz_mem : 1 + y ∈ Metric.ball (1 : ℂ) 1 := by simpa [dist_eq_norm] using hy
    let w := Complex.sqrt y
    have hw_norm : ‖w‖ < 1 := by
      have hsq : ‖w‖ ^ 2 < 1 := norm_pow w 2 ▸ (sq_sqrt y).symm ▸ hy
      nlinarith [norm_nonneg w]
    have hs1 : HasSum (fun n : ℕ ↦ w ^ n * p.coeff n) (g w) := hp_ball w hw_norm
    have hs2 : HasSum (fun n : ℕ ↦ (-w) ^ n * p.coeff n) (g w) := by
      rw [← hg_even w (by simpa using hw_norm)]
      exact hp_ball (-w) (by simpa using hw_norm)
    have hs_avg : HasSum (fun n : ℕ ↦ (w ^ n * p.coeff n + (-w) ^ n * p.coeff n) / 2) (g w) := by
      simpa [add_halves] using (hs1.add hs2).div_const (2 : ℂ)
    have hs_pair := (Nat.divModEquiv 2).symm.hasSum_iff.mpr hs_avg
    have hs_even : HasSum (fun k : ℕ ↦ y ^ k * p.coeff (2 * k)) (g w) := by
      refine hs_pair.prod_fiberwise fun k ↦ ?_
      have hfintype := hasSum_fintype
        (fun j : Fin 2 ↦ ((fun n : ℕ ↦ (w ^ n * p.coeff n + (-w) ^ n * p.coeff n) / 2) ∘
          (Nat.divModEquiv 2).symm) (k, j))
      refine hfintype.trans_eq ?_
      rw [Fin.sum_univ_two]
      dsimp only [Function.comp_def]
      have hdm0 : (Nat.divModEquiv 2).symm (k, 0) = 2 * k := by simp [Nat.divModEquiv]; ring
      have hdm1 : (Nat.divModEquiv 2).symm (k, 1) = 2 * k + 1 := by simp [Nat.divModEquiv]; ring
      rw [hdm0, hdm1]
      have heven : (-w) ^ (2 * k) = w ^ (2 * k) := by rw [pow_mul, pow_mul, neg_sq]
      have hodd : (-w) ^ (2 * k + 1) = -(w ^ (2 * k + 1)) := by
        rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]; ring
      have hw2 : w ^ (2 * k) = y ^ k := by dsimp [w]; rw [pow_mul, sq_sqrt]
      rw [heven, hodd, hw2, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero, neg_mul,
        add_neg_cancel, zero_div, add_zero]
    have hreg : arcsecReg (1 + y) = g w := by simpa [w] using hg_reg (1 + y) hz_mem
    rw [hreg]
    exact hs_even.congr_fun fun k ↦ hq_apply k y
  have hq_rad : (1 : ℝ≥0∞) ≤ q.radius := by
    by_contra! hlt
    obtain ⟨r_enn, hr_gt, hr_lt⟩ := exists_between hlt
    lift r_enn to ℝ≥0 using (hr_lt.trans_le le_top).ne
    have hr1 : (r_enn : ℝ) < 1 := by exact_mod_cast hr_lt
    have hr_norm : ‖((r_enn : ℝ) : ℂ)‖ < 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg r_enn.coe_nonneg]
      exact hr1
    have hsum_norm : Summable (fun k : ℕ ↦ ‖q k‖ * (r_enn : ℝ) ^ k) := by
      refine (hq_hasSum ((r_enn : ℝ) : ℂ) hr_norm).summable.norm.congr fun k ↦ ?_
      rw [hq_apply, norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
        abs_of_nonneg r_enn.coe_nonneg, ContinuousMultilinearMap.norm_mkPiRing, mul_comm]
    exact not_le_of_gt hr_gt (q.le_radius_of_summable hsum_norm)
  have heball0 : Metric.eball (0 : ℂ) (1 : ℝ≥0∞) = Metric.ball (0 : ℂ) 1 :=
    Metric.eball_coe (x := (0 : ℂ)) (ε := (1 : ℝ≥0))
  have heball0' : ∀ {y : ℂ}, y ∈ Metric.eball (0 : ℂ) 1 → ‖y‖ < 1 := by
    intro y hy; rw [heball0] at hy; simpa using hy
  exact ⟨q, hq0, ⟨hq_rad, zero_lt_one, fun {y} hy ↦ hq_hasSum y (heball0' hy)⟩⟩

private lemma differentiableOn_arcsecReg_ball_one :
    DifferentiableOn ℂ arcsecReg (Metric.ball (1 : ℂ) 1) := by
  obtain ⟨q, -, hq⟩ := exists_hasFPowerSeriesOnBall_arcsecReg
  have heball1 : Metric.eball (1 : ℂ) (1 : ℝ≥0∞) = Metric.ball (1 : ℂ) 1 :=
    Metric.eball_coe (x := (1 : ℂ)) (ε := (1 : ℝ≥0))
  exact heball1 ▸ hq.analyticOnNhd.differentiableOn

/-- `Complex.arcsecReg` is complex differentiable on the entire open half-plane
$\{z \in \mathbb{C} : 1 / 2 < \mathrm{Re}(z)\}$. -/
theorem differentiableOn_arcsecReg_halfPlane :
    DifferentiableOn ℂ arcsecReg {z : ℂ | 1 / 2 < z.re} := by
  intro z hz
  by_cases hball : z ∈ Metric.ball (1 : ℂ) 1
  · exact ((differentiableOn_arcsecReg_ball_one z hball).differentiableAt
      (isOpen_ball.mem_nhds hball)).differentiableWithinAt
  · have hnorm_ge : 1 ≤ ‖z - 1‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hball
    have hz_ne : z ≠ 1 := fun h1 ↦ by norm_num [h1] at hnorm_ge
    have hz_re_gt : 1 / 2 < z.re := hz
    have hz_re_pos : 0 < z.re := by linarith
    have hslit : z - 1 ∈ Complex.slitPlane := by
      rw [mem_slitPlane_iff]
      by_contra hnot; push Not at hnot
      obtain ⟨hre_le, him0⟩ := hnot
      have hsub_eq : z - 1 = ((z.re - 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [him0]
      have hn : ‖z - 1‖ < 1 / 2 := by
        rw [hsub_eq, norm_real, Real.norm_eq_abs, abs_lt]
        simp only [sub_re, one_re] at hre_le
        exact ⟨by linarith, by linarith⟩
      linarith
    have hd_arcsec : DifferentiableAt ℂ arcsec z :=
      (hasDerivAt_arcsec_of_re_pos hz_re_pos hslit).differentiableAt
    have hd_denom : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.ofReal (Real.sqrt 2) * Complex.sqrt (w - 1)) z :=
      ((hasDerivAt_sqrt_of_mem_slitPlane hslit).differentiableAt.comp z
        (differentiableAt_id.sub_const 1)).const_mul _
    have hdenom_ne : Complex.ofReal (Real.sqrt 2) * Complex.sqrt (z - 1) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne')
        (sqrt_ne_zero_of_ne_zero (sub_ne_zero.mpr hz_ne))
    have hd_div := hd_arcsec.div hd_denom hdenom_ne
    have hev : arcsecReg =ᶠ[𝓝 z]
        (fun w : ℂ ↦ arcsec w / (Complex.ofReal (Real.sqrt 2) * Complex.sqrt (w - 1))) := by
      filter_upwards [isOpen_ne.mem_nhds hz_ne] with w hw
      simp [arcsecReg, hw]
    exact (hd_div.congr_of_eventuallyEq hev).differentiableWithinAt

/-- **Convergent fractional power series for `Complex.arcsec` at $z = 1$.** There exists a sequence
$a : \mathbb{N} \to \mathbb{C}$ with $a_0 = \sqrt{2}$ such that
$\sum_{k=0}^\infty a_k (z - 1)^{k + 1/2} = \mathrm{arcsec}(z)$ for every $z \in B(1, 1)$. -/
theorem exists_hasSum_arcsec_ball_one :
    ∃ a : ℕ → ℂ, a 0 = Complex.ofReal (Real.sqrt 2) ∧
      ∀ z ∈ Metric.ball (1 : ℂ) 1,
        HasSum (fun k : ℕ ↦ a k * (z - 1) ^ ((k : ℂ) + 1 / 2)) (arcsec z) := by
  obtain ⟨q, hq0, hq⟩ := exists_hasFPowerSeriesOnBall_arcsecReg
  refine ⟨fun k ↦ Complex.ofReal (Real.sqrt 2) * q.coeff k, by dsimp; rw [hq0, mul_one], ?_⟩
  intro z hz
  rcases eq_or_ne z 1 with rfl | hz_ne
  · simp only [sub_self, arcsec_one]
    have hzero : ∀ k : ℕ,
        Complex.ofReal (Real.sqrt 2) * q.coeff k * (0 : ℂ) ^ ((k : ℂ) + 1 / 2) = 0 := by
      intro k
      have hexp_ne : (k : ℂ) + 1 / 2 ≠ 0 := fun h0 ↦ by
        have hr := congr_arg Complex.re h0
        have hhalf_re : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
        rw [add_re, natCast_re, hhalf_re, zero_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [zero_cpow hexp_ne, mul_zero]
    simp_rw [hzero]
    exact hasSum_zero
  · have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne
    have heball0 : Metric.eball (0 : ℂ) (1 : ℝ≥0∞) = Metric.ball (0 : ℂ) 1 :=
      Metric.eball_coe (x := (0 : ℂ)) (ε := (1 : ℝ≥0))
    have heball : z - 1 ∈ Metric.eball (0 : ℂ) 1 := by
      rw [heball0]; simpa [dist_eq_norm] using hz
    have hs : HasSum (fun k : ℕ ↦ (z - 1) ^ k * q.coeff k) (arcsecReg z) := by
      have h1 := hq.hasSum heball
      rw [add_sub_cancel] at h1
      exact h1.congr_fun fun k ↦ by rw [q.apply_eq_pow_smul_coeff, smul_eq_mul]
    have hs_mul := hs.mul_left (Complex.ofReal (Real.sqrt 2) * Complex.sqrt (z - 1))
    rw [← arcsec_eq_sqrt_two_mul_sqrt_mul_arcsecReg z] at hs_mul
    refine hs_mul.congr_fun fun k ↦ ?_
    rw [cpow_add _ _ hsub_ne, cpow_natCast, one_div]
    change Complex.ofReal (Real.sqrt 2) * q.coeff k * ((z - 1) ^ k * Complex.sqrt (z - 1)) =
      Complex.ofReal (Real.sqrt 2) * Complex.sqrt (z - 1) * ((z - 1) ^ k * q.coeff k)
    ring

/-! ### Order-$p$ algebraic branches and Puiseux--Laurent expansions -/

/-- `IsAlgebraicBranchOnAnnulus f a r p` states that $p > 0$, $r > 0$, and on the punctured disk
$0 < |z - a| < r$ the function $f$ factors as $f(z) = F((z - a)^{1/p})$ for some function
$F : \mathbb{C} \to \mathbb{C}$ complex differentiable on $0 < |w| < r^{1/p}$. -/
def IsAlgebraicBranchOnAnnulus (f : ℂ → ℂ) (a : ℂ) (r : ℝ) (p : ℕ) : Prop :=
  0 < p ∧ 0 < r ∧ ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < r ^ (1 / (p : ℝ))} ∧
    ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r → f z = F ((z - a) ^ ((1 : ℂ) / (p : ℂ)))

/-- Unfolding characterization of `Complex.IsAlgebraicBranchOnAnnulus`. -/
@[simp, grind =]
theorem isAlgebraicBranchOnAnnulus_iff {f : ℂ → ℂ} {a : ℂ} {r : ℝ} {p : ℕ} :
    IsAlgebraicBranchOnAnnulus f a r p ↔
      0 < p ∧ 0 < r ∧ ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < r ^ (1 / (p : ℝ))} ∧
        ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r → f z = F ((z - a) ^ ((1 : ℂ) / (p : ℂ))) :=
  Iff.rfl

/-- Integer-exponent power compatibility $(w^{1/p})^k = w^{k/p}$ for $w \ne 0$, $p \in \mathbb{N}$,
and $k \in \mathbb{Z}$. -/
theorem cpow_one_div_zpow {w : ℂ} (hw : w ≠ 0) (p : ℕ) (k : ℤ) :
    (w ^ ((1 : ℂ) / (p : ℂ))) ^ k = w ^ ((k : ℂ) / (p : ℂ)) := by
  rw [cpow_def_of_ne_zero hw, cpow_def_of_ne_zero hw, ← exp_intCast_mul]
  congr 1; ring

private lemma puncturedDisk_eq_eball_sdiff (R : ℝ) :
    {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R} =
      Metric.eball (0 : ℂ) (ENNReal.ofReal R) \ Metric.closedBall (0 : ℂ) 0 := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_eball, edist_dist, dist_zero_right,
    Metric.mem_closedBall, not_le]
  constructor
  · rintro ⟨hw0, hwR⟩
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff (hw0.trans hwR)).mpr hwR, hw0⟩
  · rintro ⟨hwR, hw0⟩
    have hR_pos : 0 < R := by
      by_contra hle; push Not at hle
      rw [ENNReal.ofReal_eq_zero.mpr hle] at hwR
      exact not_lt_zero hwR
    exact ⟨hw0, (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hwR⟩

/-- **Puiseux--Laurent expansion of an order-$p$ algebraic branch.** Every order-$p$ algebraic
branch $f$ on $0 < |z - a| < r$ expands in a convergent bi-infinite Puiseux--Laurent series
$f(z) = \sum_{k \in \mathbb{Z}} c_k (z - a)^{k/p}$ throughout $0 < |z - a| < r$. -/
theorem IsAlgebraicBranchOnAnnulus.exists_hasSum {f : ℂ → ℂ} {a : ℂ} {r : ℝ} {p : ℕ}
    (hf : IsAlgebraicBranchOnAnnulus f a r p) :
    ∃ c : ℤ → ℂ, ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r →
      HasSum (fun k : ℤ ↦ c k * (z - a) ^ ((k : ℂ) / (p : ℂ))) (f z) := by
  obtain ⟨hp, hr, F, hF_diff, hF_eq⟩ := hf
  let R : ℝ := r ^ (1 / (p : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hr _
  have hR_enn : ENNReal.ofReal 0 < ENNReal.ofReal R := by
    simpa using ENNReal.ofReal_pos.mpr hR_pos
  rw [puncturedDisk_eq_eball_sdiff R] at hF_diff
  obtain ⟨c, hc⟩ :=
    (TauCeti.differentiableOn_iff_exists_hasLaurentSeriesOnAnnulus le_rfl hR_enn).mp hF_diff
  refine ⟨c, fun z hz0 hzr ↦ ?_⟩
  have hza_ne : z - a ≠ 0 := norm_pos_iff.mp hz0
  let w : ℂ := (z - a) ^ ((1 : ℂ) / (p : ℂ))
  have hw_norm : ‖w‖ = ‖z - a‖ ^ (1 / (p : ℝ)) := by
    dsimp only [w]
    rw [show ((1 : ℂ) / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
  have hw_mem : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) \ Metric.closedBall (0 : ℂ) 0 := by
    rw [← puncturedDisk_eq_eball_sdiff R, Set.mem_ofPred_eq, hw_norm]
    exact ⟨Real.rpow_pos_of_pos hz0 _, Real.rpow_lt_rpow hz0.le hzr (by positivity)⟩
  have hsum := hc.hasSum hw_mem
  rw [← hF_eq z hz0 hzr] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [sub_zero, smul_eq_mul, mul_comm, cpow_one_div_zpow hza_ne p k]

private lemma isPreconnected_puncturedDisk {R : ℝ} (hR : 0 < R) :
    IsPreconnected {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R} := by
  let φ : ℝ × ℝ → ℂ := fun q ↦ Complex.exp ((q.1 : ℂ) + (q.2 : ℂ) * I)
  have hφ_cont : Continuous φ := by fun_prop
  have himg : φ '' (Set.Iio (Real.log R) ×ˢ Set.univ) = {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R} := by
    ext w
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩
      have hn : ‖φ (u, v)‖ = Real.exp u := by dsimp [φ]; rw [norm_exp]; simp
      rw [Set.mem_ofPred_eq, hn]
      exact ⟨Real.exp_pos u, Real.exp_log hR ▸ Real.exp_lt_exp.mpr hu⟩
    · rintro ⟨hw0, hwR⟩
      refine ⟨((Complex.log w).re, (Complex.log w).im), ?_, ?_⟩
      · exact ⟨log_re w ▸ (Real.log_lt_log_iff hw0 hR).mpr hwR, trivial⟩
      · dsimp [φ]; rw [re_add_im, exp_log (norm_pos_iff.mp hw0)]
  rw [← himg]
  exact (isPreconnected_Iio.prod isPreconnected_univ).image φ hφ_cont.continuousOn

private lemma hasLaurentSeriesOnPuncturedDisk_of_real_ray {c : ℤ → ℂ} {R : ℝ} (hR : 0 < R)
    (hray : ∀ ρ ∈ Set.Ioo 0 R, Summable (fun k : ℤ ↦ c k * (ρ : ℂ) ^ k)) :
    TauCeti.HasLaurentSeriesOnAnnulus
      (fun w ↦ ∑' k : ℤ, (w - 0) ^ k • c k) c 0 0 (ENNReal.ofReal R) where
  r_nonneg := le_rfl
  r_lt := by simpa using ENNReal.ofReal_pos.mpr hR
  hasSum {w} hw := by
    rw [← puncturedDisk_eq_eball_sdiff R] at hw
    obtain ⟨hw0, hwR⟩ := hw
    let ρ₁ : ℝ := ‖w‖ / 2
    let ρ₂ : ℝ := (‖w‖ + R) / 2
    have hρ₁_mem : ρ₁ ∈ Set.Ioo 0 R := ⟨by dsimp [ρ₁]; linarith, by dsimp [ρ₁]; linarith⟩
    have hρ₂_mem : ρ₂ ∈ Set.Ioo 0 R := ⟨by dsimp [ρ₂]; linarith, by dsimp [ρ₂]; linarith⟩
    have hw_lt_ρ₂ : ‖w‖ < ρ₂ := by dsimp [ρ₂]; linarith
    have hρ₁_lt_w : ρ₁ < ‖w‖ := by dsimp [ρ₁]; linarith
    have hsum_pos_ray : Summable (fun n : ℕ ↦ ‖c (n : ℤ) * (ρ₂ : ℂ) ^ (n : ℤ)‖) :=
      ((hray ρ₂ hρ₂_mem).comp_injective Nat.cast_injective).norm
    have hsum_pos : Summable (fun n : ℕ ↦ (w - 0) ^ (n : ℤ) • c (n : ℤ)) := by
      refine Summable.of_norm_bounded_eventually_nat hsum_pos_ray ?_
      filter_upwards with n
      rw [sub_zero, zpow_natCast, zpow_natCast, smul_eq_mul, norm_mul, norm_mul, norm_pow,
        norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hρ₂_mem.1, mul_comm (‖w‖ ^ n)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_lt_ρ₂.le n)
        (norm_nonneg _)
    have hinj_neg : Function.Injective (fun n : ℕ ↦ -((n : ℤ) + 1)) := by
      intro m n (hmn : -((m : ℤ) + 1) = -((n : ℤ) + 1)); omega
    have hsum_neg_ray : Summable (fun n : ℕ ↦
        ‖c (-((n : ℤ) + 1)) * (ρ₁ : ℂ) ^ (-((n : ℤ) + 1))‖) :=
      ((hray ρ₁ hρ₁_mem).comp_injective hinj_neg).norm
    have hsum_neg : Summable (fun n : ℕ ↦
        (w - 0) ^ (-((n : ℤ) + 1)) • c (-((n : ℤ) + 1))) := by
      refine Summable.of_norm_bounded_eventually_nat hsum_neg_ray ?_
      filter_upwards with n
      rw [sub_zero, smul_eq_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_real,
        Real.norm_eq_abs, abs_of_pos hρ₁_mem.1, mul_comm (‖w‖ ^ (-((n : ℤ) + 1)))]
      have hzpow : ‖w‖ ^ (-((n : ℤ) + 1)) ≤ ρ₁ ^ (-((n : ℤ) + 1)) := by
        rw [← Int.negSucc_eq, zpow_negSucc, zpow_negSucc]
        exact inv_anti₀ (pow_pos hρ₁_mem.1 (n + 1))
          (pow_le_pow_left₀ hρ₁_mem.1.le hρ₁_lt_w.le (n + 1))
      exact mul_le_mul_of_nonneg_left hzpow (norm_nonneg _)
    exact (Summable.of_nat_of_neg_add_one hsum_pos hsum_neg).hasSum

/-- **Uniqueness of Puiseux--Laurent coefficients.** Any two bi-infinite sequences
$c, d : \mathbb{Z} \to \mathbb{C}$ whose Puiseux--Laurent series
$\sum_{k \in \mathbb{Z}} c_k (z - a)^{k/p}$ and $\sum_{k \in \mathbb{Z}} d_k (z - a)^{k/p}$
converge to the same function $f$ on $0 < |z - a| < r$ ($p > 0, r > 0$) are identical. -/
theorem IsAlgebraicBranchOnAnnulus.coeff_unique {f : ℂ → ℂ} {a : ℂ} {r : ℝ} {p : ℕ}
    {c d : ℤ → ℂ} (hp : 0 < p) (hr : 0 < r)
    (hc : ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r →
      HasSum (fun k : ℤ ↦ c k * (z - a) ^ ((k : ℂ) / (p : ℂ))) (f z))
    (hd : ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r →
      HasSum (fun k : ℤ ↦ d k * (z - a) ^ ((k : ℂ) / (p : ℂ))) (f z)) :
    c = d := by
  let R : ℝ := r ^ (1 / (p : ℝ))
  have hR : 0 < R := Real.rpow_pos_of_pos hr _
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hray : ∀ (b : ℤ → ℂ),
      (∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r →
        HasSum (fun k : ℤ ↦ b k * (z - a) ^ ((k : ℂ) / (p : ℂ))) (f z)) →
      ∀ ρ ∈ Set.Ioo 0 R, HasSum (fun k : ℤ ↦ b k * (ρ : ℂ) ^ k) (f (a + ((ρ ^ p : ℝ) : ℂ))) := by
    intro b hb ρ hρ
    let z : ℂ := a + ((ρ ^ p : ℝ) : ℂ)
    have hza : z - a = ((ρ ^ p : ℝ) : ℂ) := by dsimp [z]; ring
    have hza_norm : ‖z - a‖ = ρ ^ p := by
      rw [hza, norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hρ.1 p)]
    have hz0 : 0 < ‖z - a‖ := hza_norm ▸ pow_pos hρ.1 p
    have hzr : ‖z - a‖ < r := by
      rw [hza_norm, ← Real.rpow_natCast]
      have hRp : R ^ (p : ℝ) = r := by
        dsimp [R]; rw [← Real.rpow_mul hr.le, one_div_mul_cancel hp_ne, Real.rpow_one]
      exact hRp ▸ Real.rpow_lt_rpow hρ.1.le hρ.2 (Nat.cast_pos.mpr hp)
    have hroot : (z - a) ^ ((1 : ℂ) / (p : ℂ)) = (ρ : ℂ) := by
      rw [hza, show ((1 : ℂ) / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_cpow (pow_nonneg hρ.1.le p)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.1.le, mul_one_div_cancel hp_ne, Real.rpow_one]
    refine (hb z hz0 hzr).congr_fun fun k ↦ ?_
    rw [← cpow_one_div_zpow (norm_pos_iff.mp hz0) p k, hroot]
  have hc_ray := hray c hc
  have hd_ray := hray d hd
  have hLc := hasLaurentSeriesOnPuncturedDisk_of_real_ray hR fun ρ hρ ↦ (hc_ray ρ hρ).summable
  have hLd := hasLaurentSeriesOnPuncturedDisk_of_real_ray hR fun ρ hρ ↦ (hd_ray ρ hρ).summable
  let Gc : ℂ → ℂ := fun w ↦ ∑' k : ℤ, (w - 0) ^ k • c k
  let Gd : ℂ → ℂ := fun w ↦ ∑' k : ℤ, (w - 0) ^ k • d k
  let U : Set ℂ := Metric.eball (0 : ℂ) (ENNReal.ofReal R) \ Metric.closedBall (0 : ℂ) 0
  have hU_conn : IsPreconnected U := by
    dsimp [U]; rw [← puncturedDisk_eq_eball_sdiff R]; exact isPreconnected_puncturedDisk hR
  let w₀ : ℂ := ((R / 2 : ℝ) : ℂ)
  have hw₀_mem : w₀ ∈ U := by
    dsimp [U, w₀]
    rw [← puncturedDisk_eq_eball_sdiff R, Set.mem_ofPred_eq, norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hR)]
    exact ⟨half_pos hR, half_lt_self hR⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] w₀, Gc w = Gd w := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.mp hV
    let δ : ℝ := min (ε / 2) (R / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
    let ρ : ℝ := R / 2 + δ
    have hρ_mem : ρ ∈ Set.Ioo 0 R := by
      have hδ_le : δ ≤ R / 4 := min_le_right _ _
      exact ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
    refine ⟨(ρ : ℂ), hεV ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show (ρ : ℂ) - w₀ = (δ : ℂ) by dsimp [ρ, w₀]; push_cast; ring,
        norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · intro heq
      have hr_eq := congr_arg Complex.re heq
      simp only [w₀, ofReal_re] at hr_eq
      dsimp [ρ] at hr_eq; linarith
    · have hc_tsum : Gc (ρ : ℂ) = f (a + ((ρ ^ p : ℝ) : ℂ)) :=
        ((hc_ray ρ hρ_mem).congr_fun fun k ↦ by rw [sub_zero, smul_eq_mul, mul_comm]).tsum_eq
      have hd_tsum : Gd (ρ : ℂ) = f (a + ((ρ ^ p : ℝ) : ℂ)) :=
        ((hd_ray ρ hρ_mem).congr_fun fun k ↦ by rw [sub_zero, smul_eq_mul, mul_comm]).tsum_eq
      rw [hc_tsum, hd_tsum]
  have hEqOn : EqOn Gc Gd U :=
    hLc.analyticOnNhd.eqOn_of_preconnected_of_frequently_eq hLd.analyticOnNhd hU_conn hw₀_mem hfreq
  exact (hLc.congr hEqOn).coeff_unique hLd

/-- **Existence and uniqueness of the Puiseux--Laurent expansion** of an order-$p$ algebraic branch
on $0 < |z - a| < r$. -/
theorem IsAlgebraicBranchOnAnnulus.existsUnique_hasSum {f : ℂ → ℂ} {a : ℂ} {r : ℝ} {p : ℕ}
    (hf : IsAlgebraicBranchOnAnnulus f a r p) :
    ∃! c : ℤ → ℂ, ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r →
      HasSum (fun k : ℤ ↦ c k * (z - a) ^ ((k : ℂ) / (p : ℂ))) (f z) := by
  obtain ⟨c, hc⟩ := hf.exists_hasSum
  exact ⟨c, hc, fun d hd ↦ IsAlgebraicBranchOnAnnulus.coeff_unique hf.1 hf.2.1 hd hc⟩

/-- **Order-$1$ base-case equivalence.** A function $f$ is an order-$1$ algebraic branch on
$0 < |z - a| < r$ if and only if $r > 0$ and $f$ is complex differentiable on $0 < |z - a| < r$. -/
theorem isAlgebraicBranchOnAnnulus_one_iff {f : ℂ → ℂ} {a : ℂ} {r : ℝ} :
    IsAlgebraicBranchOnAnnulus f a r 1 ↔
      0 < r ∧ DifferentiableOn ℂ f {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < r} := by
  rw [isAlgebraicBranchOnAnnulus_iff]
  constructor
  · rintro ⟨-, hr, F, hF_diff, hF_eq⟩
    refine ⟨hr, fun z hz ↦ ?_⟩
    rw [show r ^ (1 / ((1 : ℕ) : ℝ)) = r by simp] at hF_diff
    have hcomp : DifferentiableWithinAt ℂ (fun w : ℂ ↦ F (w - a))
        {w : ℂ | 0 < ‖w - a‖ ∧ ‖w - a‖ < r} z :=
      (hF_diff (z - a) hz).comp z (differentiableWithinAt_id.sub_const a) (fun _ hw ↦ hw)
    exact hcomp.congr (fun w hw ↦ by simpa using hF_eq w hw.1 hw.2)
      (by simpa using hF_eq z hz.1 hz.2)
  · rintro ⟨hr, hf_diff⟩
    refine ⟨one_pos, hr, fun w ↦ f (a + w), ?_, fun z _ _ ↦ by simp⟩
    rw [show r ^ (1 / ((1 : ℕ) : ℝ)) = r by simp]
    intro w hw
    exact (hf_diff (a + w) (by simpa using hw)).comp w
      (differentiableWithinAt_id.const_add a) (fun _ hu ↦ by simpa using hu)

/-- **Order-$2$ algebraic branch instantiation for `Complex.arcsec` at $z = 1$.** The principal
complex inverse secant is an order-$2$ algebraic branch on the punctured unit disk
$0 < |z - 1| < 1$. -/
theorem isAlgebraicBranchOnAnnulus_arcsec_one :
    IsAlgebraicBranchOnAnnulus arcsec 1 1 2 := by
  refine ⟨two_pos, one_pos,
    fun w ↦ Complex.ofReal (Real.sqrt 2) * arcsecOddAux w, ?_, ?_⟩
  · have hsub : {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < (1 : ℝ) ^ (1 / ((2 : ℕ) : ℝ))} ⊆
        Metric.ball (0 : ℂ) 1 := by
      intro w hw
      simp only [Real.one_rpow, Set.mem_ofPred_eq] at hw
      simpa using hw.2
    exact (differentiableOn_arcsecOddAux.const_mul _).mono hsub
  · intro z _ hzr
    have hz_ball : z ∈ Metric.ball (1 : ℂ) 1 := by simpa [dist_eq_norm] using hzr
    have hrt2_ne : Complex.ofReal (Real.sqrt 2) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    have hhalf : (z - 1) ^ ((1 : ℂ) / ((2 : ℕ) : ℂ)) = Complex.sqrt (z - 1) := by
      norm_num [Complex.sqrt]
    rw [hhalf]
    dsimp only [arcsecOddAux]
    rw [← mul_assoc, mul_inv_cancel₀ hrt2_ne, one_mul,
      show (2 : ℂ) + Complex.sqrt (z - 1) ^ 2 = z + 1 by rw [sq_sqrt]; ring,
      arcsec_eq_two_mul_arctan_sqrt hz_ball]

end Complex
