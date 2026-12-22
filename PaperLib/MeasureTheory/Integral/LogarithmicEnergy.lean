module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Regularized and Singular One-Dimensional Logarithmic Energies

This module proves positive semidefiniteness, strict positivity off the diagonal, convexity, and
mutual integrability for regularized (`m ≠ 0`) and singular (`m = 0`) one-dimensional logarithmic
energy differences between probability measures on `ℝ`:

1. **Regularized kernel**: `MeasureTheory.regLogSqKernel`, quadratic bounds, antitonicity in `δ`,
   convergence `δ → 0⁺`, and `μ.prod ν`-integrability of `log (m ^ 2 + (x - y) ^ 2)`.
2. **Poisson–Frullani Fourier identity (`m ≠ 0`)**: explicit evaluation of
   `2 * ∫_{Ioi 0} exp (-a * k) * (1 - cos (k * r)) / k = log (1 + r ^ 2 / a ^ 2)` (`a > 0`) and
   Fubini representation of the mutual energy difference via `charFun`, yielding nonnegativity,
   strict positivity (`μ ≠ ν`), and strict convexity.
3. **Singular energy (`m = 0`)**: diagonal nullity propagation, monotone-convergence mutual
   integrability of `log |x - y|`, nonnegativity, strict positivity (`μ ≠ ν`), and convexity.
4. **Witnesses**: `[0, 1]` uniform/translate positive witness and Dirac sharpness witnesses.

## Main declarations

- `MeasureTheory.regLogSqKernel`, `MeasureTheory.integrable_log_sq_add_pos_prod`,
  `MeasureTheory.two_mul_integral_Ioi_exp_neg_mul_one_sub_cos_div`,
  `MeasureTheory.integral_neg_log_sq_add_pos_diff_eq`,
  `MeasureTheory.integral_neg_log_sq_add_pos_diff_pos`,
  `MeasureTheory.integral_neg_log_sq_add_pos_strictConvex`,
  `MeasureTheory.integrable_log_abs_sub_prod`, `MeasureTheory.integral_neg_log_abs_diff_pos`,
  `MeasureTheory.integral_neg_log_abs_strictConvex`,
  `MeasureTheory.integral_neg_log_unitInterval_witness`,
  `MeasureTheory.integral_neg_log_dirac_sharpness`.

## References

* Masoud Khalkhali, Nathan Pagliaroli, Luuk S. Verhoeven, *Large N limit of fuzzy geometries
  coupled to fermions*, arXiv:2405.05056 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal

/-! ### 1. Regularized Logarithmic Kernel and Elementary Bounds -/

/-- The regularized nonnegative logarithmic kernel
`regLogSqKernel δ (x, y) = log (2 * (1 + x ^ 2) * (1 + y ^ 2) / (δ + (x - y) ^ 2))`. -/
def regLogSqKernel (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log (2 * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) / (δ + (p.1 - p.2) ^ 2))

/-- Unapplied definitional equation for `regLogSqKernel`. -/
theorem regLogSqKernel_def :
    regLogSqKernel = fun δ p ↦
      Real.log (2 * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) / (δ + (p.1 - p.2) ^ 2)) := by
  rfl

/-- Evaluation of `regLogSqKernel`. -/
@[simp, grind =]
theorem regLogSqKernel_apply (δ : ℝ) (p : ℝ × ℝ) :
    regLogSqKernel δ p =
      Real.log (2 * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) / (δ + (p.1 - p.2) ^ 2)) := by
  rfl

/-- Elementary quadratic domination `(x - y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2)`. -/
theorem sq_sub_le_two_mul_one_add_sq (x y : ℝ) :
    (x - y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
  nlinarith [sq_nonneg (x + y), sq_nonneg (x * y)]

/-- Sharpened elementary domination `1 + (x - y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2)`. -/
theorem one_add_sq_sub_le_two_mul_one_add_sq (x y : ℝ) :
    1 + (x - y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
  nlinarith [sq_nonneg (x + y), sq_nonneg (x * y)]

private lemma denom_pos_of_nonneg_of_or {δ : ℝ} (hδ0 : 0 ≤ δ) {p : ℝ × ℝ}
    (hp : 0 < δ ∨ p.1 ≠ p.2) : 0 < δ + (p.1 - p.2) ^ 2 := by
  rcases hp with hδ | hne
  · positivity
  · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- Nonnegativity of `regLogSqKernel δ p` for `0 ≤ δ ≤ 1` away from the degenerate diagonal
`δ = 0 ∧ p.1 = p.2`. -/
theorem regLogSqKernel_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {p : ℝ × ℝ}
    (hp : 0 < δ ∨ p.1 ≠ p.2) : 0 ≤ regLogSqKernel δ p := by
  rw [regLogSqKernel_apply]
  have hden := denom_pos_of_nonneg_of_or hδ0 hp
  have hle : δ + (p.1 - p.2) ^ 2 ≤ 2 * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) :=
    (add_le_add_left hδ1 _).trans
      (by simpa only [add_comm 1] using one_add_sq_sub_le_two_mul_one_add_sq p.1 p.2)
  exact Real.log_nonneg ((one_le_div hden).mpr hle)

/-- Additive decomposition of `regLogSqKernel δ p` when `δ + (p.1 - p.2) ^ 2 > 0`. -/
theorem regLogSqKernel_eq_sub {δ : ℝ} (hδ0 : 0 ≤ δ) {p : ℝ × ℝ} (hp : 0 < δ ∨ p.1 ≠ p.2) :
    regLogSqKernel δ p =
      Real.log 2 + Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2) -
        Real.log (δ + (p.1 - p.2) ^ 2) := by
  rw [regLogSqKernel_apply,
    Real.log_div (by positivity) (denom_pos_of_nonneg_of_or hδ0 hp).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]

/-- Off-diagonal decomposition of `regLogSqKernel 0 p` in terms of `Real.log |p.1 - p.2|`. -/
theorem regLogSqKernel_zero_eq_sub {p : ℝ × ℝ} (hp : p.1 ≠ p.2) :
    regLogSqKernel 0 p =
      Real.log 2 + Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2) -
        2 * Real.log |p.1 - p.2| := by
  rw [regLogSqKernel_eq_sub le_rfl (Or.inr hp), zero_add, ← sq_abs (p.1 - p.2),
    Real.log_pow, Nat.cast_ofNat]

/-- Antitonicity of `δ ↦ regLogSqKernel δ p` for positive regularization parameters
`0 < δ₁ ≤ δ₂`. -/
theorem regLogSqKernel_antitone_of_pos {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (p : ℝ × ℝ) : regLogSqKernel δ₂ p ≤ regLogSqKernel δ₁ p := by
  simp only [regLogSqKernel_apply]
  have h1 : 0 < δ₁ + (p.1 - p.2) ^ 2 := by positivity
  have h2 : 0 < δ₂ + (p.1 - p.2) ^ 2 := by linarith
  have hnum : 0 < 2 * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by positivity
  exact Real.log_le_log (div_pos hnum h2)
    (div_le_div_of_nonneg_left hnum.le h1 (add_le_add_left hδ _))

/-- Antitonicity of `δ ↦ regLogSqKernel δ p` for `0 ≤ δ₁ ≤ δ₂` off the diagonal `p.1 ≠ p.2`. -/
theorem regLogSqKernel_antitone_of_ne {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) {p : ℝ × ℝ}
    (hp : p.1 ≠ p.2) : regLogSqKernel δ₂ p ≤ regLogSqKernel δ₁ p := by
  simp only [regLogSqKernel_apply]
  have h1 := denom_pos_of_nonneg_of_or hδ₁ (Or.inr hp)
  have h2 : 0 < δ₂ + (p.1 - p.2) ^ 2 := lt_of_lt_of_le h1 (add_le_add_left hδ _)
  have hnum : 0 < 2 * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by positivity
  exact Real.log_le_log (div_pos hnum h2)
    (div_le_div_of_nonneg_left hnum.le h1 (add_le_add_left hδ _))

/-- Pointwise convergence of `regLogSqKernel δ p` as `δ → 0⁺` off the diagonal `p.1 ≠ p.2`. -/
theorem tendsto_regLogSqKernel_nhdsWithin_zero {p : ℝ × ℝ} (hp : p.1 ≠ p.2) :
    Tendsto (fun δ ↦ regLogSqKernel δ p) (𝓝[>] (0 : ℝ)) (𝓝 (regLogSqKernel 0 p)) := by
  simp only [regLogSqKernel_def]
  have hsq : 0 < (p.1 - p.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp)
  have hnum : 0 < 2 * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by positivity
  have hcont : ContinuousAt
      (fun δ : ℝ ↦ Real.log (2 * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) / (δ + (p.1 - p.2) ^ 2))) 0 :=
    ContinuousAt.log
      (continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith))
      (div_pos hnum (by linarith)).ne'
  exact hcont.continuousWithinAt.tendsto

/-- Lower bound `Real.log (m ^ 2) ≤ Real.log (m ^ 2 + (x - y) ^ 2)` for `m ≠ 0`. -/
theorem le_log_sq_add_pos {m : ℝ} (hm : m ≠ 0) (x y : ℝ) :
    Real.log (m ^ 2) ≤ Real.log (m ^ 2 + (x - y) ^ 2) :=
  Real.log_le_log (sq_pos_of_ne_zero hm) (le_add_of_nonneg_right (sq_nonneg _))

/-- Upper bound `Real.log (m ^ 2 + (x - y) ^ 2) ≤ Real.log (m ^ 2 + 2) + Real.log (1 + x ^ 2) +
Real.log (1 + y ^ 2)` for `m ≠ 0`. -/
theorem log_sq_add_pos_le {m : ℝ} (hm : m ≠ 0) (x y : ℝ) :
    Real.log (m ^ 2 + (x - y) ^ 2) ≤
      Real.log (m ^ 2 + 2) + Real.log (1 + x ^ 2) + Real.log (1 + y ^ 2) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : 0 < 1 + y ^ 2 := by positivity
  have h12 : 1 ≤ (1 + x ^ 2) * (1 + y ^ 2) :=
    one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg x]) (by linarith [sq_nonneg y])
  have hpoly : m ^ 2 + (x - y) ^ 2 ≤ (m ^ 2 + 2) * (1 + x ^ 2) * (1 + y ^ 2) := by
    have hsq := sq_sub_le_two_mul_one_add_sq x y; nlinarith [sq_nonneg m]
  have hlog := Real.log_le_log (by positivity) hpoly
  rwa [Real.log_mul (by positivity) h2.ne', Real.log_mul (by positivity) h1.ne'] at hlog

/-- Product integrability of `(x, y) ↦ Real.log (m ^ 2 + (x - y) ^ 2)` for `m ≠ 0` under finite
measures with integrable `x ↦ Real.log (1 + x ^ 2)`. -/
theorem integrable_log_sq_add_pos_prod {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {m : ℝ} (hm : m ≠ 0) :
    Integrable (fun p : ℝ × ℝ ↦ Real.log (m ^ 2 + (p.1 - p.2) ^ 2)) (μ.prod ν) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.log (m ^ 2 + (p.1 - p.2) ^ 2)) :=
    (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).log
      (fun p ↦ (add_pos_of_pos_of_nonneg hm2 (sq_nonneg _)).ne')
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (|Real.log (m ^ 2)| + |Real.log (m ^ 2 + 2)|) +
        Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2)) (μ.prod ν) :=
    ((integrable_const (|Real.log (m ^ 2)| + |Real.log (m ^ 2 + 2)|)).add (hμ.comp_fst ν)).add
      (hν.comp_snd μ)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  have hlo := le_log_sq_add_pos hm p.1 p.2
  have hhi := log_sq_add_pos_le hm p.1 p.2
  have hp1 : 0 ≤ Real.log (1 + p.1 ^ 2) := Real.log_nonneg (by linarith [sq_nonneg p.1])
  have hp2 : 0 ≤ Real.log (1 + p.2 ^ 2) := Real.log_nonneg (by linarith [sq_nonneg p.2])
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_le_abs (Real.log (m ^ 2)), abs_nonneg (Real.log (m ^ 2 + 2))],
    by linarith [le_abs_self (Real.log (m ^ 2 + 2)), abs_nonneg (Real.log (m ^ 2))]⟩

/-! ### 2. Poisson–Frullani Fourier Identity and Regularized Energy (`m ≠ 0`) -/

private lemma abs_one_sub_cos_le_abs (u : ℝ) : |1 - Real.cos u| ≤ |u| := by
  have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have h2 : Real.cos u = Real.cos (2 * (u / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq (u / 2)]
  rw [h1, abs_mul, abs_of_nonneg (by positivity), abs_pow, sq]
  calc 2 * (|Real.sin (u / 2)| * |Real.sin (u / 2)|)
      ≤ 2 * (1 * |u / 2|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one)
          (by norm_num)
    _ = |u| := by rw [one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma integrableOn_Ioi_const_mul_exp {a ε c : ℝ} (ha : 0 < a) :
    IntegrableOn (fun k : ℝ ↦ c * Real.exp (-a * k)) (Set.Ioi ε) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) ε).const_mul c).congr
    (ae_of_all _ fun k ↦ by simp [neg_mul])

private lemma aesm_exp_one_sub_cos_div (a r : ℝ) :
    AEStronglyMeasurable (fun k : ℝ ↦ Real.exp (-a * k) * (1 - Real.cos (k * r)) / k)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.div ?_ continuousOn_id (fun _ hk ↦ ne_of_gt hk)
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (continuousOn_const.sub (Real.continuous_cos.comp
      (continuous_id.mul continuous_const)).continuousOn)

/-- Integrability of `k ↦ Real.exp (-a * k) * (1 - Real.cos (k * r)) / k` on `(0, ∞)` for
`a > 0`. -/
theorem integrableOn_Ioi_exp_neg_mul_one_sub_cos_div {a : ℝ} (ha : 0 < a) (r : ℝ) :
    IntegrableOn (fun k : ℝ ↦ Real.exp (-a * k) * (1 - Real.cos (k * r)) / k)
      (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_Ioi_const_mul_exp (c := |r|) ha).mono' (aesm_exp_one_sub_cos_div a r) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk0 : (0 : ℝ) < k := hk
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hk0]
  have hcos : |1 - Real.cos (k * r)| ≤ k * |r| := by
    simpa [abs_mul, abs_of_pos hk0] using abs_one_sub_cos_le_abs (k * r)
  calc Real.exp (-a * k) * |1 - Real.cos (k * r)| / k
      ≤ Real.exp (-a * k) * (k * |r|) / k := by gcongr
    _ = |r| * Real.exp (-a * k) := by field_simp [hk0.ne']

/-- Explicit evaluation
`∫ k in Set.Ioi 0, Real.exp (-a * k) * Real.sin (k * r) = r / (a ^ 2 + r ^ 2)` for `a > 0`. -/
theorem integral_Ioi_exp_neg_mul_sin {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∫ k in Set.Ioi (0 : ℝ), Real.exp (-a * k) * Real.sin (k * r) = r / (a ^ 2 + r ^ 2) := by
  have hden : a ^ 2 + r ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ → ℝ := fun r k ↦
    -Real.exp (-a * k) * (a * Real.sin (k * r) + r * Real.cos (k * r)) / (a ^ 2 + r ^ 2)
  have hderiv : ∀ k ∈ Set.Ici (0 : ℝ),
      HasDerivAt (F r) (Real.exp (-a * k) * Real.sin (k * r)) k := by
    intro k _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * k) * (-a)) k :=
      ((hasDerivAt_id k).const_mul (-a) |>.congr_deriv (by simp)).exp
    have hkr : HasDerivAt (fun t : ℝ ↦ t * r) r k := by simpa using (hasDerivAt_id k).mul_const r
    have h2 : HasDerivAt (fun t : ℝ ↦ a * Real.sin (t * r) + r * Real.cos (t * r))
        (a * (Real.cos (k * r) * r) + r * (-Real.sin (k * r) * r)) k :=
      ((hkr.sin.const_mul a).add (by simpa [mul_neg] using hkr.cos.const_mul r)).congr_deriv
        rfl
    refine (((h1.neg.mul h2).div_const (a ^ 2 + r ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [F])).congr_deriv ?_
    simp only [Pi.neg_apply]; field_simp [hden]; ring
  have hint : IntegrableOn (fun k : ℝ ↦ Real.exp (-a * k) * Real.sin (k * r))
      (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_Ioi_const_mul_exp (c := 1) ha).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict ?_
    filter_upwards with k
    rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have htend : Tendsto (F r) atTop (𝓝 (0 : ℝ)) := by
    have hbound : ∀ k : ℝ, ‖F r k‖ ≤ (|a| + |r|) / (a ^ 2 + r ^ 2) * Real.exp (-a * k) := by
      intro k
      simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < a ^ 2 + r ^ 2)]
      have htri : |a * Real.sin (k * r) + r * Real.cos (k * r)| ≤ |a| + |r| := by
        calc |a * Real.sin (k * r) + r * Real.cos (k * r)|
            ≤ |a * Real.sin (k * r)| + |r * Real.cos (k * r)| := abs_add_le _ _
          _ = |a| * |Real.sin (k * r)| + |r| * |Real.cos (k * r)| := by simp only [abs_mul]
          _ ≤ |a| * 1 + |r| * 1 := by
              gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
          _ = |a| + |r| := by ring
      calc Real.exp (-a * k) * |a * Real.sin (k * r) + r * Real.cos (k * r)| / (a ^ 2 + r ^ 2)
          ≤ Real.exp (-a * k) * (|a| + |r|) / (a ^ 2 + r ^ 2) := by gcongr
        _ = (|a| + |r|) / (a ^ 2 + r ^ 2) * Real.exp (-a * k) := by ring
    have ht : Tendsto (fun k : ℝ ↦ Real.exp (-a * k)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    exact squeeze_zero_norm hbound (by simpa using ht.const_mul ((|a| + |r|) / (a ^ 2 + r ^ 2)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp [F]; ring

/-- Poisson–Frullani identity: for `a > 0` and all `r : ℝ`,
`2 * ∫ k in Set.Ioi 0, Real.exp (-a * k) * (1 - Real.cos (k * r)) / k =
Real.log (1 + r ^ 2 / a ^ 2)`. -/
theorem two_mul_integral_Ioi_exp_neg_mul_one_sub_cos_div {a : ℝ} (ha : 0 < a) (r : ℝ) :
    2 * ∫ k in Set.Ioi (0 : ℝ), Real.exp (-a * k) * (1 - Real.cos (k * r)) / k =
      Real.log (1 + r ^ 2 / a ^ 2) := by
  let G : ℝ → ℝ := fun x ↦
    ∫ k in Set.Ioi (0 : ℝ), Real.exp (-a * k) * (1 - Real.cos (k * x)) / k
  let L : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.log (1 + x ^ 2 / a ^ 2)
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (x / (a ^ 2 + x ^ 2)) x := by
    intro x
    let F : ℝ → ℝ → ℝ := fun y k ↦ Real.exp (-a * k) * (1 - Real.cos (k * y)) / k
    let F' : ℝ → ℝ → ℝ := fun y k ↦ Real.exp (-a * k) * Real.sin (k * y)
    have hbound : ∀ᵐ k ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ y ∈ (Set.univ : Set ℝ),
        ‖F' y k‖ ≤ Real.exp (-a * k) := by
      filter_upwards with k y _
      rw [Real.norm_eq_abs]; simp only [F', abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    have hdiff : ∀ᵐ k ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ y ∈ (Set.univ : Set ℝ),
        HasDerivAt (F · k) (F' y k) y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk y _
      have hky : HasDerivAt (fun z : ℝ ↦ k * z) k y := by
        simpa using (hasDerivAt_id y).const_mul k
      have hc : HasDerivAt (fun z : ℝ ↦ Real.cos (k * z)) (-Real.sin (k * y) * k) y := by
        simpa [neg_mul] using hky.cos
      have hdiv :=
        (((hasDerivAt_const y (1 : ℝ)).sub hc).const_mul (Real.exp (-a * k))).div_const k
      refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp [F])).congr_deriv ?_
      simp only [F']; field_simp [ne_of_gt hk]; ring
    have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (Filter.Eventually.of_forall (aesm_exp_one_sub_cos_div a))
      (integrableOn_Ioi_exp_neg_mul_one_sub_cos_div ha x)
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict
      hbound ((integrableOn_Ioi_const_mul_exp (c := 1) ha).congr
        (ae_of_all _ fun k ↦ by simp)) hdiff).2
    rwa [integral_Ioi_exp_neg_mul_sin ha x] at hpar
  have hL_deriv : ∀ x : ℝ, HasDerivAt L (x / (a ^ 2 + x ^ 2)) x := by
    intro x
    have hpos : 0 < 1 + x ^ 2 / a ^ 2 := by positivity
    have hinner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / a ^ 2) (2 * x / a ^ 2) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const (a ^ 2)).const_add (1 : ℝ)
    refine ((hinner.log hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
    field_simp [ha.ne']
  have hdiff_zero : ∀ x : ℝ, deriv (fun z ↦ G z - L z) x = 0 := fun x ↦
    ((((hG_deriv x).sub (hL_deriv x)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (sub_self _)).deriv
  have hconst : G r - L r = G 0 - L 0 := is_const_of_deriv_eq_zero
    (fun z ↦ ((hG_deriv z).sub (hL_deriv z)).differentiableAt) hdiff_zero r 0
  have hG0 : G 0 = 0 := by simp [G]
  have hL0 : L 0 = 0 := by simp [L]
  change 2 * G r = Real.log (1 + r ^ 2 / a ^ 2)
  rw [show G r = L r by linarith]; simp only [L]; ring

private lemma setIntegral_cos_sub_eq_re_charFun {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] (k : ℝ) :
    ∫ p : ℝ × ℝ, Real.cos (k * (p.1 - p.2)) ∂(ρ₁.prod ρ₂) =
      (charFun ρ₁ k * star (charFun ρ₂ k)).re := by
  have hint1 : Integrable (fun x : ℝ ↦ Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) ρ₁ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x ↦
        le_of_eq (by simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (k * x)))
  have hint2 :
      Integrable (fun y : ℝ ↦ star (Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I))) ρ₂ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun y ↦ le_of_eq (by
        simpa [norm_star, Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (k * y)))
  have hint_prod := hint1.mul_prod hint2
  have hre : ∀ p : ℝ × ℝ, Real.cos (k * (p.1 - p.2)) =
      (Complex.exp ((k : ℂ) * (p.1 : ℂ) * Complex.I) *
        star (Complex.exp ((k : ℂ) * (p.2 : ℂ) * Complex.I))).re := fun p ↦ by
    simp_rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add]
    have harg : (k : ℂ) * (p.1 : ℂ) * Complex.I + -((k : ℂ) * (p.2 : ℂ) * Complex.I) =
        ((k * (p.1 - p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre]
  have hre_int := Complex.reCLM.integral_comp_comm hint_prod
  change ∫ p : ℝ × ℝ, Complex.reCLM (Complex.exp ((k : ℂ) * (p.1 : ℂ) * Complex.I) *
      star (Complex.exp ((k : ℂ) * (p.2 : ℂ) * Complex.I))) ∂(ρ₁.prod ρ₂) =
    (charFun ρ₁ k * star (charFun ρ₂ k)).re
  rw [hre_int, Complex.reCLM_apply]
  congr 1
  rw [integral_prod_mul (fun x : ℝ ↦ Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I))
    (fun y : ℝ ↦ star (Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I)))]
  have hstar : ∫ y : ℝ, star (Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I)) ∂ρ₂ =
      star (charFun ρ₂ k) := by
    simp_rw [Complex.star_def]; rw [integral_conj, charFun_apply_real]
  rw [hstar, ← charFun_apply_real]

private lemma norm_sq_sub_eq_re_charFun_one_sub {μ ν : Measure ℝ} (k : ℝ) :
    (1 - (charFun μ k * star (charFun μ k)).re) +
      (1 - (charFun ν k * star (charFun ν k)).re) -
      2 * (1 - (charFun μ k * star (charFun ν k)).re) =
        -‖charFun ν k - charFun μ k‖ ^ 2 := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma stronglyMeasurable_cutoff_uncurry (a : ℝ) :
    StronglyMeasurable (Function.uncurry (fun (p : ℝ × ℝ) (k : ℝ) ↦
      (Real.exp (-a * k) / k) * (1 - Real.cos (k * (p.1 - p.2))))) :=
  (((measurable_const.mul measurable_snd).exp.div measurable_snd).mul
    (measurable_const.sub (Real.measurable_cos.comp
      (measurable_snd.mul (measurable_fst.fst.sub measurable_fst.snd))))).stronglyMeasurable

private lemma cutoff_fubini_pair {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∫ p : ℝ × ℝ,
      (∫ k in Set.Ioi ε, (Real.exp (-a * k) / k) * (1 - Real.cos (k * (p.1 - p.2))))
      ∂(ρ₁.prod ρ₂) =
      ∫ k in Set.Ioi ε, (Real.exp (-a * k) / k) *
        (1 - (charFun ρ₁ k * star (charFun ρ₂ k)).re) := by
  let F : ℝ × ℝ → ℝ → ℝ := fun p k ↦
    (Real.exp (-a * k) / k) * (1 - Real.cos (k * (p.1 - p.2)))
  have hint_joint : Integrable (Function.uncurry F)
      ((ρ₁.prod ρ₂).prod (volume.restrict (Set.Ioi ε))) := by
    have hbound : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ (2 / ε) * Real.exp (-a * q.2))
        ((ρ₁.prod ρ₂).prod (volume.restrict (Set.Ioi ε))) := by
      simpa using (integrable_const (1 : ℝ)).mul_prod (integrableOn_Ioi_const_mul_exp ha)
    refine hbound.mono' (stronglyMeasurable_cutoff_uncurry a).aestronglyMeasurable ?_
    have hae : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((ρ₁.prod ρ₂).prod (volume.restrict (Set.Ioi ε))),
        q.2 ∈ Set.Ioi ε :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).mpr
        (ae_of_all _ fun _ ↦ ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae] with q hq
    have hk0 : 0 < q.2 := hε.trans hq
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
    simp only [F, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hk0]
    have hcos : |1 - Real.cos (q.2 * (q.1.1 - q.1.2))| ≤ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      linarith [Real.neg_one_le_cos (q.2 * (q.1.1 - q.1.2))]
    have hinv : (q.2)⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (le_of_lt hq)
    calc Real.exp (-a * q.2) / q.2 * |1 - Real.cos (q.2 * (q.1.1 - q.1.2))|
        ≤ Real.exp (-a * q.2) * ε⁻¹ * 2 := by rw [div_eq_mul_inv]; gcongr
      _ = (2 / ε) * Real.exp (-a * q.2) := by ring
  have hswap := (integral_prod (Function.uncurry F) hint_joint).symm.trans
    (integral_prod_symm (Function.uncurry F) hint_joint)
  refine hswap.trans (setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_)
  simp only [Function.uncurry_apply_pair, F, integral_const_mul]
  have hint_cos : Integrable (fun p : ℝ × ℝ ↦ Real.cos (k * (p.1 - p.2))) (ρ₁.prod ρ₂) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  rw [integral_sub (integrable_const 1) hint_cos, integral_const, probReal_univ, one_smul,
    setIntegral_cos_sub_eq_re_charFun]

private lemma integrable_cutoff_kernel {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ ↦
      ∫ k in Set.Ioi ε, (Real.exp (-a * k) / k) * (1 - Real.cos (k * (p.1 - p.2))))
      (ρ₁.prod ρ₂) := by
  have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦
      ∫ k in Set.Ioi ε, (Real.exp (-a * k) / k) * (1 - Real.cos (k * (p.1 - p.2)))) :=
    (stronglyMeasurable_cutoff_uncurry a).integral_prod_right (ν := volume.restrict (Set.Ioi ε))
  let C : ℝ := ∫ k in Set.Ioi ε, (2 / ε) * Real.exp (-a * k)
  refine Integrable.of_bound hsm.aestronglyMeasurable C (ae_of_all _ fun p ↦ ?_)
  have h_nn : 0 ≤ ∫ k in Set.Ioi ε, (Real.exp (-a * k) / k) * (1 - Real.cos (k * (p.1 - p.2))) :=
    setIntegral_nonneg measurableSet_Ioi fun k hk ↦ mul_nonneg
      (div_nonneg (Real.exp_pos _).le (hε.trans hk).le) (sub_nonneg.mpr (Real.cos_le_one _))
  rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
  refine setIntegral_mono_of_nonneg (fun k hk ↦ mul_nonneg
      (div_nonneg (Real.exp_pos _).le (hε.trans hk).le) (sub_nonneg.mpr (Real.cos_le_one _)))
    (fun k hk ↦ ?_) (integrableOn_Ioi_const_mul_exp ha)
  have hcos_nn : 0 ≤ 1 - Real.cos (k * (p.1 - p.2)) := sub_nonneg.mpr (Real.cos_le_one _)
  have hcos : 1 - Real.cos (k * (p.1 - p.2)) ≤ 2 := by
    linarith [Real.neg_one_le_cos (k * (p.1 - p.2))]
  have hinv : k⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hk.le
  calc (Real.exp (-a * k) / k) * (1 - Real.cos (k * (p.1 - p.2)))
      ≤ (Real.exp (-a * k) * ε⁻¹) * 2 := by rw [div_eq_mul_inv]; gcongr
    _ = (2 / ε) * Real.exp (-a * k) := by ring

private lemma tendsto_cutoff_kernel {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ k in Set.Ioi ((1 : ℝ) / (n + 1)), (Real.exp (-a * k) / k) * (1 - Real.cos (k * r)))
      atTop
      (𝓝 (∫ k in Set.Ioi (0 : ℝ), Real.exp (-a * k) * (1 - Real.cos (k * r)) / k)) := by
  let g : ℝ → ℝ := fun k ↦ Real.exp (-a * k) * (1 - Real.cos (k * r)) / k
  have hg_int := integrableOn_Ioi_exp_neg_mul_one_sub_cos_div ha r
  have heq : ∀ n : ℕ,
      (∫ k in Set.Ioi ((1 : ℝ) / (n + 1)), (Real.exp (-a * k) / k) * (1 - Real.cos (k * r))) =
        ∫ k in Set.Ioi (0 : ℝ), (Set.Ioi ((1 : ℝ) / (n + 1))).indicator g k := fun n ↦ by
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi (by positivity))]
    exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by simp only [g]; ring
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun k ↦ ‖g k‖)
    (fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi) hg_int.norm ?_ ?_
  · exact fun _ ↦ ae_of_all _ fun k ↦ by rw [Set.indicator_apply]; split_ifs <;> simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1) < k :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hk)
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with n hn
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hn)]

private lemma tendsto_prod_two_mul_cutoff {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (hρ₁ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₁)
    (hρ₂ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₂)
    {m : ℝ} (hm : m ≠ 0) :
    Tendsto (fun n : ℕ ↦ 2 * ∫ p : ℝ × ℝ,
      (∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
        (Real.exp (-|m| * k) / k) * (1 - Real.cos (k * (p.1 - p.2))))
      ∂(ρ₁.prod ρ₂)) atTop
      (𝓝 ((∫ p : ℝ × ℝ, Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ρ₁.prod ρ₂)) -
        Real.log (m ^ 2))) := by
  have ha : 0 < |m| := abs_pos.mpr hm
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  let K : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    2 * ∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
      (Real.exp (-|m| * k) / k) * (1 - Real.cos (k * (p.1 - p.2)))
  let bound : ℝ × ℝ → ℝ := fun p ↦ Real.log (m ^ 2 + (p.1 - p.2) ^ 2) - Real.log (m ^ 2)
  have hK_eq : ∀ n : ℕ, 2 * ∫ p : ℝ × ℝ,
      (∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
        (Real.exp (-|m| * k) / k) * (1 - Real.cos (k * (p.1 - p.2))))
      ∂(ρ₁.prod ρ₂) = ∫ p : ℝ × ℝ, K n p ∂(ρ₁.prod ρ₂) := fun n ↦ by
    simp only [K, integral_const_mul]
  simp_rw [hK_eq]
  have hlim_eq : (∫ p : ℝ × ℝ, Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ρ₁.prod ρ₂)) -
      Real.log (m ^ 2) = ∫ p : ℝ × ℝ, bound p ∂(ρ₁.prod ρ₂) := by
    rw [integral_sub (integrable_log_sq_add_pos_prod hρ₁ hρ₂ hm) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [hlim_eq]
  refine tendsto_integral_of_dominated_convergence bound
    (fun n ↦
      ((integrable_cutoff_kernel (ρ₁ := ρ₁) (ρ₂ := ρ₂) ha (by positivity)).const_mul
        2).aestronglyMeasurable)
    ((integrable_log_sq_add_pos_prod hρ₁ hρ₂ hm).sub (integrable_const _)) ?_ ?_
  · intro n
    refine ae_of_all _ fun p ↦ ?_
    have hε : 0 < (1 : ℝ) / (n + 1) := by positivity
    have hnn : 0 ≤ K n p := mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_Ioi fun k hk ↦ mul_nonneg
        (div_nonneg (Real.exp_pos _).le (hε.trans hk).le) (sub_nonneg.mpr (Real.cos_le_one _)))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have heq0 :
        (∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
          (Real.exp (-|m| * k) / k) * (1 - Real.cos (k * (p.1 - p.2)))) =
          ∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
            Real.exp (-|m| * k) * (1 - Real.cos (k * (p.1 - p.2))) / k :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hmono :
        ∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
          (Real.exp (-|m| * k) / k) * (1 - Real.cos (k * (p.1 - p.2))) ≤
          ∫ k in Set.Ioi (0 : ℝ),
            Real.exp (-|m| * k) * (1 - Real.cos (k * (p.1 - p.2))) / k := by
      rw [heq0]
      refine setIntegral_mono_set (integrableOn_Ioi_exp_neg_mul_one_sub_cos_div ha (p.1 - p.2))
        ?_ (Eventually.of_forall fun k hk ↦ hε.trans hk)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : (0 : ℝ) < k := hk
      have hcos : 0 ≤ 1 - Real.cos (k * (p.1 - p.2)) := sub_nonneg.mpr (Real.cos_le_one _)
      positivity
    have htwo := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 2)
    rw [two_mul_integral_Ioi_exp_neg_mul_one_sub_cos_div ha (p.1 - p.2)] at htwo
    refine htwo.trans_eq ?_
    simp only [bound, sq_abs]
    rw [show 1 + (p.1 - p.2) ^ 2 / m ^ 2 = (m ^ 2 + (p.1 - p.2) ^ 2) / m ^ 2 by
        field_simp [hm2.ne'], Real.log_div (by positivity) hm2.ne']
  · refine ae_of_all _ fun p ↦ ?_
    have ht := (tendsto_cutoff_kernel ha (p.1 - p.2)).const_mul 2
    rw [two_mul_integral_Ioi_exp_neg_mul_one_sub_cos_div ha (p.1 - p.2)] at ht
    have hlog_eq : Real.log (1 + (p.1 - p.2) ^ 2 / |m| ^ 2) = bound p := by
      simp only [bound, sq_abs]
      rw [show 1 + (p.1 - p.2) ^ 2 / m ^ 2 = (m ^ 2 + (p.1 - p.2) ^ 2) / m ^ 2 by
          field_simp [hm2.ne'], Real.log_div (by positivity) hm2.ne']
    rwa [hlog_eq] at ht

private lemma integrableOn_Ioi_cutoff_charFun (ρ₁ ρ₂ : Measure ℝ)
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    IntegrableOn (fun k : ℝ ↦ (Real.exp (-a * k) / k) *
      (1 - (charFun ρ₁ k * star (charFun ρ₂ k)).re)) (Set.Ioi ε) := by
  have hm_pair : Measurable (fun k : ℝ ↦ (Real.exp (-a * k) / k) *
      (1 - (charFun ρ₁ k * star (charFun ρ₂ k)).re)) :=
    ((measurable_const.mul measurable_id).exp.div measurable_id).mul
      (measurable_const.sub (Complex.continuous_re.measurable.comp
        (measurable_charFun.mul (continuous_star.measurable.comp measurable_charFun))))
  refine (integrableOn_Ioi_const_mul_exp (c := 2 / ε) ha).mono'
    hm_pair.stronglyMeasurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk0 : 0 < k := hε.trans hk
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hk0]
  have h3 : |(charFun ρ₁ k * star (charFun ρ₂ k)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, norm_star]
      exact (mul_le_mul (norm_charFun_le_one k) (norm_charFun_le_one k)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hre_le : |1 - (charFun ρ₁ k * star (charFun ρ₂ k)).re| ≤ 2 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp h3).2], by linarith [(abs_le.mp h3).1]⟩
  have hinv : k⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hk.le
  calc Real.exp (-a * k) / k * |1 - (charFun ρ₁ k * star (charFun ρ₂ k)).re|
      ≤ Real.exp (-a * k) * ε⁻¹ * 2 := by rw [div_eq_mul_inv]; gcongr
    _ = (2 / ε) * Real.exp (-a * k) := by ring

private lemma reg_fourier_core {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {m : ℝ} (hm : m ≠ 0) :
    IntegrableOn (fun k : ℝ ↦
      (Real.exp (-|m| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
    (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod ν)) =
        2 * ∫ k in Set.Ioi (0 : ℝ),
          (Real.exp (-|m| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2 := by
  have ha : 0 < |m| := abs_pos.mpr hm
  let h : ℝ → ℝ := fun k ↦ (Real.exp (-|m| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2
  have hmeas_h : Measurable h :=
    ((measurable_const.mul measurable_id).exp.div measurable_id).mul
      (((measurable_charFun.sub measurable_charFun).norm).pow_const 2)
  let L : ℝ :=
    (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
    (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) -
    2 * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod ν))
  have h_cutoff_id : ∀ n : ℕ,
      2 * ∫ k in Set.Ioi ((1 : ℝ) / (n + 1)), h k =
        2 * (2 * ∫ p : ℝ × ℝ, (∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
            (Real.exp (-|m| * k) / k) * (1 - Real.cos (k * (p.1 - p.2)))) ∂(μ.prod ν)) -
          2 * ∫ p : ℝ × ℝ, (∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
            (Real.exp (-|m| * k) / k) * (1 - Real.cos (k * (p.1 - p.2)))) ∂(μ.prod μ) -
          2 * ∫ p : ℝ × ℝ, (∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
            (Real.exp (-|m| * k) / k) * (1 - Real.cos (k * (p.1 - p.2))))
            ∂(ν.prod ν) := fun n ↦ by
    have hε : 0 < (1 : ℝ) / (n + 1) := by positivity
    rw [cutoff_fubini_pair ha hε, cutoff_fubini_pair ha hε, cutoff_fubini_pair ha hε]
    have hint_mm := integrableOn_Ioi_cutoff_charFun μ μ ha hε
    have hint_nn := integrableOn_Ioi_cutoff_charFun ν ν ha hε
    have hint_mn := integrableOn_Ioi_cutoff_charFun μ ν ha hε
    have h_inner :
        2 * ∫ k in Set.Ioi ((1 : ℝ) / (n + 1)), h k =
          2 * ∫ k in Set.Ioi ((1 : ℝ) / (n + 1)),
            (2 * ((Real.exp (-|m| * k) / k) * (1 - (charFun μ k * star (charFun ν k)).re)) -
              (Real.exp (-|m| * k) / k) * (1 - (charFun μ k * star (charFun μ k)).re) -
              (Real.exp (-|m| * k) / k) * (1 - (charFun ν k * star (charFun ν k)).re)) := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      have hns : ‖charFun ν k - charFun μ k‖ ^ 2 =
          2 * (1 - (charFun μ k * star (charFun ν k)).re) -
            (1 - (charFun μ k * star (charFun μ k)).re) -
            (1 - (charFun ν k * star (charFun ν k)).re) := by
        linarith [norm_sq_sub_eq_re_charFun_one_sub (μ := μ) (ν := ν) k]
      simp only [h, hns]; ring
    have h12' : IntegrableOn (fun k : ℝ ↦
        2 * ((Real.exp (-|m| * k) / k) * (1 - (charFun μ k * star (charFun ν k)).re)))
        (Set.Ioi ((1 : ℝ) / (n + 1))) := hint_mn.const_mul 2
    have h12 : IntegrableOn (fun k : ℝ ↦
        2 * ((Real.exp (-|m| * k) / k) * (1 - (charFun μ k * star (charFun ν k)).re)) -
          (Real.exp (-|m| * k) / k) * (1 - (charFun μ k * star (charFun μ k)).re))
        (Set.Ioi ((1 : ℝ) / (n + 1))) := h12'.sub hint_mm
    rw [h_inner, integral_sub h12 hint_nn, integral_sub h12' hint_mm, integral_const_mul]
    ring
  have hlim_lhs : Tendsto (fun n : ℕ ↦ 2 * ∫ k in Set.Ioi ((1 : ℝ) / (n + 1)), h k)
      atTop (𝓝 L) := by
    have hL_eq : L =
        2 * ((∫ p : ℝ × ℝ, Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod ν)) - Real.log (m ^ 2)) -
          ((∫ p : ℝ × ℝ, Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) - Real.log (m ^ 2)) -
          ((∫ p : ℝ × ℝ, Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) - Real.log (m ^ 2)) := by
      simp only [L, integral_neg]; ring
    rw [hL_eq]
    exact (((tendsto_prod_two_mul_cutoff hμ hν hm).const_mul 2).sub
      (tendsto_prod_two_mul_cutoff hμ hμ hm)).sub
      (tendsto_prod_two_mul_cutoff hν hν hm) |>.congr fun n ↦ (h_cutoff_id n).symm
  have hlim_half : Tendsto (fun n : ℕ ↦ ∫ k in Set.Ioi ((1 : ℝ) / (n + 1)), h k)
      atTop (𝓝 (L / 2)) := by
    simpa [mul_comm, div_eq_mul_inv] using hlim_lhs.const_mul (1 / 2 : ℝ)
  have hL_nn : 0 ≤ L / 2 := ge_of_tendsto hlim_half (Eventually.of_forall fun n ↦
    setIntegral_nonneg measurableSet_Ioi fun k hk ↦ by
      have hk0 : 0 < k := lt_trans (by positivity) hk; positivity)
  have hint_n : ∀ n : ℕ, IntegrableOn h (Set.Ioi ((1 : ℝ) / (n + 1))) := fun n ↦ by
    have hε : 0 < (1 : ℝ) / (n + 1) := by positivity
    refine (integrableOn_Ioi_const_mul_exp (c := 4 / ((1 : ℝ) / (n + 1))) ha).mono'
      hmeas_h.stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := hε.trans hk
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm : ‖charFun ν k - charFun μ k‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (norm_charFun_le_one (μ := ν) k)
        (norm_charFun_le_one (μ := μ) k)).trans_eq (by norm_num))
    have hsq : ‖charFun ν k - charFun μ k‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (charFun ν k - charFun μ k)]
    have hinv : k⁻¹ ≤ ((1 : ℝ) / (n + 1))⁻¹ := inv_anti₀ hε hk.le
    calc h k = Real.exp (-|m| * k) * k⁻¹ * ‖charFun ν k - charFun μ k‖ ^ 2 := by
          simp only [h, div_eq_mul_inv]
      _ ≤ Real.exp (-|m| * k) * ((1 : ℝ) / (n + 1))⁻¹ * 4 := by gcongr
      _ = 4 / (1 / (↑n + 1)) * Real.exp (-|m| * k) := by ring
  let G : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Set.Ioi ((1 : ℝ) / (n + 1))).indicator (fun k ↦ ENNReal.ofReal (h k))
  have hmct : Tendsto (fun n : ℕ ↦ ∫⁻ k in Set.Ioi (0 : ℝ), G n k) atTop
      (𝓝 (∫⁻ k in Set.Ioi (0 : ℝ), ENNReal.ofReal (h k))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦
        ((ENNReal.measurable_ofReal.comp hmeas_h).indicator measurableSet_Ioi).aemeasurable)
      (ae_of_all _ fun k n₁ n₂ hn ↦ ?_) ?_
    · simp only [G, Set.indicator_apply]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (lt_of_le_of_lt (by gcongr : (1 : ℝ) / (n₂ + 1) ≤ 1 / (n₁ + 1)) h1)
      · exact bot_le
      · exact le_rfl
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards
        [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hk)] with n hn
      simp only [G, Set.indicator_of_mem (Set.mem_Ioi.mpr hn)]
  have hofReal_n : ∀ n : ℕ,
      ENNReal.ofReal (∫ k in Set.Ioi ((1 : ℝ) / (n + 1)), h k) =
        ∫⁻ k in Set.Ioi (0 : ℝ), G n k := fun n ↦ by
    have hε : 0 < (1 : ℝ) / (n + 1) := by positivity
    rw [ofReal_integral_eq_lintegral_ofReal (hint_n n)]
    · dsimp only [G]
      rw [← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi (μ := volume), Set.indicator_indicator,
        Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi (by positivity))]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := hε.trans hk; positivity
  have hlin_eq : ∫⁻ k in Set.Ioi (0 : ℝ), ENNReal.ofReal (h k) = ENNReal.ofReal (L / 2) :=
    tendsto_nhds_unique (hmct.congr fun n ↦ (hofReal_n n).symm)
      ((ENNReal.continuous_ofReal.tendsto (L / 2)).comp hlim_half)
  have hint_h : IntegrableOn h (Set.Ioi (0 : ℝ)) := by
    refine ⟨hmeas_h.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ k in Set.Ioi (0 : ℝ), ‖h k‖ₑ = ∫⁻ k in Set.Ioi (0 : ℝ), ENNReal.ofReal (h k) :=
      setLIntegral_congr_fun measurableSet_Ioi fun k hk ↦ by
        have hk0 : 0 < k := hk; exact Real.eNorm_of_nonneg (by positivity)
    rw [HasFiniteIntegral, hfin, hlin_eq]; exact ENNReal.ofReal_lt_top
  refine ⟨hint_h, ?_⟩
  have hofReal_lim : ENNReal.ofReal (∫ k in Set.Ioi (0 : ℝ), h k) = ENNReal.ofReal (L / 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_h, hlin_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := hk; positivity
  have h_nn_int : 0 ≤ ∫ k in Set.Ioi (0 : ℝ), h k :=
    setIntegral_nonneg measurableSet_Ioi fun k hk ↦ by have hk0 : 0 < k := hk; positivity
  linarith [(ENNReal.ofReal_eq_ofReal_iff h_nn_int hL_nn).mp hofReal_lim]

/-- Integrability of `k ↦ (Real.exp (-|m| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2`
on `(0, ∞)` for probability measures `μ, ν` with integrable `x ↦ Real.log (1 + x ^ 2)`
and `m ≠ 0`. -/
theorem integrableOn_Ioi_exp_div_mul_norm_charFun_sub_sq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {m : ℝ} (hm : m ≠ 0) :
    IntegrableOn (fun k : ℝ ↦
      (Real.exp (-|m| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
  (reg_fourier_core hμ hν hm).1

/-- Exact Fourier representation of the regularized logarithmic mutual energy difference
for `m ≠ 0`. -/
theorem integral_neg_log_sq_add_pos_diff_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {m : ℝ} (hm : m ≠ 0) :
    (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod ν)) =
        2 * ∫ k in Set.Ioi (0 : ℝ),
          (Real.exp (-|m| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2 :=
  (reg_fourier_core hμ hν hm).2

/-- Positive semidefiniteness of the regularized logarithmic mutual energy difference
for `m ≠ 0`. -/
theorem integral_neg_log_sq_add_pos_diff_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {m : ℝ} (hm : m ≠ 0) :
    0 ≤ (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod ν)) := by
  rw [integral_neg_log_sq_add_pos_diff_eq hμ hν hm]
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun k hk ↦ ?_)
  have hk0 : 0 < k := hk; positivity

/-- Strict positivity of the regularized logarithmic mutual energy difference for distinct
probability measures `μ ≠ ν` and `m ≠ 0`. -/
theorem integral_neg_log_sq_add_pos_diff_pos {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {m : ℝ} (hm : m ≠ 0) (hne : μ ≠ ν) :
    0 < (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod ν)) := by
  rw [integral_neg_log_sq_add_pos_diff_eq hμ hν hm]
  refine mul_pos (by norm_num) ?_
  let h : ℝ → ℝ := fun k ↦ (Real.exp (-|m| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2
  have hint := integrableOn_Ioi_exp_div_mul_norm_charFun_sub_sq hμ hν hm
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := hk; positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hne_cf : ∃ k₀ : ℝ, charFun ν k₀ ≠ charFun μ k₀ :=
    not_forall.mp fun hall ↦ hne (Measure.ext_of_charFun (funext hall).symm)
  rcases hne_cf with ⟨k₀, hk₀⟩
  have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ hk₀ (by subst h0; simp [charFun_zero])
  have hex_pos : ∃ k₁ : ℝ, 0 < k₁ ∧ charFun ν k₁ ≠ charFun μ k₁ := by
    rcases lt_or_gt_of_ne hk₀_ne with hlt | hgt
    · exact ⟨-k₀, neg_pos.mpr hlt, fun heq ↦ hk₀ (by simpa [charFun_neg] using congrArg star heq)⟩
    · exact ⟨k₀, hgt, hk₀⟩
  rcases hex_pos with ⟨k₁, hk₁_pos, hk₁_ne⟩
  have hcont_at : ContinuousAt h k₁ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.div
      continuousAt_id hk₁_pos.ne').mul
      ((continuous_charFun.sub continuous_charFun).norm.pow 2).continuousAt
  have hk₁_pos_val : 0 < h k₁ := by
    have hsub : ‖charFun ν k₁ - charFun μ k₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hk₁_ne)
    positivity
  have hev : ∀ᶠ k in 𝓝 k₁, k ∈ Function.support h ∩ Set.Ioi (0 : ℝ) := by
    filter_upwards [hcont_at.eventually (lt_mem_nhds hk₁_pos_val),
      isOpen_Ioi.mem_nhds hk₁_pos] with k hk_pos hk_I
    exact ⟨ne_of_gt hk_pos, hk_I⟩
  rcases Metric.mem_nhds_iff.mp hev with ⟨r, hr_pos, hr_sub⟩
  exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨k₁, Metric.mem_ball_self hr_pos⟩)
    (measure_mono hr_sub)

private lemma symm_kernel_convex_comb_id {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℝ × ℝ → ℝ} (hK_symm : ∀ x y : ℝ, K (x, y) = K (y, x))
    (hK_mm : Integrable K (μ.prod μ))
    (hK_nn : Integrable K (ν.prod ν))
    (hK_mn : Integrable K (μ.prod ν))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let σ : Measure ℝ := ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν
    Integrable K (σ.prod σ) ∧
      (1 - t) * (∫ p : ℝ × ℝ, K p ∂(μ.prod μ)) + t * (∫ p : ℝ × ℝ, K p ∂(ν.prod ν)) -
          (∫ p : ℝ × ℝ, K p ∂(σ.prod σ)) =
        t * (1 - t) * ((∫ p : ℝ × ℝ, K p ∂(μ.prod μ)) + (∫ p : ℝ × ℝ, K p ∂(ν.prod ν)) -
          2 * (∫ p : ℝ × ℝ, K p ∂(μ.prod ν))) := by
  intro σ
  have hc₁_real : (ENNReal.ofReal (1 - t)).toReal = 1 - t :=
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)
  have hc₂_real : (ENNReal.ofReal t).toReal = t := ENNReal.toReal_ofReal ht.1
  have hK_nm : Integrable K (ν.prod μ) :=
    hK_mn.swap.congr (ae_of_all _ fun p ↦ hK_symm p.2 p.1)
  have h_int_nm : ∫ p : ℝ × ℝ, K p ∂(ν.prod μ) = ∫ p : ℝ × ℝ, K p ∂(μ.prod ν) := by
    have hK_asm : AEStronglyMeasurable K ((μ.prod ν).map Prod.swap) := by
      rw [Measure.prod_swap]; exact hK_nm.aestronglyMeasurable
    rw [← Measure.prod_swap, integral_map measurable_swap.aemeasurable hK_asm]
    exact integral_congr_ae (ae_of_all _ fun p ↦ hK_symm p.2 p.1)
  have h_prod_eq : σ.prod σ =
      (ENNReal.ofReal (1 - t) * ENNReal.ofReal (1 - t)) • (μ.prod μ) +
        (ENNReal.ofReal (1 - t) * ENNReal.ofReal t) • (μ.prod ν) +
        ((ENNReal.ofReal t * ENNReal.ofReal (1 - t)) • (ν.prod μ) +
          (ENNReal.ofReal t * ENNReal.ofReal t) • (ν.prod ν)) := by
    simp only [σ]
    simp_rw [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul]
  have htop : ∀ a b : ℝ, ENNReal.ofReal a * ENNReal.ofReal b ≠ ∞ := fun _ _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hmm_s := hK_mm.smul_measure (htop (1 - t) (1 - t))
  have hmn_s := hK_mn.smul_measure (htop (1 - t) t)
  have hnm_s := hK_nm.smul_measure (htop t (1 - t))
  have hnn_s := hK_nn.smul_measure (htop t t)
  refine ⟨?_, ?_⟩
  · rw [h_prod_eq]; exact (hmm_s.add_measure hmn_s).add_measure (hnm_s.add_measure hnn_s)
  rw [h_prod_eq, integral_add_measure (hmm_s.add_measure hmn_s) (hnm_s.add_measure hnn_s),
    integral_add_measure hmm_s hmn_s, integral_add_measure hnm_s hnn_s,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure]
  simp_rw [ENNReal.toReal_mul, hc₁_real, hc₂_real, h_int_nm, smul_eq_mul]; ring

private lemma symm_kernel_convex_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℝ × ℝ → ℝ} (hK_symm : ∀ x y : ℝ, K (x, y) = K (y, x))
    (hK_mm : Integrable K (μ.prod μ)) (hK_nn : Integrable K (ν.prod ν))
    (hK_mn : Integrable K (μ.prod ν)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hdiff : 0 ≤ (∫ p : ℝ × ℝ, K p ∂(μ.prod μ)) + (∫ p : ℝ × ℝ, K p ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, K p ∂(μ.prod ν))) :
    let σ : Measure ℝ := ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν
    (∫ p : ℝ × ℝ, K p ∂(σ.prod σ)) ≤
      (1 - t) * (∫ p : ℝ × ℝ, K p ∂(μ.prod μ)) + t * (∫ p : ℝ × ℝ, K p ∂(ν.prod ν)) :=
  by linarith [(symm_kernel_convex_comb_id hK_symm hK_mm hK_nn hK_mn ht).2,
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hdiff]

private lemma symm_kernel_convex_pos {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℝ × ℝ → ℝ} (hK_symm : ∀ x y : ℝ, K (x, y) = K (y, x))
    (hK_mm : Integrable K (μ.prod μ)) (hK_nn : Integrable K (ν.prod ν))
    (hK_mn : Integrable K (μ.prod ν)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff : 0 < (∫ p : ℝ × ℝ, K p ∂(μ.prod μ)) + (∫ p : ℝ × ℝ, K p ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, K p ∂(μ.prod ν))) :
    let σ : Measure ℝ := ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν
    (∫ p : ℝ × ℝ, K p ∂(σ.prod σ)) <
      (1 - t) * (∫ p : ℝ × ℝ, K p ∂(μ.prod μ)) + t * (∫ p : ℝ × ℝ, K p ∂(ν.prod ν)) :=
  by linarith [(symm_kernel_convex_comb_id hK_symm hK_mm hK_nn hK_mn ⟨ht.1.le, ht.2.le⟩).2,
    mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) hdiff]

/-- Convexity of the regularized logarithmic self-energy functional for `m ≠ 0`. -/
theorem integral_neg_log_sq_add_pos_convex {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {m : ℝ} (hm : m ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2)
      ∂((ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν).prod
        (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν))) ≤
      (1 - t) * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
        t * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) :=
  symm_kernel_convex_nonneg (fun x y ↦ by simp only [Pi.neg_apply]; ring_nf)
    (integrable_log_sq_add_pos_prod hμ hμ hm).neg
    (integrable_log_sq_add_pos_prod hν hν hm).neg
    (integrable_log_sq_add_pos_prod hμ hν hm).neg ht
    (integral_neg_log_sq_add_pos_diff_nonneg hμ hν hm)

/-- Strict convexity of the regularized logarithmic self-energy functional for `μ ≠ ν`,
`t ∈ Set.Ioo 0 1`, and `m ≠ 0`. -/
theorem integral_neg_log_sq_add_pos_strictConvex {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {m : ℝ} (hm : m ≠ 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hne : μ ≠ ν) :
    (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2)
      ∂((ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν).prod
        (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν))) <
      (1 - t) * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
        t * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) :=
  symm_kernel_convex_pos (fun x y ↦ by simp only [Pi.neg_apply]; ring_nf)
    (integrable_log_sq_add_pos_prod hμ hμ hm).neg
    (integrable_log_sq_add_pos_prod hν hν hm).neg
    (integrable_log_sq_add_pos_prod hμ hν hm).neg ht
    (integral_neg_log_sq_add_pos_diff_pos hμ hν hm hne)

/-! ### 3. Singular Logarithmic Energy (`m = 0`) and Convexity -/

private lemma prod_diag_eq_zero_of_singleton_zero {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {ρ₁ ρ₂ : Measure α} [SFinite ρ₁] [SFinite ρ₂] (hsing : ∀ x : α, ρ₁ {x} = 0) :
    (ρ₁.prod ρ₂) {p : α × α | p.1 = p.2} = 0 := by
  have hdiag : MeasurableSet {p : α × α | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply_symm hdiag]
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hdiag).aemeasurable).mpr ?_
  refine ae_of_all _ fun y ↦ ?_
  have hpre : (fun x : α ↦ (x, y)) ⁻¹' {p : α × α | p.1 = p.2} = {y} := by ext x; simp
  dsimp only; rw [hpre, hsing y]; rfl

/-- If `(μ.prod μ)` gives zero measure to the diagonal `{p | p.1 = p.2}`, then `μ` is atomless
and `(μ.prod ν)` also gives zero measure to the diagonal for every `s`-finite measure `ν`. -/
theorem prod_diag_eq_zero_of_self {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {μ ν : Measure α} [SFinite μ] [SFinite ν]
    (hμ : (μ.prod μ) {p : α × α | p.1 = p.2} = 0) :
    (μ.prod ν) {p : α × α | p.1 = p.2} = 0 := by
  refine prod_diag_eq_zero_of_singleton_zero fun x ↦ ?_
  have hsub : ({x} ×ˢ {x} : Set (α × α)) ⊆ {p : α × α | p.1 = p.2} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm
  have hle : μ {x} * μ {x} ≤ 0 := by
    calc μ {x} * μ {x} = (μ.prod μ) ({x} ×ˢ {x}) := (Measure.prod_prod _ _).symm
      _ ≤ (μ.prod μ) {p : α × α | p.1 = p.2} := measure_mono hsub
      _ = 0 := hμ
  rwa [nonpos_iff_eq_zero, mul_eq_zero, or_self] at hle

private lemma ae_ne_of_prod_diag_eq_zero {ρ₁ ρ₂ : Measure ℝ}
    (h : (ρ₁.prod ρ₂) {p : ℝ × ℝ | p.1 = p.2} = 0) :
    ∀ᵐ p : ℝ × ℝ ∂(ρ₁.prod ρ₂), p.1 ≠ p.2 := by
  rw [ae_iff]; simpa [not_not] using h

private lemma measurable_regLogSqKernel (δ : ℝ) : Measurable (regLogSqKernel δ) := by
  simp only [regLogSqKernel_def]
  exact Real.measurable_log.comp
    (((continuous_const.mul (continuous_const.add (continuous_fst.pow 2))).mul
      (continuous_const.add (continuous_snd.pow 2))).measurable.div
      (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).measurable)

private lemma integral_log_one_add_sq_sum_pair {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h₁ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₁)
    (h₂ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₂) :
    Integrable (fun p : ℝ × ℝ ↦
        Real.log 2 + Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2)) (ρ₁.prod ρ₂) ∧
      ∫ p : ℝ × ℝ, (Real.log 2 + Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2))
          ∂(ρ₁.prod ρ₂) =
        Real.log 2 + (∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ₁) +
          (∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ₂) := by
  have hfst := h₁.comp_fst ρ₂
  have hsnd := h₂.comp_snd ρ₁
  have h12 : Integrable (fun p : ℝ × ℝ ↦ Real.log 2 + Real.log (1 + p.1 ^ 2)) (ρ₁.prod ρ₂) :=
    (integrable_const (Real.log 2)).add hfst
  refine ⟨h12.add hsnd, ?_⟩
  rw [integral_add h12 hsnd, integral_add (integrable_const (Real.log 2)) hfst,
    integral_const, probReal_univ, one_smul]
  have hf1 : ∫ p : ℝ × ℝ, Real.log (1 + p.1 ^ 2) ∂(ρ₁.prod ρ₂) =
      ∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ₁ := by
    rw [integral_prod _ hfst]; simp [integral_const, probReal_univ]
  have hs1 : ∫ p : ℝ × ℝ, Real.log (1 + p.2 ^ 2) ∂(ρ₁.prod ρ₂) =
      ∫ y : ℝ, Real.log (1 + y ^ 2) ∂ρ₂ := by
    rw [integral_prod _ hsnd]; simp [integral_const, probReal_univ]
  rw [hf1, hs1]

private lemma integrable_regLogSqKernel_pos {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (hρ₁ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₁)
    (hρ₂ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₂)
    {δ : ℝ} (hδ : 0 < δ) :
    Integrable (regLogSqKernel δ) (ρ₁.prod ρ₂) := by
  have hm : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hsum : Integrable (fun p : ℝ × ℝ ↦
      (Real.log 2 + Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2)) -
        Real.log ((Real.sqrt δ) ^ 2 + (p.1 - p.2) ^ 2)) (ρ₁.prod ρ₂) :=
    ((integral_log_one_add_sq_sum_pair hρ₁ hρ₂).1).sub (integrable_log_sq_add_pos_prod hρ₁ hρ₂ hm)
  refine hsum.congr (ae_of_all _ fun p ↦ ?_)
  rw [regLogSqKernel_eq_sub hδ.le (Or.inl hδ), Real.sq_sqrt hδ.le]

private lemma integrable_regLogSqKernel_zero_self {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ]
    (hρ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ)
    (hρ_diag : (ρ.prod ρ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hρ_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ρ.prod ρ)) :
    Integrable (regLogSqKernel 0) (ρ.prod ρ) := by
  have hsum : Integrable (fun p : ℝ × ℝ ↦
      (Real.log 2 + Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2)) -
        2 * Real.log |p.1 - p.2|) (ρ.prod ρ) :=
    ((integral_log_one_add_sq_sum_pair hρ_log hρ_log).1).sub (hρ_int.const_mul 2)
  refine hsum.congr ?_
  filter_upwards [ae_ne_of_prod_diag_eq_zero hρ_diag] with p hp
  exact (regLogSqKernel_zero_eq_sub hp).symm

private lemma regLogSqKernel_diff_eq_neg_log_sq_add_pos_diff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ p : ℝ × ℝ, regLogSqKernel δ p ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, regLogSqKernel δ p ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, regLogSqKernel δ p ∂(μ.prod ν)) =
        (∫ p : ℝ × ℝ, -Real.log (δ + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
          (∫ p : ℝ × ℝ, -Real.log (δ + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) -
          2 * (∫ p : ℝ × ℝ, -Real.log (δ + (p.1 - p.2) ^ 2) ∂(μ.prod ν)) := by
  have hm : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hlog_pair : ∀ ρ₁ ρ₂ : Measure ℝ, [IsProbabilityMeasure ρ₁] → [IsProbabilityMeasure ρ₂] →
      Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₁ →
      Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₂ →
      ∫ p : ℝ × ℝ, regLogSqKernel δ p ∂(ρ₁.prod ρ₂) =
        Real.log 2 + (∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ₁) +
          (∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ₂) +
          ∫ p : ℝ × ℝ, -Real.log (δ + (p.1 - p.2) ^ 2) ∂(ρ₁.prod ρ₂) := by
    intro ρ₁ ρ₂ _ _ h1 h2
    have hB := integral_log_one_add_sq_sum_pair h1 h2
    have hL : Integrable (fun p : ℝ × ℝ ↦ -Real.log (δ + (p.1 - p.2) ^ 2)) (ρ₁.prod ρ₂) := by
      simpa [Real.sq_sqrt hδ.le] using (integrable_log_sq_add_pos_prod h1 h2 hm).neg
    have hcongr : (fun p : ℝ × ℝ ↦ regLogSqKernel δ p) = fun p : ℝ × ℝ ↦
        (Real.log 2 + Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2)) +
          -Real.log (δ + (p.1 - p.2) ^ 2) :=
      funext fun p ↦ by rw [regLogSqKernel_eq_sub hδ.le (Or.inl hδ), sub_eq_add_neg]
    rw [hcongr, integral_add hB.1 hL, hB.2]
  rw [hlog_pair μ μ hμ hμ, hlog_pair ν ν hν hν, hlog_pair μ ν hμ hν]; ring

private lemma integral_regLogSqKernel_pos_le_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ)
    (hρ_diag : (ρ.prod ρ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hρ_0 : Integrable (regLogSqKernel 0) (ρ.prod ρ)) {δ : ℝ} (hδ : 0 < δ) :
    ∫ p : ℝ × ℝ, regLogSqKernel δ p ∂(ρ.prod ρ) ≤
      ∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(ρ.prod ρ) := by
  refine integral_mono_ae (integrable_regLogSqKernel_pos hρ_log hρ_log hδ) hρ_0 ?_
  filter_upwards [ae_ne_of_prod_diag_eq_zero hρ_diag] with p hp
  exact regLogSqKernel_antitone_of_ne le_rfl hδ.le hp

/-- Mutual integrability of the limiting regularized kernel `regLogSqKernel 0` under `μ.prod ν`
from finite self-energies and null diagonals. -/
theorem integrable_regLogSqKernel_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    (hμ_diag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hν_diag : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hμ_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ))
    (hν_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν)) :
    Integrable (regLogSqKernel 0) (μ.prod ν) := by
  have hmn_diag := prod_diag_eq_zero_of_self (ν := ν) hμ_diag
  have h_mm0 := integrable_regLogSqKernel_zero_self hμ_log hμ_diag hμ_int
  have h_nn0 := integrable_regLogSqKernel_zero_self hν_log hν_diag hν_int
  let δ : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hδ_le_one : ∀ n : ℕ, δ n ≤ 1 := fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  have hbound_n : ∀ n : ℕ,
      2 * ∫ p : ℝ × ℝ, regLogSqKernel (δ n) p ∂(μ.prod ν) ≤
        (∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(μ.prod μ)) +
          (∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(ν.prod ν)) := fun n ↦ by
    have hm_ne : Real.sqrt (δ n) ≠ 0 := (Real.sqrt_pos.mpr (hδ_pos n)).ne'
    have hdiff := regLogSqKernel_diff_eq_neg_log_sq_add_pos_diff hμ_log hν_log (hδ_pos n)
    have hpos_diff := integral_neg_log_sq_add_pos_diff_nonneg hμ_log hν_log hm_ne
    simp only [Real.sq_sqrt (hδ_pos n).le] at hpos_diff
    have hmm_le := integral_regLogSqKernel_pos_le_zero hμ_log hμ_diag h_mm0 (hδ_pos n)
    have hnn_le := integral_regLogSqKernel_pos_le_zero hν_log hν_diag h_nn0 (hδ_pos n)
    linarith
  let M : ℝ := ((∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(μ.prod μ)) +
    (∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(ν.prod ν))) / 2
  have hmct : Tendsto
      (fun n : ℕ ↦ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (regLogSqKernel (δ n) p) ∂(μ.prod ν))
      atTop (𝓝 (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (regLogSqKernel 0 p) ∂(μ.prod ν))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (ENNReal.measurable_ofReal.comp (measurable_regLogSqKernel (δ n))).aemeasurable)
      (ae_of_all _ fun p n₁ n₂ hn ↦ ENNReal.ofReal_le_ofReal
        (regLogSqKernel_antitone_of_pos (hδ_pos n₂) (by dsimp only [δ]; gcongr) p)) ?_
    filter_upwards [ae_ne_of_prod_diag_eq_zero hmn_diag] with p hp
    have hδ_tend : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hδ_pos)
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_regLogSqKernel_nhdsWithin_zero hp).comp hδ_tend)
  have hle_top :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (regLogSqKernel 0 p) ∂(μ.prod ν) ≤ ENNReal.ofReal M := by
    refine le_of_tendsto hmct (Eventually.of_forall fun n ↦ ?_)
    have hint_n := integrable_regLogSqKernel_pos hμ_log hν_log (hδ_pos n)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_of_all _ fun p ↦ regLogSqKernel_nonneg (hδ_pos n).le (hδ_le_one n) (Or.inl (hδ_pos n)))]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [M]; linarith [hbound_n n])
  refine ⟨(measurable_regLogSqKernel 0).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  have hfin : ∫⁻ p : ℝ × ℝ, ‖regLogSqKernel 0 p‖ₑ ∂(μ.prod ν) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (regLogSqKernel 0 p) ∂(μ.prod ν) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_of_prod_diag_eq_zero hmn_diag] with p hp
    exact Real.eNorm_of_nonneg (regLogSqKernel_nonneg le_rfl zero_le_one (Or.inr hp))
  rw [HasFiniteIntegral, hfin]
  exact lt_of_le_of_lt hle_top ENNReal.ofReal_lt_top

/-- Mutual integrability of `(x, y) ↦ Real.log |x - y|` under `μ.prod ν` from finite
self-energies, null diagonals, and `log (1 + x ^ 2)` integrability. -/
theorem integrable_log_abs_sub_prod {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    (hμ_diag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hν_diag : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hμ_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ))
    (hν_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν)) :
    Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod ν) := by
  have hker := integrable_regLogSqKernel_zero hμ_log hν_log hμ_diag hν_diag hμ_int hν_int
  have hmn_diag := prod_diag_eq_zero_of_self (ν := ν) hμ_diag
  have hsum : Integrable (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * ((Real.log 2 + Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2)) -
        regLogSqKernel 0 p)) (μ.prod ν) :=
    ((integral_log_one_add_sq_sum_pair hμ_log hν_log).1.sub hker).const_mul (1 / 2 : ℝ)
  refine hsum.congr ?_
  filter_upwards [ae_ne_of_prod_diag_eq_zero hmn_diag] with p hp
  rw [regLogSqKernel_zero_eq_sub hp]; ring

private lemma tendsto_regLogSqKernel_diff_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    (hμ_diag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hν_diag : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hμ_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ))
    (hν_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν)) :
    Tendsto (fun n : ℕ ↦
      (∫ p : ℝ × ℝ, regLogSqKernel ((1 : ℝ) / (n + 1)) p ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, regLogSqKernel ((1 : ℝ) / (n + 1)) p ∂(ν.prod ν)) -
        2 * (∫ p : ℝ × ℝ, regLogSqKernel ((1 : ℝ) / (n + 1)) p ∂(μ.prod ν)))
      atTop
      (𝓝 (2 * ((∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) -
        2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν))))) := by
  let δ : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hδ_le_one : ∀ n : ℕ, δ n ≤ 1 := fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  have ht_pair : ∀ ρ₁ ρ₂ : Measure ℝ, [IsProbabilityMeasure ρ₁] → [IsProbabilityMeasure ρ₂] →
      Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₁ →
      Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₂ →
      (ρ₁.prod ρ₂) {p : ℝ × ℝ | p.1 = p.2} = 0 → Integrable (regLogSqKernel 0) (ρ₁.prod ρ₂) →
      Tendsto (fun n : ℕ ↦ ∫ p : ℝ × ℝ, regLogSqKernel (δ n) p ∂(ρ₁.prod ρ₂))
        atTop (𝓝 (∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(ρ₁.prod ρ₂))) := by
    intro ρ₁ ρ₂ _ _ h1 h2 hdiag h0
    refine tendsto_integral_of_dominated_convergence (regLogSqKernel 0)
      (fun n ↦ (integrable_regLogSqKernel_pos h1 h2 (hδ_pos n)).aestronglyMeasurable) h0 ?_ ?_
    · refine fun n ↦ by filter_upwards [ae_ne_of_prod_diag_eq_zero hdiag] with p hp; rw [
        Real.norm_eq_abs, abs_of_nonneg
          (regLogSqKernel_nonneg (hδ_pos n).le (hδ_le_one n) (Or.inl (hδ_pos n)))]; exact
        regLogSqKernel_antitone_of_ne le_rfl (hδ_pos n).le hp
    · filter_upwards [ae_ne_of_prod_diag_eq_zero hdiag] with p hp
      exact (tendsto_regLogSqKernel_nhdsWithin_zero hp).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hδ_pos))
  have hmn_diag := prod_diag_eq_zero_of_self (ν := ν) hμ_diag
  have ht_comb := ((ht_pair μ μ hμ_log hμ_log hμ_diag
    (integrable_regLogSqKernel_zero_self hμ_log hμ_diag hμ_int)).add
    (ht_pair ν ν hν_log hν_log hν_diag
      (integrable_regLogSqKernel_zero_self hν_log hν_diag hν_int))).sub
    ((ht_pair μ ν hμ_log hν_log hmn_diag
      (integrable_regLogSqKernel_zero hμ_log hν_log hμ_diag hν_diag hμ_int hν_int)).const_mul 2)
  have h_split : ∀ ρ₁ ρ₂ : Measure ℝ, [IsProbabilityMeasure ρ₁] → [IsProbabilityMeasure ρ₂] →
      Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₁ →
      Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₂ →
      (ρ₁.prod ρ₂) {p : ℝ × ℝ | p.1 = p.2} = 0 →
      Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ρ₁.prod ρ₂) →
      ∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(ρ₁.prod ρ₂) =
        Real.log 2 + (∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ₁) +
          (∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ₂) +
          2 * ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ρ₁.prod ρ₂) := by
    intro ρ₁ ρ₂ _ _ h1 h2 hdiag hint
    have hB := integral_log_one_add_sq_sum_pair h1 h2
    have hcongr : (fun p : ℝ × ℝ ↦ regLogSqKernel 0 p) =ᵐ[ρ₁.prod ρ₂]
        (fun p : ℝ × ℝ ↦ (Real.log 2 + Real.log (1 + p.1 ^ 2) + Real.log (1 + p.2 ^ 2)) +
          2 * -Real.log |p.1 - p.2|) := by
      filter_upwards [ae_ne_of_prod_diag_eq_zero hdiag] with p hp
      rw [regLogSqKernel_zero_eq_sub hp]; ring
    have h2log : Integrable (fun p : ℝ × ℝ ↦ 2 * -Real.log |p.1 - p.2|) (ρ₁.prod ρ₂) :=
      hint.neg.const_mul 2
    rw [integral_congr_ae hcongr, integral_add hB.1 h2log, hB.2, integral_const_mul]
  have hmn_int := integrable_log_abs_sub_prod hμ_log hν_log hμ_diag hν_diag hμ_int hν_int
  have h_id_0 :
      (∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(ν.prod ν)) -
        2 * (∫ p : ℝ × ℝ, regLogSqKernel 0 p ∂(μ.prod ν)) =
      2 * ((∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) -
        2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν))) := by
    rw [h_split μ μ hμ_log hμ_log hμ_diag hμ_int, h_split ν ν hν_log hν_log hν_diag hν_int,
      h_split μ ν hμ_log hν_log hmn_diag hmn_int]; ring
  rwa [h_id_0] at ht_comb

/-- Positive semidefiniteness of the singular logarithmic mutual energy difference (`m = 0`) for
probability measures with null diagonals and finite self-energies. -/
theorem integral_neg_log_abs_diff_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    (hμ_diag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hν_diag : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hμ_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ))
    (hν_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν)) :
    0 ≤ (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν)) := by
  have ht := tendsto_regLogSqKernel_diff_zero hμ_log hν_log hμ_diag hν_diag hμ_int hν_int
  have hnn : 0 ≤ 2 * ((∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν))) := by
    refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
    have hδ : 0 < (1 : ℝ) / (n + 1) := by positivity
    rw [regLogSqKernel_diff_eq_neg_log_sq_add_pos_diff hμ_log hν_log hδ]
    have hm_ne : Real.sqrt ((1 : ℝ) / (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    have hp := integral_neg_log_sq_add_pos_diff_nonneg hμ_log hν_log hm_ne
    rwa [Real.sq_sqrt hδ.le] at hp
  linarith

/-- Strict positivity of the singular logarithmic mutual energy difference (`m = 0`) for distinct
probability measures `μ ≠ ν` with null diagonals and finite self-energies. -/
theorem integral_neg_log_abs_diff_pos {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    (hμ_diag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hν_diag : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hμ_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ))
    (hν_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν))
    (hne : μ ≠ ν) :
    0 < (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν)) := by
  have ht := tendsto_regLogSqKernel_diff_zero hμ_log hν_log hμ_diag hν_diag hμ_int hν_int
  have hm1_int := integrableOn_Ioi_exp_div_mul_norm_charFun_sub_sq hμ_log hν_log one_ne_zero
  have hm1_pos : 0 < 2 * ∫ k in Set.Ioi (0 : ℝ),
      (Real.exp (-|(1 : ℝ)| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2 := by
    rw [← integral_neg_log_sq_add_pos_diff_eq hμ_log hν_log one_ne_zero]
    exact integral_neg_log_sq_add_pos_diff_pos hμ_log hν_log one_ne_zero hne
  have hle_seq : ∀ n : ℕ, 2 * ∫ k in Set.Ioi (0 : ℝ),
      (Real.exp (-|(1 : ℝ)| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2 ≤
      (∫ p : ℝ × ℝ, regLogSqKernel ((1 : ℝ) / (n + 1)) p ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, regLogSqKernel ((1 : ℝ) / (n + 1)) p ∂(ν.prod ν)) -
        2 * (∫ p : ℝ × ℝ, regLogSqKernel ((1 : ℝ) / (n + 1)) p ∂(μ.prod ν)) := fun n ↦ by
    have hδ : 0 < (1 : ℝ) / (n + 1) := by positivity
    have hδ_le : (1 : ℝ) / (n + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    let mn : ℝ := Real.sqrt ((1 : ℝ) / (n + 1))
    have hmn_ne : mn ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    have hmn_le : |mn| ≤ 1 := by
      rw [abs_of_pos (Real.sqrt_pos.mpr hδ)]; exact (Real.sqrt_le_one).mpr hδ_le
    rw [regLogSqKernel_diff_eq_neg_log_sq_add_pos_diff hμ_log hν_log hδ]
    have hmn_eq := integral_neg_log_sq_add_pos_diff_eq hμ_log hν_log hmn_ne
    rw [Real.sq_sqrt hδ.le] at hmn_eq
    rw [hmn_eq]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hm1_int
      (integrableOn_Ioi_exp_div_mul_norm_charFun_sub_sq hμ_log hν_log hmn_ne) measurableSet_Ioi
      fun k hk ↦ ?_) (by norm_num)
    have hk0 : 0 < k := hk
    have hexp : Real.exp (-|(1 : ℝ)| * k) ≤ Real.exp (-|mn| * k) :=
      Real.exp_le_exp.mpr (by simp only [abs_one]; nlinarith)
    have h_nn : 0 ≤ ‖charFun ν k - charFun μ k‖ ^ 2 / k := by positivity
    calc (Real.exp (-|(1 : ℝ)| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2
        = Real.exp (-|(1 : ℝ)| * k) * (‖charFun ν k - charFun μ k‖ ^ 2 / k) := by ring
      _ ≤ Real.exp (-|mn| * k) * (‖charFun ν k - charFun μ k‖ ^ 2 / k) := by gcongr
      _ = (Real.exp (-|mn| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2 := by ring
  linarith [ge_of_tendsto ht (Eventually.of_forall hle_seq)]

/-- Convexity of the singular logarithmic self-energy functional (`m = 0`) for probability
measures with null diagonals and finite self-energies. -/
theorem integral_neg_log_abs_convex {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    (hμ_diag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hν_diag : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hμ_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ))
    (hν_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2|
      ∂((ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν).prod
        (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν))) ≤
      (1 - t) * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
        t * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) :=
  symm_kernel_convex_nonneg (fun x y ↦ by simp only [Pi.neg_apply]; rw [abs_sub_comm])
    hμ_int.neg hν_int.neg
    (integrable_log_abs_sub_prod hμ_log hν_log hμ_diag hν_diag hμ_int hν_int).neg ht
    (integral_neg_log_abs_diff_nonneg hμ_log hν_log hμ_diag hν_diag hμ_int hν_int)

/-- Strict convexity of the singular logarithmic self-energy functional (`m = 0`) for distinct
probability measures `μ ≠ ν` with null diagonals and finite self-energies. -/
theorem integral_neg_log_abs_strictConvex {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    (hμ_diag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hν_diag : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hμ_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ))
    (hν_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hne : μ ≠ ν) :
    (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2|
      ∂((ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν).prod
        (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν))) <
      (1 - t) * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
        t * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) :=
  symm_kernel_convex_pos (fun x y ↦ by simp only [Pi.neg_apply]; rw [abs_sub_comm])
    hμ_int.neg hν_int.neg
    (integrable_log_abs_sub_prod hμ_log hν_log hμ_diag hν_diag hμ_int hν_int).neg ht
    (integral_neg_log_abs_diff_pos hμ_log hν_log hμ_diag hν_diag hμ_int hν_int hne)

/-! ### 4. Positive and Sharpness Witnesses -/

/-- Positive witness: the uniform probability measure `μ = volume.restrict (Set.Icc 0 1)` and its
unit translate `ν = μ.map (· + 1)` satisfy all regularity, diagonal-null, and self-energy
integrability hypotheses and yield strictly positive mutual energy differences at both `m = 1`
and `m = 0`. -/
theorem integral_neg_log_unitInterval_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let ν : Measure ℝ := μ.map (· + (1 : ℝ))
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ ∧
      Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν ∧
      Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ) ∧
      Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν) ∧
      0 < (∫ p : ℝ × ℝ, -Real.log (1 ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, -Real.log (1 ^ 2 + (p.1 - p.2) ^ 2) ∂(ν.prod ν)) -
        2 * (∫ p : ℝ × ℝ, -Real.log (1 ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod ν)) ∧
      0 < (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) -
        2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν)) := by
  intro μ ν
  have hprob_μ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const (1 : ℝ)).aemeasurable).mpr hprob_μ
  have hne : μ ≠ ν := fun heq ↦ by
    have h1 : μ (Set.Icc (0 : ℝ) 1) = 1 := by simp [μ, Real.volume_Icc]
    have h2 : ν (Set.Icc (0 : ℝ) 1) = 0 := by
      rw [Measure.map_apply (measurable_add_const (1 : ℝ)) measurableSet_Icc,
        show (· + (1 : ℝ)) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 by ext x; simp,
        Measure.restrict_apply measurableSet_Icc,
        show Set.Icc (-1 : ℝ) 0 ∩ Set.Icc 0 1 = {0} by ext x; simp, Real.volume_singleton]
    exact one_ne_zero ((heq ▸ h1).symm.trans h2)
  have hcont_log : Continuous (fun x : ℝ ↦ Real.log (1 + x ^ 2)) :=
    (continuous_const.add (continuous_pow 2)).log
      (fun x ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)))
  have hμ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ :=
    ContinuousOn.integrableOn_Icc hcont_log.continuousOn
  have hν_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν :=
    (integrable_map_measure hcont_log.aestronglyMeasurable
      (measurable_add_const (1 : ℝ)).aemeasurable).mpr
      (ContinuousOn.integrableOn_Icc
        (hcont_log.comp (continuous_id.add continuous_const)).continuousOn)
  have hsing_μ : ∀ x : ℝ, μ {x} = 0 := fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (by simp)
  have hsing_ν : ∀ x : ℝ, ν {x} = 0 := fun x ↦ by
    rw [Measure.map_apply (measurable_add_const (1 : ℝ)) (measurableSet_singleton x),
      show (· + (1 : ℝ)) ⁻¹' {x} = {x - 1} by ext y; simp [sub_eq_add_neg]]
    exact hsing_μ (x - 1)
  have hμ_diag := prod_diag_eq_zero_of_singleton_zero (ρ₂ := μ) hsing_μ
  have hν_diag := prod_diag_eq_zero_of_singleton_zero (ρ₂ := ν) hsing_ν
  have hmeas_diff : Measurable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) :=
    Real.measurable_log.comp
      (continuous_abs.measurable.comp (continuous_fst.sub continuous_snd).measurable)
  have hμ_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ) := by
    rw [integrable_prod_iff hmeas_diff.stronglyMeasurable.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · change IntegrableOn (fun y : ℝ ↦ Real.log |x - y|) (Set.Icc (0 : ℝ) 1) volume
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      have h2 := (intervalIntegral.intervalIntegrable_log' (a := x - 1) (b := x)).comp_sub_left x
      simp only [sub_sub_cancel, sub_self] at h2
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
        (by simpa only [Real.log_abs] using h2.symm)
    · let B : ℝ := ∫ t : ℝ in Set.Ioc (-1 : ℝ) 1, |Real.log t|
      have hint_log1 : IntegrableOn (fun t : ℝ ↦ |Real.log t|) (Set.Ioc (-1 : ℝ) 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
          intervalIntegral.intervalIntegrable_log').norm.congr
          (ae_of_all _ fun t ↦ Real.norm_eq_abs (Real.log t))
      refine Integrable.of_bound
        hmeas_diff.norm.stronglyMeasurable.aestronglyMeasurable.integral_prod_right' B ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq_iv : ∫ y : ℝ, ‖Real.log |x - y|‖ ∂μ = ∫ y in (0 : ℝ)..1, |Real.log (x - y)| := by
        dsimp only [μ]
        rw [integral_Icc_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
          rw [Real.norm_eq_abs, Real.log_abs]]
        exact (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
      rw [heq_iv, intervalIntegral.integral_comp_sub_left (f := fun t ↦ |Real.log t|) x,
        sub_zero, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hint_log1 (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩)
  have hν_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (ν.prod ν) := by
    rw [show ν.prod ν = (μ.prod μ).map (Prod.map (· + (1 : ℝ)) (· + (1 : ℝ))) from
      Measure.map_prod_map μ μ (measurable_add_const 1) (measurable_add_const 1)]
    refine (integrable_map_measure hmeas_diff.stronglyMeasurable.aestronglyMeasurable
      ((measurable_fst.add_const 1).prodMk (measurable_snd.add_const 1)).aemeasurable).mpr ?_
    exact hμ_int.congr (ae_of_all _ fun p ↦ by simp [add_sub_add_right_eq_sub])
  exact ⟨hprob_μ, hprob_ν, hne, hμ_log, hν_log, hμ_int, hν_int,
    integral_neg_log_sq_add_pos_diff_pos hμ_log hν_log one_ne_zero hne,
    integral_neg_log_abs_diff_pos hμ_log hν_log hμ_diag hν_diag hμ_int hν_int hne⟩

/-- Sharpness witness: for Dirac measures `μ = Measure.dirac 0` and `ν = Measure.dirac (1 / 2)`:
1. at `m ≠ 0`, the mutual energy difference of `μ` with itself vanishes;
2. `(μ.prod μ) {p | p.1 = p.2} = 1 ≠ 0` violates the diagonal-null hypothesis; and
3. at `m = 0`, the mutual energy difference between distinct `μ` and `ν` is `-2 * Real.log 2 < 0`,
   showing that the diagonal-null hypothesis is sharp for both nonnegativity and positivity. -/
theorem integral_neg_log_dirac_sharpness :
    let μ : Measure ℝ := Measure.dirac 0
    let ν : Measure ℝ := Measure.dirac (1 / 2 : ℝ)
    (∀ {m : ℝ}, m ≠ 0 →
      (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) -
        2 * (∫ p : ℝ × ℝ, -Real.log (m ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ)) = 0) ∧
    (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 1 ∧
    (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} ≠ 0 ∧
    (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν)) = -2 * Real.log 2 ∧
    (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν)) < 0 := by
  intro μ ν
  have hdiag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 1 := by simp [μ, Measure.dirac_prod_dirac]
  have hmm : ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ) = 0 := by
    simp [μ, Measure.dirac_prod_dirac]
  have hnn : ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν) = 0 := by
    simp [ν, Measure.dirac_prod_dirac]
  have hmn : ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν) = Real.log 2 := by
    simp only [μ, ν, Measure.dirac_prod_dirac, integral_dirac, zero_sub, abs_neg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv, neg_neg]
  have hval : (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν)) = -2 * Real.log 2 := by
    rw [hmm, hnn, hmn]; ring
  refine ⟨fun _ ↦ by ring, hdiag, by rw [hdiag]; exact one_ne_zero, hval, ?_⟩
  rw [hval]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end MeasureTheory

end
