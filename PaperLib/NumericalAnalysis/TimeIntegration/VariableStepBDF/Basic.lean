module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Variable-Step $\mathrm{BDF}2$ Weights, Truncation Bounds, and Zero-Stability Threshold

Algebraic, polynomial-exactness, Taylor-truncation, and zero-stability foundations for
variable-step two-step backward differentiation formulas ($\mathrm{vBDF}2$) on non-uniform temporal
grids in normed vector spaces:

* **Step-ratio weights & operators**: `vBDF2Coeff0`, `vBDF2Coeff1`, `vBDF2Coeff2`,
  `vBDF2RatioFactor`, `vBDF2ZeroStabBound = 1 + √2`, linear extrapolation `vBDF2Extrap`, and
  three-level backward difference `vBDF2Diff`.
* **Moment identities, linearity & difference telescoping**: zero-sum property
  `vBDF2Coeff_sum_eq_zero`, affine exactness of `vBDF2Extrap`, quadratic polynomial exactness and
  $\mathbb{R}$-linearity / linear-map commutation of `vBDF2Diff`, and normalized first-difference
  telescoping `vBDF2Coeff0_smul_diff_sub_ratio_eq`.
* **Completeness-free Taylor truncation bounds**: sharp $O(\Delta t^2)$ extrapolation bound
  `norm_vBDF2Extrap_sub_le`, one-sided $\mathrm{BDF}1$ bound
  `norm_vBDF2Diff_zero_sub_derivWithin_le`, and sharp $O(\Delta t^3)$ Peano-antiderivative
  truncation bounds `norm_vBDF2_truncation_within_le`, `norm_vBDF2Diff_sub_derivWithin_le`,
  `norm_vBDF2_truncation_le`, and `norm_vBDF2Diff_sub_deriv_le` on any real seminormed space
  without `CompleteSpace`.
* **Grigorieff silver-ratio zero-stability threshold & supercritical blow-up**: strict monotonicity
  `strictMonoOn_vBDF2RatioFactor`, `vBDF2RatioFactor_lt_one_iff` ($\vartheta(\rho) < 1 \iff
  \rho < 1 + \sqrt{2}$), and unbounded homogeneous divergence for $\rho > 1 + \sqrt{2}$
  (`tendsto_atTop_of_vBDF2_homogeneous_gt_bound`,
  `tendsto_atTop_of_vBDF2_homogeneous_five_halves`).

## Main declarations

- `NumericalAnalysis.vBDF2Coeff0`, `NumericalAnalysis.vBDF2Coeff1`,
  `NumericalAnalysis.vBDF2Coeff2`, `NumericalAnalysis.vBDF2RatioFactor`,
  `NumericalAnalysis.vBDF2ZeroStabBound`, `NumericalAnalysis.vBDF2Extrap`,
  `NumericalAnalysis.vBDF2Diff`.
- `NumericalAnalysis.vBDF2Coeff_sum_eq_zero`, `NumericalAnalysis.vBDF2_linear_comb_eq_diff`,
  `NumericalAnalysis.vBDF2Coeff0_smul_diff_sub_ratio_eq`,
  `NumericalAnalysis.vBDF2Extrap_affine_exact`, `NumericalAnalysis.vBDF2Diff_quadratic_exact`,
  `NumericalAnalysis.vBDF2Diff_const`, `NumericalAnalysis.vBDF2Diff_add`,
  `NumericalAnalysis.vBDF2Diff_sub`, `NumericalAnalysis.vBDF2Diff_smul`,
  `NumericalAnalysis.vBDF2Diff_map_linearMap`.
- `NumericalAnalysis.norm_vBDF2Extrap_sub_le`,
  `NumericalAnalysis.norm_vBDF2Extrap_sub_le_of_rhoMin`,
  `NumericalAnalysis.norm_vBDF2Diff_zero_sub_derivWithin_le`,
  `NumericalAnalysis.norm_vBDF2_truncation_within_le`,
  `NumericalAnalysis.norm_vBDF2Diff_sub_derivWithin_le`,
  `NumericalAnalysis.norm_vBDF2_truncation_le`,
  `NumericalAnalysis.norm_vBDF2Diff_sub_deriv_le`.
- `NumericalAnalysis.strictMonoOn_vBDF2RatioFactor`,
  `NumericalAnalysis.vBDF2RatioFactor_eq_one_at_bound`,
  `NumericalAnalysis.vBDF2RatioFactor_lt_one_iff`,
  `NumericalAnalysis.tendsto_atTop_of_vBDF2_homogeneous_gt_bound`,
  `NumericalAnalysis.tendsto_atTop_of_vBDF2_homogeneous_five_halves`.

## References

* Suki Shergill, JF Williams, *Energy-rate equidistribution for adaptive SSAV--BDF2 integration
  of gradient flows*, arXiv:2610.30454 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### Variable-Step BDF2 Weights, Extrapolation, and Difference Operator -/

section Coefficients

/-- Leading variable-step $\mathrm{BDF}2$ weight $\alpha_0(\rho) = \frac{1 + 2\rho}{1 + \rho}$. -/
@[expose] noncomputable def vBDF2Coeff0 (ρ : ℝ) : ℝ :=
  (1 + 2 * ρ) / (1 + ρ)

/-- Middle variable-step $\mathrm{BDF}2$ weight $\alpha_1(\rho) = -(1 + \rho)$. -/
@[expose] def vBDF2Coeff1 (ρ : ℝ) : ℝ :=
  -(1 + ρ)

/-- Trailing variable-step $\mathrm{BDF}2$ weight $\alpha_2(\rho) = \frac{\rho^2}{1 + \rho}$. -/
@[expose] noncomputable def vBDF2Coeff2 (ρ : ℝ) : ℝ :=
  ρ ^ 2 / (1 + ρ)

/-- First-difference amplification factor $\vartheta(\rho) = \frac{\rho^2}{1 + 2\rho}$ governing
variable-step $\mathrm{BDF}2$ zero-stability. -/
@[expose] noncomputable def vBDF2RatioFactor (ρ : ℝ) : ℝ :=
  ρ ^ 2 / (1 + 2 * ρ)

/-- Grigorieff silver-ratio zero-stability threshold $\rho_{\mathrm{stab}} = 1 + \sqrt{2}$ for
variable-step $\mathrm{BDF}2$. -/
@[expose] noncomputable def vBDF2ZeroStabBound : ℝ :=
  1 + Real.sqrt 2

lemma vBDF2Coeff0_def (ρ : ℝ) : vBDF2Coeff0 ρ = (1 + 2 * ρ) / (1 + ρ) := rfl

lemma vBDF2Coeff1_def (ρ : ℝ) : vBDF2Coeff1 ρ = -(1 + ρ) := rfl

lemma vBDF2Coeff2_def (ρ : ℝ) : vBDF2Coeff2 ρ = ρ ^ 2 / (1 + ρ) := rfl

lemma vBDF2RatioFactor_def (ρ : ℝ) : vBDF2RatioFactor ρ = ρ ^ 2 / (1 + 2 * ρ) := rfl

lemma vBDF2ZeroStabBound_def : vBDF2ZeroStabBound = 1 + Real.sqrt 2 := rfl

@[simp, grind =] lemma vBDF2Coeff0_zero : vBDF2Coeff0 0 = 1 := by
  norm_num [vBDF2Coeff0]

@[simp, grind =] lemma vBDF2Coeff1_zero : vBDF2Coeff1 0 = -1 := by
  norm_num [vBDF2Coeff1]

@[simp, grind =] lemma vBDF2Coeff2_zero : vBDF2Coeff2 0 = 0 := by
  norm_num [vBDF2Coeff2]

@[simp, grind =] lemma vBDF2RatioFactor_zero : vBDF2RatioFactor 0 = 0 := by
  norm_num [vBDF2RatioFactor]

@[simp, grind =] lemma vBDF2Coeff0_one : vBDF2Coeff0 1 = 3 / 2 := by
  norm_num [vBDF2Coeff0]

@[simp, grind =] lemma vBDF2Coeff1_one : vBDF2Coeff1 1 = -2 := by
  norm_num [vBDF2Coeff1]

@[simp, grind =] lemma vBDF2Coeff2_one : vBDF2Coeff2 1 = 1 / 2 := by
  norm_num [vBDF2Coeff2]

@[simp, grind =] lemma vBDF2RatioFactor_one : vBDF2RatioFactor 1 = 1 / 3 := by
  norm_num [vBDF2RatioFactor]

/-- Lower bound $1 \le \alpha_0(\rho)$ for all $\rho \ge 0$. -/
theorem one_le_vBDF2Coeff0 {ρ : ℝ} (hρ : 0 ≤ ρ) : 1 ≤ vBDF2Coeff0 ρ := by
  rw [vBDF2Coeff0_def, le_div_iff₀ (by linarith)]
  linarith

/-- Strict positivity $0 < \alpha_0(\rho)$ for all $\rho \ge 0$. -/
theorem vBDF2Coeff0_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < vBDF2Coeff0 ρ :=
  zero_lt_one.trans_le (one_le_vBDF2Coeff0 hρ)

/-- Upper bound $\alpha_0(\rho) < 2$ for all $\rho \ge 0$. -/
theorem vBDF2Coeff0_lt_two {ρ : ℝ} (hρ : 0 ≤ ρ) : vBDF2Coeff0 ρ < 2 := by
  rw [vBDF2Coeff0_def, div_lt_iff₀ (by linarith)]
  linarith

/-- Non-negativity $0 \le \alpha_2(\rho)$ for all $\rho \ge 0$. -/
theorem vBDF2Coeff2_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ vBDF2Coeff2 ρ := by
  rw [vBDF2Coeff2_def]
  positivity

/-- Non-negativity $0 \le \vartheta(\rho)$ for all $\rho \ge 0$. -/
theorem vBDF2RatioFactor_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ vBDF2RatioFactor ρ := by
  rw [vBDF2RatioFactor_def]
  positivity

/-- Strict lower bound $2 < 1 + \sqrt{2}$ on `vBDF2ZeroStabBound`. -/
theorem two_lt_vBDF2ZeroStabBound : 2 < vBDF2ZeroStabBound := by
  rw [vBDF2ZeroStabBound_def]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-- Strict positivity of `vBDF2ZeroStabBound`. -/
theorem vBDF2ZeroStabBound_pos : 0 < vBDF2ZeroStabBound :=
  zero_lt_two.trans two_lt_vBDF2ZeroStabBound

/-- Zero-sum consistency identity $\alpha_0(\rho) + \alpha_1(\rho) + \alpha_2(\rho) = 0$ whenever
$1 + \rho \ne 0$. -/
theorem vBDF2Coeff_sum_eq_zero {ρ : ℝ} (hρ : 1 + ρ ≠ 0) :
    vBDF2Coeff0 ρ + vBDF2Coeff1 ρ + vBDF2Coeff2 ρ = 0 := by
  rw [vBDF2Coeff0_def, vBDF2Coeff1_def, vBDF2Coeff2_def]
  field_simp [hρ]
  ring

/-- Factorization $\alpha_0(\rho) \vartheta(\rho) = \alpha_2(\rho)$ whenever $1 + 2\rho \ne 0$. -/
theorem vBDF2Coeff0_mul_ratioFactor {ρ : ℝ} (hρ : 1 + 2 * ρ ≠ 0) :
    vBDF2Coeff0 ρ * vBDF2RatioFactor ρ = vBDF2Coeff2 ρ := by
  rw [vBDF2Coeff0_def, vBDF2RatioFactor_def, vBDF2Coeff2_def]
  by_cases h1 : 1 + ρ = 0
  · rw [h1, div_zero, zero_mul, div_zero]
  · field_simp [h1, hρ]

end Coefficients

section Operators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-level linear extrapolation $\mathcal{E}_\rho(u_{\mathrm{curr}}, u_{\mathrm{prev}}) =
(1 + \rho) u_{\mathrm{curr}} - \rho u_{\mathrm{prev}}$. -/
@[expose] def vBDF2Extrap (ρ : ℝ) (uCurr uPrev : E) : E :=
  (1 + ρ) • uCurr - ρ • uPrev

/-- Three-level variable-step $\mathrm{BDF}2$ backward difference operator
$\mathcal{D}_{\Delta t, \rho}(u_{\mathrm{next}}, u_{\mathrm{curr}}, u_{\mathrm{prev}}) =
\Delta t^{-1}(\alpha_0(\rho) u_{\mathrm{next}} + \alpha_1(\rho) u_{\mathrm{curr}} +
\alpha_2(\rho) u_{\mathrm{prev}})$. -/
@[expose] noncomputable def vBDF2Diff (dt ρ : ℝ) (uNext uCurr uPrev : E) : E :=
  dt⁻¹ • (vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev)

lemma vBDF2Extrap_def (ρ : ℝ) (uCurr uPrev : E) :
    vBDF2Extrap ρ uCurr uPrev = (1 + ρ) • uCurr - ρ • uPrev := rfl

lemma vBDF2Diff_def (dt ρ : ℝ) (uNext uCurr uPrev : E) :
    vBDF2Diff dt ρ uNext uCurr uPrev =
      dt⁻¹ • (vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) := rfl

@[simp, grind =] lemma vBDF2Extrap_zero (uCurr uPrev : E) :
    vBDF2Extrap 0 uCurr uPrev = uCurr := by
  simp [vBDF2Extrap]

@[simp, grind =] lemma vBDF2Extrap_self (ρ : ℝ) (u : E) :
    vBDF2Extrap ρ u u = u := by
  rw [vBDF2Extrap_def]
  module

@[simp, grind =] lemma vBDF2Diff_zero_ratio (dt : ℝ) (uNext uCurr uPrev : E) :
    vBDF2Diff dt 0 uNext uCurr uPrev = dt⁻¹ • (uNext - uCurr) := by
  rw [vBDF2Diff_def, vBDF2Coeff0_zero, vBDF2Coeff1_zero, vBDF2Coeff2_zero,
    one_smul, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg]

@[simp, grind =] lemma vBDF2Diff_zero_dt (ρ : ℝ) (uNext uCurr uPrev : E) :
    vBDF2Diff 0 ρ uNext uCurr uPrev = 0 := by
  simp [vBDF2Diff]

/-- Clearing the step-size denominator in `vBDF2Diff` when `dt ≠ 0`. -/
theorem smul_vBDF2Diff_of_ne_zero {dt : ℝ} (hdt : dt ≠ 0) (ρ : ℝ) (uNext uCurr uPrev : E) :
    dt • vBDF2Diff dt ρ uNext uCurr uPrev =
      vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev := by
  rw [vBDF2Diff_def, smul_smul, mul_inv_cancel₀ hdt, one_smul]

/-- Two-difference decomposition $\alpha_0 u_{\mathrm{next}} + \alpha_1 u_{\mathrm{curr}} +
\alpha_2 u_{\mathrm{prev}} = \alpha_0(u_{\mathrm{next}} - u_{\mathrm{curr}}) -
\alpha_2(u_{\mathrm{curr}} - u_{\mathrm{prev}})$ whenever $1 + \rho \ne 0$. -/
theorem vBDF2_linear_comb_eq_diff {ρ : ℝ} (hρ : 1 + ρ ≠ 0) (uNext uCurr uPrev : E) :
    vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev =
      vBDF2Coeff0 ρ • (uNext - uCurr) - vBDF2Coeff2 ρ • (uCurr - uPrev) := by
  have hc1 : vBDF2Coeff1 ρ = -vBDF2Coeff0 ρ - vBDF2Coeff2 ρ := by
    linarith [vBDF2Coeff_sum_eq_zero hρ]
  rw [hc1]
  module

/-- Normalized first-difference telescoping identity for $\rho \ge 0$:
$\alpha_0(\rho)\bigl((e_{\mathrm{next}} - e_{\mathrm{curr}}) - \vartheta(\rho)(e_{\mathrm{curr}} -
e_{\mathrm{prev}})\bigr) = \alpha_0(\rho) e_{\mathrm{next}} + \alpha_1(\rho) e_{\mathrm{curr}} +
\alpha_2(\rho) e_{\mathrm{prev}}$. -/
theorem vBDF2Coeff0_smul_diff_sub_ratio_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (eNext eCurr ePrev : E) :
    vBDF2Coeff0 ρ • ((eNext - eCurr) - vBDF2RatioFactor ρ • (eCurr - ePrev)) =
      vBDF2Coeff0 ρ • eNext + vBDF2Coeff1 ρ • eCurr + vBDF2Coeff2 ρ • ePrev := by
  rw [vBDF2_linear_comb_eq_diff (by linarith), smul_sub, smul_smul,
    vBDF2Coeff0_mul_ratioFactor (by linarith)]

/-- Exactness of `vBDF2Extrap` on affine functions $t \mapsto c_0 + t \cdot c_1$. -/
theorem vBDF2Extrap_affine_exact {tPrev tCurr tNext dtPrev dt ρ : ℝ}
    (hdtPrev : dtPrev ≠ 0) (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (hρ : ρ = dt / dtPrev) (c₀ c₁ : E) :
    vBDF2Extrap ρ (c₀ + tCurr • c₁) (c₀ + tPrev • c₁) = c₀ + tNext • c₁ := by
  have hdt_eq : ρ * dtPrev = dt := by rw [hρ, div_mul_cancel₀ _ hdtPrev]
  have htime : (1 + ρ) * tCurr - ρ * tPrev = tNext := by
    rw [htNext, htCurr, ← hdt_eq]
    ring
  rw [vBDF2Extrap_def]
  calc
    (1 + ρ) • (c₀ + tCurr • c₁) - ρ • (c₀ + tPrev • c₁)
      = ((1 + ρ) - ρ) • c₀ + ((1 + ρ) * tCurr - ρ * tPrev) • c₁ := by module
    _ = c₀ + tNext • c₁ := by rw [htime]; simp

/-- Exactness of `vBDF2Diff` on all quadratic polynomials $p(t) = c_0 + t c_1 + t^2 c_2$ in `E`:
$\mathcal{D}_{\Delta t, \rho}(p(t_{\mathrm{next}}), p(t_{\mathrm{curr}}), p(t_{\mathrm{prev}})) =
c_1 + (2 t_{\mathrm{next}}) c_2$. -/
theorem vBDF2Diff_quadratic_exact {tPrev tCurr tNext dtPrev dt ρ : ℝ}
    (hdtPrev : dtPrev ≠ 0) (hdt : dt ≠ 0) (h1ρ : 1 + ρ ≠ 0)
    (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (hρ : ρ = dt / dtPrev) (c₀ c₁ c₂ : E) :
    let p : ℝ → E := fun t ↦ c₀ + t • c₁ + (t ^ 2) • c₂
    vBDF2Diff dt ρ (p tNext) (p tCurr) (p tPrev) = c₁ + (2 * tNext) • c₂ := by
  intro p
  have hρ_ne : ρ ≠ 0 := hρ ▸ div_ne_zero hdt hdtPrev
  have hdtPrev_eq : dtPrev = dt / ρ := by
    rw [hρ, div_div_cancel₀ hdt]
  have htCurr_sub : tCurr = tNext - dt := by linarith
  have htPrev_sub : tPrev = tNext - dt - dt / ρ := by linarith
  have hm0 : vBDF2Coeff0 ρ + vBDF2Coeff1 ρ + vBDF2Coeff2 ρ = 0 := vBDF2Coeff_sum_eq_zero h1ρ
  have hm1 : dt⁻¹ * (vBDF2Coeff0 ρ * tNext + vBDF2Coeff1 ρ * tCurr + vBDF2Coeff2 ρ * tPrev) =
      1 := by
    rw [htCurr_sub, htPrev_sub, vBDF2Coeff0_def, vBDF2Coeff1_def, vBDF2Coeff2_def]
    field_simp [hdt, hρ_ne, h1ρ]
    ring
  have hm2 : dt⁻¹ * (vBDF2Coeff0 ρ * tNext ^ 2 + vBDF2Coeff1 ρ * tCurr ^ 2 +
      vBDF2Coeff2 ρ * tPrev ^ 2) = 2 * tNext := by
    rw [htCurr_sub, htPrev_sub, vBDF2Coeff0_def, vBDF2Coeff1_def, vBDF2Coeff2_def]
    field_simp [hdt, hρ_ne, h1ρ]
    ring
  dsimp only [p]
  rw [vBDF2Diff_def]
  calc
    dt⁻¹ • (vBDF2Coeff0 ρ • (c₀ + tNext • c₁ + (tNext ^ 2) • c₂) +
        vBDF2Coeff1 ρ • (c₀ + tCurr • c₁ + (tCurr ^ 2) • c₂) +
        vBDF2Coeff2 ρ • (c₀ + tPrev • c₁ + (tPrev ^ 2) • c₂))
      = (dt⁻¹ * (vBDF2Coeff0 ρ + vBDF2Coeff1 ρ + vBDF2Coeff2 ρ)) • c₀ +
          (dt⁻¹ * (vBDF2Coeff0 ρ * tNext + vBDF2Coeff1 ρ * tCurr + vBDF2Coeff2 ρ * tPrev)) • c₁ +
          (dt⁻¹ * (vBDF2Coeff0 ρ * tNext ^ 2 + vBDF2Coeff1 ρ * tCurr ^ 2 +
            vBDF2Coeff2 ρ * tPrev ^ 2)) • c₂ := by module
    _ = c₁ + (2 * tNext) • c₂ := by rw [hm0, hm1, hm2, mul_zero, zero_smul, zero_add, one_smul]

/-- Vanishing of `vBDF2Diff` on any constant state `(c, c, c)` for all `dt, ρ : ℝ`. -/
@[simp] theorem vBDF2Diff_const (dt ρ : ℝ) (c : E) :
    vBDF2Diff dt ρ c c c = 0 := by
  rw [vBDF2Diff_def]
  have hsum : vBDF2Coeff0 ρ + vBDF2Coeff1 ρ + vBDF2Coeff2 ρ = 0 := by
    by_cases hρ : 1 + ρ = 0
    · have hρ' : ρ = -1 := by linarith
      subst hρ'
      norm_num [vBDF2Coeff0, vBDF2Coeff1, vBDF2Coeff2]
    · exact vBDF2Coeff_sum_eq_zero hρ
  calc
    dt⁻¹ • (vBDF2Coeff0 ρ • c + vBDF2Coeff1 ρ • c + vBDF2Coeff2 ρ • c)
      = (dt⁻¹ * (vBDF2Coeff0 ρ + vBDF2Coeff1 ρ + vBDF2Coeff2 ρ)) • c := by module
    _ = 0 := by rw [hsum, mul_zero, zero_smul]

/-- Vanishing of `vBDF2Diff` on `(0, 0, 0)`. -/
theorem vBDF2Diff_zero (dt ρ : ℝ) : vBDF2Diff dt ρ (0 : E) 0 0 = 0 :=
  vBDF2Diff_const dt ρ 0

/-- Additivity of `vBDF2Diff` in the state triple. -/
theorem vBDF2Diff_add (dt ρ : ℝ) (u₀ u₁ u₂ v₀ v₁ v₂ : E) :
    vBDF2Diff dt ρ (u₀ + v₀) (u₁ + v₁) (u₂ + v₂) =
      vBDF2Diff dt ρ u₀ u₁ u₂ + vBDF2Diff dt ρ v₀ v₁ v₂ := by
  rw [vBDF2Diff_def, vBDF2Diff_def, vBDF2Diff_def]
  module

/-- Negation compatibility of `vBDF2Diff` in the state triple. -/
theorem vBDF2Diff_neg (dt ρ : ℝ) (u₀ u₁ u₂ : E) :
    vBDF2Diff dt ρ (-u₀) (-u₁) (-u₂) = -vBDF2Diff dt ρ u₀ u₁ u₂ := by
  rw [vBDF2Diff_def, vBDF2Diff_def]
  module

/-- Subtraction compatibility of `vBDF2Diff` in the state triple. -/
theorem vBDF2Diff_sub (dt ρ : ℝ) (u₀ u₁ u₂ v₀ v₁ v₂ : E) :
    vBDF2Diff dt ρ (u₀ - v₀) (u₁ - v₁) (u₂ - v₂) =
      vBDF2Diff dt ρ u₀ u₁ u₂ - vBDF2Diff dt ρ v₀ v₁ v₂ := by
  rw [vBDF2Diff_def, vBDF2Diff_def, vBDF2Diff_def]
  module

/-- Scalar homogeneity of `vBDF2Diff` in the state triple. -/
theorem vBDF2Diff_smul (dt ρ c : ℝ) (u₀ u₁ u₂ : E) :
    vBDF2Diff dt ρ (c • u₀) (c • u₁) (c • u₂) = c • vBDF2Diff dt ρ u₀ u₁ u₂ := by
  rw [vBDF2Diff_def, vBDF2Diff_def]
  module

/-- Commutation of `vBDF2Diff` with any $\mathbb{R}$-linear map $L : E \to_{\mathbb{R}} F$. -/
theorem vBDF2Diff_map_linearMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (dt ρ : ℝ) (u₀ u₁ u₂ : E) :
    vBDF2Diff dt ρ (L u₀) (L u₁) (L u₂) = L (vBDF2Diff dt ρ u₀ u₁ u₂) := by
  simp only [vBDF2Diff_def, map_smul, map_add]

end Operators

/-! ### Completeness-Free Taylor Truncation Estimates -/

section Truncation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_taylor_fwd_two_le {u u' u'' : ℝ → E} {t₀ t₁ dt M₂ : ℝ}
    (hdt : 0 ≤ dt) (ht₁ : t₁ = t₀ + dt)
    (hu : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt u' (u'' s) s)
    (hM₂ : ∀ s ∈ Set.Icc t₀ t₁, ‖u'' s‖ ≤ M₂) :
    ‖u t₁ - u t₀ - dt • u' t₀‖ ≤ (1 / 2) * M₂ * dt ^ 2 := by
  let φ : ℝ → E := fun s ↦ u (t₀ + s) - u t₀ - s • u' t₀
  let B : ℝ → ℝ := fun s ↦ (1 / 2) * M₂ * s ^ 2
  have hφ_deriv : ∀ s ∈ Set.Icc 0 dt, HasDerivAt φ (u' (t₀ + s) - u' t₀) s := fun s hs ↦ by
    have hmem : t₀ + s ∈ Set.Icc t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hlin : HasDerivAt (fun τ : ℝ ↦ t₀ + τ) 1 s :=
      ((hasDerivAt_const s t₀).add (hasDerivAt_id s)).congr_deriv (zero_add 1)
    have hd1 : HasDerivAt (fun τ ↦ u (t₀ + τ)) (u' (t₀ + s)) s :=
      ((hu (t₀ + s) hmem).scomp s hlin).congr_deriv (one_smul ℝ _)
    have hd2 : HasDerivAt (fun τ : ℝ ↦ τ • u' t₀) (u' t₀) s :=
      ((hasDerivAt_id s).smul_const (u' t₀)).congr_deriv (one_smul ℝ _)
    exact (hd1.sub_const (u t₀)).sub hd2
  have hφ'_bd : ∀ s ∈ Set.Ico 0 dt, ‖u' (t₀ + s) - u' t₀‖ ≤ M₂ * s := fun s hs ↦ by
    have hsub : ∀ τ ∈ Set.Icc t₀ (t₀ + s),
        HasDerivWithinAt u' (u'' τ) (Set.Icc t₀ (t₀ + s)) τ := fun τ hτ ↦
      (hu' τ ⟨hτ.1, by linarith [hτ.2, hs.2.le]⟩).hasDerivWithinAt
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hsub
      (fun τ hτ ↦ hM₂ τ ⟨hτ.1, by linarith [hτ.2.le, hs.2.le]⟩)
      (t₀ + s) ⟨by linarith [hs.1], le_rfl⟩
    exact hmvt.trans_eq (by ring)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (M₂ * s) s := fun s ↦
    ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * M₂)).congr_deriv (by ring)
  have hbd := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := φ) (f' := fun s ↦ u' (t₀ + s) - u' t₀) (B := B) (B' := fun s ↦ M₂ * s)
    (a := 0) (b := dt)
    (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [φ, B]) hB_deriv hφ'_bd ⟨hdt, le_rfl⟩
  simpa [φ, B, ← ht₁] using hbd

private lemma norm_taylor_bwd_two_within_le {u u' u'' : ℝ → E} {t₀ t₁ dt M₂ : ℝ}
    (hdt : 0 ≤ dt) (ht₁ : t₁ = t₀ + dt)
    (hu : ∀ s ∈ Set.Icc t₀ t₁, HasDerivWithinAt u (u' s) (Set.Icc t₀ t₁) s)
    (hu' : ∀ s ∈ Set.Icc t₀ t₁, HasDerivWithinAt u' (u'' s) (Set.Icc t₀ t₁) s)
    (hM₂ : ∀ s ∈ Set.Icc t₀ t₁, ‖u'' s‖ ≤ M₂) :
    ‖u t₀ - u t₁ + dt • u' t₁‖ ≤ (1 / 2) * M₂ * dt ^ 2 := by
  let φ : ℝ → E := fun s ↦ u (t₁ - s) - u t₁ + s • u' t₁
  let B : ℝ → ℝ := fun s ↦ (1 / 2) * M₂ * s ^ 2
  have hφ_deriv : ∀ s ∈ Set.Icc 0 dt,
      HasDerivWithinAt φ (-u' (t₁ - s) + u' t₁) (Set.Icc 0 dt) s := fun s hs ↦ by
    have hmem : t₁ - s ∈ Set.Icc t₀ t₁ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hlin : HasDerivWithinAt (fun τ : ℝ ↦ t₁ - τ) (-1) (Set.Icc 0 dt) s :=
      ((hasDerivWithinAt_const s _ t₁).sub (hasDerivWithinAt_id s _)).congr_deriv (by ring)
    have hmaps : Set.MapsTo (fun τ : ℝ ↦ t₁ - τ) (Set.Icc 0 dt) (Set.Icc t₀ t₁) := fun τ hτ ↦
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hd1 : HasDerivWithinAt (fun τ ↦ u (t₁ - τ)) (-u' (t₁ - s)) (Set.Icc 0 dt) s :=
      ((hu (t₁ - s) hmem).scomp s hlin hmaps).congr_deriv (by simp)
    have hd2 : HasDerivWithinAt (fun τ : ℝ ↦ τ • u' t₁) (u' t₁) (Set.Icc 0 dt) s :=
      ((hasDerivWithinAt_id s _).smul_const (u' t₁)).congr_deriv (one_smul ℝ _)
    exact (hd1.sub_const (u t₁)).add hd2
  have hφ'_bd : ∀ s ∈ Set.Ico 0 dt, ‖-u' (t₁ - s) + u' t₁‖ ≤ M₂ * s := fun s hs ↦ by
    have hsub : ∀ τ ∈ Set.Icc (t₁ - s) t₁,
        HasDerivWithinAt u' (u'' τ) (Set.Icc (t₁ - s) t₁) τ := fun τ hτ ↦
      (hu' τ ⟨by linarith [hτ.1, hs.2.le], hτ.2⟩).mono
        (Set.Icc_subset_Icc_left (by linarith [hs.2.le]))
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hsub
      (fun τ hτ ↦ hM₂ τ ⟨by linarith [hτ.1, hs.2.le], hτ.2.le⟩)
      t₁ ⟨by linarith [hs.1], le_rfl⟩
    rw [show -u' (t₁ - s) + u' t₁ = u' t₁ - u' (t₁ - s) by abel]
    exact hmvt.trans_eq (by ring)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (M₂ * s) s := fun s ↦
    ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * M₂)).congr_deriv (by ring)
  have hbd := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := φ) (f' := fun s ↦ -u' (t₁ - s) + u' t₁) (B := B) (B' := fun s ↦ M₂ * s)
    (a := 0) (b := dt)
    (fun s hs ↦ (hφ_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hφ_deriv s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (isOpen_Iio.mem_nhds hs.2))
        fun x hx ↦ ⟨hs.1.trans hx.1, hx.2.le⟩))
    (by simp [φ, B]) hB_deriv hφ'_bd ⟨hdt, le_rfl⟩
  have hdt_sub : t₁ - dt = t₀ := by linarith
  simpa [φ, B, hdt_sub] using hbd

/-- Completeness-free backward-Euler ($\mathrm{BDF}1$, $\rho = 0$) truncation bound on $[t_0, t_1]$
using one-sided interval derivatives `HasDerivWithinAt`:
`‖vBDF2Diff dt 0 (u t₁) (u t₀) (u t₀) - u' t₁‖ ≤ (1 / 2) * dt * M₂`. -/
theorem norm_vBDF2Diff_zero_sub_derivWithin_le
    {u u' u'' : ℝ → E} {t₀ t₁ dt M₂ : ℝ}
    (hdt : 0 < dt) (ht₁ : t₁ = t₀ + dt)
    (hu : ∀ s ∈ Set.Icc t₀ t₁, HasDerivWithinAt u (u' s) (Set.Icc t₀ t₁) s)
    (hu' : ∀ s ∈ Set.Icc t₀ t₁, HasDerivWithinAt u' (u'' s) (Set.Icc t₀ t₁) s)
    (hM₂ : ∀ s ∈ Set.Icc t₀ t₁, ‖u'' s‖ ≤ M₂) :
    ‖vBDF2Diff dt 0 (u t₁) (u t₀) (u t₀) - u' t₁‖ ≤ (1 / 2) * dt * M₂ := by
  have hbwd := norm_taylor_bwd_two_within_le hdt.le ht₁ hu hu' hM₂
  have hfac : vBDF2Diff dt 0 (u t₁) (u t₀) (u t₀) - u' t₁ =
      -(dt⁻¹ • (u t₀ - u t₁ + dt • u' t₁)) := by
    rw [vBDF2Diff_zero_ratio]
    have hdt_ne : dt ≠ 0 := hdt.ne'
    calc
      dt⁻¹ • (u t₁ - u t₀) - u' t₁
        = dt⁻¹ • (u t₁ - u t₀) - (dt⁻¹ * dt) • u' t₁ := by rw [inv_mul_cancel₀ hdt_ne, one_smul]
      _ = -(dt⁻¹ • (u t₀ - u t₁ + dt • u' t₁)) := by module
  rw [hfac, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdt)]
  calc
    dt⁻¹ * ‖u t₀ - u t₁ + dt • u' t₁‖ ≤ dt⁻¹ * ((1 / 2) * M₂ * dt ^ 2) :=
      mul_le_mul_of_nonneg_left hbwd (inv_nonneg.mpr hdt.le)
    _ = (1 / 2) * dt * M₂ := by field_simp [hdt.ne']

/-- Sharp second-order extrapolation error bound: for any $C^2$ curve $u$ on
$[t_{\mathrm{prev}}, t_{\mathrm{next}}]$ with $\|u''(s)\| \le M_2$,
`‖vBDF2Extrap ρ (u tCurr) (u tPrev) - u tNext‖ ≤ ((1 + ρ⁻¹) / 2) * M₂ * dt ^ 2`. -/
theorem norm_vBDF2Extrap_sub_le
    {u u' u'' : ℝ → E} {tPrev tCurr tNext dtPrev dt ρ M₂ : ℝ}
    (hdtPrev : 0 < dtPrev) (hdt : 0 < dt)
    (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (hρ : ρ = dt / dtPrev)
    (hu : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u' (u'' s) s)
    (hM₂ : ∀ s ∈ Set.Icc tPrev tNext, ‖u'' s‖ ≤ M₂) :
    ‖vBDF2Extrap ρ (u tCurr) (u tPrev) - u tNext‖ ≤ ((1 + ρ⁻¹) / 2) * M₂ * dt ^ 2 := by
  have hρ_pos : 0 < ρ := by rw [hρ]; exact div_pos hdt hdtPrev
  have hρ_dt : ρ * dtPrev = dt := by rw [hρ, div_mul_cancel₀ _ hdtPrev.ne']
  have hdtPrev_eq : dtPrev = ρ⁻¹ * dt := by
    rw [hρ]; field_simp [hdtPrev.ne', hdt.ne']
  have hfwd : ‖u tNext - u tCurr - dt • u' tCurr‖ ≤ (1 / 2) * M₂ * dt ^ 2 :=
    norm_taylor_fwd_two_le hdt.le htNext
      (fun s hs ↦ hu s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hu' s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hM₂ s ⟨by linarith [hs.1], hs.2⟩)
  have hbwd : ‖u tPrev - u tCurr + dtPrev • u' tCurr‖ ≤ (1 / 2) * M₂ * dtPrev ^ 2 :=
    norm_taylor_bwd_two_within_le hdtPrev.le htCurr
      (fun s hs ↦ (hu s ⟨hs.1, by linarith [hs.2]⟩).hasDerivWithinAt)
      (fun s hs ↦ (hu' s ⟨hs.1, by linarith [hs.2]⟩).hasDerivWithinAt)
      (fun s hs ↦ hM₂ s ⟨hs.1, by linarith [hs.2]⟩)
  have hident :
      vBDF2Extrap ρ (u tCurr) (u tPrev) - u tNext =
        -(ρ • (u tPrev - u tCurr + dtPrev • u' tCurr)) -
          (u tNext - u tCurr - dt • u' tCurr) := by
    rw [vBDF2Extrap_def]
    calc
      (1 + ρ) • u tCurr - ρ • u tPrev - u tNext
        = -(ρ • (u tPrev - u tCurr)) - (u tNext - u tCurr) -
            (ρ * dtPrev - dt) • u' tCurr := by
          rw [hρ_dt, sub_self, zero_smul, sub_zero]
          module
      _ = -(ρ • (u tPrev - u tCurr + dtPrev • u' tCurr)) -
            (u tNext - u tCurr - dt • u' tCurr) := by module
  rw [hident]
  calc
    ‖-(ρ • (u tPrev - u tCurr + dtPrev • u' tCurr)) -
        (u tNext - u tCurr - dt • u' tCurr)‖
      ≤ ‖-(ρ • (u tPrev - u tCurr + dtPrev • u' tCurr))‖ +
          ‖u tNext - u tCurr - dt • u' tCurr‖ := norm_sub_le _ _
    _ = ρ * ‖u tPrev - u tCurr + dtPrev • u' tCurr‖ +
          ‖u tNext - u tCurr - dt • u' tCurr‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
    _ ≤ ρ * ((1 / 2) * M₂ * dtPrev ^ 2) + (1 / 2) * M₂ * dt ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hbwd hρ_pos.le) hfwd
    _ = ((1 + ρ⁻¹) / 2) * M₂ * dt ^ 2 := by
        rw [hdtPrev_eq]
        field_simp [hρ_pos.ne']
        ring

/-- Uniform-in-ratio second-order extrapolation error bound when $0 < \rho_{\min} \le \rho$. -/
theorem norm_vBDF2Extrap_sub_le_of_rhoMin
    {u u' u'' : ℝ → E} {tPrev tCurr tNext dtPrev dt ρ ρMin M₂ : ℝ}
    (hdtPrev : 0 < dtPrev) (hdt : 0 < dt)
    (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (hρ : ρ = dt / dtPrev) (hρMin_pos : 0 < ρMin) (hρMin : ρMin ≤ ρ)
    (hu : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u' (u'' s) s)
    (hM₂ : ∀ s ∈ Set.Icc tPrev tNext, ‖u'' s‖ ≤ M₂) :
    ‖vBDF2Extrap ρ (u tCurr) (u tPrev) - u tNext‖ ≤ ((1 + ρMin⁻¹) / 2) * M₂ * dt ^ 2 := by
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ tNext ⟨by linarith, le_rfl⟩)
  have hinv : ρ⁻¹ ≤ ρMin⁻¹ := inv_anti₀ hρMin_pos hρMin
  exact (norm_vBDF2Extrap_sub_le hdtPrev hdt htCurr htNext hρ hu hu' hM₂).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hM₂_nn) (sq_nonneg dt))

private lemma hasDerivWithinAt_quad_peano {u u' u'' u''' : ℝ → E} {S : Set ℝ} {c₂ c₁ c₀ s : ℝ}
    (hu : HasDerivWithinAt u (u' s) S s) (hu' : HasDerivWithinAt u' (u'' s) S s)
    (hu'' : HasDerivWithinAt u'' (u''' s) S s) :
    let K : ℝ → ℝ := fun ξ ↦ c₂ * ξ ^ 2 + c₁ * ξ + c₀
    let K' : ℝ → ℝ := fun ξ ↦ 2 * c₂ * ξ + c₁
    let K'' : ℝ := 2 * c₂
    HasDerivWithinAt (fun ξ ↦ K ξ • u'' ξ - K' ξ • u' ξ + K'' • u ξ)
      ((K s) • u''' s) S s := by
  intro K K' K''
  have hK : HasDerivWithinAt K (K' s) S s := by
    have h1 : HasDerivWithinAt (fun ξ : ℝ ↦ c₂ * ξ ^ 2) (2 * c₂ * s) S s :=
      ((hasDerivWithinAt_pow 2 s).const_mul c₂).congr_deriv (by ring)
    have h2 : HasDerivWithinAt (fun ξ : ℝ ↦ c₁ * ξ) c₁ S s :=
      ((hasDerivWithinAt_id s S).const_mul c₁).congr_deriv (mul_one c₁)
    exact (h1.add h2).add_const c₀
  have hK' : HasDerivWithinAt K' K'' S s :=
    (((hasDerivWithinAt_id s S).const_mul (2 * c₂)).congr_deriv (mul_one _)).add_const c₁
  have ht1 : HasDerivWithinAt (fun ξ ↦ K ξ • u'' ξ) (K s • u''' s + K' s • u'' s) S s :=
    hK.smul hu''
  have ht2 : HasDerivWithinAt (fun ξ ↦ K' ξ • u' ξ) (K' s • u'' s + K'' • u' s) S s :=
    hK'.smul hu'
  have ht3 : HasDerivWithinAt (fun ξ ↦ K'' • u ξ) (K'' • u' s) S s :=
    hu.const_smul K''
  refine ((ht1.sub ht2).add ht3).congr_deriv ?_
  module

/-- **Sharp Completeness-Free $\mathrm{vBDF}2$ Local Truncation Bound (One-Sided Interval
Derivatives)**: for any curve $u$ on $[t_{\mathrm{prev}}, t_{\mathrm{next}}]$ with
one-sided interval derivatives `u'`, `u''`, `u'''` and $\|u'''(s)\| \le M_3$,
`‖(vBDF2Coeff0 ρ • u tNext + vBDF2Coeff1 ρ • u tCurr + vBDF2Coeff2 ρ • u tPrev) - dt • u' tNext‖ ≤
((1 + ρ⁻¹) / 6) * M₃ * dt ^ 3`. -/
theorem norm_vBDF2_truncation_within_le
    {u u' u'' u''' : ℝ → E} {tPrev tCurr tNext dtPrev dt ρ M₃ : ℝ}
    (hdtPrev : 0 < dtPrev) (hdt : 0 < dt)
    (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (hρ : ρ = dt / dtPrev)
    (hu : ∀ s ∈ Set.Icc tPrev tNext, HasDerivWithinAt u (u' s) (Set.Icc tPrev tNext) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivWithinAt u' (u'' s) (Set.Icc tPrev tNext) s)
    (hu'' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivWithinAt u'' (u''' s) (Set.Icc tPrev tNext) s)
    (hM₃ : ∀ s ∈ Set.Icc tPrev tNext, ‖u''' s‖ ≤ M₃) :
    ‖(vBDF2Coeff0 ρ • u tNext + vBDF2Coeff1 ρ • u tCurr + vBDF2Coeff2 ρ • u tPrev) -
        dt • u' tNext‖ ≤ ((1 + ρ⁻¹) / 6) * M₃ * dt ^ 3 := by
  have hρ_pos : 0 < ρ := by rw [hρ]; exact div_pos hdt hdtPrev
  let α₀ := vBDF2Coeff0 ρ
  let α₁ := vBDF2Coeff1 ρ
  let α₂ := vBDF2Coeff2 ρ
  have hα₀_lt2 : α₀ < 2 := vBDF2Coeff0_lt_two hρ_pos.le
  have hα₂_nn : 0 ≤ α₂ := vBDF2Coeff2_nonneg hρ_pos.le
  -- Subinterval 1: [tPrev, tCurr] with K₁(ξ) = -(α₂ / 2) * (ξ - tPrev)^2
  let a₂ := -(α₂ / 2)
  let a₁ := α₂ * tPrev
  let a₀ := -(α₂ / 2) * tPrev ^ 2
  let K₁ : ℝ → ℝ := fun ξ ↦ a₂ * ξ ^ 2 + a₁ * ξ + a₀
  let K₁' : ℝ → ℝ := fun ξ ↦ 2 * a₂ * ξ + a₁
  let F₁ : ℝ → E := fun ξ ↦ K₁ ξ • u'' ξ - K₁' ξ • u' ξ + (2 * a₂) • u ξ
  let B₁ : ℝ → ℝ := fun ξ ↦ (1 / 6) * α₂ * M₃ * (ξ - tPrev) ^ 3
  have hK₁_eq : ∀ ξ : ℝ, K₁ ξ = -(α₂ / 2) * (ξ - tPrev) ^ 2 := fun ξ ↦ by
    dsimp only [K₁, a₂, a₁, a₀]; ring
  have hK₁'_eq : ∀ ξ : ℝ, K₁' ξ = -α₂ * (ξ - tPrev) := fun ξ ↦ by
    dsimp only [K₁', a₂, a₁]; ring
  have hF₁_deriv : ∀ ξ ∈ Set.Icc tPrev tCurr,
      HasDerivWithinAt F₁ (K₁ ξ • u''' ξ) (Set.Icc tPrev tCurr) ξ := fun ξ hξ ↦
    (hasDerivWithinAt_quad_peano (hu ξ ⟨hξ.1, by linarith [hξ.2]⟩)
      (hu' ξ ⟨hξ.1, by linarith [hξ.2]⟩) (hu'' ξ ⟨hξ.1, by linarith [hξ.2]⟩)).mono
      (Set.Icc_subset_Icc_right (by linarith))
  have hB₁_deriv : ∀ ξ : ℝ, HasDerivAt B₁ ((α₂ / 2) * M₃ * (ξ - tPrev) ^ 2) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ - tPrev) 1 ξ :=
      (hasDerivAt_id ξ).sub_const tPrev
    exact ((hlin.pow 3).const_mul ((1 / 6) * α₂ * M₃)).congr_deriv (by ring)
  have hF₁_bd : ∀ ξ ∈ Set.Ico tPrev tCurr, ‖K₁ ξ • u''' ξ‖ ≤ (α₂ / 2) * M₃ * (ξ - tPrev) ^ 2 :=
    fun ξ hξ ↦ by
      rw [norm_smul, Real.norm_eq_abs, hK₁_eq ξ, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ α₂ / 2), abs_of_nonneg (sq_nonneg _)]
      calc
        (α₂ / 2) * (ξ - tPrev) ^ 2 * ‖u''' ξ‖
          ≤ (α₂ / 2) * (ξ - tPrev) ^ 2 * M₃ :=
            mul_le_mul_of_nonneg_left (hM₃ ξ ⟨hξ.1, by linarith [hξ.2.le]⟩) (by positivity)
        _ = (α₂ / 2) * M₃ * (ξ - tPrev) ^ 2 := by ring
  have hI₁ : ‖F₁ tCurr - F₁ tPrev‖ ≤ (1 / 6) * α₂ * M₃ * dtPrev ^ 3 := by
    let G₁ : ℝ → E := fun ξ ↦ F₁ ξ - F₁ tPrev
    have hbd := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := G₁) (f' := fun ξ ↦ K₁ ξ • u''' ξ) (B := B₁)
      (B' := fun ξ ↦ (α₂ / 2) * M₃ * (ξ - tPrev) ^ 2) (a := tPrev) (b := tCurr)
      (fun ξ hξ ↦ ((hF₁_deriv ξ hξ).sub_const (F₁ tPrev)).continuousWithinAt)
      (fun ξ hξ ↦ ((hF₁_deriv ξ (Set.Ico_subset_Icc_self hξ)).sub_const
        (F₁ tPrev)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici ξ) (isOpen_Iio.mem_nhds hξ.2))
          fun x hx ↦ ⟨hξ.1.trans hx.1, hx.2.le⟩))
      (by simp [G₁, B₁]) hB₁_deriv hF₁_bd ⟨by linarith, le_rfl⟩
    have hsub_dt : tCurr - tPrev = dtPrev := by linarith
    simpa [G₁, B₁, hsub_dt] using hbd
  -- Subinterval 2: [tCurr, tNext] with K₂(ξ) = (α₀ / 2) * (tNext - ξ)^2 - dt * (tNext - ξ)
  let b₂ := α₀ / 2
  let b₁ := dt - α₀ * tNext
  let b₀ := (α₀ / 2) * tNext ^ 2 - dt * tNext
  let K₂ : ℝ → ℝ := fun ξ ↦ b₂ * ξ ^ 2 + b₁ * ξ + b₀
  let K₂' : ℝ → ℝ := fun ξ ↦ 2 * b₂ * ξ + b₁
  let F₂ : ℝ → E := fun ξ ↦ K₂ ξ • u'' ξ - K₂' ξ • u' ξ + (2 * b₂) • u ξ
  let B₂ : ℝ → ℝ := fun ξ ↦
    M₃ * ((1 / 6) * α₀ * (tNext - ξ) ^ 3 - (1 / 2) * dt * (tNext - ξ) ^ 2 +
      ((1 / 2) - (1 / 6) * α₀) * dt ^ 3)
  have hK₂_eq : ∀ ξ : ℝ, K₂ ξ = (α₀ / 2) * (tNext - ξ) ^ 2 - dt * (tNext - ξ) := fun ξ ↦ by
    dsimp only [K₂, b₂, b₁, b₀]; ring
  have hK₂'_eq : ∀ ξ : ℝ, K₂' ξ = dt - α₀ * (tNext - ξ) := fun ξ ↦ by
    dsimp only [K₂', b₂, b₁]; ring
  have hF₂_deriv : ∀ ξ ∈ Set.Icc tCurr tNext,
      HasDerivWithinAt F₂ (K₂ ξ • u''' ξ) (Set.Icc tCurr tNext) ξ := fun ξ hξ ↦
    (hasDerivWithinAt_quad_peano (hu ξ ⟨by linarith [hξ.1], hξ.2⟩)
      (hu' ξ ⟨by linarith [hξ.1], hξ.2⟩) (hu'' ξ ⟨by linarith [hξ.1], hξ.2⟩)).mono
      (Set.Icc_subset_Icc_left (by linarith))
  have hB₂_deriv : ∀ ξ : ℝ,
      HasDerivAt B₂ (M₃ * (dt * (tNext - ξ) - (α₀ / 2) * (tNext - ξ) ^ 2)) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ tNext - τ) (-1) ξ :=
      ((hasDerivAt_const ξ tNext).sub (hasDerivAt_id ξ)).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun τ : ℝ ↦ (tNext - τ) ^ 3) (-3 * (tNext - ξ) ^ 2) ξ :=
      (hlin.pow 3).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun τ : ℝ ↦ (tNext - τ) ^ 2) (-2 * (tNext - ξ)) ξ :=
      (hlin.pow 2).congr_deriv (by ring)
    have hcomb := ((hp3.const_mul ((1 / 6) * α₀)).sub
      (hp2.const_mul ((1 / 2) * dt))).add_const (((1 / 2) - (1 / 6) * α₀) * dt ^ 3)
    exact (hcomb.const_mul M₃).congr_deriv (by ring)
  have hF₂_bd : ∀ ξ ∈ Set.Ico tCurr tNext,
      ‖K₂ ξ • u''' ξ‖ ≤ M₃ * (dt * (tNext - ξ) - (α₀ / 2) * (tNext - ξ) ^ 2) := fun ξ hξ ↦ by
    have hrem_nn : 0 ≤ tNext - ξ := by linarith [hξ.2.le]
    have hrem_le : tNext - ξ ≤ dt := by linarith [hξ.1]
    have hK₂_nonpos : K₂ ξ ≤ 0 := by
      rw [hK₂_eq ξ]
      have h1 : (α₀ / 2) * (tNext - ξ) ≤ dt := by nlinarith [hα₀_lt2]
      nlinarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hK₂_nonpos]
    calc
      (-K₂ ξ) * ‖u''' ξ‖ ≤ (-K₂ ξ) * M₃ :=
        mul_le_mul_of_nonneg_left (hM₃ ξ ⟨by linarith [hξ.1], hξ.2.le⟩) (by linarith)
      _ = M₃ * (dt * (tNext - ξ) - (α₀ / 2) * (tNext - ξ) ^ 2) := by rw [hK₂_eq ξ]; ring
  have hI₂ : ‖F₂ tNext - F₂ tCurr‖ ≤ ((1 / 2) - (1 / 6) * α₀) * M₃ * dt ^ 3 := by
    let G₂ : ℝ → E := fun ξ ↦ F₂ ξ - F₂ tCurr
    have hB₂_tCurr : B₂ tCurr = 0 := by
      dsimp only [B₂]
      rw [show tNext - tCurr = dt by linarith]
      ring
    have hbd := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := G₂) (f' := fun ξ ↦ K₂ ξ • u''' ξ) (B := B₂)
      (B' := fun ξ ↦ M₃ * (dt * (tNext - ξ) - (α₀ / 2) * (tNext - ξ) ^ 2))
      (a := tCurr) (b := tNext)
      (fun ξ hξ ↦ ((hF₂_deriv ξ hξ).sub_const (F₂ tCurr)).continuousWithinAt)
      (fun ξ hξ ↦ ((hF₂_deriv ξ (Set.Ico_subset_Icc_self hξ)).sub_const
        (F₂ tCurr)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici ξ) (isOpen_Iio.mem_nhds hξ.2))
          fun x hx ↦ ⟨hξ.1.trans hx.1, hx.2.le⟩))
      (by simp [G₂, hB₂_tCurr]) hB₂_deriv hF₂_bd ⟨by linarith, le_rfl⟩
    have hB₂_tNext : B₂ tNext = ((1 / 2) - (1 / 6) * α₀) * M₃ * dt ^ 3 := by
      dsimp only [B₂]; ring
    simpa [G₂, hB₂_tNext] using hbd
  -- Junction telescoping: (F₁ tCurr - F₁ tPrev) + (F₂ tNext - F₂ tCurr) = τ
  have hdt_rel : dt = ρ * dtPrev := by rw [hρ, div_mul_cancel₀ _ hdtPrev.ne']
  have hK_junc : K₂ tCurr = K₁ tCurr := by
    rw [hK₂_eq tCurr, hK₁_eq tCurr, show tNext - tCurr = dt by linarith,
      show tCurr - tPrev = dtPrev by linarith, hdt_rel]
    dsimp only [α₀, α₂]
    rw [vBDF2Coeff0_def, vBDF2Coeff2_def]
    field_simp [(by linarith : 1 + ρ ≠ 0)]
    ring
  have hK'_junc : K₂' tCurr = K₁' tCurr := by
    rw [hK₂'_eq tCurr, hK₁'_eq tCurr, show tNext - tCurr = dt by linarith,
      show tCurr - tPrev = dtPrev by linarith, hdt_rel]
    dsimp only [α₀, α₂]
    rw [vBDF2Coeff0_def, vBDF2Coeff2_def]
    field_simp [(by linarith : 1 + ρ ≠ 0)]
    ring
  have htel :
      (F₁ tCurr - F₁ tPrev) + (F₂ tNext - F₂ tCurr) =
        (α₀ • u tNext + α₁ • u tCurr + α₂ • u tPrev) - dt • u' tNext := by
    dsimp only [F₁, F₂]
    have hK₁_0 : K₁ tPrev = 0 := by rw [hK₁_eq tPrev]; ring
    have hK₁'_0 : K₁' tPrev = 0 := by rw [hK₁'_eq tPrev]; ring
    have hK₂_1 : K₂ tNext = 0 := by rw [hK₂_eq tNext]; ring
    have hK₂'_1 : K₂' tNext = dt := by rw [hK₂'_eq tNext]; ring
    have h2a₂ : 2 * a₂ = -α₂ := by dsimp only [a₂]; ring
    have h2b₂ : 2 * b₂ = α₀ := by dsimp only [b₂]; ring
    have hsum : α₁ = -α₂ - α₀ := by
      dsimp only [α₀, α₁, α₂]
      linarith [vBDF2Coeff_sum_eq_zero (show 1 + ρ ≠ 0 by linarith)]
    rw [hK_junc, hK'_junc, hK₁_0, hK₁'_0, hK₂_1, hK₂'_1, h2a₂, h2b₂, hsum]
    module
  have hdtPrev_pow : dtPrev ^ 3 = (dt / ρ) ^ 3 := by
    rw [hdt_rel, mul_div_cancel_left₀ _ hρ_pos.ne']
  have hcoeff_sum : (1 / 6) * α₂ * (dt / ρ) ^ 3 + ((1 / 2) - (1 / 6) * α₀) * dt ^ 3 =
      ((1 + ρ⁻¹) / 6) * dt ^ 3 := by
    dsimp only [α₀, α₂]
    rw [vBDF2Coeff0_def, vBDF2Coeff2_def]
    field_simp [hρ_pos.ne', (show 1 + ρ ≠ 0 by linarith)]
    ring
  rw [← htel]
  calc
    ‖(F₁ tCurr - F₁ tPrev) + (F₂ tNext - F₂ tCurr)‖
      ≤ ‖F₁ tCurr - F₁ tPrev‖ + ‖F₂ tNext - F₂ tCurr‖ := norm_add_le _ _
    _ ≤ (1 / 6) * α₂ * M₃ * dtPrev ^ 3 + ((1 / 2) - (1 / 6) * α₀) * M₃ * dt ^ 3 :=
        add_le_add hI₁ hI₂
    _ = M₃ * ((1 / 6) * α₂ * (dt / ρ) ^ 3 + ((1 / 2) - (1 / 6) * α₀) * dt ^ 3) := by
        rw [hdtPrev_pow]; ring
    _ = ((1 + ρ⁻¹) / 6) * M₃ * dt ^ 3 := by rw [hcoeff_sum]; ring

/-- Divided-difference form of `norm_vBDF2_truncation_within_le`:
`‖vBDF2Diff dt ρ (u tNext) (u tCurr) (u tPrev) - u' tNext‖ ≤ ((1 + ρ⁻¹) / 6) * M₃ * dt ^ 2`. -/
theorem norm_vBDF2Diff_sub_derivWithin_le
    {u u' u'' u''' : ℝ → E} {tPrev tCurr tNext dtPrev dt ρ M₃ : ℝ}
    (hdtPrev : 0 < dtPrev) (hdt : 0 < dt)
    (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (hρ : ρ = dt / dtPrev)
    (hu : ∀ s ∈ Set.Icc tPrev tNext, HasDerivWithinAt u (u' s) (Set.Icc tPrev tNext) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivWithinAt u' (u'' s) (Set.Icc tPrev tNext) s)
    (hu'' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivWithinAt u'' (u''' s) (Set.Icc tPrev tNext) s)
    (hM₃ : ∀ s ∈ Set.Icc tPrev tNext, ‖u''' s‖ ≤ M₃) :
    ‖vBDF2Diff dt ρ (u tNext) (u tCurr) (u tPrev) - u' tNext‖ ≤
      ((1 + ρ⁻¹) / 6) * M₃ * dt ^ 2 := by
  have htrunc := norm_vBDF2_truncation_within_le hdtPrev hdt htCurr htNext hρ hu hu' hu'' hM₃
  have hfactor :
      vBDF2Diff dt ρ (u tNext) (u tCurr) (u tPrev) - u' tNext =
        dt⁻¹ • ((vBDF2Coeff0 ρ • u tNext + vBDF2Coeff1 ρ • u tCurr + vBDF2Coeff2 ρ • u tPrev) -
          dt • u' tNext) := by
    rw [vBDF2Diff_def, smul_sub, smul_smul, inv_mul_cancel₀ hdt.ne', one_smul]
  rw [hfactor, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdt)]
  calc
    dt⁻¹ * ‖(vBDF2Coeff0 ρ • u tNext + vBDF2Coeff1 ρ • u tCurr + vBDF2Coeff2 ρ • u tPrev) -
        dt • u' tNext‖
      ≤ dt⁻¹ * (((1 + ρ⁻¹) / 6) * M₃ * dt ^ 3) :=
        mul_le_mul_of_nonneg_left htrunc (inv_nonneg.mpr hdt.le)
    _ = ((1 + ρ⁻¹) / 6) * M₃ * dt ^ 2 := by
        have hdt_ne : dt ≠ 0 := hdt.ne'
        field_simp [hdt_ne]

/-- **Sharp Completeness-Free $\mathrm{vBDF}2$ Local Truncation Bound**: for any $C^3$ curve $u$ on
$[t_{\mathrm{prev}}, t_{\mathrm{next}}]$ with $\|u'''(s)\| \le M_3$ and step ratio
$0 < \rho_{\min} \le \rho = \Delta t / \Delta t_{\mathrm{prev}}$,
`‖(vBDF2Coeff0 ρ • u tNext + vBDF2Coeff1 ρ • u tCurr + vBDF2Coeff2 ρ • u tPrev) - dt • u' tNext‖ ≤
((1 + ρMin⁻¹) / 6) * M₃ * dt ^ 3`. -/
theorem norm_vBDF2_truncation_le
    {u u' u'' u''' : ℝ → E} {tPrev tCurr tNext dtPrev dt ρ ρMin M₃ : ℝ}
    (hdtPrev : 0 < dtPrev) (hdt : 0 < dt)
    (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (hρ : ρ = dt / dtPrev) (hρMin_pos : 0 < ρMin) (hρMin : ρMin ≤ ρ)
    (hu : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u' (u'' s) s)
    (hu'' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u'' (u''' s) s)
    (hM₃ : ∀ s ∈ Set.Icc tPrev tNext, ‖u''' s‖ ≤ M₃) :
    ‖(vBDF2Coeff0 ρ • u tNext + vBDF2Coeff1 ρ • u tCurr + vBDF2Coeff2 ρ • u tPrev) -
        dt • u' tNext‖ ≤ ((1 + ρMin⁻¹) / 6) * M₃ * dt ^ 3 := by
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ tNext ⟨by linarith, le_rfl⟩)
  have hinv_le : ρ⁻¹ ≤ ρMin⁻¹ := inv_anti₀ hρMin_pos hρMin
  have hbase := norm_vBDF2_truncation_within_le hdtPrev hdt htCurr htNext hρ
    (fun s hs ↦ (hu s hs).hasDerivWithinAt)
    (fun s hs ↦ (hu' s hs).hasDerivWithinAt)
    (fun s hs ↦ (hu'' s hs).hasDerivWithinAt)
    hM₃
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hM₃_nn) (by positivity))

/-- Divided-difference form of the $\mathrm{vBDF}2$ local truncation error bound:
`‖vBDF2Diff dt ρ (u tNext) (u tCurr) (u tPrev) - u' tNext‖ ≤ ((1 + ρMin⁻¹) / 6) * M₃ * dt ^ 2`. -/
theorem norm_vBDF2Diff_sub_deriv_le
    {u u' u'' u''' : ℝ → E} {tPrev tCurr tNext dtPrev dt ρ ρMin M₃ : ℝ}
    (hdtPrev : 0 < dtPrev) (hdt : 0 < dt)
    (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (hρ : ρ = dt / dtPrev) (hρMin_pos : 0 < ρMin) (hρMin : ρMin ≤ ρ)
    (hu : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u' (u'' s) s)
    (hu'' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u'' (u''' s) s)
    (hM₃ : ∀ s ∈ Set.Icc tPrev tNext, ‖u''' s‖ ≤ M₃) :
    ‖vBDF2Diff dt ρ (u tNext) (u tCurr) (u tPrev) - u' tNext‖ ≤
      ((1 + ρMin⁻¹) / 6) * M₃ * dt ^ 2 := by
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ tNext ⟨by linarith, le_rfl⟩)
  have hinv_le : ρ⁻¹ ≤ ρMin⁻¹ := inv_anti₀ hρMin_pos hρMin
  have hbase := norm_vBDF2Diff_sub_derivWithin_le hdtPrev hdt htCurr htNext hρ
    (fun s hs ↦ (hu s hs).hasDerivWithinAt)
    (fun s hs ↦ (hu' s hs).hasDerivWithinAt)
    (fun s hs ↦ (hu'' s hs).hasDerivWithinAt)
    hM₃
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hM₃_nn) (sq_nonneg dt))

end Truncation

/-! ### Silver-Ratio Zero-Stability Threshold and Supercritical Blow-Up -/

section ZeroStability

/-- Strict monotonicity of $\vartheta(\rho) = \frac{\rho^2}{1 + 2\rho}$ on $[0, \infty)$. -/
theorem strictMonoOn_vBDF2RatioFactor : StrictMonoOn vBDF2RatioFactor (Set.Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  change 0 ≤ ρ₁ at hρ₁
  change 0 ≤ ρ₂ at hρ₂
  rw [vBDF2RatioFactor_def, vBDF2RatioFactor_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  have hdiff : ρ₂ ^ 2 * (1 + 2 * ρ₁) - ρ₁ ^ 2 * (1 + 2 * ρ₂) =
      (ρ₂ - ρ₁) * (ρ₁ + ρ₂ + 2 * ρ₁ * ρ₂) := by ring
  have hpos : 0 < (ρ₂ - ρ₁) * (ρ₁ + ρ₂ + 2 * ρ₁ * ρ₂) :=
    mul_pos (sub_pos.mpr hlt) (by nlinarith)
  linarith

/-- Monotonicity of `vBDF2RatioFactor` on $[0, \infty)$. -/
theorem monotoneOn_vBDF2RatioFactor : MonotoneOn vBDF2RatioFactor (Set.Ici 0) :=
  strictMonoOn_vBDF2RatioFactor.monotoneOn

/-- Exact evaluation $\vartheta(1 + \sqrt{2}) = 1$ at the Grigorieff zero-stability boundary. -/
theorem vBDF2RatioFactor_eq_one_at_bound : vBDF2RatioFactor vBDF2ZeroStabBound = 1 := by
  rw [vBDF2RatioFactor_def, vBDF2ZeroStabBound_def]
  have hden : 1 + 2 * (1 + Real.sqrt 2) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hden]
  calc
    (1 + Real.sqrt 2) ^ 2 = 1 + 2 * Real.sqrt 2 + (Real.sqrt 2) ^ 2 := by ring
    _ = 1 + 2 * Real.sqrt 2 + 2 := by rw [Real.sq_sqrt zero_le_two]
    _ = 1 + 2 * (1 + Real.sqrt 2) := by ring

/-- Characterization of the zero-stability region on $[0, \infty)$:
$\vartheta(\rho) < 1 \iff \rho < 1 + \sqrt{2}$. -/
theorem vBDF2RatioFactor_lt_one_iff {ρ : ℝ} (hρ : 0 ≤ ρ) :
    vBDF2RatioFactor ρ < 1 ↔ ρ < vBDF2ZeroStabBound := by
  rw [← vBDF2RatioFactor_eq_one_at_bound]
  exact strictMonoOn_vBDF2RatioFactor.lt_iff_lt hρ vBDF2ZeroStabBound_pos.le

/-- Characterization of the supercritical instability region on $[0, \infty)$:
$1 < \vartheta(\rho) \iff 1 + \sqrt{2} < \rho$. -/
theorem vBDF2RatioFactor_gt_one_iff {ρ : ℝ} (hρ : 0 ≤ ρ) :
    1 < vBDF2RatioFactor ρ ↔ vBDF2ZeroStabBound < ρ := by
  rw [← vBDF2RatioFactor_eq_one_at_bound]
  exact strictMonoOn_vBDF2RatioFactor.lt_iff_lt vBDF2ZeroStabBound_pos.le hρ

/-- **Supercritical Homogeneous Blow-Up**: for any constant step ratio $\rho > 1 + \sqrt{2}$, every
real sequence $(y_n)$ satisfying $y_0 = 0$, $y_1 > 0$, and the homogeneous $\mathrm{vBDF}2$
recurrence $\alpha_0(\rho) y_{n+2} + \alpha_1(\rho) y_{n+1} + \alpha_2(\rho) y_n = 0$ diverges to
$+\infty$ as $n \to \infty$. -/
theorem tendsto_atTop_of_vBDF2_homogeneous_gt_bound {ρ : ℝ} (hρ : vBDF2ZeroStabBound < ρ)
    {y : ℕ → ℝ} (hy0 : y 0 = 0) (hy1 : 0 < y 1)
    (hrec : ∀ n : ℕ, vBDF2Coeff0 ρ * y (n + 2) + vBDF2Coeff1 ρ * y (n + 1) +
      vBDF2Coeff2 ρ * y n = 0) :
    Filter.Tendsto y Filter.atTop Filter.atTop := by
  have hρ0 : 0 ≤ ρ := (vBDF2ZeroStabBound_pos.trans hρ).le
  have hϑ_gt1 : 1 < vBDF2RatioFactor ρ := (vBDF2RatioFactor_gt_one_iff hρ0).mpr hρ
  have hc0_ne : vBDF2Coeff0 ρ ≠ 0 := (vBDF2Coeff0_pos hρ0).ne'
  have hstep_diff : ∀ n : ℕ, y (n + 1) - y n = (vBDF2RatioFactor ρ) ^ n * y 1 := by
    intro n
    induction n with
    | zero => simp [hy0]
    | succ n ih =>
      have htel := vBDF2Coeff0_smul_diff_sub_ratio_eq (E := ℝ) hρ0 (y (n + 2)) (y (n + 1)) (y n)
      simp only [smul_eq_mul] at htel
      rw [hrec n] at htel
      have hzero : (y (n + 2) - y (n + 1)) - vBDF2RatioFactor ρ * (y (n + 1) - y n) = 0 :=
        (mul_eq_zero.mp htel).resolve_left hc0_ne
      calc
        y (n + 2) - y (n + 1) = vBDF2RatioFactor ρ * (y (n + 1) - y n) := sub_eq_zero.mp hzero
        _ = vBDF2RatioFactor ρ * ((vBDF2RatioFactor ρ) ^ n * y 1) := by rw [ih]
        _ = (vBDF2RatioFactor ρ) ^ (n + 1) * y 1 := by ring
  have hy_ge : ∀ n : ℕ, (n : ℝ) * y 1 ≤ y n := by
    intro n
    induction n with
    | zero => simp [hy0]
    | succ n ih =>
      have hpow_ge1 : 1 ≤ (vBDF2RatioFactor ρ) ^ n := one_le_pow₀ hϑ_gt1.le
      have hinc : y 1 ≤ y (n + 1) - y n := by
        rw [hstep_diff n]
        calc
          y 1 = 1 * y 1 := (one_mul _).symm
          _ ≤ (vBDF2RatioFactor ρ) ^ n * y 1 := mul_le_mul_of_nonneg_right hpow_ge1 hy1.le
      push_cast
      linarith
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_ge (B / y 1)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hBn : B ≤ (n : ℝ) * y 1 := by
    have h1 : B / y 1 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    rwa [div_le_iff₀ hy1] at h1
  exact hBn.trans (hy_ge n)

/-- Concrete rational supercritical instability at $\rho = 5 / 2 > 1 + \sqrt{2}$. -/
theorem tendsto_atTop_of_vBDF2_homogeneous_five_halves
    {y : ℕ → ℝ} (hy0 : y 0 = 0) (hy1 : 0 < y 1)
    (hrec : ∀ n : ℕ, vBDF2Coeff0 (5 / 2) * y (n + 2) + vBDF2Coeff1 (5 / 2) * y (n + 1) +
      vBDF2Coeff2 (5 / 2) * y n = 0) :
    Filter.Tendsto y Filter.atTop Filter.atTop := by
  refine tendsto_atTop_of_vBDF2_homogeneous_gt_bound ?_ hy0 hy1 hrec
  rw [vBDF2ZeroStabBound_def]
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    calc
      Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  linarith

end ZeroStability

end NumericalAnalysis
