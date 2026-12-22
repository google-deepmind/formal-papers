module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourth-Order Numerov Compact Spatial Difference Operators and Tridiagonal Solvability

Develops the fourth-order Numerov (Padé) spatial averaging and compact finite-difference operators
on uniform one-dimensional grids $\{0, 1, \dots, M\}$, establishing the exact sixth-derivative
Peano kernel identity, sharp fourth-order $\frac{M_6}{240} h^4$ spatial truncation error bounds,
polynomial exactness up to degree $5$ with sixth-degree sharpness, discrete energy coercivity
$\langle \mu \mathcal{A}_x v - \delta_x^2 v, v \rangle \ge \frac{2}{3} \mu \|v\|_2^2$, and unique
solvability (`∃!`) of implicit Numerov–Helmholtz Dirichlet tridiagonal boundary value problems.

## Main declarations

- `NumericalAnalysis.spatialSecondDiff`, `NumericalAnalysis.numerovAvg`,
  `NumericalAnalysis.numerovKernel`, `NumericalAnalysis.numerovSpatialResidual`:
  centered second-order spatial difference $\delta_x^2$, Numerov three-point spatial averaging
  operator $\mathcal{A}_x$, fifth-degree Numerov Peano kernel
  $\theta(s) = (1 - s)^3(5 - 3(1 - s)^2)$, and spatial compact truncation residual
  $R_x^3[w(x_i)] = (\mathcal{A}_x w'')_i - \delta_x^2 w_i$.
- `NumericalAnalysis.numerovAvg_eq_add_spatialSecondDiff`,
  `NumericalAnalysis.abs_numerovAvg_le`, `NumericalAnalysis.numerovKernel_nonneg`,
  `NumericalAnalysis.integral_numerovKernel`: operator identity
  $\mathcal{A}_x = I + \frac{h^2}{12}\delta_x^2$, $L^\infty$ contractivity, kernel nonnegativity,
  and $\int_0^1 \theta(s)\,\mathrm{d}s = \frac{3}{4}$.
- `NumericalAnalysis.numerovSpatialResidual_eq_peano_integral`,
  `NumericalAnalysis.abs_numerovSpatialResidual_le`,
  `NumericalAnalysis.numerovSpatialResidual_pow_six`: exact sixth-derivative Peano integral
  representation, fourth-order error bound $|R_x^3[w(x_i)]| \le \frac{M_6}{240} h^4$, and sharp
  $x^6$ witness $R_x^3[x^6|_{x_i}] = 3 h^4$.
- `NumericalAnalysis.numerovHelmholtz_coercive`,
  `NumericalAnalysis.existsUnique_numerovHelmholtz_dirichlet`: discrete energy coercivity on
  homogeneous Dirichlet profiles and unique solvability of inhomogeneous Dirichlet
  Numerov–Helmholtz tridiagonal systems for all $\mu > 0$ and $h > 0$.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace NumericalAnalysis

/-! ### Centered Second Difference, Numerov Average, and Peano Kernel -/

section Definitions

/-- Centered second-order spatial finite difference
$\delta_x^2 u_i = \frac{u_{i - 1} - 2 u_i + u_{i + 1}}{h^2}$ on a uniform mesh of step size $h$. -/
noncomputable def spatialSecondDiff (h : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  (u (i - 1) - 2 * u i + u (i + 1)) / h ^ 2

/-- Definitional expansion of `NumericalAnalysis.spatialSecondDiff`. -/
lemma spatialSecondDiff_def (h : ℝ) (u : ℕ → ℝ) (i : ℕ) :
    spatialSecondDiff h u i = (u (i - 1) - 2 * u i + u (i + 1)) / h ^ 2 := rfl

@[simp, grind =]
lemma spatialSecondDiff_zero_profile (h : ℝ) (i : ℕ) :
    spatialSecondDiff h (0 : ℕ → ℝ) i = 0 := by
  simp [spatialSecondDiff_def]

/-- Additivity of `spatialSecondDiff`. -/
theorem spatialSecondDiff_add (h : ℝ) (u v : ℕ → ℝ) (i : ℕ) :
    spatialSecondDiff h (fun j ↦ u j + v j) i =
      spatialSecondDiff h u i + spatialSecondDiff h v i := by
  simp only [spatialSecondDiff_def]
  ring

/-- Subtraction compatibility of `spatialSecondDiff`. -/
theorem spatialSecondDiff_sub (h : ℝ) (u v : ℕ → ℝ) (i : ℕ) :
    spatialSecondDiff h (fun j ↦ u j - v j) i =
      spatialSecondDiff h u i - spatialSecondDiff h v i := by
  simp only [spatialSecondDiff_def]
  ring

/-- Scalar homogeneity of `spatialSecondDiff`. -/
theorem spatialSecondDiff_const_mul (h c : ℝ) (u : ℕ → ℝ) (i : ℕ) :
    spatialSecondDiff h (fun j ↦ c * u j) i = c * spatialSecondDiff h u i := by
  simp only [spatialSecondDiff_def]
  ring

@[simp]
lemma spatialSecondDiff_const (h c : ℝ) (i : ℕ) :
    spatialSecondDiff h (fun _ ↦ c) i = 0 := by
  simp only [spatialSecondDiff_def]
  ring

/-- Numerov three-point spatial averaging operator
$(\mathcal{A}_x u)_i = \frac{1}{12}(u_{i - 1} + 10 u_i + u_{i + 1})$ at interior nodes
$1 \le i \le M - 1$, acting as the identity on boundary/exterior indices $i = 0$ or $i \ge M$. -/
noncomputable def numerovAvg (M : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i + 1 ≤ M then (u (i - 1) + 10 * u i + u (i + 1)) / 12 else u i

/-- Definitional expansion of `NumericalAnalysis.numerovAvg`. -/
lemma numerovAvg_def (M : ℕ) (u : ℕ → ℝ) (i : ℕ) :
    numerovAvg M u i =
      if 1 ≤ i ∧ i + 1 ≤ M then (u (i - 1) + 10 * u i + u (i + 1)) / 12 else u i := rfl

/-- Interior evaluation of `numerovAvg` for $1 \le i$ and $i + 1 \le M$. -/
@[simp, grind =]
theorem numerovAvg_of_interior {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i + 1 ≤ M) (u : ℕ → ℝ) :
    numerovAvg M u i = (u (i - 1) + 10 * u i + u (i + 1)) / 12 := by
  rw [numerovAvg_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi1, hiM⟩ h]

/-- Left-boundary evaluation of `numerovAvg` at $i = 0$. -/
@[simp, grind =]
theorem numerovAvg_zero (M : ℕ) (u : ℕ → ℝ) : numerovAvg M u 0 = u 0 := by
  rw [numerovAvg_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Right-boundary/exterior evaluation of `numerovAvg` for $M \le i$. -/
@[simp, grind =]
theorem numerovAvg_of_le {M i : ℕ} (hi : M ≤ i) (u : ℕ → ℝ) : numerovAvg M u i = u i := by
  rw [numerovAvg_def, ite_eq_right_iff.mpr fun h ↦ by omega]

@[simp, grind =]
lemma numerovAvg_zero_profile (M i : ℕ) : numerovAvg M (0 : ℕ → ℝ) i = 0 := by
  by_cases h : 1 ≤ i ∧ i + 1 ≤ M <;> simp [numerovAvg_def, h]

/-- Additivity of `numerovAvg`. -/
theorem numerovAvg_add (M : ℕ) (u v : ℕ → ℝ) (i : ℕ) :
    numerovAvg M (fun j ↦ u j + v j) i = numerovAvg M u i + numerovAvg M v i := by
  rw [numerovAvg_def, numerovAvg_def, numerovAvg_def]
  split_ifs <;> ring

/-- Subtraction compatibility of `numerovAvg`. -/
theorem numerovAvg_sub (M : ℕ) (u v : ℕ → ℝ) (i : ℕ) :
    numerovAvg M (fun j ↦ u j - v j) i = numerovAvg M u i - numerovAvg M v i := by
  rw [numerovAvg_def, numerovAvg_def, numerovAvg_def]
  split_ifs <;> ring

/-- Scalar homogeneity of `numerovAvg`. -/
theorem numerovAvg_const_mul (M : ℕ) (c : ℝ) (u : ℕ → ℝ) (i : ℕ) :
    numerovAvg M (fun j ↦ c * u j) i = c * numerovAvg M u i := by
  rw [numerovAvg_def, numerovAvg_def]
  split_ifs <;> ring

@[simp]
lemma numerovAvg_const (M : ℕ) (c : ℝ) (i : ℕ) :
    numerovAvg M (fun _ ↦ c) i = c := by
  rw [numerovAvg_def]
  split_ifs <;> ring

/-- Operator identity $(\mathcal{A}_x u)_i = u_i + \frac{h^2}{12} \delta_x^2 u_i$ at every interior
node $1 \le i \le M - 1$ for $h \neq 0$. -/
theorem numerovAvg_eq_add_spatialSecondDiff {M i : ℕ} {h : ℝ}
    (hi1 : 1 ≤ i) (hiM : i + 1 ≤ M) (hh : h ≠ 0) (u : ℕ → ℝ) :
    numerovAvg M u i = u i + h ^ 2 / 12 * spatialSecondDiff h u i := by
  rw [numerovAvg_of_interior hi1 hiM, spatialSecondDiff_def]
  field_simp [hh]
  ring

/-- Discrete maximum-norm contractivity of `numerovAvg`: if $|u_{i - 1}|, |u_i|, |u_{i + 1}| \le B$
at an interior node $1 \le i \le M - 1$, then $|(\mathcal{A}_x u)_i| \le B$. -/
theorem abs_numerovAvg_le {M i : ℕ} {B : ℝ} (hi1 : 1 ≤ i) (hiM : i + 1 ≤ M) (u : ℕ → ℝ)
    (h1 : |u (i - 1)| ≤ B) (h2 : |u i| ≤ B) (h3 : |u (i + 1)| ≤ B) :
    |numerovAvg M u i| ≤ B := by
  rw [numerovAvg_of_interior hi1 hiM, abs_div, show |(12 : ℝ)| = 12 by norm_num]
  have h10 : |(10 : ℝ)| = 10 := by norm_num
  have htri : |u (i - 1) + 10 * u i + u (i + 1)| ≤ |u (i - 1)| + 10 * |u i| + |u (i + 1)| := by
    calc |u (i - 1) + 10 * u i + u (i + 1)|
        ≤ |u (i - 1) + 10 * u i| + |u (i + 1)| := abs_add_le _ _
      _ ≤ |u (i - 1)| + |10 * u i| + |u (i + 1)| := by linarith [abs_add_le (u (i - 1)) (10 * u i)]
      _ = |u (i - 1)| + 10 * |u i| + |u (i + 1)| := by rw [abs_mul, h10]
  linarith

/-- Fifth-degree Numerov Peano kernel $\theta(s) = (1 - s)^3 (5 - 3(1 - s)^2)$. -/
def numerovKernel (s : ℝ) : ℝ :=
  (1 - s) ^ 3 * (5 - 3 * (1 - s) ^ 2)

/-- Definitional expansion of `NumericalAnalysis.numerovKernel`. -/
lemma numerovKernel_def (s : ℝ) :
    numerovKernel s = (1 - s) ^ 3 * (5 - 3 * (1 - s) ^ 2) := rfl

/-- Nonnegativity of the Numerov Peano kernel $\theta(s)$ on $[0, 1]$. -/
theorem numerovKernel_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ numerovKernel s := by
  rw [numerovKernel_def]
  have hr0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hr1 : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  exact mul_nonneg (pow_nonneg hr0 3) (by linarith)

private lemma continuous_numerovKernel : Continuous numerovKernel := by
  unfold numerovKernel
  fun_prop

private lemma hasDerivAt_one_sub_pow (n : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (n + 1)) (-((n + 1 : ℝ) * (1 - s) ^ n)) s := by
  have hr : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) s :=
    HasDerivAt.sub (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_id' s)
  have hp : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (n + 1))
      ((n + 1 : ℕ) * (1 - s) ^ (n + 1 - 1) * (0 - 1)) s := hr.pow (n + 1)
  exact hp.congr_deriv (by push_cast; ring)

/-- Exact mass $\int_0^1 \theta(s)\,\mathrm{d}s = \frac{3}{4}$ of the Numerov Peano kernel. -/
theorem integral_numerovKernel : (∫ s in (0 : ℝ)..1, numerovKernel s) = 3 / 4 := by
  let F : ℝ → ℝ := fun s ↦ -(5 / 4) * (1 - s) ^ 4 + (1 / 2) * (1 - s) ^ 6
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (numerovKernel s) s := by
    intro s _
    have hd4 : HasDerivAt (fun x : ℝ ↦ -(5 / 4) * (1 - x) ^ 4)
        (-(5 / 4) * -((3 + 1 : ℝ) * (1 - s) ^ 3)) s :=
      (hasDerivAt_one_sub_pow 3 s).const_mul (-(5 / 4))
    have hd6 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * (1 - x) ^ 6)
        ((1 / 2) * -((5 + 1 : ℝ) * (1 - s) ^ 5)) s :=
      (hasDerivAt_one_sub_pow 5 s).const_mul (1 / 2)
    have hdF : HasDerivAt F
        (-(5 / 4) * -((3 + 1 : ℝ) * (1 - s) ^ 3) +
          (1 / 2) * -((5 + 1 : ℝ) * (1 - s) ^ 5)) s :=
      HasDerivAt.add hd4 hd6
    refine hdF.congr_deriv ?_
    rw [numerovKernel_def]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_numerovKernel.intervalIntegrable _ _)]
  dsimp [F]
  norm_num

/-- Numerov spatial compact truncation residual
$R_x^3[w(x_i)] = (\mathcal{A}_x w'')_i - \delta_x^2 w_i$ at mesh node $x_i = i h$. -/
noncomputable def numerovSpatialResidual (M : ℕ) (h : ℝ) (w : ℝ → ℝ) (i : ℕ) : ℝ :=
  numerovAvg M (fun j ↦
    iteratedDerivWithin 2 w (Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h))
      ((j : ℝ) * h)) i -
    spatialSecondDiff h (fun j ↦ w ((j : ℝ) * h)) i

/-- Definitional expansion of `NumericalAnalysis.numerovSpatialResidual`. -/
lemma numerovSpatialResidual_def (M : ℕ) (h : ℝ) (w : ℝ → ℝ) (i : ℕ) :
    numerovSpatialResidual M h w i =
      numerovAvg M (fun j ↦
        iteratedDerivWithin 2 w (Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h))
          ((j : ℝ) * h)) i -
        spatialSecondDiff h (fun j ↦ w ((j : ℝ) * h)) i := rfl

/-- On globally $C^2$ functions, `numerovSpatialResidual` evaluates via `iteratedDeriv 2 w`. -/
theorem numerovSpatialResidual_eq_of_contDiff {M i : ℕ} {h : ℝ} (hi1 : 1 ≤ i) (hiM : i + 1 ≤ M)
    (hh : 0 < h) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    numerovSpatialResidual M h w i =
      numerovAvg M (fun j ↦ iteratedDeriv 2 w ((j : ℝ) * h)) i -
        spatialSecondDiff h (fun j ↦ w ((j : ℝ) * h)) i := by
  have hab : ((i - 1 : ℕ) : ℝ) * h < ((i + 1 : ℕ) : ℝ) * h := by
    have hlt : (i - 1 : ℕ) < i + 1 := by omega
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hh
  have hud : UniqueDiffOn ℝ (Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)) :=
    uniqueDiffOn_Icc hab
  rw [numerovSpatialResidual_def, numerovAvg_of_interior hi1 hiM, numerovAvg_of_interior hi1 hiM]
  have h1 : (((i - 1 : ℕ) : ℝ) * h) ∈ Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) :=
    ⟨le_rfl, hab.le⟩
  have h2 : ((i : ℝ) * h) ∈ Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) := by
    refine ⟨mul_le_mul_of_nonneg_right ?_ hh.le, mul_le_mul_of_nonneg_right ?_ hh.le⟩ <;>
      exact_mod_cast (by omega)
  have h3 : (((i + 1 : ℕ) : ℝ) * h) ∈ Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) :=
    ⟨hab.le, le_rfl⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hud hw.contDiffAt h1,
    iteratedDerivWithin_eq_iteratedDeriv hud hw.contDiffAt h2,
    iteratedDerivWithin_eq_iteratedDeriv hud hw.contDiffAt h3]

end Definitions

/-! ### Exact Peano Representation and Fourth-Order Spatial Error Bound -/

section PeanoError

/-- Exact Peano kernel representation of the Numerov spatial truncation residual for
$w \in C^6([x_{i - 1}, x_{i + 1}])$:
$R_x^3[w(x_i)] = \frac{h^4}{360} \int_0^1
(w^{(6)}(x_i - s h) + w^{(6)}(x_i + s h))\theta(s)\,\mathrm{d}s$. -/
theorem numerovSpatialResidual_eq_peano_integral {M i : ℕ} {h : ℝ}
    (hi1 : 1 ≤ i) (hiM : i + 1 ≤ M) (hh : 0 < h) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 6 w (Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h))) :
    let S := Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)
    numerovSpatialResidual M h w i =
      h ^ 4 / 360 * ∫ s in (0 : ℝ)..1,
        (iteratedDerivWithin 6 w S ((i : ℝ) * h - s * h) +
          iteratedDerivWithin 6 w S ((i : ℝ) * h + s * h)) * numerovKernel s := by
  intro S
  have hab : ((i - 1 : ℕ) : ℝ) * h < ((i + 1 : ℕ) : ℝ) * h := by
    have hlt : (i - 1 : ℕ) < i + 1 := by omega
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hh
  have hud : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hab
  let d : ℕ → ℝ → ℝ := fun k x ↦ iteratedDerivWithin k w S x
  have hd_cont : ∀ k ≤ 6, ContinuousOn (d k) S := fun k hk ↦
    hw.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) hud
  have hd_deriv : ∀ k < 6, ∀ x ∈ S, HasDerivWithinAt (d k) (d (k + 1) x) S x := by
    intro k hk x hx
    have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin k w S) S x :=
      hw.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hud x hx
    have heq : derivWithin (iteratedDerivWithin k w S) S x = iteratedDerivWithin (k + 1) w S x :=
      (congrFun iteratedDerivWithin_succ x).symm
    simpa [d, heq] using hdiff.hasDerivWithinAt
  have hi_sub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by simp [Nat.cast_sub hi1]
  have hi_add : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := Nat.cast_add_one i
  have hmem_minus : ∀ s ∈ Icc (0 : ℝ) 1, (i : ℝ) * h - s * h ∈ S := by
    intro s hs
    exact ⟨by rw [hi_sub]; nlinarith [hs.2, hh], by rw [hi_add]; nlinarith [hs.1, hh]⟩
  have hmem_plus : ∀ s ∈ Icc (0 : ℝ) 1, (i : ℝ) * h + s * h ∈ S := by
    intro s hs
    exact ⟨by rw [hi_sub]; nlinarith [hs.1, hh], by rw [hi_add]; nlinarith [hs.2, hh]⟩
  have hd_plus_Ioo : ∀ k < 6, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ d k ((i : ℝ) * h + t * h)) (h * d (k + 1) ((i : ℝ) * h + s * h)) s := by
    intro k hk s hs
    have hx_oo : (i : ℝ) * h + s * h ∈ Ioo (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) :=
      ⟨by rw [hi_sub]; nlinarith [hs.1, hh], by rw [hi_add]; nlinarith [hs.2, hh]⟩
    have hd_at : HasDerivAt (d k) (d (k + 1) ((i : ℝ) * h + s * h)) ((i : ℝ) * h + s * h) :=
      (hd_deriv k hk _ (Ioo_subset_Icc_self hx_oo)).hasDerivAt (Icc_mem_nhds hx_oo.1 hx_oo.2)
    have hlin : HasDerivAt (fun t : ℝ ↦ (i : ℝ) * h + t * h) (0 + 1 * h) s :=
      HasDerivAt.add (hasDerivAt_const s ((i : ℝ) * h)) ((hasDerivAt_id' s).mul_const h)
    have hcomp : HasDerivAt (fun t ↦ d k ((i : ℝ) * h + t * h))
        (d (k + 1) ((i : ℝ) * h + s * h) * (0 + 1 * h)) s := by
      simpa [Function.comp_def] using hd_at.comp s hlin
    exact hcomp.congr_deriv (by ring)
  have hd_minus_Ioo : ∀ k < 6, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ d k ((i : ℝ) * h - t * h))
        (-h * d (k + 1) ((i : ℝ) * h - s * h)) s := by
    intro k hk s hs
    have hx_oo : (i : ℝ) * h - s * h ∈ Ioo (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) :=
      ⟨by rw [hi_sub]; nlinarith [hs.2, hh], by rw [hi_add]; nlinarith [hs.1, hh]⟩
    have hd_at : HasDerivAt (d k) (d (k + 1) ((i : ℝ) * h - s * h)) ((i : ℝ) * h - s * h) :=
      (hd_deriv k hk _ (Ioo_subset_Icc_self hx_oo)).hasDerivAt (Icc_mem_nhds hx_oo.1 hx_oo.2)
    have hlin : HasDerivAt (fun t : ℝ ↦ (i : ℝ) * h - t * h) (0 - 1 * h) s :=
      HasDerivAt.sub (hasDerivAt_const s ((i : ℝ) * h)) ((hasDerivAt_id' s).mul_const h)
    have hcomp : HasDerivAt (fun t ↦ d k ((i : ℝ) * h - t * h))
        (d (k + 1) ((i : ℝ) * h - s * h) * (0 - 1 * h)) s := by
      simpa [Function.comp_def] using hd_at.comp s hlin
    exact hcomp.congr_deriv (by ring)
  let G : ℕ → ℝ → ℝ := fun k s ↦ d k ((i : ℝ) * h + s * h) + d k ((i : ℝ) * h - s * h)
  let D : ℕ → ℝ → ℝ := fun k s ↦ d k ((i : ℝ) * h + s * h) - d k ((i : ℝ) * h - s * h)
  have hG_cont : ∀ k ≤ 6, ContinuousOn (G k) (Icc 0 1) := by
    intro k hk
    refine ((hd_cont k hk).comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      hmem_plus).add
      ((hd_cont k hk).comp (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
        hmem_minus)
  have hD_cont : ∀ k ≤ 6, ContinuousOn (D k) (Icc 0 1) := by
    intro k hk
    refine ((hd_cont k hk).comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      hmem_plus).sub
      ((hd_cont k hk).comp (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
        hmem_minus)
  have hG_deriv : ∀ k < 6, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (G k) (h * D (k + 1) s) s := by
    intro k hk s hs
    have hsum : HasDerivAt (G k)
        (h * d (k + 1) ((i : ℝ) * h + s * h) + (-h * d (k + 1) ((i : ℝ) * h - s * h))) s :=
      HasDerivAt.add (hd_plus_Ioo k hk s hs) (hd_minus_Ioo k hk s hs)
    exact hsum.congr_deriv (by dsimp [D]; ring)
  have hD_deriv : ∀ k < 6, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (D k) (h * G (k + 1) s) s := by
    intro k hk s hs
    have hsub : HasDerivAt (D k)
        (h * d (k + 1) ((i : ℝ) * h + s * h) - (-h * d (k + 1) ((i : ℝ) * h - s * h))) s :=
      HasDerivAt.sub (hd_plus_Ioo k hk s hs) (hd_minus_Ioo k hk s hs)
    exact hsub.congr_deriv (by dsimp [G]; ring)
  let Φ : ℝ → ℝ := fun s ↦
    (-1) * G 0 s
      + h * (-(1 - s) ^ 1) * D 1 s
      + h ^ 2 * ((1 - 6 * (1 - s) ^ 2) / 12) * G 2 s
      + h ^ 3 * (((1 - s) ^ 1 - 2 * (1 - s) ^ 3) / 12) * D 3 s
      + h ^ 4 * (((1 - s) ^ 2 - (1 - s) ^ 4) / 24) * G 4 s
      + h ^ 5 * ((5 * (1 - s) ^ 3 - 3 * (1 - s) ^ 5) / 360) * D 5 s
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
    dsimp only [Φ]
    refine ((((((continuousOn_const.mul (hG_cont 0 (by omega))).add
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 1).neg).mul
        (hD_cont 1 (by omega)))).add
      ((continuousOn_const.mul ((continuousOn_const.sub
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))).div_const _)).mul
        (hG_cont 2 (by omega)))).add
      ((continuousOn_const.mul ((((continuousOn_const.sub continuousOn_id).pow 1).sub
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 3))).div_const _)).mul
        (hD_cont 3 (by omega)))).add
      ((continuousOn_const.mul ((((continuousOn_const.sub continuousOn_id).pow 2).sub
        ((continuousOn_const.sub continuousOn_id).pow 4)).div_const _)).mul
        (hG_cont 4 (by omega)))).add
      ((continuousOn_const.mul (((continuousOn_const.mul
        ((continuousOn_const.sub continuousOn_id).pow 3)).sub
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 5))).div_const _)).mul
        (hD_cont 5 (by omega))))
  have hΦ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt Φ (h ^ 6 / 360 * (G 6 s * numerovKernel s)) s := by
    intro s hs
    have hr1 := hasDerivAt_one_sub_pow 0 s
    have hr2 := hasDerivAt_one_sub_pow 1 s
    have hr3 := hasDerivAt_one_sub_pow 2 s
    have hr4 := hasDerivAt_one_sub_pow 3 s
    have hr5 := hasDerivAt_one_sub_pow 4 s
    have hp0 : HasDerivAt (fun _ : ℝ ↦ (-1 : ℝ)) 0 s := hasDerivAt_const s (-1)
    have hp1 : HasDerivAt (fun x : ℝ ↦ h * -(1 - x) ^ 1) h s :=
      (hr1.neg.const_mul h).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun x : ℝ ↦ h ^ 2 * ((1 - 6 * (1 - x) ^ 2) / 12))
        (h ^ 2 * (1 - s)) s := by
      have hsub := HasDerivAt.sub (hasDerivAt_const s (1 : ℝ)) (hr2.const_mul 6)
      exact ((hsub.div_const 12).const_mul (h ^ 2)).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun x : ℝ ↦ h ^ 3 * (((1 - x) ^ 1 - 2 * (1 - x) ^ 3) / 12))
        (h ^ 3 * (-(1 - 6 * (1 - s) ^ 2) / 12)) s := by
      have hsub := HasDerivAt.sub hr1 (hr3.const_mul 2)
      exact ((hsub.div_const 12).const_mul (h ^ 3)).congr_deriv (by ring)
    have hp4 : HasDerivAt (fun x : ℝ ↦ h ^ 4 * (((1 - x) ^ 2 - (1 - x) ^ 4) / 24))
        (h ^ 4 * (-((1 - s) - 2 * (1 - s) ^ 3) / 12)) s := by
      have hsub := HasDerivAt.sub hr2 hr4
      exact ((hsub.div_const 24).const_mul (h ^ 4)).congr_deriv (by ring)
    have hp5 : HasDerivAt (fun x : ℝ ↦ h ^ 5 * ((5 * (1 - x) ^ 3 - 3 * (1 - x) ^ 5) / 360))
        (h ^ 5 * (-((1 - s) ^ 2 - (1 - s) ^ 4) / 24)) s := by
      have hsub := HasDerivAt.sub (hr3.const_mul 5) (hr5.const_mul 3)
      exact ((hsub.div_const 360).const_mul (h ^ 5)).congr_deriv (by ring)
    have ht0 := HasDerivAt.mul hp0 (hG_deriv 0 (by omega) s hs)
    have ht1 := HasDerivAt.mul hp1 (hD_deriv 1 (by omega) s hs)
    have ht2 := HasDerivAt.mul hp2 (hG_deriv 2 (by omega) s hs)
    have ht3 := HasDerivAt.mul hp3 (hD_deriv 3 (by omega) s hs)
    have ht4 := HasDerivAt.mul hp4 (hG_deriv 4 (by omega) s hs)
    have ht5 := HasDerivAt.mul hp5 (hD_deriv 5 (by omega) s hs)
    have hdsum :=
      HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.add ht0 ht1) ht2)
        ht3) ht4) ht5
    refine hdsum.congr_deriv ?_
    rw [numerovKernel_def]
    ring
  have hint_rhs : IntervalIntegrable (fun s ↦ h ^ 6 / 360 * (G 6 s * numerovKernel s))
      MeasureTheory.volume (0 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((hG_cont 6 le_rfl).mul continuous_numerovKernel.continuousOn)
  have hftc : (∫ s in (0 : ℝ)..1, h ^ 6 / 360 * (G 6 s * numerovKernel s)) = Φ 1 - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont hΦ_deriv hint_rhs
  have hw0 : ∀ x ∈ S, d 0 x = w x := fun x _ ↦ rfl
  have hx_minus : (i : ℝ) * h - 1 * h = ((i - 1 : ℕ) : ℝ) * h := by rw [hi_sub]; ring
  have hx_plus : (i : ℝ) * h + 1 * h = ((i + 1 : ℕ) : ℝ) * h := by rw [hi_add]; ring
  have hx_zero_p : (i : ℝ) * h + 0 * h = (i : ℝ) * h := by ring
  have hx_zero_m : (i : ℝ) * h - 0 * h = (i : ℝ) * h := by ring
  have hΦ_diff : Φ 1 - Φ 0 = h ^ 2 * numerovSpatialResidual M h w i := by
    rw [numerovSpatialResidual_def, numerovAvg_of_interior hi1 hiM, spatialSecondDiff_def,
      mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne')]
    dsimp only [Φ, G, D]
    rw [hx_plus, hx_minus, hx_zero_p, hx_zero_m,
      hw0 _ ⟨hab.le, le_rfl⟩, hw0 _ ⟨le_rfl, hab.le⟩,
      hw0 _ (by simpa [hx_zero_p] using hmem_plus 0 ⟨le_rfl, zero_le_one⟩)]
    dsimp only [d, S]
    ring
  have hpull : (∫ s in (0 : ℝ)..1, h ^ 6 / 360 * (G 6 s * numerovKernel s)) =
      h ^ 2 * (h ^ 4 / 360 * ∫ s in (0 : ℝ)..1,
        (d 6 ((i : ℝ) * h - s * h) + d 6 ((i : ℝ) * h + s * h)) *
          numerovKernel s) := by
    rw [intervalIntegral.integral_const_mul]
    have hcongr : (∫ s in (0 : ℝ)..1, G 6 s * numerovKernel s) =
        ∫ s in (0 : ℝ)..1, (d 6 ((i : ℝ) * h - s * h) + d 6 ((i : ℝ) * h + s * h)) *
          numerovKernel s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [G]
      ring
    rw [hcongr]
    ring
  rw [hpull] at hftc
  exact mul_left_cancel₀ (pow_ne_zero 2 hh.ne') (hftc.trans hΦ_diff).symm

/-- Sharp fourth-order Numerov spatial truncation error bound: if
$w \in C^6([x_{i - 1}, x_{i + 1}])$ satisfies $|w^{(6)}(x)| \le M_6$ on
$[x_{i - 1}, x_{i + 1}]$, then $|R_x^3[w(x_i)]| \le \frac{M_6}{240} h^4$. -/
theorem abs_numerovSpatialResidual_le {M i : ℕ} {h M₆ : ℝ}
    (hi1 : 1 ≤ i) (hiM : i + 1 ≤ M) (hh : 0 < h) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 6 w (Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)))
    (hM₆ : ∀ x ∈ Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h),
      |iteratedDerivWithin 6 w
        (Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)) x| ≤ M₆) :
    |numerovSpatialResidual M h w i| ≤ M₆ / 240 * h ^ 4 := by
  let S := Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)
  have hab : ((i - 1 : ℕ) : ℝ) * h < ((i + 1 : ℕ) : ℝ) * h := by
    have hlt : (i - 1 : ℕ) < i + 1 := by omega
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hh
  have hud : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hab
  have hd6_cont : ContinuousOn (iteratedDerivWithin 6 w S) S :=
    hw.continuousOn_iteratedDerivWithin le_rfl hud
  have hi_sub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by simp [Nat.cast_sub hi1]
  have hi_add : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := Nat.cast_add_one i
  have hmem_minus : ∀ s ∈ Icc (0 : ℝ) 1, (i : ℝ) * h - s * h ∈ S := fun s hs ↦
    ⟨by rw [hi_sub]; nlinarith [hs.2, hh], by rw [hi_add]; nlinarith [hs.1, hh]⟩
  have hmem_plus : ∀ s ∈ Icc (0 : ℝ) 1, (i : ℝ) * h + s * h ∈ S := fun s hs ↦
    ⟨by rw [hi_sub]; nlinarith [hs.1, hh], by rw [hi_add]; nlinarith [hs.2, hh]⟩
  rw [numerovSpatialResidual_eq_peano_integral hi1 hiM hh hw, abs_mul,
    abs_of_pos (by positivity : 0 < h ^ 4 / 360)]
  have hint_abs : IntervalIntegrable
      (fun s ↦ |(iteratedDerivWithin 6 w S ((i : ℝ) * h - s * h) +
        iteratedDerivWithin 6 w S ((i : ℝ) * h + s * h)) * numerovKernel s|)
      MeasureTheory.volume (0 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine (((hd6_cont.comp (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      hmem_minus).add
      (hd6_cont.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        hmem_plus)).mul continuous_numerovKernel.continuousOn).abs
  have hint_dom : IntervalIntegrable (fun s ↦ 2 * M₆ * numerovKernel s)
      MeasureTheory.volume (0 : ℝ) 1 :=
    (continuous_numerovKernel.const_mul (2 * M₆)).intervalIntegrable _ _
  have hbound : |∫ s in (0 : ℝ)..1,
      (iteratedDerivWithin 6 w S ((i : ℝ) * h - s * h) +
        iteratedDerivWithin 6 w S ((i : ℝ) * h + s * h)) * numerovKernel s| ≤
      3 / 2 * M₆ := by
    calc |∫ s in (0 : ℝ)..1,
          (iteratedDerivWithin 6 w S ((i : ℝ) * h - s * h) +
            iteratedDerivWithin 6 w S ((i : ℝ) * h + s * h)) * numerovKernel s|
        ≤ ∫ s in (0 : ℝ)..1,
            |(iteratedDerivWithin 6 w S ((i : ℝ) * h - s * h) +
              iteratedDerivWithin 6 w S ((i : ℝ) * h + s * h)) * numerovKernel s| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, 2 * M₆ * numerovKernel s := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_abs hint_dom fun s hs ↦ ?_
          rw [abs_mul, abs_of_nonneg (numerovKernel_nonneg hs)]
          refine mul_le_mul_of_nonneg_right ?_ (numerovKernel_nonneg hs)
          calc |iteratedDerivWithin 6 w S ((i : ℝ) * h - s * h) +
                iteratedDerivWithin 6 w S ((i : ℝ) * h + s * h)|
              ≤ |iteratedDerivWithin 6 w S ((i : ℝ) * h - s * h)| +
                  |iteratedDerivWithin 6 w S ((i : ℝ) * h + s * h)| := abs_add_le _ _
            _ ≤ M₆ + M₆ := add_le_add (hM₆ _ (hmem_minus s hs)) (hM₆ _ (hmem_plus s hs))
            _ = 2 * M₆ := by ring
      _ = 2 * M₆ * ∫ s in (0 : ℝ)..1, numerovKernel s :=
          intervalIntegral.integral_const_mul (2 * M₆) numerovKernel
      _ = 3 / 2 * M₆ := by rw [integral_numerovKernel]; ring
  calc h ^ 4 / 360 * |∫ s in (0 : ℝ)..1,
        (iteratedDerivWithin 6 w S ((i : ℝ) * h - s * h) +
          iteratedDerivWithin 6 w S ((i : ℝ) * h + s * h)) * numerovKernel s|
      ≤ h ^ 4 / 360 * (3 / 2 * M₆) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = M₆ / 240 * h ^ 4 := by ring

/-- Exactness and sixth-degree sharpness witness: for $w(x) = x^6$ at any interior node
$1 \le i \le M - 1$ with $h > 0$, $R_x^3[w(x_i)] = 3 h^4 = \frac{720}{240} h^4 > 0$. -/
theorem numerovSpatialResidual_pow_six {M i : ℕ} {h : ℝ}
    (hi1 : 1 ≤ i) (hiM : i + 1 ≤ M) (hh : 0 < h) :
    numerovSpatialResidual M h (fun x : ℝ ↦ x ^ 6) i = 3 * h ^ 4 := by
  have hw : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 6) := contDiff_id.pow 6
  rw [numerovSpatialResidual_eq_of_contDiff hi1 hiM hh hw,
    numerovAvg_of_interior hi1 hiM, spatialSecondDiff_def]
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) x = 30 * x ^ 4 := by
    intro x
    rw [iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have hi_sub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by simp [Nat.cast_sub hi1]
  rw [hd2, hd2, hd2, hi_sub, Nat.cast_add_one]
  field_simp [hh.ne']
  ring

end PeanoError

/-! ### Discrete Energy Coercivity and Unique Tridiagonal Solvability -/

section Solvability

/-- Discrete energy coercivity of the implicit Numerov–Helmholtz operator
$\mu \mathcal{A}_x - \delta_x^2$ on homogeneous Dirichlet grid profiles ($v_0 = v_M = 0$):
$\sum_{i = 1}^{M - 1} v_i (\mu (\mathcal{A}_x v)_i - \delta_x^2 v_i)
\ge \frac{2}{3} \mu \sum_{i = 1}^{M - 1} v_i^2$. -/
theorem numerovHelmholtz_coercive {M : ℕ} {h μ : ℝ}
    (hh : 0 < h) (hμ : 0 ≤ μ) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hvM : v M = 0) :
    2 / 3 * μ * (∑ i ∈ Finset.Ico 1 M, v i ^ 2) ≤
      ∑ i ∈ Finset.Ico 1 M, v i * (μ * numerovAvg M v i - spatialSecondDiff h v i) := by
  rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | hMpos
  · simp
  have hsbp : ∑ i ∈ Finset.Ico 1 M, (-v i * (v (i - 1) - 2 * v i + v (i + 1))) =
      ∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 := by
    have htele : ∀ K : ℕ, 1 ≤ K →
        ∑ i ∈ Finset.Ico 1 K, (-v i * (v (i - 1) - 2 * v i + v (i + 1))) =
          (∑ j ∈ Finset.range K, (v (j + 1) - v j) ^ 2) - v 0 ^ 2 + v 0 * v 1 +
            v (K - 1) * v K - v K ^ 2 := by
      intro K hK
      induction K with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hK with h1 | hk1
        · have hk0 : k = 0 := by omega
          subst hk0
          simp
          ring
        · have hk_ge : 1 ≤ k := by omega
          rw [Finset.sum_Ico_succ_top hk_ge, ih hk_ge, Finset.sum_range_succ]
          have hsub : k + 1 - 1 = k := by omega
          rw [hsub]
          ring
    rw [htele M hMpos, hv0, hvM]
    ring
  have hdiff_bound : ∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 ≤
      4 * ∑ i ∈ Finset.Ico 1 M, v i ^ 2 := by
    have hpt : ∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 ≤
        ∑ j ∈ Finset.range M, (2 * v (j + 1) ^ 2 + 2 * v j ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      nlinarith [sq_nonneg (v (j + 1) + v j)]
    have hsum_sq : ∑ j ∈ Finset.range M, (2 * v (j + 1) ^ 2 + 2 * v j ^ 2) =
        4 * ∑ i ∈ Finset.Ico 1 M, v i ^ 2 := by
      have h1 : ∑ j ∈ Finset.range M, v (j + 1) ^ 2 = ∑ i ∈ Finset.Ico 1 M, v i ^ 2 := by
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hMpos) with ⟨m, rfl⟩
        rw [Finset.sum_range_succ, hvM, zero_pow two_ne_zero, add_zero]
        have hshift := Finset.sum_Ico_add (fun i ↦ v i ^ 2) 0 m 1
        simpa [Nat.zero_add, Nat.add_comm] using hshift
      have h2 : ∑ j ∈ Finset.range M, v j ^ 2 = ∑ i ∈ Finset.Ico 1 M, v i ^ 2 := by
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hMpos) with ⟨m, rfl⟩
        rw [Finset.sum_range_succ', hv0, zero_pow two_ne_zero, add_zero]
        have hshift := Finset.sum_Ico_add (fun i ↦ v i ^ 2) 0 m 1
        simpa [Nat.zero_add, Nat.add_comm] using hshift
      calc ∑ j ∈ Finset.range M, (2 * v (j + 1) ^ 2 + 2 * v j ^ 2)
          = 2 * (∑ j ∈ Finset.range M, v (j + 1) ^ 2) + 2 * (∑ j ∈ Finset.range M, v j ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 4 * ∑ i ∈ Finset.Ico 1 M, v i ^ 2 := by rw [h1, h2]; ring
    exact hpt.trans_eq hsum_sq
  have hexpand : ∑ i ∈ Finset.Ico 1 M, v i * (μ * numerovAvg M v i - spatialSecondDiff h v i) =
      μ * (∑ i ∈ Finset.Ico 1 M, v i ^ 2) +
        (1 / h ^ 2 - μ / 12) * ∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 := by
    have hcongr : ∑ i ∈ Finset.Ico 1 M, v i * (μ * numerovAvg M v i - spatialSecondDiff h v i) =
        ∑ i ∈ Finset.Ico 1 M,
          (μ * v i ^ 2 + (1 / h ^ 2 - μ / 12) * (-v i * (v (i - 1) - 2 * v i + v (i + 1)))) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [numerovAvg_eq_add_spatialSecondDiff hi.1 hi.2 hh.ne', spatialSecondDiff_def]
      field_simp [hh.ne']
      ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsbp]
  rw [hexpand]
  have hsq_nn : 0 ≤ ∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : (1 / h ^ 2) * ∑ j ∈ Finset.range M, (v (j + 1) - v j) ^ 2 ≥ 0 :=
    mul_nonneg (by positivity) hsq_nn
  nlinarith

/-- Unique solvability (`∃!`) of the inhomogeneous Dirichlet Numerov–Helmholtz tridiagonal boundary
value problem on $\{0, 1, \dots, M\}$: for $M \ge 1$, $h > 0$, $\mu > 0$, boundary values
$g_0, g_M \in \mathbb{R}$, and interior forcing $r : \mathbb{N} \to \mathbb{R}$, there exists a
unique profile $u : \mathbb{N} \to \mathbb{R}$ supported on $\{0, \dots, M\}$ (i.e. $u_i = 0$ for
$i > M$) satisfying $u_0 = g_0$, $u_M = g_M$, and $\mu (\mathcal{A}_x u)_i - \delta_x^2 u_i = r_i$
for all $1 \le i \le M - 1$. -/
theorem existsUnique_numerovHelmholtz_dirichlet {M : ℕ} {h μ : ℝ}
    (hM : 1 ≤ M) (hh : 0 < h) (hμ : 0 < μ) (g₀ gₘ : ℝ) (r : ℕ → ℝ) :
    ∃! u : ℕ → ℝ,
      u 0 = g₀ ∧ u M = gₘ ∧ (∀ i, M < i → u i = 0) ∧
        ∀ i, 1 ≤ i → i + 1 ≤ M → μ * numerovAvg M u i - spatialSecondDiff h u i = r i := by
  let extendInt : (Fin (M - 1) → ℝ) → (ℕ → ℝ) := fun w i ↦
    if hi : 1 ≤ i ∧ i + 1 ≤ M then w ⟨i - 1, by omega⟩ else 0
  let bdy : ℕ → ℝ := fun i ↦ if i = 0 then g₀ else if i = M then gₘ else 0
  let L : (Fin (M - 1) → ℝ) →ₗ[ℝ] (Fin (M - 1) → ℝ) :=
    { toFun := fun w k ↦
        μ * numerovAvg M (extendInt w) (k.val + 1) - spatialSecondDiff h (extendInt w) (k.val + 1)
      map_add' := fun w₁ w₂ ↦ by
        ext k
        have hext : extendInt (w₁ + w₂) = fun j ↦ extendInt w₁ j + extendInt w₂ j := by
          ext j
          dsimp only [extendInt]
          split_ifs with hj
          · rfl
          · ring
        rw [hext, numerovAvg_add, spatialSecondDiff_add, Pi.add_apply]
        ring
      map_smul' := fun c w ↦ by
        ext k
        have hext : extendInt (c • w) = fun j ↦ c * extendInt w j := by
          ext j
          dsimp only [extendInt]
          split_ifs with hj
          · rfl
          · ring
        rw [hext, numerovAvg_const_mul, spatialSecondDiff_const_mul, RingHom.id_apply,
          Pi.smul_apply, smul_eq_mul]
        ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    let v : ℕ → ℝ := extendInt w
    have hv0 : v 0 = 0 := by simp [v, extendInt]
    have hvM : v M = 0 := by simp [v, extendInt]
    have hcoer := numerovHelmholtz_coercive hh hμ.le hv0 hvM
    have hrhs0 :
        ∑ i ∈ Finset.Ico 1 M, v i * (μ * numerovAvg M v i - spatialSecondDiff h v i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      let k : Fin (M - 1) := ⟨i - 1, by omega⟩
      have hk : k.val + 1 = i := by dsimp [k]; omega
      have hLk : L w k = 0 := congrFun hw k
      dsimp [L, v] at hLk
      rw [hk] at hLk
      rw [hLk, mul_zero]
    rw [hrhs0] at hcoer
    ext k
    have hk_mem : k.val + 1 ∈ Finset.Ico 1 M := by
      rw [Finset.mem_Ico]; omega
    have hsum_le : v (k.val + 1) ^ 2 ≤ ∑ i ∈ Finset.Ico 1 M, v i ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) hk_mem
    have hsq0 : v (k.val + 1) ^ 2 ≤ 0 := by
      have hcpos : 0 < 2 / 3 * μ := by positivity
      nlinarith
    have hv_zero : v (k.val + 1) = 0 := by nlinarith [sq_nonneg (v (k.val + 1))]
    have heval : v (k.val + 1) = w k := by
      have hcond : 1 ≤ k.val + 1 ∧ (k.val + 1) + 1 ≤ M := ⟨by omega, by omega⟩
      dsimp only [v, extendInt]
      simp [hcond]
    exact heval.symm.trans hv_zero
  have hsurj : Function.Surjective L := LinearMap.surjective_of_injective hinj
  let rhs : Fin (M - 1) → ℝ := fun k ↦
    r (k.val + 1) - (μ * numerovAvg M bdy (k.val + 1) - spatialSecondDiff h bdy (k.val + 1))
  obtain ⟨w, hw⟩ := hsurj rhs
  refine ⟨fun i ↦ bdy i + extendInt w i, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [bdy, extendInt]
    · have hM0 : M ≠ 0 := by omega
      simp [bdy, extendInt, hM0]
    · intro i hi
      have hi0 : i ≠ 0 := by omega
      have hiM : i ≠ M := by omega
      have hnot : ¬ (i < M) := by omega
      simp [bdy, extendInt, hi0, hiM, hnot]
    · intro i hi1 hiM
      let k : Fin (M - 1) := ⟨i - 1, by omega⟩
      have hk : k.val + 1 = i := by dsimp [k]; omega
      have hLw : L w k = rhs k := congrFun hw k
      dsimp [L, rhs] at hLw
      rw [hk] at hLw
      rw [numerovAvg_add, spatialSecondDiff_add]
      linarith
  · intro u' ⟨hu'0, hu'M, hu'ext, hu'eq⟩
    let w' : Fin (M - 1) → ℝ := fun k ↦ u' (k.val + 1)
    have hu'_decomp : u' = fun i ↦ bdy i + extendInt w' i := by
      ext i
      by_cases hi0 : i = 0
      · subst hi0; simp [bdy, extendInt, hu'0]
      · by_cases hiM : i = M
        · subst hiM; simp [bdy, extendInt, hi0, hu'M]
        · by_cases hint : 1 ≤ i ∧ i + 1 ≤ M
          · have hsub : i - 1 + 1 = i := by omega
            have hlt : i < M := by omega
            simp [bdy, extendInt, w', hi0, hiM, hint.1, hlt, hsub]
          · have hgt : M < i := by omega
            have hnot : ¬ (i < M) := by omega
            simp [bdy, extendInt, hi0, hiM, hnot, hu'ext i hgt]
    have hLw' : L w' = rhs := by
      ext k
      have hk1 : 1 ≤ k.val + 1 := by omega
      have hkM : (k.val + 1) + 1 ≤ M := by omega
      have heq := hu'eq (k.val + 1) hk1 hkM
      rw [hu'_decomp, numerovAvg_add, spatialSecondDiff_add] at heq
      dsimp [L, rhs]
      linarith
    have hw_eq : w' = w := hinj (hLw'.trans hw.symm)
    rw [hu'_decomp, hw_eq]

end Solvability

end NumericalAnalysis
