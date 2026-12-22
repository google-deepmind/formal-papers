module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complex-Analytic Faber Series, Exterior Conformal Maps, and Kövari–Pommerenke Bounds

This module develops the complex-analytic theory of Faber series on planar continua:

1. **Continua and exterior conformal maps**: nondegenerate planar continua
   `Complex.IsContinuum` (compact, connected, and nontrivial subsets of `ℂ`), exterior conformal
   maps `Complex.IsExteriorConformalMap` from `{w : ℂ | 1 < ‖w‖}` onto `Kᶜ` normalized at infinity
   by logarithmic capacity `γ > 0`, and the explicit disk exterior map
   `Complex.diskExteriorMap c r w = c + r * w`.
2. **Faber coefficients via circle integrals**: `Complex.faberCoeff` defined by Cauchy contour
   integration around `C(0, r)`, its linearity and Cauchy modulus estimate
   `Complex.norm_faberCoeff_le`, exact disk Faber–Taylor coincidence
   `Complex.faberCoeff_diskExteriorMap_eq_iteratedDeriv`, and shrunk-circle coefficient scaling
   and monotonicity (`Complex.faberCoeff_diskExteriorMap_shrunk`,
   `Complex.norm_faberCoeff_diskExteriorMap_shrunk_le`).
3. **Uniform Faber expansions and Kövari–Pommerenke polynomial approximation bounds**:
   `Complex.HasUniformFaberSeries`, disk Faber polynomials `Complex.diskFaberPoly`, the
   unconditional disk Faber–Taylor uniform expansion and absolute coefficient summability theorem
   `Complex.hasUniformFaberSeries_diskFaberPoly`, and general Kövari–Pommerenke tail and geometric
   uniform polynomial approximation error bounds (`Complex.norm_sub_eval_faberPartialSum_le`,
   `Complex.norm_sub_eval_faberPartialSum_le_geometric`, and
   `Complex.exists_poly_norm_sub_le_of_differentiableOn_ball`).
4. **Non-vacuity and sharpness witnesses**: exact Faber coefficients and uniform Faber series for
   `Complex.exp` on the closed unit disk `Metric.closedBall 0 1`, together with negative witnesses
   for `Complex.IsContinuum`, `Complex.IsExteriorConformalMap`, and
   `Complex.HasUniformFaberSeries`.

## Main declarations

* `Complex.IsContinuum`, `Complex.isContinuum_def`, `Complex.isContinuum_iff`,
  `Complex.isContinuum_closedBall`, `Complex.not_isContinuum_singleton`: nondegenerate planar
  continua, closed disks, and singleton failure.
* `Complex.IsExteriorConformalMap`, `Complex.isExteriorConformalMap_def`,
  `Complex.isExteriorConformalMap_iff`, `Complex.diskExteriorMap`,
  `Complex.isExteriorConformalMap_diskExteriorMap`, `Complex.not_isExteriorConformalMap_const`:
  exterior conformal maps normalized by logarithmic capacity and the unconditional disk map.
* `Complex.faberCoeff`, `Complex.faberCoeff_def`, `Complex.faberCoeff_zero_fun`,
  `Complex.faberCoeff_const`, `Complex.faberCoeff_add`, `Complex.faberCoeff_smul`,
  `Complex.norm_faberCoeff_le`, `Complex.faberCoeff_diskExteriorMap_eq_iteratedDeriv`,
  `Complex.faberCoeff_diskExteriorMap_shrunk`,
  `Complex.norm_faberCoeff_diskExteriorMap_shrunk_le`: circle-integral Faber coefficients,
  Cauchy bounds, disk Faber–Taylor coincidence, and shrunk-circle monotonicity.
* `Complex.HasUniformFaberSeries`, `Complex.hasUniformFaberSeries_def`,
  `Complex.hasUniformFaberSeries_iff`, `Complex.diskFaberPoly`, `Complex.eval_diskFaberPoly`,
  `Complex.natDegree_diskFaberPoly`, `Complex.norm_eval_diskFaberPoly_le_one`,
  `Complex.faberPartialSum`, `Complex.summable_norm_faberCoeff_diskExteriorMap`,
  `Complex.hasUniformFaberSeries_diskFaberPoly`: disk Faber polynomials and unconditional disk
  Faber–Taylor expansion.
* `Complex.norm_sub_eval_faberPartialSum_le`,
  `Complex.norm_sub_eval_faberPartialSum_le_geometric`,
  `Complex.exists_poly_norm_sub_le_of_hasUniformFaberSeries`,
  `Complex.exists_poly_norm_sub_le_of_differentiableOn_ball`: Kövari–Pommerenke uniform
  polynomial approximation error bounds.
* `Complex.faberCoeff_exp_diskExteriorMap`, `Complex.faberCoeff_exp_diskExteriorMap_zero`,
  `Complex.faberCoeff_exp_diskExteriorMap_one`,
  `Complex.hasUniformFaberSeries_exp_closedBall`,
  `Complex.not_hasUniformFaberSeries_indicator_zero`: explicit exponential and non-tautology
  witnesses.

## References

* Fernando V. Ravelo, Pedro S. Peixoto, Martin Schreiber, *An explicit exponential time
  integrator based on Faber polynomials and its application to seismic wave modelling*,
  arXiv:2211.00084 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Polynomial Set Topology
open scoped Real

namespace Complex

/-! ### 1. Continua and Exterior Conformal Maps -/

section Continua

/-- A subset `K ⊆ ℂ` is a *planar continuum* (in the complex-analytic sense of Faber theory)
if it is compact, connected, and nontrivial (contains at least two distinct points). -/
def IsContinuum (K : Set ℂ) : Prop :=
  IsCompact K ∧ IsConnected K ∧ K.Nontrivial

/-- Definitional formula for `Complex.IsContinuum`. -/
theorem isContinuum_def (K : Set ℂ) :
    IsContinuum K = (IsCompact K ∧ IsConnected K ∧ K.Nontrivial) := by
  rfl

/-- Logical equivalence unfolding `Complex.IsContinuum`. -/
@[simp, grind =]
theorem isContinuum_iff {K : Set ℂ} :
    IsContinuum K ↔ IsCompact K ∧ IsConnected K ∧ K.Nontrivial := by
  rfl

/-- Every planar continuum is compact. -/
theorem IsContinuum.isCompact {K : Set ℂ} (hK : IsContinuum K) : IsCompact K :=
  hK.1

/-- Every planar continuum is connected. -/
theorem IsContinuum.isConnected {K : Set ℂ} (hK : IsContinuum K) : IsConnected K :=
  hK.2.1

/-- Every planar continuum is nontrivial. -/
theorem IsContinuum.nontrivial {K : Set ℂ} (hK : IsContinuum K) : K.Nontrivial :=
  hK.2.2

/-- Every planar continuum is nonempty. -/
theorem IsContinuum.nonempty {K : Set ℂ} (hK : IsContinuum K) : K.Nonempty :=
  hK.nontrivial.nonempty

/-- Every planar continuum is closed in `ℂ`. -/
theorem IsContinuum.isClosed {K : Set ℂ} (hK : IsContinuum K) : IsClosed K :=
  hK.isCompact.isClosed

/-- Every closed disk `Metric.closedBall c r` of positive radius `0 < r` is a planar continuum. -/
theorem isContinuum_closedBall {c : ℂ} {r : ℝ} (hr : 0 < r) :
    IsContinuum (closedBall c r) := by
  refine ⟨isCompact_closedBall c r,
    (convex_closedBall c r).isConnected (nonempty_closedBall.2 hr.le), ?_⟩
  refine ⟨c, mem_closedBall_self hr.le, c + (r : ℂ), ?_, ?_⟩
  · simp [mem_closedBall, dist_eq_norm, abs_of_pos hr]
  · intro h
    have hr0 : (r : ℂ) = 0 := by
      have := congrArg (fun z : ℂ ↦ z - c) h
      simpa using this.symm
    exact hr.ne' (Complex.ofReal_eq_zero.mp hr0)

/-- No singleton `{c}` in `ℂ` is a planar continuum, since it fails nontriviality. -/
theorem not_isContinuum_singleton (c : ℂ) : ¬ IsContinuum ({c} : Set ℂ) := fun hK ↦
  not_nontrivial_singleton hK.nontrivial

end Continua

section ExteriorConformalMap

/-- A map `ψ : ℂ → ℂ` is an *exterior conformal map* of a subset `K ⊆ ℂ` with logarithmic
capacity `γ > 0` if `ψ` maps `{w : ℂ | 1 < ‖w‖}` bijectively onto `Kᶜ`, is complex differentiable
on `{w : ℂ | 1 < ‖w‖}`, and satisfies `ψ w / (γ * w) → 1` as `w → ∞` along `Filter.cocompact ℂ`. -/
def IsExteriorConformalMap (K : Set ℂ) (ψ : ℂ → ℂ) (γ : ℝ) : Prop :=
  BijOn ψ {w : ℂ | 1 < ‖w‖} Kᶜ ∧
    DifferentiableOn ℂ ψ {w : ℂ | 1 < ‖w‖} ∧
    0 < γ ∧
    Tendsto (fun w : ℂ ↦ ψ w / ((γ : ℂ) * w)) (cocompact ℂ) (𝓝 1)

/-- Definitional formula for `Complex.IsExteriorConformalMap`. -/
theorem isExteriorConformalMap_def (K : Set ℂ) (ψ : ℂ → ℂ) (γ : ℝ) :
    IsExteriorConformalMap K ψ γ =
      (BijOn ψ {w : ℂ | 1 < ‖w‖} Kᶜ ∧
        DifferentiableOn ℂ ψ {w : ℂ | 1 < ‖w‖} ∧
        0 < γ ∧
        Tendsto (fun w : ℂ ↦ ψ w / ((γ : ℂ) * w)) (cocompact ℂ) (𝓝 1)) := by
  rfl

/-- Logical equivalence unfolding `Complex.IsExteriorConformalMap`. -/
@[simp, grind =]
theorem isExteriorConformalMap_iff {K : Set ℂ} {ψ : ℂ → ℂ} {γ : ℝ} :
    IsExteriorConformalMap K ψ γ ↔
      BijOn ψ {w : ℂ | 1 < ‖w‖} Kᶜ ∧
        DifferentiableOn ℂ ψ {w : ℂ | 1 < ‖w‖} ∧
        0 < γ ∧
        Tendsto (fun w : ℂ ↦ ψ w / ((γ : ℂ) * w)) (cocompact ℂ) (𝓝 1) := by
  rfl

/-- An exterior conformal map maps `{w : ℂ | 1 < ‖w‖}` bijectively onto `Kᶜ`. -/
theorem IsExteriorConformalMap.bijOn {K : Set ℂ} {ψ : ℂ → ℂ} {γ : ℝ}
    (hψ : IsExteriorConformalMap K ψ γ) :
    BijOn ψ {w : ℂ | 1 < ‖w‖} Kᶜ :=
  hψ.1

/-- An exterior conformal map is complex differentiable on `{w : ℂ | 1 < ‖w‖}`. -/
theorem IsExteriorConformalMap.differentiableOn {K : Set ℂ} {ψ : ℂ → ℂ} {γ : ℝ}
    (hψ : IsExteriorConformalMap K ψ γ) :
    DifferentiableOn ℂ ψ {w : ℂ | 1 < ‖w‖} :=
  hψ.2.1

/-- The logarithmic capacity `γ` of an exterior conformal map is strictly positive. -/
theorem IsExteriorConformalMap.capacity_pos {K : Set ℂ} {ψ : ℂ → ℂ} {γ : ℝ}
    (hψ : IsExteriorConformalMap K ψ γ) :
    0 < γ :=
  hψ.2.2.1

/-- An exterior conformal map is normalized at infinity by `ψ w / (γ * w) → 1`. -/
theorem IsExteriorConformalMap.tendsto_div_cocompact {K : Set ℂ} {ψ : ℂ → ℂ} {γ : ℝ}
    (hψ : IsExteriorConformalMap K ψ γ) :
    Tendsto (fun w : ℂ ↦ ψ w / ((γ : ℂ) * w)) (cocompact ℂ) (𝓝 1) :=
  hψ.2.2.2

/-- The canonical exterior conformal map `w ↦ c + r * w` of the closed disk
`Metric.closedBall c r`. -/
noncomputable def diskExteriorMap (c : ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  c + (r : ℂ) * w

/-- Definitional formula for `Complex.diskExteriorMap`. -/
theorem diskExteriorMap_def (c : ℂ) (r : ℝ) :
    diskExteriorMap c r = fun w ↦ c + (r : ℂ) * w := by
  rfl

/-- Evaluation formula for `Complex.diskExteriorMap`. -/
@[simp, grind =]
theorem diskExteriorMap_apply (c : ℂ) (r : ℝ) (w : ℂ) :
    diskExteriorMap c r w = c + (r : ℂ) * w := by
  rfl

/-- The disk exterior map `Complex.diskExteriorMap c r` is entire. -/
theorem differentiable_diskExteriorMap (c : ℂ) (r : ℝ) :
    Differentiable ℂ (diskExteriorMap c r) :=
  (differentiable_id.const_mul (r : ℂ)).const_add c

/-- The disk exterior map `Complex.diskExteriorMap c r` is continuous on `ℂ`. -/
theorem continuous_diskExteriorMap (c : ℂ) (r : ℝ) :
    Continuous (diskExteriorMap c r) :=
  (differentiable_diskExteriorMap c r).continuous

/-- For every center `c : ℂ` and radius `0 < r`, the affine map `Complex.diskExteriorMap c r` is
an exterior conformal map of `Metric.closedBall c r` with logarithmic capacity `r`. -/
theorem isExteriorConformalMap_diskExteriorMap (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsExteriorConformalMap (closedBall c r) (diskExteriorMap c r) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨⟨?_, ?_, ?_⟩, (differentiable_diskExteriorMap c r).differentiableOn, hr, ?_⟩
  · intro w hw
    simp only [mem_ofPred_eq] at hw
    simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, diskExteriorMap_apply,
      add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, not_le]
    nlinarith
  · intro w₁ _ w₂ _ h
    simp only [diskExteriorMap_apply, add_right_inj, mul_eq_mul_left_iff, hrC, or_false] at h
    exact h
  · intro z hz
    simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
    refine ⟨(z - c) / (r : ℂ), ?_, ?_⟩
    · simp only [mem_ofPred_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (one_lt_div hr).2 hz
    · simp only [diskExteriorMap_apply, mul_div_cancel₀ _ hrC, add_sub_cancel]
  · have hinv : Tendsto (fun w : ℂ ↦ w⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have hlim : Tendsto (fun w : ℂ ↦ 1 + (c / (r : ℂ)) * w⁻¹) (cocompact ℂ) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (hinv.const_mul (c / (r : ℂ)))
    refine hlim.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
    have hw0 : w ≠ 0 := by simpa using hw
    simp only [diskExteriorMap_apply]
    field_simp
    ring

/-- No constant map is an exterior conformal map of any set `K ⊆ ℂ` (since it fails injectivity
on `{w : ℂ | 1 < ‖w‖}`). -/
theorem not_isExteriorConformalMap_const (K : Set ℂ) (a : ℂ) (γ : ℝ) :
    ¬ IsExteriorConformalMap K (fun _ ↦ a) γ := by
  intro h
  have h2 : (2 : ℂ) ∈ {w : ℂ | 1 < ‖w‖} := by norm_num
  have hneg2 : (-2 : ℂ) ∈ {w : ℂ | 1 < ‖w‖} := by norm_num
  have heq : (2 : ℂ) = -2 := h.bijOn.injOn h2 hneg2 rfl
  norm_num at heq

end ExteriorConformalMap

/-! ### 2. Faber Coefficients via Circle Integrals -/

section FaberCoeff

/-- The `j`-th Faber coefficient of `f : ℂ → ℂ` with respect to an exterior map `ψ : ℂ → ℂ`
along the circle `C(0, r)`, defined by
`(2 * π * I)⁻¹ * ∮ w in C(0, r), f (ψ w) / w ^ (j + 1)`. -/
noncomputable def faberCoeff (f ψ : ℂ → ℂ) (r : ℝ) (j : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, r), f (ψ w) / w ^ (j + 1)

/-- Definitional formula for `Complex.faberCoeff`. -/
theorem faberCoeff_def (f ψ : ℂ → ℂ) (r : ℝ) (j : ℕ) :
    faberCoeff f ψ r j = (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, r), f (ψ w) / w ^ (j + 1) := by
  rfl

/-- At radius `0`, every Faber coefficient vanishes. -/
@[simp, grind =]
theorem faberCoeff_zero_radius (f ψ : ℂ → ℂ) (j : ℕ) :
    faberCoeff f ψ 0 j = 0 := by
  simp [faberCoeff]

/-- Every Faber coefficient of the identically zero function vanishes. -/
@[simp, grind =]
theorem faberCoeff_zero_fun (ψ : ℂ → ℂ) (r : ℝ) (j : ℕ) :
    faberCoeff (fun _ ↦ 0) ψ r j = 0 := by
  simp [faberCoeff, circleIntegral]

/-- On any circle of nonzero radius `r ≠ 0`, the Faber coefficients of the constant function
`fun _ ↦ a` equal `a` for `j = 0` and `0` for `j ≥ 1`. -/
theorem faberCoeff_const (a : ℂ) (ψ : ℂ → ℂ) {r : ℝ} (hr : r ≠ 0) (j : ℕ) :
    faberCoeff (fun _ ↦ a) ψ r j = if j = 0 then a else 0 := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  cases j with
  | zero =>
    have hEq : (fun w : ℂ ↦ a / w ^ 1) = fun w ↦ a * (w - 0)⁻¹ := by
      ext w
      simp [div_eq_mul_inv]
    rw [faberCoeff, hEq, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_center_inv 0 hr]
    simp only [↓reduceIte]
    field_simp [h2piI]
  | succ k =>
    have hEq : (fun w : ℂ ↦ a / w ^ (k + 2)) = fun w ↦ a * (w - 0) ^ (-((k + 2 : ℕ) : ℤ)) := by
      ext w
      rw [sub_zero, zpow_neg, zpow_natCast, div_eq_mul_inv]
    have hne : (-((k + 2 : ℕ) : ℤ)) ≠ -1 := by omega
    rw [faberCoeff, hEq, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne hne 0 0 r]
    simp

/-- Congruence of `Complex.faberCoeff` for functions agreeing on `Metric.sphere 0 r` (`0 ≤ r`). -/
theorem faberCoeff_congr {f₁ f₂ ψ₁ ψ₂ : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : EqOn (f₁ ∘ ψ₁) (f₂ ∘ ψ₂) (sphere 0 r)) (j : ℕ) :
    faberCoeff f₁ ψ₁ r j = faberCoeff f₂ ψ₂ r j := by
  simp only [faberCoeff]
  congr 1
  refine circleIntegral.integral_congr hr fun w hw ↦ ?_
  have hw' := h hw
  simp only [Function.comp_apply] at hw'
  rw [hw']

private lemma circleIntegrable_div_pow_of_circleIntegrable {g : ℂ → ℂ} {r : ℝ} (hr : r ≠ 0)
    (hg : CircleIntegrable g 0 r) (j : ℕ) :
    CircleIntegrable (fun w : ℂ ↦ g w / w ^ (j + 1)) 0 r := by
  have h0 : (0 : ℂ) ∉ sphere (0 : ℂ) |r| := by
    simp [mem_sphere_iff_norm, eq_comm, hr]
  have hsub := hg.sub_zpow_smul (-((j + 1 : ℕ) : ℤ)) h0
  refine hsub.congr_codiscreteWithin ?_
  filter_upwards with w
  rw [sub_zero, zpow_neg, zpow_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Additivity of `Complex.faberCoeff` for circle-integrable pullbacks `f ∘ ψ` and `g ∘ ψ`. -/
theorem faberCoeff_add {f g ψ : ℂ → ℂ} {r : ℝ} (j : ℕ)
    (hf : CircleIntegrable (f ∘ ψ) 0 r) (hg : CircleIntegrable (g ∘ ψ) 0 r) :
    faberCoeff (fun z ↦ f z + g z) ψ r j = faberCoeff f ψ r j + faberCoeff g ψ r j := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hf' : CircleIntegrable (fun w : ℂ ↦ f (ψ w) / w ^ (j + 1)) 0 r :=
      circleIntegrable_div_pow_of_circleIntegrable hr hf j
    have hg' : CircleIntegrable (fun w : ℂ ↦ g (ψ w) / w ^ (j + 1)) 0 r :=
      circleIntegrable_div_pow_of_circleIntegrable hr hg j
    simp only [faberCoeff, add_div]
    rw [circleIntegral.integral_add hf' hg', mul_add]

/-- Scalar homogeneity of `Complex.faberCoeff` under pointwise scalar multiplication `a • f`. -/
@[simp, grind =]
theorem faberCoeff_smul (a : ℂ) (f ψ : ℂ → ℂ) (r : ℝ) (j : ℕ) :
    faberCoeff (a • f) ψ r j = a * faberCoeff f ψ r j := by
  simp only [faberCoeff, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    circleIntegral.integral_const_mul]
  ring

/-- **Cauchy modulus bound for Faber coefficients**: if `0 < r` and `‖f (ψ w)‖ ≤ M` on
`Metric.sphere 0 r`, then `‖faberCoeff f ψ r j‖ ≤ M / r ^ j`. -/
theorem norm_faberCoeff_le {f ψ : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ w ∈ sphere (0 : ℂ) r, ‖f (ψ w)‖ ≤ M) (j : ℕ) :
    ‖faberCoeff f ψ r j‖ ≤ M / r ^ j := by
  have hbound : ∀ w ∈ sphere (0 : ℂ) r, ‖f (ψ w) / w ^ (j + 1)‖ ≤ M / r ^ (j + 1) := by
    intro w hw
    have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm] using hw
    rw [norm_div, norm_pow, hwn]
    exact div_le_div_of_nonneg_right (hM w hw) (pow_nonneg hr.le _)
  have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hbound
  have hmul : r * (M / r ^ (j + 1)) = M / r ^ j := by
    rw [pow_succ']
    field_simp [hr.ne']
  simpa only [faberCoeff, smul_eq_mul, hmul] using hci

/-- Change-of-variables identity relating the circle integral of `f (c + r₀ * w) / w ^ (j + 1)`
over `C(0, r)` to the Cauchy derivative circle integral of `f` over `C(c, r₀ * r)`. -/
theorem circleIntegral_diskExteriorMap_div_pow (f : ℂ → ℂ) (c : ℂ) {r₀ r : ℝ} (hr₀ : r₀ ≠ 0)
    (j : ℕ) :
    (∮ w in C(0, r), f (diskExteriorMap c r₀ w) / w ^ (j + 1)) =
      (r₀ : ℂ) ^ j * ∮ z in C(c, r₀ * r), (1 / (z - c) ^ (j + 1)) • f z := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hr₀C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
    simp only [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hw_ne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr
    have hmap : diskExteriorMap c r₀ (circleMap 0 r θ) = circleMap c (r₀ * r) θ := by
      simp [diskExteriorMap, circleMap, mul_assoc]
    have hsub : circleMap c (r₀ * r) θ - c = (r₀ : ℂ) * circleMap 0 r θ := by
      simp [circleMap, mul_assoc]
    have hderiv : deriv (circleMap c (r₀ * r)) θ = (r₀ : ℂ) * deriv (circleMap 0 r) θ := by
      simp [deriv_circleMap, circleMap, mul_assoc]
    rw [hmap, hsub, hderiv]
    simp only [smul_eq_mul, one_div]
    rw [mul_pow, pow_succ]
    field_simp [hr₀C, hw_ne]
    ring

/-- **Disk Faber–Taylor coincidence**: for a function `f` complex differentiable on
`Metric.closedBall c R` and positive radii `0 < r₀`, `0 < r` with `r₀ * r ≤ R`, the `j`-th Faber
coefficient with respect to `Complex.diskExteriorMap c r₀` equals
`(r₀ ^ j / j!) * iteratedDeriv j f c`. -/
theorem faberCoeff_diskExteriorMap_eq_iteratedDeriv {f : ℂ → ℂ} {c : ℂ} {r₀ r R : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hR : r₀ * r ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (j : ℕ) :
    faberCoeff f (diskExteriorMap c r₀) r j =
      ((r₀ : ℂ) ^ j / (j.factorial : ℂ)) * iteratedDeriv j f c := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hf' : DifferentiableOn ℂ f (closedBall c (r₀ * r)) :=
    hf.mono (closedBall_subset_closedBall hR)
  have hcauchy := hf'.circleIntegral_one_div_sub_center_pow_smul (mul_pos hr₀ hr) j
  rw [faberCoeff, circleIntegral_diskExteriorMap_div_pow f c hr₀.ne' j, hcauchy]
  simp only [smul_eq_mul]
  field_simp [h2piI]

/-- Disk Faber–Taylor coincidence on an open ball `Metric.ball c R` when `r₀ * r < R`. -/
theorem faberCoeff_diskExteriorMap_eq_iteratedDeriv_of_ball {f : ℂ → ℂ} {c : ℂ} {r₀ r R : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hR : r₀ * r < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (j : ℕ) :
    faberCoeff f (diskExteriorMap c r₀) r j =
      ((r₀ : ℂ) ^ j / (j.factorial : ℂ)) * iteratedDeriv j f c :=
  faberCoeff_diskExteriorMap_eq_iteratedDeriv hr₀ hr le_rfl
    (hf.mono (closedBall_subset_ball hR)) j

/-- Contour-radius independence of disk Faber coefficients inside the domain of holomorphy. -/
theorem faberCoeff_diskExteriorMap_eq_of_le {f : ℂ → ℂ} {c : ℂ} {r₀ r₁ r₂ R : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hR₁ : r₀ * r₁ ≤ R) (hR₂ : r₀ * r₂ ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (j : ℕ) :
    faberCoeff f (diskExteriorMap c r₀) r₁ j = faberCoeff f (diskExteriorMap c r₀) r₂ j := by
  rw [faberCoeff_diskExteriorMap_eq_iteratedDeriv hr₀ hr₁ hR₁ hf j,
    faberCoeff_diskExteriorMap_eq_iteratedDeriv hr₀ hr₂ hR₂ hf j]

/-- **Shrunk-circle Faber coefficient scaling**: shrinking the disk radius from `r₀` to `ρ * r₀`
(`0 < ρ ≤ 1`) scales the `j`-th Faber coefficient by `ρ ^ j`. -/
theorem faberCoeff_diskExteriorMap_shrunk {f : ℂ → ℂ} {c : ℂ} {r₀ r R ρ : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hR : r₀ * r ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (j : ℕ) :
    faberCoeff f (diskExteriorMap c (ρ * r₀)) r j =
      (ρ : ℂ) ^ j * faberCoeff f (diskExteriorMap c r₀) r j := by
  have hR' : (ρ * r₀) * r ≤ R := by
    calc
      (ρ * r₀) * r = ρ * (r₀ * r) := mul_assoc ρ r₀ r
      _ ≤ 1 * (r₀ * r) := mul_le_mul_of_nonneg_right hρ1 (mul_pos hr₀ hr).le
      _ = r₀ * r := one_mul _
      _ ≤ R := hR
  rw [faberCoeff_diskExteriorMap_eq_iteratedDeriv (mul_pos hρ0 hr₀) hr hR' hf j,
    faberCoeff_diskExteriorMap_eq_iteratedDeriv hr₀ hr hR hf j]
  push_cast
  rw [mul_pow]
  ring

/-- **Shrunk-circle Faber coefficient monotonicity**: shrinking the disk radius from `r₀` to
`ρ * r₀` (`0 < ρ ≤ 1`) does not increase the modulus of any Faber coefficient. -/
theorem norm_faberCoeff_diskExteriorMap_shrunk_le {f : ℂ → ℂ} {c : ℂ} {r₀ r R ρ : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hR : r₀ * r ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (j : ℕ) :
    ‖faberCoeff f (diskExteriorMap c (ρ * r₀)) r j‖ ≤
      ‖faberCoeff f (diskExteriorMap c r₀) r j‖ := by
  rw [faberCoeff_diskExteriorMap_shrunk hr₀ hr hρ0 hρ1 hR hf j, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  calc
    ρ ^ j * ‖faberCoeff f (diskExteriorMap c r₀) r j‖ ≤
        1 * ‖faberCoeff f (diskExteriorMap c r₀) r j‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0.le hρ1) (norm_nonneg _)
    _ = ‖faberCoeff f (diskExteriorMap c r₀) r j‖ := one_mul _

end FaberCoeff

/-! ### 3. Faber Series Expansion and Kövari–Pommerenke Error Bounds -/

section FaberSeries

/-- A function `f : ℂ → ℂ` admits a *uniform Faber series expansion* on `K ⊆ ℂ` with polynomial
family `F : ℕ → ℂ[X]` and coefficients `a : ℕ → ℂ` if `(F j).natDegree ≤ j` for every `j` and the
partial sums `z ↦ ∑ j ∈ Finset.range k, a j * (F j).eval z` converge uniformly to `f` on `K`. -/
def HasUniformFaberSeries (K : Set ℂ) (f : ℂ → ℂ) (F : ℕ → ℂ[X]) (a : ℕ → ℂ) : Prop :=
  (∀ j, (F j).natDegree ≤ j) ∧
    TendstoUniformlyOn (fun k z ↦ ∑ j ∈ Finset.range k, a j * (F j).eval z) f atTop K

/-- Definitional formula for `Complex.HasUniformFaberSeries`. -/
theorem hasUniformFaberSeries_def (K : Set ℂ) (f : ℂ → ℂ) (F : ℕ → ℂ[X]) (a : ℕ → ℂ) :
    HasUniformFaberSeries K f F a =
      ((∀ j, (F j).natDegree ≤ j) ∧
        TendstoUniformlyOn (fun k z ↦ ∑ j ∈ Finset.range k, a j * (F j).eval z) f atTop K) := by
  rfl

/-- Logical equivalence unfolding `Complex.HasUniformFaberSeries`. -/
@[simp, grind =]
theorem hasUniformFaberSeries_iff {K : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ[X]} {a : ℕ → ℂ} :
    HasUniformFaberSeries K f F a ↔
      (∀ j, (F j).natDegree ≤ j) ∧
        TendstoUniformlyOn (fun k z ↦ ∑ j ∈ Finset.range k, a j * (F j).eval z) f atTop K := by
  rfl

/-- Degree bound for each polynomial in a uniform Faber series. -/
theorem HasUniformFaberSeries.natDegree_le {K : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ[X]} {a : ℕ → ℂ}
    (h : HasUniformFaberSeries K f F a) (j : ℕ) : (F j).natDegree ≤ j :=
  h.1 j

/-- Uniform convergence of the partial sums of a uniform Faber series on `K`. -/
theorem HasUniformFaberSeries.tendstoUniformlyOn {K : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ[X]}
    {a : ℕ → ℂ} (h : HasUniformFaberSeries K f F a) :
    TendstoUniformlyOn (fun k z ↦ ∑ j ∈ Finset.range k, a j * (F j).eval z) f atTop K :=
  h.2

/-- Pointwise convergence of a uniform Faber series at every point `z ∈ K`. -/
theorem HasUniformFaberSeries.tendsto_at {K : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ[X]} {a : ℕ → ℂ}
    (h : HasUniformFaberSeries K f F a) {z : ℂ} (hz : z ∈ K) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.range k, a j * (F j).eval z) atTop (𝓝 (f z)) :=
  h.tendstoUniformlyOn.tendsto_at hz

/-- Restricting a uniform Faber series to a subset `K' ⊆ K`. -/
theorem HasUniformFaberSeries.mono {K K' : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ[X]} {a : ℕ → ℂ}
    (h : HasUniformFaberSeries K f F a) (hsub : K' ⊆ K) :
    HasUniformFaberSeries K' f F a :=
  ⟨h.1, h.2.mono hsub⟩

/-- The `j`-th Faber polynomial of the closed disk `Metric.closedBall c r`, given by
`((r : ℂ)⁻¹ • (X - C c)) ^ j`. -/
noncomputable def diskFaberPoly (c : ℂ) (r : ℝ) (j : ℕ) : ℂ[X] :=
  ((r : ℂ)⁻¹ • (Polynomial.X - Polynomial.C c)) ^ j

/-- Definitional formula for `Complex.diskFaberPoly`. -/
theorem diskFaberPoly_def (c : ℂ) (r : ℝ) (j : ℕ) :
    diskFaberPoly c r j = ((r : ℂ)⁻¹ • (Polynomial.X - Polynomial.C c)) ^ j := by
  rfl

/-- The `0`-th disk Faber polynomial is `1`. -/
@[simp, grind =]
theorem diskFaberPoly_zero (c : ℂ) (r : ℝ) : diskFaberPoly c r 0 = 1 := by
  rw [diskFaberPoly, pow_zero]

/-- The `1`-st disk Faber polynomial is `(r : ℂ)⁻¹ • (X - C c)`. -/
@[simp, grind =]
theorem diskFaberPoly_one (c : ℂ) (r : ℝ) :
    diskFaberPoly c r 1 = (r : ℂ)⁻¹ • (Polynomial.X - Polynomial.C c) := by
  rw [diskFaberPoly, pow_one]

/-- Pointwise evaluation of the `j`-th disk Faber polynomial:
`(diskFaberPoly c r j).eval z = ((z - c) / r) ^ j`. -/
@[simp, grind =]
theorem eval_diskFaberPoly (c : ℂ) (r : ℝ) (j : ℕ) (z : ℂ) :
    (diskFaberPoly c r j).eval z = ((z - c) / (r : ℂ)) ^ j := by
  simp [diskFaberPoly, Polynomial.smul_eq_C_mul, div_eq_mul_inv, mul_comm]

/-- For nonzero radius `r ≠ 0`, the `j`-th disk Faber polynomial has exact degree `j`. -/
theorem natDegree_diskFaberPoly (c : ℂ) {r : ℝ} (hr : r ≠ 0) (j : ℕ) :
    (diskFaberPoly c r j).natDegree = j := by
  have hrC : ((r : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr)
  rw [diskFaberPoly, Polynomial.smul_eq_C_mul, natDegree_pow, natDegree_C_mul hrC,
    natDegree_X_sub_C, mul_one]

/-- Every disk Faber polynomial `diskFaberPoly c r j` has degree at most `j`. -/
theorem natDegree_diskFaberPoly_le (c : ℂ) (r : ℝ) (j : ℕ) :
    (diskFaberPoly c r j).natDegree ≤ j := by
  by_cases hr : r = 0
  · subst hr
    simp only [diskFaberPoly, Complex.ofReal_zero, inv_zero, zero_smul]
    cases j <;> simp
  · exact (natDegree_diskFaberPoly c hr j).le

/-- On `Metric.closedBall c r` (`0 < r`), every disk Faber polynomial has modulus at most `1`. -/
theorem norm_eval_diskFaberPoly_le_one {c : ℂ} {r : ℝ} (hr : 0 < r) (j : ℕ) {z : ℂ}
    (hz : z ∈ closedBall c r) :
    ‖(diskFaberPoly c r j).eval z‖ ≤ 1 := by
  rw [eval_diskFaberPoly, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hzc : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
  exact pow_le_one₀ (div_nonneg (norm_nonneg _) hr.le) ((div_le_one hr).2 hzc)

/-- The degree-`k` partial-sum polynomial `∑ j ∈ Finset.range (k + 1), C (a j) * F j` of a
Faber series with basis `F` and coefficients `a`. -/
noncomputable def faberPartialSum (F : ℕ → ℂ[X]) (a : ℕ → ℂ) (k : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C (a j) * F j

/-- Definitional formula for `Complex.faberPartialSum`. -/
theorem faberPartialSum_def (F : ℕ → ℂ[X]) (a : ℕ → ℂ) (k : ℕ) :
    faberPartialSum F a k = ∑ j ∈ Finset.range (k + 1), Polynomial.C (a j) * F j := by
  rfl

/-- Pointwise evaluation of `Complex.faberPartialSum`. -/
@[simp, grind =]
theorem eval_faberPartialSum (F : ℕ → ℂ[X]) (a : ℕ → ℂ) (k : ℕ) (z : ℂ) :
    (faberPartialSum F a k).eval z = ∑ j ∈ Finset.range (k + 1), a j * (F j).eval z := by
  rw [faberPartialSum, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- If `(F j).natDegree ≤ j` for every `j`, then `faberPartialSum F a k` has degree at most `k`. -/
theorem natDegree_faberPartialSum_le {F : ℕ → ℂ[X]} (hdeg : ∀ j, (F j).natDegree ≤ j)
    (a : ℕ → ℂ) (k : ℕ) :
    (faberPartialSum F a k).natDegree ≤ k := by
  refine (natDegree_sum_le (Finset.range (k + 1)) _).trans ?_
  refine Finset.sup_le fun j hj ↦ ?_
  exact (natDegree_C_mul_le (a j) (F j)).trans
    ((hdeg j).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- **Geometric bound and absolute summability of disk Faber coefficients**: if `f` is complex
differentiable on `Metric.ball c R` and `0 < r < R`, then its disk Faber coefficients on
`Metric.closedBall c r` are absolutely summable. -/
theorem summable_norm_faberCoeff_diskExteriorMap {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball c R)) :
    Summable (fun j ↦ ‖faberCoeff f (diskExteriorMap c r) 1 j‖) := by
  let s : ℝ := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hs : 0 < s := hr.trans hrs
  have hf_s : DifferentiableOn ℂ f (closedBall c s) := hf.mono (closedBall_subset_ball hsR)
  have hcomp_cont : ContinuousOn (fun w ↦ f (diskExteriorMap c r w)) (sphere (0 : ℂ) (s / r)) := by
    refine hf_s.continuousOn.comp (continuous_diskExteriorMap c r).continuousOn fun w hw ↦ ?_
    have hwn : ‖w‖ = s / r := by simpa [mem_sphere_zero_iff_norm] using hw
    have hdist : ‖diskExteriorMap c r w - c‖ = s := by
      simp only [diskExteriorMap_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, hwn]
      field_simp [hr.ne']
    rw [mem_closedBall, dist_eq_norm, hdist]
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) (s / r)).exists_bound_of_continuousOn hcomp_cont
  have hq0 : 0 ≤ r / s := div_nonneg hr.le hs.le
  have hq1 : r / s < 1 := (div_lt_one hs).2 hrs
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
  have hshift : faberCoeff f (diskExteriorMap c r) 1 j =
      faberCoeff f (diskExteriorMap c r) (s / r) j := by
    refine faberCoeff_diskExteriorMap_eq_of_le hr zero_lt_one (div_pos hs hr) ?_ ?_ hf_s j
    · linarith
    · rw [mul_div_cancel₀ _ hr.ne']
  rw [hshift]
  have hle := norm_faberCoeff_le (div_pos hs hr) hM j
  have heq : M / (s / r) ^ j = M * (r / s) ^ j := by
    rw [div_eq_mul_inv, ← inv_pow, inv_div]
  rwa [heq] at hle

/-- **Unconditional disk Faber–Taylor expansion theorem**: if `f` is complex differentiable on
`Metric.ball c R` and `0 < r < R`, then `f` admits a uniform Faber series expansion on
`Metric.closedBall c r` with respect to `Complex.diskFaberPoly c r` and
`Complex.faberCoeff f (Complex.diskExteriorMap c r) 1`. -/
theorem hasUniformFaberSeries_diskFaberPoly {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball c R)) :
    HasUniformFaberSeries (closedBall c r) f (diskFaberPoly c r)
      (faberCoeff f (diskExteriorMap c r) 1) := by
  refine ⟨natDegree_diskFaberPoly_le c r, ?_⟩
  let s : ℝ := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hs : 0 < s := hr.trans hrs
  let sNN : NNReal := ⟨s, hs.le⟩
  have hsNN : (sNN : ℝ) = s := rfl
  have hf_s : DifferentiableOn ℂ f (closedBall c sNN) :=
    hf.mono (closedBall_subset_ball (by simpa [hsNN] using hsR))
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f c sNN) c sNN :=
    hf_s.hasFPowerSeriesOnBall (NNReal.coe_pos.mp hs)
  have hterm : ∀ (j : ℕ) (z : ℂ),
      (cauchyPowerSeries f c sNN j fun _ ↦ z - c) =
        faberCoeff f (diskExteriorMap c r) 1 j * (diskFaberPoly c r j).eval z := by
    intro j z
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcauchy := hf_s.circleIntegral_one_div_sub_center_pow_smul (hsNN.symm ▸ hs) j
    have hcoeff : faberCoeff f (diskExteriorMap c r) 1 j =
        ((r : ℂ) ^ j / (j.factorial : ℂ)) * iteratedDeriv j f c :=
      faberCoeff_diskExteriorMap_eq_iteratedDeriv hr zero_lt_one (by simpa [hsNN] using hrs.le)
        hf_s j
    have hci_eq :
        (∮ w in C(c, (sNN : ℝ)), ((z - c) / (w - c)) ^ j • (w - c)⁻¹ • f w) =
          (z - c) ^ j * ∮ w in C(c, (sNN : ℝ)), (1 / (w - c) ^ (j + 1)) • f w := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr sNN.coe_nonneg fun w _ ↦ ?_
      simp only [smul_eq_mul, div_eq_mul_inv, mul_pow, one_mul, pow_succ, mul_inv]
      ring
    rw [cauchyPowerSeries_apply, smul_eq_mul, hci_eq, hcauchy, hcoeff, eval_diskFaberPoly]
    simp only [smul_eq_mul, div_pow]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp [h2piI, hrC]
  have hsum_eq : ∀ z ∈ closedBall c r,
      (∑' j : ℕ, faberCoeff f (diskExteriorMap c r) 1 j * (diskFaberPoly c r j).eval z) = f z := by
    intro z hz
    have hzc : ‖z - c‖ < s := lt_of_le_of_lt (by simpa [mem_closedBall, dist_eq_norm] using hz) hrs
    have hmem : z - c ∈ Metric.eball (0 : ℂ) (sNN : ENNReal) := by
      simpa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, hsNN] using hzc
    have hhas := hps.hasSum hmem
    simp only [add_sub_cancel, hterm] at hhas
    exact hhas.tsum_eq
  have hu : TendstoUniformlyOn
      (fun k z ↦ ∑ j ∈ Finset.range k,
        faberCoeff f (diskExteriorMap c r) 1 j * (diskFaberPoly c r j).eval z)
      (fun z ↦ ∑' j : ℕ, faberCoeff f (diskExteriorMap c r) 1 j * (diskFaberPoly c r j).eval z)
      atTop (closedBall c r) :=
    tendstoUniformlyOn_tsum_nat
      (summable_norm_faberCoeff_diskExteriorMap hr hrR hf)
      (f := fun j z ↦ faberCoeff f (diskExteriorMap c r) 1 j * (diskFaberPoly c r j).eval z)
      (s := closedBall c r) fun j z hz ↦ by
        rw [norm_mul]
        calc
          ‖faberCoeff f (diskExteriorMap c r) 1 j‖ * ‖(diskFaberPoly c r j).eval z‖ ≤
              ‖faberCoeff f (diskExteriorMap c r) 1 j‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_eval_diskFaberPoly_le_one hr j hz) (norm_nonneg _)
          _ = ‖faberCoeff f (diskExteriorMap c r) 1 j‖ := mul_one _
  exact hu.congr_right fun z hz ↦ hsum_eq z hz

/-- **Kövari–Pommerenke uniform polynomial approximation bound**: if `f` has a uniform Faber
series on `K` with uniformly bounded basis `‖(F j).eval z‖ ≤ C` on `K` and absolutely summable
coefficients `a`, then the degree-`≤ k` partial sum `faberPartialSum F a k` satisfies
`‖f z - (faberPartialSum F a k).eval z‖ ≤ C * ∑' j, ‖a (k + 1 + j)‖` for every `z ∈ K`. -/
theorem norm_sub_eval_faberPartialSum_le {K : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ[X]} {a : ℕ → ℂ}
    {C : ℝ} (hF : HasUniformFaberSeries K f F a)
    (hFC : ∀ j, ∀ z ∈ K, ‖(F j).eval z‖ ≤ C)
    (ha : Summable (fun j ↦ ‖a j‖)) (k : ℕ) {z : ℂ} (hz : z ∈ K) :
    ‖f z - (faberPartialSum F a k).eval z‖ ≤ C * ∑' j : ℕ, ‖a (k + 1 + j)‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hFC 0 z hz)
  have hterm_le : ∀ j, ‖a j * (F j).eval z‖ ≤ C * ‖a j‖ := fun j ↦ by
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hFC j z hz) (norm_nonneg _)
  have hsumm_norm : Summable (fun j ↦ ‖a j * (F j).eval z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (ha.mul_left C)
  have hsumm : Summable (fun j ↦ a j * (F j).eval z) := hsumm_norm.of_norm
  have hfz : f z = ∑' j, a j * (F j).eval z :=
    tendsto_nhds_unique (hF.tendsto_at hz) hsumm.hasSum.tendsto_sum_nat
  have hsplit : ∑ j ∈ Finset.range (k + 1), a j * (F j).eval z +
      ∑' j, a (k + 1 + j) * (F (k + 1 + j)).eval z = ∑' j, a j * (F j).eval z := by
    simpa only [add_comm (k + 1)] using hsumm.sum_add_tsum_nat_add (k + 1)
  have hsub : f z - (faberPartialSum F a k).eval z =
      ∑' j, a (k + 1 + j) * (F (k + 1 + j)).eval z := by
    rw [hfz, eval_faberPartialSum, ← hsplit, add_sub_cancel_left]
  rw [hsub]
  have hshift_norm : Summable (fun j ↦ ‖a (k + 1 + j) * (F (k + 1 + j)).eval z‖) := by
    simpa only [add_comm (k + 1)] using (summable_nat_add_iff (k + 1)).2 hsumm_norm
  have hshift_a : Summable (fun j ↦ ‖a (k + 1 + j)‖) := by
    simpa only [add_comm (k + 1)] using (summable_nat_add_iff (k + 1)).2 ha
  calc
    ‖∑' j, a (k + 1 + j) * (F (k + 1 + j)).eval z‖ ≤
        ∑' j, ‖a (k + 1 + j) * (F (k + 1 + j)).eval z‖ :=
      norm_tsum_le_tsum_norm hshift_norm
    _ ≤ ∑' j, C * ‖a (k + 1 + j)‖ :=
      hshift_norm.tsum_le_tsum (fun j ↦ hterm_le (k + 1 + j)) (hshift_a.mul_left C)
    _ = C * ∑' j, ‖a (k + 1 + j)‖ := tsum_mul_left

/-- **Geometric Kövari–Pommerenke uniform error bound**: when the Faber coefficients satisfy
`‖a j‖ ≤ M * q ^ j` with `0 ≤ q < 1`, the degree-`≤ k` partial sum `faberPartialSum F a k`
approximates `f` uniformly on `K` with error at most `C * M * q ^ (k + 1) / (1 - q)`. -/
theorem norm_sub_eval_faberPartialSum_le_geometric {K : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ[X]}
    {a : ℕ → ℂ} {C M q : ℝ} (hF : HasUniformFaberSeries K f F a)
    (hFC : ∀ j, ∀ z ∈ K, ‖(F j).eval z‖ ≤ C)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : ∀ j, ‖a j‖ ≤ M * q ^ j) (k : ℕ) {z : ℂ} (hz : z ∈ K) :
    ‖f z - (faberPartialSum F a k).eval z‖ ≤ C * M * q ^ (k + 1) / (1 - q) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hFC 0 z hz)
  have hgeom : Summable (fun j : ℕ ↦ q ^ j) := summable_geometric_of_lt_one hq0 hq1
  have hsumm_a : Summable (fun j ↦ ‖a j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha (hgeom.mul_left M)
  have htail_le : (∑' j : ℕ, ‖a (k + 1 + j)‖) ≤ M * q ^ (k + 1) / (1 - q) := by
    have hshift : Summable (fun j : ℕ ↦ ‖a (k + 1 + j)‖) := by
      simpa only [add_comm (k + 1)] using (summable_nat_add_iff (k + 1)).2 hsumm_a
    have hdom : Summable (fun j : ℕ ↦ M * q ^ (k + 1) * q ^ j) :=
      hgeom.mul_left (M * q ^ (k + 1))
    calc
      (∑' j : ℕ, ‖a (k + 1 + j)‖) ≤ ∑' j : ℕ, M * q ^ (k + 1) * q ^ j :=
        hshift.tsum_le_tsum (fun j ↦ by
          simpa [pow_add, mul_assoc] using ha (k + 1 + j)) hdom
      _ = M * q ^ (k + 1) * ∑' j : ℕ, q ^ j := tsum_mul_left
      _ = M * q ^ (k + 1) * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
      _ = M * q ^ (k + 1) / (1 - q) := by rw [div_eq_mul_inv]
  calc
    ‖f z - (faberPartialSum F a k).eval z‖ ≤ C * ∑' j : ℕ, ‖a (k + 1 + j)‖ :=
      norm_sub_eval_faberPartialSum_le hF hFC hsumm_a k hz
    _ ≤ C * (M * q ^ (k + 1) / (1 - q)) := mul_le_mul_of_nonneg_left htail_le hC
    _ = C * M * q ^ (k + 1) / (1 - q) := by ring

/-- Existential polynomial-approximation form of the Kövari–Pommerenke bound: every function with
a uniform Faber series and bounded basis admits a polynomial of degree `≤ k` with uniform error at
most `C * ∑' j, ‖a (k + 1 + j)‖` on `K`. -/
theorem exists_poly_norm_sub_le_of_hasUniformFaberSeries {K : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ[X]}
    {a : ℕ → ℂ} {C : ℝ} (hF : HasUniformFaberSeries K f F a)
    (hFC : ∀ j, ∀ z ∈ K, ‖(F j).eval z‖ ≤ C)
    (ha : Summable (fun j ↦ ‖a j‖)) (k : ℕ) :
    ∃ p : ℂ[X], p.natDegree ≤ k ∧ ∀ z ∈ K, ‖f z - p.eval z‖ ≤ C * ∑' j : ℕ, ‖a (k + 1 + j)‖ :=
  ⟨faberPartialSum F a k, natDegree_faberPartialSum_le hF.natDegree_le a k,
    fun _ hz ↦ norm_sub_eval_faberPartialSum_le hF hFC ha k hz⟩

/-- **Unconditional geometric polynomial approximation on disks**: if `f` is complex differentiable
on `Metric.ball c R`, `0 < r < s < R`, and `‖f z‖ ≤ M` on `Metric.sphere c s`, then for every
`k : ℕ` there exists a polynomial `p : ℂ[X]` of degree `≤ k` such that
`‖f z - p.eval z‖ ≤ M * (r / s) ^ (k + 1) / (1 - r / s)` for all `z ∈ Metric.closedBall c r`. -/
theorem exists_poly_norm_sub_le_of_differentiableOn_ball {f : ℂ → ℂ} {c : ℂ} {r s R M : ℝ}
    (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hM : ∀ z ∈ sphere c s, ‖f z‖ ≤ M) (k : ℕ) :
    ∃ p : ℂ[X], p.natDegree ≤ k ∧
      ∀ z ∈ closedBall c r, ‖f z - p.eval z‖ ≤ M * (r / s) ^ (k + 1) / (1 - r / s) := by
  have hs : 0 < s := hr.trans hrs
  have hf_s : DifferentiableOn ℂ f (closedBall c s) := hf.mono (closedBall_subset_ball hsR)
  have hF := hasUniformFaberSeries_diskFaberPoly hr (hrs.trans hsR) hf
  have hcoeff_bound : ∀ j : ℕ, ‖faberCoeff f (diskExteriorMap c r) 1 j‖ ≤ M * (r / s) ^ j := by
    intro j
    have hshift : faberCoeff f (diskExteriorMap c r) 1 j =
        faberCoeff f (diskExteriorMap c r) (s / r) j :=
      faberCoeff_diskExteriorMap_eq_of_le hr zero_lt_one (div_pos hs hr)
        (by linarith) (by rw [mul_div_cancel₀ _ hr.ne']) hf_s j
    rw [hshift]
    have hM' : ∀ w ∈ sphere (0 : ℂ) (s / r), ‖f (diskExteriorMap c r w)‖ ≤ M := by
      intro w hw
      refine hM (diskExteriorMap c r w) ?_
      have hwn : ‖w‖ = s / r := by simpa [mem_sphere_zero_iff_norm] using hw
      simp only [mem_sphere, dist_eq_norm, diskExteriorMap_apply, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le, hwn]
      field_simp [hr.ne']
    have hle := norm_faberCoeff_le (div_pos hs hr) hM' j
    have heq : M / (s / r) ^ j = M * (r / s) ^ j := by
      rw [div_eq_mul_inv, ← inv_pow, inv_div]
    rwa [heq] at hle
  refine ⟨faberPartialSum (diskFaberPoly c r) (faberCoeff f (diskExteriorMap c r) 1) k,
    natDegree_faberPartialSum_le hF.natDegree_le _ k, fun z hz ↦ ?_⟩
  simpa only [one_mul] using norm_sub_eval_faberPartialSum_le_geometric hF
    (fun j _ hz' ↦ norm_eval_diskFaberPoly_le_one hr j hz')
    (div_nonneg hr.le hs.le) ((div_lt_one hs).2 hrs) hcoeff_bound k hz

end FaberSeries

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact Faber coefficients of `Complex.exp` on the closed unit disk:
`faberCoeff Complex.exp (diskExteriorMap 0 1) 1 j = (j.factorial : ℂ)⁻¹`. -/
theorem faberCoeff_exp_diskExteriorMap (j : ℕ) :
    faberCoeff Complex.exp (diskExteriorMap 0 1) 1 j = (j.factorial : ℂ)⁻¹ := by
  have hderiv : iteratedDeriv j Complex.exp 0 = 1 := by
    have h := congrFun (iteratedDeriv_cexp_const_mul j 1) 0
    simpa using h
  rw [faberCoeff_diskExteriorMap_eq_iteratedDeriv (R := 1) zero_lt_one zero_lt_one
    (by norm_num) Complex.differentiable_exp.differentiableOn j, hderiv]
  simp

/-- The `0`-th Faber coefficient of `Complex.exp` on the closed unit disk equals `1`. -/
theorem faberCoeff_exp_diskExteriorMap_zero :
    faberCoeff Complex.exp (diskExteriorMap 0 1) 1 0 = 1 := by
  simp [faberCoeff_exp_diskExteriorMap]

/-- The `1`-st Faber coefficient of `Complex.exp` on the closed unit disk equals `1`. -/
theorem faberCoeff_exp_diskExteriorMap_one :
    faberCoeff Complex.exp (diskExteriorMap 0 1) 1 1 = 1 := by
  simp [faberCoeff_exp_diskExteriorMap]

/-- Concrete positive witness for `Complex.HasUniformFaberSeries`: `Complex.exp` admits a
uniform Faber series on the closed unit disk `Metric.closedBall 0 1`. -/
theorem hasUniformFaberSeries_exp_closedBall :
    HasUniformFaberSeries (closedBall (0 : ℂ) 1) Complex.exp (diskFaberPoly 0 1)
      (faberCoeff Complex.exp (diskExteriorMap 0 1) 1) :=
  hasUniformFaberSeries_diskFaberPoly zero_lt_one one_lt_two
    Complex.differentiable_exp.differentiableOn

/-- Concrete negative witness for `Complex.HasUniformFaberSeries`: the discontinuous indicator
function of `{0}` admits no uniform Faber series on `Metric.closedBall 0 1`. -/
theorem not_hasUniformFaberSeries_indicator_zero (F : ℕ → ℂ[X]) (a : ℕ → ℂ) :
    ¬ HasUniformFaberSeries (closedBall (0 : ℂ) 1)
      (Set.indicator {(0 : ℂ)} (fun _ ↦ (1 : ℂ))) F a := by
  intro hF
  have hcont : ContinuousOn (Set.indicator {(0 : ℂ)} (fun _ ↦ (1 : ℂ))) (closedBall (0 : ℂ) 1) := by
    refine hF.tendstoUniformlyOn.continuousOn
      (Eventually.frequently (Eventually.of_forall fun k ↦ ?_))
    have hpoly : (fun z : ℂ ↦ ∑ j ∈ Finset.range k, a j * (F j).eval z) =
        (∑ j ∈ Finset.range k, Polynomial.C (a j) * F j).eval := by
      ext z
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp
    rw [hpoly]
    exact (∑ j ∈ Finset.range k, Polynomial.C (a j) * F j).continuousOn
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop
      (𝓝[closedBall (0 : ℂ) 1] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have hreal : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hc : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa using hc
    · simp only [mem_closedBall, dist_zero_right, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by norm_cast; omega)
  have hval := (hcont 0 h0).tendsto.comp hlim
  have hzero : (fun n : ℕ ↦ Set.indicator {(0 : ℂ)} (fun _ ↦ (1 : ℂ)) (((n + 1 : ℕ) : ℂ)⁻¹)) =
      fun _ ↦ (0 : ℂ) := by
    ext n
    have hne : (((n + 1 : ℕ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    exact Set.indicator_of_notMem hne _
  rw [Function.comp_def, hzero] at hval
  have heq : (0 : ℂ) = Set.indicator {(0 : ℂ)} (fun _ ↦ (1 : ℂ)) 0 :=
    tendsto_nhds_unique tendsto_const_nhds hval
  simp at heq

end Witnesses

end Complex
