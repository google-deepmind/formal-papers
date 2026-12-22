module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.TrustRegion.QuadraticModel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Hilbert-Space Adaptive Cubic Regularization Convergence Theory

Global first-order convergence theory for Adaptive Regularization using Cubics (ARCs) on arbitrary
real inner product and Hilbert spaces, supporting arbitrary quasi-Newton Hessian approximations
`B_k : X →L[ℝ] X` (possibly indefinite and non-symmetric) and shape-changing cubic regularizers
`Phi_k : X → ℝ` equivalent to the Hilbert norm:

1. **Cubic model and ARCs update functions** (`PaperLib.Optimization.hilbertCubicModel`,
   `PaperLib.Optimization.arcsRatio`, `PaperLib.Optimization.arcsNextTheta`,
   `PaperLib.Optimization.arcsNextMu`): exact signed actual-to-model reduction ratio
   `(f x - f (x + s)) / (-mVal)`, iterate acceptance rule, and regularization-parameter update
   with positive-mu invariance.
2. **Cauchy decrease and step bounds** (`PaperLib.Optimization.cauchy_decrease_hilbertCubicModel`,
   `PaperLib.Optimization.cauchy_decrease_hilbertCubicModel_of_isMin`,
   `PaperLib.Optimization.norm_step_le_of_hilbertCubicModel_nonpos`,
   `PaperLib.Optimization.one_sub_arcsRatio_le_of_osc`): quantitative model reduction along the
   negative-gradient ray, cubic-coercivity step upper bound, and ratio-residual Taylor bound.
3. **Global first-order convergence** (`PaperLib.Optimization.hilbert_arcs_liminf_eq_zero`,
   `PaperLib.Optimization.hilbert_arcs_liminf_eq_zero_of_isMin`,
   `PaperLib.Optimization.hilbert_arcs_tendsto_zero`,
   `PaperLib.Optimization.hilbert_arcs_tendsto_zero_of_isMin`): Cartis–Gould–Toint
   `liminf ‖g_k‖ = 0` convergence on general real Hilbert spaces (without finite-dimensional
   compactness or uniform gradient continuity) and full-sequence convergence `‖g_k‖ → 0` under
   uniform continuity along step-vanishing subsequences.
4. **Sharpness properties**: necessity of the negative sign in `arcsRatio` (showing
   `(f x - f (x + s)) / m_k s < 0` on decreasing quadratic steps) and of the expansion condition
   `2 < gamma1 + gamma2` (constant `mu_k` stagnation at a non-stationary point when
   `gamma1 = gamma2 = 1`).

## Main declarations

- **ARCs definitions**: `PaperLib.Optimization.hilbertCubicModel`,
  `PaperLib.Optimization.hilbertCubicModel_def`, `PaperLib.Optimization.hilbertCubicModel_zero`,
  `PaperLib.Optimization.hilbertCubicModel_zero_of_map_zero`, `PaperLib.Optimization.arcsRatio`,
  `PaperLib.Optimization.arcsRatio_def`, `PaperLib.Optimization.arcsRatio_zero_model`,
  `PaperLib.Optimization.arcsRatio_zero_step`, `PaperLib.Optimization.arcsNextTheta`,
  `PaperLib.Optimization.arcsNextTheta_def`, `PaperLib.Optimization.arcsNextTheta_of_le`,
  `PaperLib.Optimization.arcsNextTheta_of_lt`, `PaperLib.Optimization.arcsNextMu`,
  `PaperLib.Optimization.arcsNextMu_def`, `PaperLib.Optimization.arcsNextMu_of_gt`,
  `PaperLib.Optimization.arcsNextMu_of_mem_Icc`, `PaperLib.Optimization.arcsNextMu_of_lt`,
  `PaperLib.Optimization.arcsNextMu_pos`.
- **Cauchy decrease and step bounds**: `PaperLib.Optimization.cauchy_decrease_hilbertCubicModel`,
  `PaperLib.Optimization.cauchy_decrease_hilbertCubicModel_of_isMin`,
  `PaperLib.Optimization.norm_step_le_of_hilbertCubicModel_nonpos`,
  `PaperLib.Optimization.one_sub_arcsRatio_le_of_osc`.
- **Global convergence**: `PaperLib.Optimization.hilbert_arcs_liminf_eq_zero`,
  `PaperLib.Optimization.hilbert_arcs_liminf_eq_zero_of_isMin`,
  `PaperLib.Optimization.hilbert_arcs_tendsto_zero`,
  `PaperLib.Optimization.hilbert_arcs_tendsto_zero_of_isMin`.

## References

- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer, New York, 2006,
  doi:10.1007/978-0-387-40065-5.
- Yu. Nesterov, *Lectures on Convex Optimization*, Springer, Cham, 2018,
  doi:10.1007/978-3-319-91578-4.
- C. Cartis, N. I. M. Gould, and P. L. Toint, *Adaptive cubic regularisation methods for
  unconstrained optimization. Part I: motivation, convergence and numerical results*, Math. Program.
  (2009), doi:10.1007/s10107-009-0286-5.
- Yu. E. Nesterov and B. T. Polyak, *Cubic regularization of Newton method and its global
  performance*, Math. Program. (2006), doi:10.1007/s10107-006-0706-8.
* Aditya Ranganath, Mukesh Singhal, Roummel Marcia, *Symmetric Rank-One Quasi-Newton Methods for
  Deep Learning Using Cubic Regularization*, arXiv:2502.12298 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Set Optimization
open scoped Gradient InnerProductSpace Topology

namespace PaperLib.Optimization

section ARCsDefs

section CubicModel

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Hilbert-space cubic regularization model at a point with value `f0`, gradient `g`,
curvature operator `B`, regularizer `phi`, and regularization weight `mu`, evaluated at step
`s`. -/
noncomputable def hilbertCubicModel (f0 : ℝ) (g : X) (B : X →L[ℝ] X)
    (phi : X → ℝ) (mu : ℝ) (s : X) : ℝ :=
  f0 + ⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪s, B s⟫_ℝ + (mu / 3) * (phi s) ^ 3

/-- Definitional unfolding of `PaperLib.Optimization.hilbertCubicModel`. -/
lemma hilbertCubicModel_def (f0 : ℝ) (g : X) (B : X →L[ℝ] X)
    (phi : X → ℝ) (mu : ℝ) (s : X) :
    hilbertCubicModel f0 g B phi mu s =
      f0 + ⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪s, B s⟫_ℝ + (mu / 3) * (phi s) ^ 3 := by
  rfl

/-- Evaluation of `PaperLib.Optimization.hilbertCubicModel` at step `0`. -/
@[simp, grind =]
lemma hilbertCubicModel_zero (f0 : ℝ) (g : X) (B : X →L[ℝ] X)
    (phi : X → ℝ) (mu : ℝ) :
    hilbertCubicModel f0 g B phi mu 0 = f0 + (mu / 3) * (phi 0) ^ 3 := by
  simp [hilbertCubicModel]

/-- Evaluation of `PaperLib.Optimization.hilbertCubicModel` at step `0` when `phi 0 = 0`. -/
lemma hilbertCubicModel_zero_of_map_zero {phi : X → ℝ} (hphi : phi 0 = 0)
    (f0 : ℝ) (g : X) (B : X →L[ℝ] X) (mu : ℝ) :
    hilbertCubicModel f0 g B phi mu 0 = f0 := by
  simp [hphi]

end CubicModel

section RatioAndTheta

/-- Signed actual-to-model reduction ratio `(f x - f (x + s)) / (-mVal)` for an ARCs trial
step `s` with zero-centered model value `mVal`. Defaults to `0` when `mVal = 0`. -/
noncomputable def arcsRatio {X : Type*} [Add X] (f : X → ℝ) (x : X) (mVal : ℝ) (s : X) : ℝ :=
  (f x - f (x + s)) / (-mVal)

/-- Definitional unfolding of `PaperLib.Optimization.arcsRatio`. -/
lemma arcsRatio_def {X : Type*} [Add X] (f : X → ℝ) (x : X) (mVal : ℝ) (s : X) :
    arcsRatio f x mVal s = (f x - f (x + s)) / (-mVal) := by
  rfl

/-- Totalized-value guard: `PaperLib.Optimization.arcsRatio` vanishes when `mVal = 0`. -/
@[simp, grind =]
lemma arcsRatio_zero_model {X : Type*} [Add X] (f : X → ℝ) (x s : X) :
    arcsRatio f x 0 s = 0 := by
  simp [arcsRatio]

/-- `PaperLib.Optimization.arcsRatio` vanishes when the trial step `s = 0`. -/
@[simp, grind =]
lemma arcsRatio_zero_step {X : Type*} [AddZeroClass X] (f : X → ℝ) (x : X) (mVal : ℝ) :
    arcsRatio f x mVal 0 = 0 := by
  simp [arcsRatio]

/-- ARCs iterate update: accepts `x + s` when `eta1 ≤ rho` and retains `x` otherwise. -/
noncomputable def arcsNextTheta {X : Type*} [Add X] (x s : X) (eta1 rho : ℝ) : X :=
  if eta1 ≤ rho then x + s else x

/-- Definitional unfolding of `PaperLib.Optimization.arcsNextTheta`. -/
lemma arcsNextTheta_def {X : Type*} [Add X] (x s : X) (eta1 rho : ℝ) :
    arcsNextTheta x s eta1 rho = if eta1 ≤ rho then x + s else x := by
  rfl

/-- Acceptance branch for `PaperLib.Optimization.arcsNextTheta` when `eta1 ≤ rho`. -/
@[simp, grind =]
lemma arcsNextTheta_of_le {X : Type*} [Add X] {x s : X} {eta1 rho : ℝ} (h : eta1 ≤ rho) :
    arcsNextTheta x s eta1 rho = x + s :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Rejection branch for `PaperLib.Optimization.arcsNextTheta` when `rho < eta1`. -/
@[simp, grind =]
lemma arcsNextTheta_of_lt {X : Type*} [Add X] {x s : X} {eta1 rho : ℝ} (h : rho < eta1) :
    arcsNextTheta x s eta1 rho = x :=
  ite_eq_right_of_eq_false _ _ (eq_false h.not_ge)

end RatioAndTheta

section RegularizationUpdate

/-- ARCs regularization-parameter update: halves `mu` when `eta2 < rho`, sets
`(1 / 2) * mu * (1 + gamma1)` when `eta1 ≤ rho ≤ eta2`, and sets `(1 / 2) * mu * (gamma1 + gamma2)`
when `rho < eta1` (with `rho ≤ eta2`). -/
noncomputable def arcsNextMu (mu gamma1 gamma2 eta1 eta2 rho : ℝ) : ℝ :=
  if eta2 < rho then (1 / 2 : ℝ) * mu
  else if eta1 ≤ rho then (1 / 2 : ℝ) * mu * (1 + gamma1)
  else (1 / 2 : ℝ) * mu * (gamma1 + gamma2)

/-- Definitional unfolding of `PaperLib.Optimization.arcsNextMu`. -/
lemma arcsNextMu_def (mu gamma1 gamma2 eta1 eta2 rho : ℝ) :
    arcsNextMu mu gamma1 gamma2 eta1 eta2 rho =
      if eta2 < rho then (1 / 2 : ℝ) * mu
      else if eta1 ≤ rho then (1 / 2 : ℝ) * mu * (1 + gamma1)
      else (1 / 2 : ℝ) * mu * (gamma1 + gamma2) := by
  rfl

/-- Very successful branch of `PaperLib.Optimization.arcsNextMu` when `eta2 < rho`. -/
@[simp, grind =]
lemma arcsNextMu_of_gt {mu gamma1 gamma2 eta1 eta2 rho : ℝ} (h : eta2 < rho) :
    arcsNextMu mu gamma1 gamma2 eta1 eta2 rho = (1 / 2 : ℝ) * mu :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Successful branch of `PaperLib.Optimization.arcsNextMu` when `eta1 ≤ rho ≤ eta2`. -/
@[simp, grind =]
lemma arcsNextMu_of_mem_Icc {mu gamma1 gamma2 eta1 eta2 rho : ℝ}
    (h1 : eta1 ≤ rho) (h2 : rho ≤ eta2) :
    arcsNextMu mu gamma1 gamma2 eta1 eta2 rho = (1 / 2 : ℝ) * mu * (1 + gamma1) := by
  rw [arcsNextMu_def, ite_eq_right_of_eq_false _ _ (eq_false h2.not_gt),
    ite_eq_left_of_eq_true _ _ (eq_true h1)]

/-- Unsuccessful (rejected) branch of `PaperLib.Optimization.arcsNextMu` when `rho < eta1` and
`rho ≤ eta2`. -/
@[simp, grind =]
lemma arcsNextMu_of_lt {mu gamma1 gamma2 eta1 eta2 rho : ℝ}
    (h1 : rho < eta1) (h2 : rho ≤ eta2) :
    arcsNextMu mu gamma1 gamma2 eta1 eta2 rho = (1 / 2 : ℝ) * mu * (gamma1 + gamma2) := by
  rw [arcsNextMu_def, ite_eq_right_of_eq_false _ _ (eq_false h2.not_gt),
    ite_eq_right_of_eq_false _ _ (eq_false h1.not_ge)]

/-- Positivity of `PaperLib.Optimization.arcsNextMu` under `0 < mu`, `0 < gamma1`, and
`gamma1 ≤ gamma2`. -/
lemma arcsNextMu_pos {mu gamma1 gamma2 eta1 eta2 rho : ℝ}
    (hmu : 0 < mu) (hg1 : 0 < gamma1) (hg12 : gamma1 ≤ gamma2) :
    0 < arcsNextMu mu gamma1 gamma2 eta1 eta2 rho := by
  rw [arcsNextMu_def]
  split_ifs
  · positivity
  · positivity
  · have hsum : 0 < gamma1 + gamma2 := by linarith
    positivity

private lemma half_mul_le_arcsNextMu {mu gamma1 gamma2 eta1 eta2 rho : ℝ}
    (hmu : 0 < mu) (hg1 : 0 < gamma1) (hsum : 2 < gamma1 + gamma2) :
    (1 / 2 : ℝ) * mu ≤ arcsNextMu mu gamma1 gamma2 eta1 eta2 rho := by
  rw [arcsNextMu_def]
  split_ifs
  · exact le_rfl
  · nlinarith
  · nlinarith

end RegularizationUpdate

end ARCsDefs

section CauchyAndStepBounds

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma cube_mono {a b : ℝ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have hnn : 0 ≤ (b - a) * ((b + a / 2) ^ 2 + (3 / 4 : ℝ) * a ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h) (by positivity)
  linarith [show b ^ 3 - a ^ 3 = (b - a) * ((b + a / 2) ^ 2 + (3 / 4 : ℝ) * a ^ 2) by ring]

private lemma inner_apply_le_opNorm_mul_sq (B : X →L[ℝ] X) {kappaB : ℝ} (hB : ‖B‖ ≤ kappaB)
    (v : X) : |⟪v, B v⟫_ℝ| ≤ kappaB * ‖v‖ ^ 2 := by
  calc |⟪v, B v⟫_ℝ| ≤ ‖v‖ * ‖B v‖ := abs_real_inner_le_norm v (B v)
    _ ≤ ‖v‖ * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg v)
    _ = ‖B‖ * ‖v‖ ^ 2 := by ring
    _ ≤ kappaB * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)

/-- **Cauchy decrease for Hilbert-space cubic models**: if `phi v ≤ c2 * ‖v‖`, `‖B‖ ≤ kappaB`,
`0 < mu`, and `s` is at least as good as every point on the negative-gradient ray
`{-t • g | t ≥ 0}`, then with
`t = min (1 / (2 * (kappaB + 1))) (1 / √(4 * mu * c2 ^ 3 * ‖g‖ + 1))` we have `0 < t` and
`-hilbertCubicModel 0 g B phi mu s ≥ (1 / 2) * t * ‖g‖ ^ 2`. -/
theorem cauchy_decrease_hilbertCubicModel {g : X} {B : X →L[ℝ] X} {phi : X → ℝ}
    {mu kappaB c2 : ℝ} {s : X} (hc2 : 0 < c2) (hphi : ∀ v, phi v ≤ c2 * ‖v‖)
    (hkappaB : 0 ≤ kappaB) (hB : ‖B‖ ≤ kappaB) (hmu : 0 < mu)
    (hray : ∀ t : ℝ, 0 ≤ t →
      hilbertCubicModel 0 g B phi mu s ≤ hilbertCubicModel 0 g B phi mu (-t • g)) :
    let t := min (1 / (2 * (kappaB + 1))) (1 / Real.sqrt (4 * mu * c2 ^ 3 * ‖g‖ + 1))
    0 < t ∧ (1 / 2 : ℝ) * t * ‖g‖ ^ 2 ≤ -hilbertCubicModel 0 g B phi mu s := by
  set a : ℝ := 1 / (2 * (kappaB + 1))
  set rad : ℝ := 4 * mu * c2 ^ 3 * ‖g‖ + 1
  set b : ℝ := 1 / Real.sqrt rad
  set t : ℝ := min a b
  have hrad_pos : 0 < rad := by positivity
  have hb_pos : 0 < b := by positivity
  have ht_pos : 0 < t := lt_min (by positivity) hb_pos
  have hquad_t : t * kappaB ≤ 1 / 2 := by
    have hmul : t * (2 * (kappaB + 1)) ≤ 1 := by
      calc t * (2 * (kappaB + 1)) ≤ a * (2 * (kappaB + 1)) :=
            mul_le_mul_of_nonneg_right (min_le_left a b) (by positivity)
        _ = 1 := by dsimp only [a]; field_simp [(by positivity : 2 * (kappaB + 1) ≠ 0)]
    nlinarith [ht_pos]
  have hcub_t : mu * c2 ^ 3 * t ^ 2 * ‖g‖ ≤ 1 / 4 := by
    have hsq_le : t ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) (min_le_right a b)
    have hb_sq : b ^ 2 = 1 / rad := by simp only [b, div_pow, one_pow, Real.sq_sqrt hrad_pos.le]
    have hmul : t ^ 2 * rad ≤ 1 := by
      rw [hb_sq] at hsq_le
      simpa [hrad_pos.ne'] using mul_le_mul_of_nonneg_right hsq_le hrad_pos.le
    nlinarith [sq_nonneg t, show 4 * mu * c2 ^ 3 * ‖g‖ ≤ rad by linarith]
  have hmodel_neg :
      hilbertCubicModel 0 g B phi mu (-t • g) ≤ -(1 / 2 : ℝ) * (t * ‖g‖ ^ 2) := by
    rw [hilbertCubicModel_def, zero_add]
    have hlin : ⟪g, -t • g⟫_ℝ = -(t * ‖g‖ ^ 2) := by
      rw [neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hB_est : ⟪-t • g, B (-t • g)⟫_ℝ ≤ kappaB * t ^ 2 * ‖g‖ ^ 2 := by
      have hsq : ⟪-t • g, B (-t • g)⟫_ℝ = t ^ 2 * ⟪g, B g⟫_ℝ := by
        rw [neg_smul, map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg,
          inner_smul_left, inner_smul_right]
        simp only [conj_trivial]; ring
      rw [hsq]
      have h1 := (le_abs_self _).trans (inner_apply_le_opNorm_mul_sq B hB g)
      nlinarith [sq_nonneg t]
    have hphi_est : (phi (-t • g)) ^ 3 ≤ c2 ^ 3 * t ^ 3 * ‖g‖ ^ 3 := by
      have hn : ‖-t • g‖ = t * ‖g‖ := by
        rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (cube_mono ((hphi (-t • g)).trans_eq (by rw [hn]))).trans_eq (by ring)
    have htgnn : 0 ≤ t * ‖g‖ ^ 2 := mul_nonneg ht_pos.le (sq_nonneg ‖g‖)
    have hquad_term : (1 / 2 : ℝ) * ⟪-t • g, B (-t • g)⟫_ℝ ≤ (1 / 4 : ℝ) * (t * ‖g‖ ^ 2) := by
      have h1 : (1 / 2 : ℝ) * (t * kappaB) ≤ 1 / 4 := by linarith
      calc (1 / 2 : ℝ) * ⟪-t • g, B (-t • g)⟫_ℝ
          ≤ (1 / 2 : ℝ) * (t * kappaB) * (t * ‖g‖ ^ 2) := by linarith [hB_est]
        _ ≤ (1 / 4 : ℝ) * (t * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_right h1 htgnn
    have hcub_term : (mu / 3) * (phi (-t • g)) ^ 3 ≤ (1 / 12 : ℝ) * (t * ‖g‖ ^ 2) := by
      have h1 : (1 / 3 : ℝ) * (mu * c2 ^ 3 * t ^ 2 * ‖g‖) ≤ 1 / 12 := by linarith
      calc (mu / 3) * (phi (-t • g)) ^ 3
          ≤ (mu / 3) * (c2 ^ 3 * t ^ 3 * ‖g‖ ^ 3) :=
            mul_le_mul_of_nonneg_left hphi_est (by positivity)
        _ = (1 / 3 : ℝ) * (mu * c2 ^ 3 * t ^ 2 * ‖g‖) * (t * ‖g‖ ^ 2) := by ring
        _ ≤ (1 / 12 : ℝ) * (t * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_right h1 htgnn
    linarith [hlin, hquad_term, hcub_term]
  exact ⟨ht_pos, by nlinarith [hray t ht_pos.le, hmodel_neg]⟩

/-- Specialization of `PaperLib.Optimization.cauchy_decrease_hilbertCubicModel` when `s` is a
global minimizer of `hilbertCubicModel 0 g B phi mu`. -/
theorem cauchy_decrease_hilbertCubicModel_of_isMin {g : X} {B : X →L[ℝ] X} {phi : X → ℝ}
    {mu kappaB c2 : ℝ} {s : X} (hc2 : 0 < c2) (hphi : ∀ v, phi v ≤ c2 * ‖v‖)
    (hkappaB : 0 ≤ kappaB) (hB : ‖B‖ ≤ kappaB) (hmu : 0 < mu)
    (hmin : ∀ v, hilbertCubicModel 0 g B phi mu s ≤ hilbertCubicModel 0 g B phi mu v) :
    let t := min (1 / (2 * (kappaB + 1))) (1 / Real.sqrt (4 * mu * c2 ^ 3 * ‖g‖ + 1))
    0 < t ∧ (1 / 2 : ℝ) * t * ‖g‖ ^ 2 ≤ -hilbertCubicModel 0 g B phi mu s :=
  cauchy_decrease_hilbertCubicModel hc2 hphi hkappaB hB hmu fun t _ ↦ hmin (-t • g)

/-- **Cubic-coercivity step bound**: any step `s` with `hilbertCubicModel 0 g B phi mu s ≤ 0`
satisfies `‖s‖ ≤ √(3 * ‖g‖ / (mu * c1 ^ 3)) + 3 * kappaB / (2 * mu * c1 ^ 3)`. -/
theorem norm_step_le_of_hilbertCubicModel_nonpos {g : X} {B : X →L[ℝ] X} {phi : X → ℝ}
    {mu kappaB c1 : ℝ} {s : X} (hc1 : 0 < c1) (hphi : ∀ v, c1 * ‖v‖ ≤ phi v)
    (hkappaB : 0 ≤ kappaB) (hB : ‖B‖ ≤ kappaB) (hmu : 0 < mu)
    (hm : hilbertCubicModel 0 g B phi mu s ≤ 0) :
    ‖s‖ ≤ Real.sqrt (3 * ‖g‖ / (mu * c1 ^ 3)) + 3 * kappaB / (2 * mu * c1 ^ 3) := by
  set c : ℝ := 3 * ‖g‖ / (mu * c1 ^ 3)
  set b : ℝ := 3 * kappaB / (2 * mu * c1 ^ 3)
  have hc_nonneg : 0 ≤ c := by positivity
  have hb_nonneg : 0 ≤ b := by positivity
  rcases eq_or_lt_of_le (norm_nonneg s) with hs0 | hs_pos
  · rw [← hs0]; positivity
  · have hlin : -‖g‖ * ‖s‖ ≤ ⟪g, s⟫_ℝ := by
      linarith [neg_le_of_abs_le (abs_real_inner_le_norm g s)]
    have hquad : -(1 / 2 : ℝ) * kappaB * ‖s‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪s, B s⟫_ℝ := by
      linarith [neg_le_of_abs_le (inner_apply_le_opNorm_mul_sq B hB s)]
    have hcub : (mu / 3 : ℝ) * c1 ^ 3 * ‖s‖ ^ 3 ≤ (mu / 3) * (phi s) ^ 3 := by
      have h2 := mul_le_mul_of_nonneg_left (cube_mono (hphi s)) (by positivity : 0 ≤ mu / 3)
      linarith [show (mu / 3) * (c1 * ‖s‖) ^ 3 = (mu / 3 : ℝ) * c1 ^ 3 * ‖s‖ ^ 3 by ring]
    rw [hilbertCubicModel_def, zero_add] at hm
    have hpoly : (mu / 3 : ℝ) * c1 ^ 3 * ‖s‖ ^ 3 ≤ ‖g‖ * ‖s‖ + (1 / 2 : ℝ) * kappaB * ‖s‖ ^ 2 := by
      linarith
    have hden_pos : 0 < mu * c1 ^ 3 := by positivity
    have hdiv_s : (mu / 3 : ℝ) * c1 ^ 3 * ‖s‖ ^ 2 ≤ ‖g‖ + (1 / 2 : ℝ) * kappaB * ‖s‖ := by
      rw [show (mu / 3 : ℝ) * c1 ^ 3 * ‖s‖ ^ 3 = ((mu / 3 : ℝ) * c1 ^ 3 * ‖s‖ ^ 2) * ‖s‖ by ring,
        show ‖g‖ * ‖s‖ + (1 / 2 : ℝ) * kappaB * ‖s‖ ^ 2 =
          (‖g‖ + (1 / 2 : ℝ) * kappaB * ‖s‖) * ‖s‖ by ring] at hpoly
      exact le_of_mul_le_mul_right hpoly hs_pos
    have hquad_ineq : ‖s‖ ^ 2 ≤ b * ‖s‖ + c := by
      have hmul := mul_le_mul_of_nonneg_right hdiv_s (by positivity : 0 ≤ 3 / (mu * c1 ^ 3))
      have hlhs : ((mu / 3 : ℝ) * c1 ^ 3 * ‖s‖ ^ 2) * (3 / (mu * c1 ^ 3)) = ‖s‖ ^ 2 := by
        field_simp [hden_pos.ne']
      have hrhs : (‖g‖ + (1 / 2 : ℝ) * kappaB * ‖s‖) * (3 / (mu * c1 ^ 3)) = b * ‖s‖ + c := by
        simp only [b, c]; ring
      linarith [hlhs, hrhs]
    by_contra hlt
    push Not at hlt
    set R : ℝ := Real.sqrt c + b
    have h1 : Real.sqrt c < ‖s‖ - b := by linarith
    have h2 : R * Real.sqrt c < ‖s‖ * (‖s‖ - b) :=
      (mul_le_mul_of_nonneg_right hlt.le (Real.sqrt_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left h1 hs_pos)
    have h3 : c ≤ R * Real.sqrt c := by
      rw [show R * Real.sqrt c = Real.sqrt c * Real.sqrt c + b * Real.sqrt c by simp only [R]; ring,
        Real.mul_self_sqrt hc_nonneg]
      linarith [mul_nonneg hb_nonneg (Real.sqrt_nonneg c)]
    linarith [hquad_ineq, h2, h3]

/-- **Taylor ratio-residual upper bound**: when `0 < -mVal` with
`mVal = hilbertCubicModel 0 g B phi mu s`, `0 ≤ mu`, `∀ v, 0 ≤ phi v`, `‖B‖ ≤ kappaB`, and
`|f (x + s) - f x - ⟪g, s⟫_ℝ| ≤ osc * ‖s‖`, we have
`1 - arcsRatio f x mVal s ≤ (osc * ‖s‖ + (1 / 2) * kappaB * ‖s‖ ^ 2) / (-mVal)`. -/
theorem one_sub_arcsRatio_le_of_osc {f : X → ℝ} {x g : X} {B : X →L[ℝ] X}
    {phi : X → ℝ} {mu kappaB mVal osc : ℝ} {s : X} (hm_pos : 0 < -mVal)
    (hm_eq : mVal = hilbertCubicModel 0 g B phi mu s) (hmu : 0 ≤ mu)
    (hphi : ∀ v, 0 ≤ phi v) (hB : ‖B‖ ≤ kappaB)
    (hosc : |f (x + s) - f x - ⟪g, s⟫_ℝ| ≤ osc * ‖s‖) :
    1 - arcsRatio f x mVal s ≤ (osc * ‖s‖ + (1 / 2 : ℝ) * kappaB * ‖s‖ ^ 2) / (-mVal) := by
  have hm_ne : -mVal ≠ 0 := hm_pos.ne'
  rw [arcsRatio_def]
  have h1 : 1 - (f x - f (x + s)) / (-mVal) = (f (x + s) - f x - mVal) / (-mVal) := by
    calc 1 - (f x - f (x + s)) / (-mVal)
        = (-mVal) / (-mVal) - (f x - f (x + s)) / (-mVal) := by rw [div_self hm_ne]
      _ = (-mVal - (f x - f (x + s))) / (-mVal) := (sub_div _ _ _).symm
      _ = (f (x + s) - f x - mVal) / (-mVal) := by ring_nf
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ hm_pos.le
  rw [hm_eq, hilbertCubicModel_def, zero_add]
  have hrem : f (x + s) - f x - ⟪g, s⟫_ℝ ≤ osc * ‖s‖ := (le_abs_self _).trans hosc
  have hB_est : -(1 / 2 : ℝ) * ⟪s, B s⟫_ℝ ≤ (1 / 2 : ℝ) * kappaB * ‖s‖ ^ 2 := by
    linarith [(neg_le_abs _).trans (inner_apply_le_opNorm_mul_sq B hB s)]
  have hcub_nn : 0 ≤ (mu / 3) * (phi s) ^ 3 := mul_nonneg (by positivity) (pow_nonneg (hphi s) 3)
  linarith

private lemma obj_decrease_nonneg_of_ray {f : X → ℝ} {x g : X} {B : X →L[ℝ] X}
    {phi : X → ℝ} {mu kappaB c2 eta1 : ℝ} {s : X} (hc2 : 0 < c2)
    (hphi_ub : ∀ v, phi v ≤ c2 * ‖v‖) (hkappaB : 0 ≤ kappaB) (hB : ‖B‖ ≤ kappaB)
    (hmu : 0 < mu) (heta1 : 0 < eta1)
    (hray : ∀ t : ℝ, 0 ≤ t →
      hilbertCubicModel 0 g B phi mu s ≤ hilbertCubicModel 0 g B phi mu (-t • g)) :
    0 ≤ f x - f (arcsNextTheta x s eta1 (arcsRatio f x (hilbertCubicModel 0 g B phi mu s) s)) := by
  set mVal := hilbertCubicModel 0 g B phi mu s
  set rho := arcsRatio f x mVal s
  by_cases hacc : eta1 ≤ rho
  · rw [arcsNextTheta_of_le hacc]
    obtain ⟨_, hdec⟩ := cauchy_decrease_hilbertCubicModel hc2 hphi_ub hkappaB hB hmu hray
    have hm_nn : 0 ≤ -mVal := (by positivity : 0 ≤ (1 / 2 : ℝ) * _ * ‖g‖ ^ 2).trans hdec
    rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
    · have hrho0 : rho = 0 := by simp [rho, show mVal = 0 by linarith]
      linarith [hacc, hrho0]
    · have h1 := (le_div_iff₀ hm_pos).mp (by simpa [rho, arcsRatio_def] using hacc)
      exact (by positivity : 0 ≤ eta1 * (-mVal)).trans h1
  · push Not at hacc
    rw [arcsNextTheta_of_lt hacc, sub_self]

end CauchyAndStepBounds

section GlobalConvergence

private lemma arcs_mu_pos_seq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {g : X → X} {B : ℕ → (X →L[ℝ] X)} {phi : ℕ → X → ℝ}
    {gamma1 gamma2 eta1 eta2 mu0 : ℝ} {x s : ℕ → X} {mu : ℕ → ℝ}
    (hgamma1 : 0 < gamma1) (hgamma12 : gamma1 ≤ gamma2) (hmu0 : 0 < mu0) (hx0 : mu 0 = mu0)
    (hmu_rec : ∀ k, mu (k + 1) = arcsNextMu (mu k) gamma1 gamma2 eta1 eta2
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k))) :
    ∀ k, 0 < mu k := fun k ↦ by
  induction k with
  | zero => rw [hx0]; exact hmu0
  | succ k ih => rw [hmu_rec k]; exact arcsNextMu_pos ih hgamma1 hgamma12

private lemma norm_sub_le_sum_Ico {X : Type*} [NormedAddCommGroup X] (x : ℕ → X) (a d : ℕ) :
    ‖x (a + d) - x a‖ ≤ ∑ k ∈ Finset.Ico a (a + d), ‖x (k + 1) - x k‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    calc ‖x (a + d + 1) - x a‖
        = ‖(x (a + d + 1) - x (a + d)) + (x (a + d) - x a)‖ := by abel_nf
      _ ≤ ‖x (a + d + 1) - x (a + d)‖ + ‖x (a + d) - x a‖ := norm_add_le _ _
      _ ≤ (∑ k ∈ Finset.Ico a (a + d), ‖x (k + 1) - x k‖) +
          ‖x (a + d + 1) - x (a + d)‖ := by linarith only [ih]

private lemma sum_Ico_sub_succ (u : ℕ → ℝ) (a d : ℕ) :
    ∑ k ∈ Finset.Ico a (a + d), (u k - u (k + 1)) = u a - u (a + d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih]; ring

private lemma norm_step_le_const_mul_neg_model_of_sqrt_le
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {g : X} {B : X →L[ℝ] X} {phi : X → ℝ} {mu kappaB c1 c2 ε : ℝ} {s : X}
    (hc1 : 0 < c1) (hc2 : c1 ≤ c2)
    (hphi_lb : ∀ v, c1 * ‖v‖ ≤ phi v) (hphi_ub : ∀ v, phi v ≤ c2 * ‖v‖)
    (hkappaB : 0 ≤ kappaB) (hB : ‖B‖ ≤ kappaB) (hmu : 0 < mu)
    (hray : ∀ t : ℝ, 0 ≤ t →
      hilbertCubicModel 0 g B phi mu s ≤ hilbertCubicModel 0 g B phi mu (-t • g))
    (hε : 0 < ε) (hg : ε ≤ ‖g‖)
    (hsqrt : 1 / Real.sqrt (4 * mu * c2 ^ 3 * ‖g‖ + 1) ≤ 1 / (2 * (kappaB + 1))) :
    ‖s‖ ≤ ((6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / ε) *
      (-hilbertCubicModel 0 g B phi mu s) := by
  have hc2_pos : 0 < c2 := hc1.trans_le hc2
  have hg_pos : 0 < ‖g‖ := hε.trans_le hg
  obtain ⟨_, hdec⟩ := cauchy_decrease_hilbertCubicModel hc2_pos hphi_ub hkappaB hB hmu hray
  rw [min_eq_right hsqrt] at hdec
  set mVal : ℝ := hilbertCubicModel 0 g B phi mu s
  have hm_neg : 0 < -mVal := lt_of_lt_of_le (by positivity) hdec
  have hstep := norm_step_le_of_hilbertCubicModel_nonpos hc1 hphi_lb hkappaB hB hmu (by linarith)
  have hrad_ge_sq := (one_div_le_one_div (by positivity) (by positivity)).mp hsqrt
  have hmu_g : 3 / 4 ≤ mu * c2 ^ 3 * ‖g‖ := by
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.sqrt (4 * mu * c2 ^ 3 * ‖g‖ + 1)) ^ 2 := by
      nlinarith [show (2 : ℝ) ≤ Real.sqrt (4 * mu * c2 ^ 3 * ‖g‖ + 1) by linarith]
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  set R : ℝ := Real.sqrt (mu * c2 ^ 3 * ‖g‖)
  have hR_pos : 0 < R := by positivity
  have hrad_le : Real.sqrt (4 * mu * c2 ^ 3 * ‖g‖ + 1) ≤ 3 * R := by
    calc Real.sqrt (4 * mu * c2 ^ 3 * ‖g‖ + 1)
        ≤ Real.sqrt (9 * (mu * c2 ^ 3 * ‖g‖)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (3 ^ 2) * Real.sqrt (mu * c2 ^ 3 * ‖g‖) := by
          rw [Real.sqrt_mul (by positivity)]; norm_num
      _ = 3 * R := by rw [Real.sqrt_sq (by positivity)]
  have hm_lb : ‖g‖ ^ 2 ≤ 6 * R * (-mVal) := by
    have h1 : (1 / 2 : ℝ) * (1 / (3 * R)) * ‖g‖ ^ 2 ≤ -mVal :=
      (by gcongr : (1 / 2 : ℝ) * (1 / (3 * R)) * ‖g‖ ^ 2 ≤
        (1 / 2 : ℝ) * (1 / Real.sqrt (4 * mu * c2 ^ 3 * ‖g‖ + 1)) * ‖g‖ ^ 2).trans hdec
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * R)
    have hlhs : 6 * R * ((1 / 2 : ℝ) * (1 / (3 * R)) * ‖g‖ ^ 2) = ‖g‖ ^ 2 := by
      field_simp [hR_pos.ne']; ring
    linarith [hlhs]
  have hterm1 : Real.sqrt (3 * ‖g‖ / (mu * c1 ^ 3)) ≤
      (6 * Real.sqrt (3 * (c2 / c1) ^ 3) / ε) * (-mVal) := by
    have hprod : Real.sqrt (3 * ‖g‖ / (mu * c1 ^ 3)) * R =
        Real.sqrt (3 * (c2 / c1) ^ 3) * ‖g‖ := by
      rw [← Real.sqrt_mul (by positivity), show 3 * ‖g‖ / (mu * c1 ^ 3) * (mu * c2 ^ 3 * ‖g‖) =
        3 * (c2 / c1) ^ 3 * ‖g‖ ^ 2 by field_simp [hmu.ne', hc1.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq hg_pos.le]
    have hmul_eps : (Real.sqrt (3 * ‖g‖ / (mu * c1 ^ 3)) * ε) * R ≤
        (6 * Real.sqrt (3 * (c2 / c1) ^ 3) * (-mVal)) * R := by
      calc (Real.sqrt (3 * ‖g‖ / (mu * c1 ^ 3)) * ε) * R
          = Real.sqrt (3 * (c2 / c1) ^ 3) * (‖g‖ * ε) := by rw [mul_right_comm, hprod]; ring
        _ ≤ Real.sqrt (3 * (c2 / c1) ^ 3) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hg]) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (3 * (c2 / c1) ^ 3) * (6 * R * (-mVal)) :=
          mul_le_mul_of_nonneg_left hm_lb (Real.sqrt_nonneg _)
        _ = (6 * Real.sqrt (3 * (c2 / c1) ^ 3) * (-mVal)) * R := by ring
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hε).mpr (le_of_mul_le_mul_right hmul_eps hR_pos)
  have hterm2 : 3 * kappaB / (2 * mu * c1 ^ 3) ≤
      (18 * kappaB * c2 ^ 3 / (c1 ^ 3 * ε)) * (-mVal) := by
    have hR_div_mu : R / mu ≤ 2 * c2 ^ 3 * ‖g‖ := by
      have hsq_le : (R / mu) ^ 2 ≤ (2 * c2 ^ 3 * ‖g‖) ^ 2 := by
        dsimp only [R]; rw [div_pow, Real.sq_sqrt (by positivity),
          show mu * c2 ^ 3 * ‖g‖ / mu ^ 2 = c2 ^ 3 * ‖g‖ / mu by field_simp [hmu.ne'],
          div_le_iff₀ hmu]
        have hpos_m : 0 ≤ c2 ^ 6 * ‖g‖ ^ 2 * mu := by positivity
        have hmul := mul_le_mul_of_nonneg_left hmu_g (by positivity : 0 ≤ 4 * c2 ^ 3 * ‖g‖ / 3)
        calc c2 ^ 3 * ‖g‖ = (4 * c2 ^ 3 * ‖g‖ / 3) * (3 / 4) := by ring
          _ ≤ (4 * c2 ^ 3 * ‖g‖ / 3) * (mu * c2 ^ 3 * ‖g‖) := hmul
          _ = (4 / 3 : ℝ) * (c2 ^ 6 * ‖g‖ ^ 2 * mu) := by ring
          _ ≤ 4 * (c2 ^ 6 * ‖g‖ ^ 2 * mu) := by linarith
          _ = (2 * c2 ^ 3 * ‖g‖) ^ 2 * mu := by ring
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    have hmul_eps2 : ((3 * kappaB / (2 * mu * c1 ^ 3)) * ε) * R ≤
        (18 * kappaB * c2 ^ 3 / c1 ^ 3 * (-mVal)) * R := by
      calc ((3 * kappaB / (2 * mu * c1 ^ 3)) * ε) * R
          = (3 * kappaB / (2 * c1 ^ 3)) * (R / mu) * ε := by ring
        _ ≤ (3 * kappaB / (2 * c1 ^ 3)) * (2 * c2 ^ 3 * ‖g‖) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_div_mu (by positivity)) hε.le
        _ = (3 * kappaB * c2 ^ 3 / c1 ^ 3) * (‖g‖ * ε) := by ring
        _ ≤ (3 * kappaB * c2 ^ 3 / c1 ^ 3) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hg]) (by positivity)
        _ ≤ (3 * kappaB * c2 ^ 3 / c1 ^ 3) * (6 * R * (-mVal)) :=
          mul_le_mul_of_nonneg_left hm_lb (by positivity)
        _ = (18 * kappaB * c2 ^ 3 / c1 ^ 3 * (-mVal)) * R := by ring
    rw [show 18 * kappaB * c2 ^ 3 / (c1 ^ 3 * ε) * (-mVal) =
      (18 * kappaB * c2 ^ 3 / c1 ^ 3 * (-mVal)) / ε by ring]
    exact (le_div_iff₀ hε).mpr (le_of_mul_le_mul_right hmul_eps2 hR_pos)
  have hsum : Real.sqrt (3 * ‖g‖ / (mu * c1 ^ 3)) + 3 * kappaB / (2 * mu * c1 ^ 3) ≤
      ((6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / ε) * (-mVal) := by
    linarith [add_le_add hterm1 hterm2,
      show (6 * Real.sqrt (3 * (c2 / c1) ^ 3) / ε) * (-mVal) +
        (18 * kappaB * c2 ^ 3 / (c1 ^ 3 * ε)) * (-mVal) =
        ((6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / ε) * (-mVal) by ring]
  exact hstep.trans hsum

private lemma norm_arcsNextTheta_sub_le_of_decrease_lt
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {x g : X} {B : X →L[ℝ] X} {phi : X → ℝ} {mu kappaB c1 c2 eta1 ε : ℝ} {s : X}
    (hc1 : 0 < c1) (hc2 : c1 ≤ c2)
    (hphi_lb : ∀ v, c1 * ‖v‖ ≤ phi v) (hphi_ub : ∀ v, phi v ≤ c2 * ‖v‖)
    (hkappaB : 0 ≤ kappaB) (hB : ‖B‖ ≤ kappaB) (hmu : 0 < mu) (heta1 : 0 < eta1)
    (hray : ∀ t : ℝ, 0 ≤ t →
      hilbertCubicModel 0 g B phi mu s ≤ hilbertCubicModel 0 g B phi mu (-t • g))
    (hε : 0 < ε) (hg : ε ≤ ‖g‖)
    (hsmall : f x - f (arcsNextTheta x s eta1
        (arcsRatio f x (hilbertCubicModel 0 g B phi mu s) s)) <
      eta1 * (1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))) * ε ^ 2) :
    ‖arcsNextTheta x s eta1 (arcsRatio f x (hilbertCubicModel 0 g B phi mu s) s) - x‖ ≤
      ((6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / (ε * eta1)) *
        (f x - f (arcsNextTheta x s eta1
          (arcsRatio f x (hilbertCubicModel 0 g B phi mu s) s))) := by
  set mVal : ℝ := hilbertCubicModel 0 g B phi mu s
  set rho : ℝ := arcsRatio f x mVal s
  have hc2_pos : 0 < c2 := hc1.trans_le hc2
  by_cases hacc : eta1 ≤ rho
  · rw [arcsNextTheta_of_le hacc, add_sub_cancel_left]
    rw [arcsNextTheta_of_le hacc] at hsmall
    obtain ⟨_, hdec⟩ := cauchy_decrease_hilbertCubicModel hc2_pos hphi_ub hkappaB hB hmu hray
    have hg_pos : 0 < ‖g‖ := hε.trans_le hg
    have hm_pos : 0 < -mVal := lt_of_lt_of_le (by positivity) hdec
    have hmul : eta1 * (-mVal) ≤ f x - f (x + s) :=
      (le_div_iff₀ hm_pos).mp (by simpa [rho, arcsRatio_def] using hacc)
    have hsqrt : 1 / Real.sqrt (4 * mu * c2 ^ 3 * ‖g‖ + 1) ≤ 1 / (2 * (kappaB + 1)) := by
      by_contra hgt
      push Not at hgt
      rw [min_eq_left hgt.le] at hdec
      have hsq : ε ^ 2 ≤ ‖g‖ ^ 2 := sq_le_sq' (by linarith) hg
      have h1 := (mul_le_mul_of_nonneg_left hsq (by positivity :
        0 ≤ (1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))))).trans hdec
      have hbig : eta1 * (1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))) * ε ^ 2 ≤ f x - f (x + s) := by
        calc eta1 * (1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))) * ε ^ 2
            = eta1 * ((1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))) * ε ^ 2) := by ring
          _ ≤ eta1 * (-mVal) := mul_le_mul_of_nonneg_left h1 heta1.le
          _ ≤ f x - f (x + s) := hmul
      linarith
    have hstep_m := norm_step_le_const_mul_neg_model_of_sqrt_le hc1 hc2 hphi_lb hphi_ub hkappaB hB
      hmu hray hε hg hsqrt
    have hm_le : -mVal ≤ (f x - f (x + s)) / eta1 := (le_div_iff₀ heta1).mpr (by linarith)
    have hC_nn : 0 ≤ (6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / ε := by
      positivity
    calc ‖s‖ ≤ ((6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / ε) *
          (-mVal) := hstep_m
      _ ≤ ((6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / ε) *
          ((f x - f (x + s)) / eta1) := mul_le_mul_of_nonneg_left hm_le hC_nn
      _ = ((6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / (ε * eta1)) *
          (f x - f (x + s)) := by ring
  · push Not at hacc
    rw [arcsNextTheta_of_lt hacc, sub_self, norm_zero, sub_self, mul_zero]

private lemma arcs_obj_diff_tendsto_and_summable
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {g : X → X} (hf_bdd : BddBelow (Set.range f))
    {B : ℕ → (X →L[ℝ] X)} {kappaB : ℝ} (hkappaB : 0 ≤ kappaB) (hB_bdd : ∀ k, ‖B k‖ ≤ kappaB)
    {phi : ℕ → X → ℝ} {c2 : ℝ} (hc2 : 0 < c2) (hphi_ub : ∀ k v, phi k v ≤ c2 * ‖v‖)
    {eta1 : ℝ} (heta1 : 0 < eta1) {x s : ℕ → X} {mu : ℕ → ℝ} (hmu_pos : ∀ k, 0 < mu k)
    (hs_ray : ∀ k (t : ℝ), 0 ≤ t →
      hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k) ≤
        hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (-t • g (x k)))
    (hx_rec : ∀ k, x (k + 1) = arcsNextTheta (x k) (s k) eta1
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k))) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (⨅ k, f (x k))) ∧
      Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) ∧
      Summable (fun k ↦ f (x k) - f (x (k + 1))) := by
  have hdec_nn : ∀ k, 0 ≤ f (x k) - f (x (k + 1)) := fun k ↦ by
    rw [hx_rec k]
    exact obj_decrease_nonneg_of_ray hc2 (hphi_ub k) hkappaB (hB_bdd k) (hmu_pos k) heta1
      (hs_ray k)
  have hfx_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (⨅ k, f (x k))) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ by linarith [hdec_nn k])
      (hf_bdd.mono (Set.range_comp_subset_range x f))
  have hdiff_lim : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa only [sub_self] using hfx_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr hfx_lim)
  have hsum_diff : Summable (fun k ↦ f (x k) - f (x (k + 1))) := by
    obtain ⟨lb, hlb⟩ := hf_bdd
    refine summable_of_sum_range_le hdec_nn (c := f (x 0) - lb) fun n ↦ ?_
    have htel : ∑ k ∈ Finset.range n, (f (x k) - f (x (k + 1))) = f (x 0) - f (x n) := by
      simpa using sum_Ico_sub_succ (fun k ↦ f (x k)) 0 n
    rw [htel]
    linarith [hlb (mem_range_self (x n))]
  exact ⟨hfx_lim, hdiff_lim, hsum_diff⟩

private lemma arcs_iterates_converge_of_norm_ge
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {f : X → ℝ} {g : X → X} (hg_cont : Continuous g)
    {B : ℕ → (X →L[ℝ] X)} {kappaB : ℝ} (hkappaB : 0 ≤ kappaB) (hB_bdd : ∀ k, ‖B k‖ ≤ kappaB)
    {phi : ℕ → X → ℝ} {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 ≤ c2)
    (hphi_lb : ∀ k v, c1 * ‖v‖ ≤ phi k v) (hphi_ub : ∀ k v, phi k v ≤ c2 * ‖v‖)
    {eta1 : ℝ} (heta1 : 0 < eta1) {x s : ℕ → X} {mu : ℕ → ℝ} (hmu_pos : ∀ k, 0 < mu k)
    (hs_ray : ∀ k (t : ℝ), 0 ≤ t →
      hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k) ≤
        hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (-t • g (x k)))
    (hx_rec : ∀ k, x (k + 1) = arcsNextTheta (x k) (s k) eta1
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hno : ∀ k ≥ N, ε ≤ ‖g (x k)‖)
    (hdiff_lim : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0))
    (hsum_diff : Summable (fun k ↦ f (x k) - f (x (k + 1)))) :
    ∃ xStar : X, Tendsto x atTop (𝓝 xStar) ∧ ∃ Gmax : ℝ, 0 < Gmax ∧ ∀ k, ‖g (x k)‖ ≤ Gmax := by
  set δ0 : ℝ := eta1 * (1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))) * ε ^ 2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdiff_lim (Iio_mem_nhds (by positivity : 0 < δ0)))
  set K0 : ℕ := max N N₁
  set C : ℝ := (6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / (ε * eta1)
  have hstep_tail : ∀ k ≥ K0, ‖x (k + 1) - x k‖ ≤ C * (f (x k) - f (x (k + 1))) := by
    intro k hk
    rw [hx_rec k]
    exact norm_arcsNextTheta_sub_le_of_decrease_lt hc1 hc2 (hphi_lb k) (hphi_ub k) hkappaB
      (hB_bdd k) (hmu_pos k) heta1 (hs_ray k) hε (hno k (le_trans (le_max_left _ _) hk))
      (by rw [← hx_rec k]; exact hN₁ k (le_trans (le_max_right _ _) hk))
  have hsum_step : Summable (fun k ↦ dist (x (k + K0)) (x (k + 1 + K0))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      ((hsum_diff.comp_injective (add_left_injective K0)).mul_left C)
    rw [dist_comm, dist_eq_norm, show k + 1 + K0 = k + K0 + 1 by ring]
    exact hstep_tail (k + K0) (Nat.le_add_left K0 k)
  obtain ⟨xStar, hxStar_shift⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := fun k ↦ x (k + K0))
      (by simpa only [Nat.succ_eq_add_one, add_right_comm] using hsum_step))
  have hxStar : Tendsto x atTop (𝓝 xStar) := (tendsto_add_atTop_iff_nat K0).mp hxStar_shift
  have hg_lim : Tendsto (fun k ↦ g (x k)) atTop (𝓝 (g xStar)) :=
    hg_cont.continuousAt.tendsto.comp hxStar
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hg_lim 1 zero_lt_one)
  let M : ℝ := Finset.sup' (Finset.range (N₂ + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun k ↦ ‖g (x k)‖)
  refine ⟨xStar, hxStar, max (‖g xStar‖ + 1) (M + 1), by positivity, fun k ↦ ?_⟩
  by_cases hk : k < N₂ + 1
  · exact (Finset.le_sup' (fun j ↦ ‖g (x j)‖) (Finset.mem_range.mpr hk)).trans
      ((by linarith : M ≤ M + 1).trans (le_max_right _ _))
  · push Not at hk
    have h1 : ‖g (x k) - g xStar‖ < 1 := by simpa only [dist_eq_norm] using hN₂ k (by omega)
    have h2 : ‖g (x k)‖ ≤ ‖g xStar‖ + ‖g (x k) - g xStar‖ := by
      calc ‖g (x k)‖ = ‖g xStar + (g (x k) - g xStar)‖ := by abel_nf
        _ ≤ ‖g xStar‖ + ‖g (x k) - g xStar‖ := norm_add_le _ _
    linarith [le_max_left (‖g xStar‖ + 1) (M + 1)]

private lemma arcs_mu_tendsto_atTop
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {g : X → X} {B : ℕ → (X →L[ℝ] X)} {kappaB : ℝ} (hkappaB : 0 ≤ kappaB)
    (hB_bdd : ∀ k, ‖B k‖ ≤ kappaB) {phi : ℕ → X → ℝ} {c2 : ℝ} (hc2 : 0 < c2)
    (hphi_ub : ∀ k v, phi k v ≤ c2 * ‖v‖)
    {eta1 eta2 gamma1 gamma2 : ℝ} (heta1 : 0 < eta1) (heta12 : eta1 ≤ eta2)
    (hgamma1 : 0 < gamma1) (hgamma_sum : 2 < gamma1 + gamma2)
    {x s : ℕ → X} {mu : ℕ → ℝ} (hmu_pos : ∀ k, 0 < mu k)
    (hs_ray : ∀ k (t : ℝ), 0 ≤ t →
      hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k) ≤
        hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (-t • g (x k)))
    (hx_rec : ∀ k, x (k + 1) = arcsNextTheta (x k) (s k) eta1
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    (hmu_rec : ∀ k, mu (k + 1) = arcsNextMu (mu k) gamma1 gamma2 eta1 eta2
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    {ε Gmax : ℝ} (hε : 0 < ε) (hGmax_pos : 0 < Gmax) {N : ℕ}
    (hno : ∀ k ≥ N, ε ≤ ‖g (x k)‖) (hGmax : ∀ k, ‖g (x k)‖ ≤ Gmax)
    (hdiff_lim : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0)) :
    Tendsto mu atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let isAcc : ℕ → Prop := fun k ↦ eta1 ≤
    arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k)
  by_cases hfin : ∃ Nacc : ℕ, ∀ k ≥ Nacc, ¬ isAcc k
  · obtain ⟨Nacc, hNacc⟩ := hfin
    set r : ℝ := (gamma1 + gamma2) / 2
    have hr : 1 < r := by dsimp only [r]; linarith
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const (hmu_pos Nacc)) M
    have hmu_eq : ∀ n : ℕ, mu (Nacc + n) = r ^ n * mu Nacc := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : arcsRatio f (x (Nacc + n)) (hilbertCubicModel 0 (g (x (Nacc + n))) (B (Nacc + n))
            (phi (Nacc + n)) (mu (Nacc + n)) (s (Nacc + n))) (s (Nacc + n)) < eta1 :=
          lt_of_not_ge (hNacc (Nacc + n) (Nat.le_add_right _ _))
        rw [← Nat.add_assoc, hmu_rec (Nacc + n), arcsNextMu_of_lt hlt (hlt.le.trans heta12), ih]
        simp only [r, pow_succ']; ring
    refine ⟨Nacc + N₂, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show Nacc ≤ k by omega)
    rw [hmu_eq n]
    exact hN₂ n (by omega)
  · push Not at hfin
    set δ0 : ℝ := eta1 * (1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))) * ε ^ 2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdiff_lim (Iio_mem_nhds (by positivity : 0 < δ0)))
    have hmu_acc : ∀ Bnd : ℝ, ∃ N_a : ℕ, ∀ k ≥ N_a, isAcc k → Bnd ≤ mu k := by
      intro Bnd
      set K_b : ℝ := max Bnd 1
      set target : ℝ :=
        eta1 * (1 / 2 : ℝ) * (1 / Real.sqrt (4 * K_b * c2 ^ 3 * Gmax + 1)) * ε ^ 2
      obtain ⟨N₂, hN₂⟩ :=
        eventually_atTop.mp (hdiff_lim (Iio_mem_nhds
          (by have : 0 < K_b := lt_of_lt_of_le zero_lt_one (le_max_right _ _); positivity :
            0 < target)))
      refine ⟨max (max N N₁) N₂, fun k hk hacc ↦ ?_⟩
      have hkN : N ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
      have hkN₁ : N₁ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
      have hkN₂ : N₂ ≤ k := le_trans (le_max_right _ _) hk
      have hg_k : ε ≤ ‖g (x k)‖ := hno k hkN
      have hmu_k : 0 < mu k := hmu_pos k
      have hg_pos : 0 < ‖g (x k)‖ := hε.trans_le hg_k
      obtain ⟨_, hdec⟩ := cauchy_decrease_hilbertCubicModel hc2 (hphi_ub k) hkappaB
        (hB_bdd k) hmu_k (hs_ray k)
      set mVal := hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)
      have hm_pos : 0 < -mVal := lt_of_lt_of_le (by positivity) hdec
      dsimp only [isAcc] at hacc
      have hmul : eta1 * (-mVal) ≤ f (x k) - f (x (k + 1)) := by
        rw [hx_rec k, arcsNextTheta_of_le hacc]
        exact (le_div_iff₀ hm_pos).mp (by simpa [arcsRatio_def] using hacc)
      have hsq : ε ^ 2 ≤ ‖g (x k)‖ ^ 2 := sq_le_sq' (by linarith only [hε, hg_k]) hg_k
      have ht_min : min (1 / (2 * (kappaB + 1)))
          (1 / Real.sqrt (4 * mu k * c2 ^ 3 * ‖g (x k)‖ + 1)) =
          1 / Real.sqrt (4 * mu k * c2 ^ 3 * ‖g (x k)‖ + 1) := by
        by_contra hne
        have hle : 1 / (2 * (kappaB + 1)) ≤
            1 / Real.sqrt (4 * mu k * c2 ^ 3 * ‖g (x k)‖ + 1) := by
          by_contra hgt; exact hne (min_eq_right (le_of_not_ge hgt))
        rw [min_eq_left hle] at hdec
        have h1 := (mul_le_mul_of_nonneg_left hsq (by positivity :
          0 ≤ (1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))))).trans hdec
        have hδ_le : δ0 ≤ f (x k) - f (x (k + 1)) := by
          calc δ0 = eta1 * ((1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))) * ε ^ 2) := by ring
            _ ≤ eta1 * (-mVal) := mul_le_mul_of_nonneg_left h1 heta1.le
            _ ≤ f (x k) - f (x (k + 1)) := hmul
        exact absurd (hN₁ k hkN₁) (not_lt_of_ge hδ_le)
      rw [ht_min] at hdec
      have hsqrt_lt : 1 / Real.sqrt (4 * mu k * c2 ^ 3 * ‖g (x k)‖ + 1) <
          1 / Real.sqrt (4 * K_b * c2 ^ 3 * Gmax + 1) := by
        by_contra hge
        push Not at hge
        have h1 : (1 / 2 : ℝ) * (1 / Real.sqrt (4 * K_b * c2 ^ 3 * Gmax + 1)) * ε ^ 2 ≤ -mVal :=
          (by gcongr : (1 / 2 : ℝ) * (1 / Real.sqrt (4 * K_b * c2 ^ 3 * Gmax + 1)) * ε ^ 2 ≤
            (1 / 2 : ℝ) * (1 / Real.sqrt (4 * mu k * c2 ^ 3 * ‖g (x k)‖ + 1)) *
              ‖g (x k)‖ ^ 2).trans hdec
        have ht_le : target ≤ f (x k) - f (x (k + 1)) := by
          calc target = eta1 * ((1 / 2 : ℝ) * (1 / Real.sqrt (4 * K_b * c2 ^ 3 * Gmax + 1)) *
                  ε ^ 2) := by ring
            _ ≤ eta1 * (-mVal) := mul_le_mul_of_nonneg_left h1 heta1.le
            _ ≤ f (x k) - f (x (k + 1)) := hmul
        exact absurd (hN₂ k hkN₂) (not_lt_of_ge ht_le)
      have hrad_lt := (Real.sqrt_lt_sqrt_iff (by positivity)).mp
        ((one_div_lt_one_div (by positivity) (by positivity)).mp hsqrt_lt)
      have hmul_le := mul_le_mul_of_nonneg_left (hGmax k)
        (by positivity : 0 ≤ 4 * mu k * c2 ^ 3)
      have hprod_lt : K_b * (4 * c2 ^ 3 * Gmax) < mu k * (4 * c2 ^ 3 * Gmax) := by
        linarith only [hrad_lt, hmul_le]
      exact (le_max_left Bnd 1).trans
        (lt_of_mul_lt_mul_right hprod_lt (by positivity : 0 ≤ 4 * c2 ^ 3 * Gmax)).le
    obtain ⟨N_a, hN_a⟩ := hmu_acc (2 * max M 1)
    obtain ⟨k₀, hk₀_ge, hk₀_acc⟩ := hfin N_a
    have hge_M : ∀ n : ℕ, max M 1 ≤ mu (k₀ + n) := fun n ↦ by
      induction n with
      | zero =>
        exact (by linarith only [le_max_left M 1, le_max_right M 1] :
          max M 1 ≤ 2 * max M 1).trans (hN_a k₀ hk₀_ge hk₀_acc)
      | succ n ih =>
        rw [← Nat.add_assoc, hmu_rec (k₀ + n)]
        by_cases hacc_n : isAcc (k₀ + n)
        · have hmu_n := hN_a (k₀ + n) (by omega) hacc_n
          have hhalf := half_mul_le_arcsNextMu (hmu_pos (k₀ + n)) hgamma1 hgamma_sum
            (eta1 := eta1) (eta2 := eta2)
            (rho := arcsRatio f (x (k₀ + n)) (hilbertCubicModel 0 (g (x (k₀ + n))) (B (k₀ + n))
              (phi (k₀ + n)) (mu (k₀ + n)) (s (k₀ + n))) (s (k₀ + n)))
          have h2m : max M 1 ≤ (1 / 2 : ℝ) * (2 * max M 1) := by linarith only
          exact h2m.trans ((mul_le_mul_of_nonneg_left hmu_n (by norm_num)).trans hhalf)
        · have hlt : arcsRatio f (x (k₀ + n)) (hilbertCubicModel 0 (g (x (k₀ + n))) (B (k₀ + n))
              (phi (k₀ + n)) (mu (k₀ + n)) (s (k₀ + n))) (s (k₀ + n)) < eta1 :=
            lt_of_not_ge hacc_n
          rw [arcsNextMu_of_lt hlt (hlt.le.trans heta12)]
          have hmu_nn : 0 ≤ (1 / 2 : ℝ) * mu (k₀ + n) := by have := hmu_pos (k₀ + n); positivity
          exact ih.trans (by calc mu (k₀ + n) = (1 / 2 : ℝ) * mu (k₀ + n) * 2 := by ring
            _ ≤ (1 / 2 : ℝ) * mu (k₀ + n) * (gamma1 + gamma2) :=
              mul_le_mul_of_nonneg_left hgamma_sum.le hmu_nn)
    refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (le_max_left M 1).trans (hge_M n)

private lemma frequently_norm_lt_of_arcs
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {f : X → ℝ} {g : X → X}
    (hgrad : ∀ z, HasGradientAt f (g z) z) (hg_cont : Continuous g)
    (hf_bdd : BddBelow (Set.range f)) {B : ℕ → (X →L[ℝ] X)} {kappaB : ℝ} (hkappaB : 0 ≤ kappaB)
    (hB_bdd : ∀ k, ‖B k‖ ≤ kappaB) {phi : ℕ → X → ℝ} {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 ≤ c2)
    (hphi_lb : ∀ k v, c1 * ‖v‖ ≤ phi k v) (hphi_ub : ∀ k v, phi k v ≤ c2 * ‖v‖)
    {eta1 eta2 gamma1 gamma2 mu0 : ℝ} (heta1 : 0 < eta1) (heta12 : eta1 ≤ eta2) (heta2 : eta2 < 1)
    (hgamma1 : 0 < gamma1) (hgamma12 : gamma1 ≤ gamma2) (hgamma_sum : 2 < gamma1 + gamma2)
    (hmu0 : 0 < mu0) {x s : ℕ → X} {mu : ℕ → ℝ} (hx0 : mu 0 = mu0)
    (hs_ray : ∀ k (t : ℝ), 0 ≤ t →
      hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k) ≤
        hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (-t • g (x k)))
    (hx_rec : ∀ k, x (k + 1) = arcsNextTheta (x k) (s k) eta1
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    (hmu_rec : ∀ k, mu (k + 1) = arcsNextMu (mu k) gamma1 gamma2 eta1 eta2
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, ‖g (x k)‖ < ε := by
  by_contra hno
  push Not at hno
  have hc2_pos : 0 < c2 := hc1.trans_le hc2
  have hmu_pos : ∀ k, 0 < mu k := arcs_mu_pos_seq hgamma1 hgamma12 hmu0 hx0 hmu_rec
  obtain ⟨_, hdiff_lim, hsum_diff⟩ :=
    arcs_obj_diff_tendsto_and_summable hf_bdd hkappaB hB_bdd hc2_pos hphi_ub heta1 hmu_pos
      hs_ray hx_rec
  obtain ⟨xStar, hxStar, Gmax, hGmax_pos, hGmax⟩ :=
    arcs_iterates_converge_of_norm_ge hg_cont hkappaB hB_bdd hc1 hc2 hphi_lb hphi_ub heta1
      hmu_pos hs_ray hx_rec hε hno hdiff_lim hsum_diff
  have hmu_tendsto : Tendsto mu atTop atTop :=
    arcs_mu_tendsto_atTop hkappaB hB_bdd hc2_pos hphi_ub heta1 heta12 hgamma1 hgamma_sum
      hmu_pos hs_ray hx_rec hmu_rec hε hGmax_pos hno hGmax hdiff_lim
  have hs_lim : Tendsto (fun k ↦ ‖s k‖) atTop (𝓝 0) := by
    have hbd : ∀ k, ‖s k‖ ≤
        Real.sqrt (3 * Gmax / (mu k * c1 ^ 3)) + 3 * kappaB / (2 * mu k * c1 ^ 3) := by
      intro k
      have hmu_k := hmu_pos k
      obtain ⟨_, hdec⟩ := cauchy_decrease_hilbertCubicModel hc2_pos (hphi_ub k) hkappaB
        (hB_bdd k) hmu_k (hs_ray k)
      have hm_nonpos : hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k) ≤ 0 :=
        neg_nonneg.mp ((by positivity : 0 ≤ (1 / 2 : ℝ) * _ * ‖g (x k)‖ ^ 2).trans hdec)
      have h1 := norm_step_le_of_hilbertCubicModel_nonpos hc1 (hphi_lb k) hkappaB (hB_bdd k)
        hmu_k hm_nonpos
      have h2 : Real.sqrt (3 * ‖g (x k)‖ / (mu k * c1 ^ 3)) ≤
          Real.sqrt (3 * Gmax / (mu k * c1 ^ 3)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hGmax k) zero_le_three) (by positivity))
      exact h1.trans (add_le_add h2 le_rfl)
    have hlim1 : Tendsto (fun k ↦ Real.sqrt (3 * Gmax / (mu k * c1 ^ 3))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop (hmu_tendsto.atTop_mul_const (by positivity)))
    have hlim2 : Tendsto (fun k ↦ 3 * kappaB / (2 * mu k * c1 ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Tendsto.const_mul_atTop (by positivity) hmu_tendsto).atTop_mul_const (by positivity))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by simpa using hlim1.add hlim2)
  let A : X → (X →L[ℝ] ℝ) := fun z ↦ (InnerProductSpace.toDual ℝ X (g z) : X →L[ℝ] ℝ)
  have hA_cont : Continuous A := (InnerProductSpace.toDual ℝ X).continuous.comp hg_cont
  have hosc_lim : Tendsto (fun k ↦ segmentOscillation A (x k) (s k)) atTop (𝓝 0) :=
    tendsto_segmentOscillation_zero hA_cont.continuousAt hxStar
      (tendsto_zero_iff_norm_tendsto_zero.mpr hs_lim)
  set C₀ : ℝ := (6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / ε
  have hrho_lim : Tendsto (fun k ↦ (segmentOscillation A (x k) (s k) +
      (1 / 2 : ℝ) * kappaB * ‖s k‖) * C₀) atTop (𝓝 0) := by
    have h1 := hosc_lim.add ((tendsto_const_nhds (x := (1 / 2 : ℝ) * kappaB)).mul hs_lim)
    simpa only [add_zero, mul_zero, zero_mul] using h1.mul_const C₀
  have hmu_thresh : ∀ᶠ k in atTop,
      1 / Real.sqrt (4 * mu k * c2 ^ 3 * ‖g (x k)‖ + 1) ≤ 1 / (2 * (kappaB + 1)) := by
    filter_upwards [hmu_tendsto (Ici_mem_atTop (4 * (kappaB + 1) ^ 2 / (4 * c2 ^ 3 * ε))),
      eventually_ge_atTop N] with k hk_mu hkN
    have hg_k : ε ≤ ‖g (x k)‖ := hno k hkN
    have hmu_k : 0 < mu k := hmu_pos k
    have h4 : 4 * (kappaB + 1) ^ 2 ≤ 4 * mu k * c2 ^ 3 * ‖g (x k)‖ + 1 := by
      have hpos : 0 < 4 * c2 ^ 3 * ε := by positivity
      have h1 : 4 * (kappaB + 1) ^ 2 ≤ 4 * mu k * c2 ^ 3 * ε := by
        calc 4 * (kappaB + 1) ^ 2
            = (4 * (kappaB + 1) ^ 2 / (4 * c2 ^ 3 * ε)) * (4 * c2 ^ 3 * ε) := by
              field_simp [hpos.ne']
          _ ≤ mu k * (4 * c2 ^ 3 * ε) := mul_le_mul_of_nonneg_right hk_mu hpos.le
          _ = 4 * mu k * c2 ^ 3 * ε := by ring
      exact (h1.trans (mul_le_mul_of_nonneg_left hg_k (by positivity))).trans
        (le_add_of_nonneg_right zero_le_one)
    have hsq : 2 * (kappaB + 1) ≤ Real.sqrt (4 * mu k * c2 ^ 3 * ‖g (x k)‖ + 1) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (kappaB + 1))]
      exact Real.sqrt_le_sqrt (by linarith only [h4])
    exact (one_div_le_one_div (by positivity) (by positivity)).mpr hsq
  obtain ⟨K_all, hK_all⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and
    (hmu_thresh.and (hrho_lim (Iio_mem_nhds (sub_pos.mpr heta2)))))
  have hgt_eta2 : ∀ k ≥ K_all,
      eta2 < arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k))
        (s k) := by
    intro k hk
    obtain ⟨hkN, hk_mu, hk_rem⟩ := hK_all k hk
    have hg_k : ε ≤ ‖g (x k)‖ := hno k hkN
    have hmu_k : 0 < mu k := hmu_pos k
    have hg_pos : 0 < ‖g (x k)‖ := hε.trans_le hg_k
    set mVal := hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)
    obtain ⟨_, hdec⟩ := cauchy_decrease_hilbertCubicModel hc2_pos (hphi_ub k) hkappaB
      (hB_bdd k) hmu_k (hs_ray k)
    have hm_pos : 0 < -mVal := lt_of_lt_of_le (by positivity) hdec
    have hs_m : ‖s k‖ ≤ C₀ * (-mVal) :=
      norm_step_le_const_mul_neg_model_of_sqrt_le hc1 hc2 (hphi_lb k) (hphi_ub k) hkappaB
        (hB_bdd k) hmu_k (hs_ray k) hε hg_k hk_mu
    have hrem : |f (x k + s k) - f (x k) - ⟪g (x k), s k⟫_ℝ| ≤
        segmentOscillation A (x k) (s k) * ‖s k‖ := by
      have hnt := norm_sub_fderiv_le_segmentOscillation convex_univ (mem_univ (x k))
        (mem_univ (x k + s k)) hA_cont.continuousOn
        (fun τ _ ↦ (hgrad (x k + τ • s k)).hasFDerivAt)
      simpa only [A, Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using hnt
    have hone_sub := one_sub_arcsRatio_le_of_osc hm_pos rfl hmu_k.le
      (fun v ↦ (mul_nonneg hc1.le (norm_nonneg v)).trans (hphi_lb k v)) (hB_bdd k) hrem
    have hnum_le : segmentOscillation A (x k) (s k) * ‖s k‖ + (1 / 2 : ℝ) * kappaB * ‖s k‖ ^ 2 ≤
        (segmentOscillation A (x k) (s k) + (1 / 2 : ℝ) * kappaB * ‖s k‖) * C₀ * (-mVal) := by
      have hnn : 0 ≤ segmentOscillation A (x k) (s k) + (1 / 2 : ℝ) * kappaB * ‖s k‖ :=
        add_nonneg (segmentOscillation_nonneg _ _ _) (by positivity)
      calc segmentOscillation A (x k) (s k) * ‖s k‖ + (1 / 2 : ℝ) * kappaB * ‖s k‖ ^ 2
          = (segmentOscillation A (x k) (s k) + (1 / 2 : ℝ) * kappaB * ‖s k‖) * ‖s k‖ := by ring
        _ ≤ (segmentOscillation A (x k) (s k) + (1 / 2 : ℝ) * kappaB * ‖s k‖) * (C₀ * (-mVal)) :=
          mul_le_mul_of_nonneg_left hs_m hnn
        _ = (segmentOscillation A (x k) (s k) + (1 / 2 : ℝ) * kappaB * ‖s k‖) * C₀ * (-mVal) := by
          ring
    change (segmentOscillation A (x k) (s k) + (1 / 2 : ℝ) * kappaB * ‖s k‖) * C₀ <
      1 - eta2 at hk_rem
    linarith only [hone_sub.trans ((div_le_iff₀ hm_pos).mpr hnum_le), hk_rem]
  have hmu_anti : ∀ n : ℕ, mu (K_all + n) ≤ mu K_all := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hgt := hgt_eta2 (K_all + n) (Nat.le_add_right _ _)
      rw [← Nat.add_assoc, hmu_rec (K_all + n), arcsNextMu_of_gt hgt,
        show (1 / 2 : ℝ) * mu (K_all + n) = mu (K_all + n) / 2 by ring]
      exact (half_le_self (hmu_pos (K_all + n)).le).trans ih
  obtain ⟨K_big, hK_big⟩ := tendsto_atTop_atTop.mp hmu_tendsto (mu K_all + 1)
  exact not_lt_of_ge ((hK_big (K_all + K_big) (Nat.le_add_left _ _)).trans (hmu_anti K_big))
    (lt_add_one (mu K_all))

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Global `liminf` convergence of ARCs in Hilbert spaces**: under continuous differentiability
of `f` (`HasGradientAt f (g z) z` with `Continuous g`), lower boundedness of `f`, uniformly
bounded operators `‖B k‖ ≤ kappaB`, norm-equivalent regularizers `c1 * ‖v‖ ≤ phi k v ≤ c2 * ‖v‖`,
ray-minimal trial steps `s k`, and standard ARCs update parameters with `2 < gamma1 + gamma2`,
we have `Filter.liminf (fun k ↦ ‖g (x k)‖) Filter.atTop = 0`. -/
theorem hilbert_arcs_liminf_eq_zero {f : X → ℝ} {g : X → X}
    (hgrad : ∀ z, HasGradientAt f (g z) z) (hg_cont : Continuous g)
    (hf_bdd : BddBelow (Set.range f)) {B : ℕ → (X →L[ℝ] X)} {kappaB : ℝ} (hkappaB : 0 ≤ kappaB)
    (hB_bdd : ∀ k, ‖B k‖ ≤ kappaB) {phi : ℕ → X → ℝ} {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 ≤ c2)
    (hphi_lb : ∀ k v, c1 * ‖v‖ ≤ phi k v) (hphi_ub : ∀ k v, phi k v ≤ c2 * ‖v‖)
    {eta1 eta2 gamma1 gamma2 mu0 : ℝ} (heta1 : 0 < eta1) (heta12 : eta1 ≤ eta2) (heta2 : eta2 < 1)
    (hgamma1 : 0 < gamma1) (hgamma12 : gamma1 ≤ gamma2) (hgamma_sum : 2 < gamma1 + gamma2)
    (hmu0 : 0 < mu0) {x s : ℕ → X} {mu : ℕ → ℝ} (hx0 : mu 0 = mu0)
    (hs_ray : ∀ k (t : ℝ), 0 ≤ t →
      hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k) ≤
        hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (-t • g (x k)))
    (hx_rec : ∀ k, x (k + 1) = arcsNextTheta (x k) (s k) eta1
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    (hmu_rec : ∀ k, mu (k + 1) = arcsNextMu (mu k) gamma1 gamma2 eta1 eta2
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k))) :
    Filter.liminf (fun k ↦ ‖g (x k)‖) Filter.atTop = 0 := by
  have hfreq : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖g (x k)‖ < ε :=
    fun ε hε N ↦ frequently_norm_lt_of_arcs hgrad hg_cont hf_bdd hkappaB hB_bdd hc1 hc2 hphi_lb
      hphi_ub heta1 heta12 heta2 hgamma1 hgamma12 hgamma_sum hmu0 hx0 hs_ray hx_rec hmu_rec hε N
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖g (x k)‖) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ norm_nonneg (g (x k)))⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖g (x k)‖) :=
    IsCoboundedUnder.of_frequently_le (a := 1)
      (frequently_atTop.mpr fun N ↦ let ⟨k, hk, hlt⟩ := hfreq 1 zero_lt_one N; ⟨k, hk, hlt.le⟩)
  have hzero_le : 0 ≤ Filter.liminf (fun k ↦ ‖g (x k)‖) Filter.atTop :=
    le_liminf_of_le hcobdd (Eventually.of_forall fun k : ℕ ↦ norm_nonneg (g (x k)))
  refine le_antisymm ?_ hzero_le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact liminf_le_of_frequently_le
    (frequently_atTop.mpr fun N ↦ let ⟨k, hk, hlt⟩ := hfreq ε hε N; ⟨k, hk, hlt.le⟩) hbdd_below

/-- Specialization of `PaperLib.Optimization.hilbert_arcs_liminf_eq_zero` for `ContDiff ℝ 1 f`
and exact global cubic-model minimizers `s k`. -/
theorem hilbert_arcs_liminf_eq_zero_of_isMin {f : X → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_bdd : BddBelow (Set.range f)) {B : ℕ → (X →L[ℝ] X)} {kappaB : ℝ} (hkappaB : 0 ≤ kappaB)
    (hB_bdd : ∀ k, ‖B k‖ ≤ kappaB) {phi : ℕ → X → ℝ} {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 ≤ c2)
    (hphi_lb : ∀ k v, c1 * ‖v‖ ≤ phi k v) (hphi_ub : ∀ k v, phi k v ≤ c2 * ‖v‖)
    {eta1 eta2 gamma1 gamma2 mu0 : ℝ} (heta1 : 0 < eta1) (heta12 : eta1 ≤ eta2) (heta2 : eta2 < 1)
    (hgamma1 : 0 < gamma1) (hgamma12 : gamma1 ≤ gamma2) (hgamma_sum : 2 < gamma1 + gamma2)
    (hmu0 : 0 < mu0) {x s : ℕ → X} {mu : ℕ → ℝ} (hx0 : mu 0 = mu0)
    (hs_min : ∀ k v,
      hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k) ≤
        hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) v)
    (hx_rec : ∀ k, x (k + 1) = arcsNextTheta (x k) (s k) eta1
      (arcsRatio f (x k) (hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    (hmu_rec : ∀ k, mu (k + 1) = arcsNextMu (mu k) gamma1 gamma2 eta1 eta2
      (arcsRatio f (x k) (hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k)) (s k))) :
    Filter.liminf (fun k ↦ ‖∇ f (x k)‖) Filter.atTop = 0 :=
  hilbert_arcs_liminf_eq_zero (fun z ↦ (hf.differentiable one_ne_zero z).hasGradientAt)
    ((InnerProductSpace.toDual ℝ X).symm.continuous.comp (hf.continuous_fderiv one_ne_zero))
    hf_bdd hkappaB hB_bdd hc1 hc2 hphi_lb hphi_ub heta1 heta12 heta2 hgamma1 hgamma12 hgamma_sum
    hmu0 hx0 (fun k t _ ↦ hs_min k (-t • ∇ f (x k))) hx_rec hmu_rec

/-- **Full-sequence global convergence of ARCs in Hilbert spaces**: under the hypotheses of
`PaperLib.Optimization.hilbert_arcs_liminf_eq_zero` together with uniform continuity of `g`
along step-vanishing pairs of subsequences (`hA3`), we have
`Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0)`. -/
theorem hilbert_arcs_tendsto_zero {f : X → ℝ} {g : X → X}
    (hgrad : ∀ z, HasGradientAt f (g z) z) (hg_cont : Continuous g)
    (hf_bdd : BddBelow (Set.range f)) {B : ℕ → (X →L[ℝ] X)} {kappaB : ℝ} (hkappaB : 0 ≤ kappaB)
    (hB_bdd : ∀ k, ‖B k‖ ≤ kappaB) {phi : ℕ → X → ℝ} {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 ≤ c2)
    (hphi_lb : ∀ k v, c1 * ‖v‖ ≤ phi k v) (hphi_ub : ∀ k v, phi k v ≤ c2 * ‖v‖)
    {eta1 eta2 gamma1 gamma2 mu0 : ℝ} (heta1 : 0 < eta1) (heta12 : eta1 ≤ eta2) (heta2 : eta2 < 1)
    (hgamma1 : 0 < gamma1) (hgamma12 : gamma1 ≤ gamma2) (hgamma_sum : 2 < gamma1 + gamma2)
    (hmu0 : 0 < mu0) {x s : ℕ → X} {mu : ℕ → ℝ} (hx0 : mu 0 = mu0)
    (hs_ray : ∀ k (t : ℝ), 0 ≤ t →
      hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k) ≤
        hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (-t • g (x k)))
    (hx_rec : ∀ k, x (k + 1) = arcsNextTheta (x k) (s k) eta1
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    (hmu_rec : ∀ k, mu (k + 1) = arcsNextMu (mu k) gamma1 gamma2 eta1 eta2
      (arcsRatio f (x k) (hilbertCubicModel 0 (g (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    (hA3 : ∀ t l : ℕ → ℕ, StrictMono t → StrictMono l →
      Filter.Tendsto (fun i ↦ x (t i) - x (l i)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun i ↦ g (x (t i)) - g (x (l i))) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ ‖g (x k)‖) Filter.atTop (𝓝 0) := by
  classical
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨r, hr_pos, hbig⟩ := hnot
  set ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr_pos
  have hbig' : ∀ N : ℕ, ∃ k ≥ N, 2 * ε ≤ ‖g (x k)‖ := fun N ↦
    let ⟨k, hk, hge⟩ := hbig N
    ⟨k, hk, by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ε,
      show 2 * (r / 2) = r by ring] using hge⟩
  have hfreq : ∀ N : ℕ, ∃ k ≥ N, ‖g (x k)‖ < ε :=
    frequently_norm_lt_of_arcs hgrad hg_cont hf_bdd hkappaB hB_bdd hc1 hc2 hphi_lb hphi_ub
      heta1 heta12 heta2 hgamma1 hgamma12 hgamma_sum hmu0 hx0 hs_ray hx_rec hmu_rec hε
  let nextPair : ℕ → ℕ × ℕ := fun N ↦
    let a := (hbig' N).choose
    (a, Nat.find (hfreq (a + 1)))
  let pair : ℕ → ℕ × ℕ := Nat.rec (nextPair 0) (fun _ p ↦ nextPair (p.2 + 1))
  let t : ℕ → ℕ := fun i ↦ (pair i).1
  let l : ℕ → ℕ := fun i ↦ (pair i).2
  have hpair_prop : ∀ N, N ≤ (nextPair N).1 ∧ (nextPair N).1 < (nextPair N).2 ∧
      2 * ε ≤ ‖g (x (nextPair N).1)‖ ∧ ‖g (x (nextPair N).2)‖ < ε ∧
      ∀ k, (nextPair N).1 ≤ k → k < (nextPair N).2 → ε ≤ ‖g (x k)‖ := by
    intro N
    dsimp only [nextPair]
    set a := (hbig' N).choose
    have hb_spec := Nat.find_spec (hfreq (a + 1))
    refine ⟨(hbig' N).choose_spec.1, hb_spec.1, (hbig' N).choose_spec.2, hb_spec.2,
      fun k hka hkb ↦ ?_⟩
    rcases eq_or_lt_of_le hka with rfl | hka_lt
    · linarith only [(hbig' N).choose_spec.2, hε]
    · by_contra hlt; push Not at hlt; exact Nat.find_min (hfreq (a + 1)) hkb ⟨hka_lt, hlt⟩
  have ht_lt_l : ∀ i, t i < l i := fun i ↦ by
    cases i with
    | zero => exact (hpair_prop 0).2.1
    | succ i => exact (hpair_prop ((pair i).2 + 1)).2.1
  have hl_lt_t : ∀ i, l i < t (i + 1) := fun i ↦ (hpair_prop ((pair i).2 + 1)).1
  have ht_mono : StrictMono t := strictMono_nat_of_lt_succ fun i ↦ (ht_lt_l i).trans (hl_lt_t i)
  have hl_mono : StrictMono l :=
    strictMono_nat_of_lt_succ fun i ↦ (hl_lt_t i).trans (ht_lt_l (i + 1))
  have hc2_pos : 0 < c2 := hc1.trans_le hc2
  have hmu_pos : ∀ k, 0 < mu k := arcs_mu_pos_seq hgamma1 hgamma12 hmu0 hx0 hmu_rec
  obtain ⟨hfx_lim, hdiff_lim, _⟩ :=
    arcs_obj_diff_tendsto_and_summable hf_bdd hkappaB hB_bdd hc2_pos hphi_ub heta1 hmu_pos
      hs_ray hx_rec
  set δ0 : ℝ := eta1 * (1 / 2 : ℝ) * (1 / (2 * (kappaB + 1))) * ε ^ 2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdiff_lim (Iio_mem_nhds (by positivity : 0 < δ0)))
  set C : ℝ := (6 * Real.sqrt (3 * (c2 / c1) ^ 3) + 18 * kappaB * c2 ^ 3 / c1 ^ 3) / (ε * eta1)
  have hstep_ico : ∀ i, N₁ ≤ t i →
      ‖x (t i) - x (l i)‖ ≤ C * (f (x (t i)) - f (x (l i))) := by
    intro i hi
    have hIco : ∀ k ∈ Finset.Ico (t i) (l i),
        ‖x (k + 1) - x k‖ ≤ C * (f (x k) - f (x (k + 1))) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      have hk_ge_ε : ε ≤ ‖g (x k)‖ := by
        cases i with
        | zero => exact (hpair_prop 0).2.2.2.2 k hk.1 hk.2
        | succ i => exact (hpair_prop ((pair i).2 + 1)).2.2.2.2 k hk.1 hk.2
      rw [hx_rec k]
      exact norm_arcsNextTheta_sub_le_of_decrease_lt hc1 hc2 (hphi_lb k) (hphi_ub k) hkappaB
        (hB_bdd k) (hmu_pos k) heta1 (hs_ray k) hε hk_ge_ε
        (by rw [← hx_rec k]; exact hN₁ k (hi.trans hk.1))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (ht_lt_l i).le
    calc ‖x (t i) - x (l i)‖ = ‖x (t i + d) - x (t i)‖ := by rw [norm_sub_rev, hd]
      _ ≤ ∑ k ∈ Finset.Ico (t i) (t i + d), ‖x (k + 1) - x k‖ := norm_sub_le_sum_Ico x (t i) d
      _ ≤ ∑ k ∈ Finset.Ico (t i) (t i + d), C * (f (x k) - f (x (k + 1))) :=
        Finset.sum_le_sum fun k hk ↦ hIco k (by simpa [hd] using hk)
      _ = C * ∑ k ∈ Finset.Ico (t i) (t i + d), (f (x k) - f (x (k + 1))) :=
        (Finset.mul_sum _ _ _).symm
      _ = C * (f (x (t i)) - f (x (l i))) := by
        rw [sum_Ico_sub_succ (fun k ↦ f (x k)) (t i) d, hd]
  have hx_diff_lim : Tendsto (fun i ↦ x (t i) - x (l i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hfdiff : Tendsto (fun i ↦ C * (f (x (t i)) - f (x (l i)))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, mul_zero] using tendsto_const_nhds.mul
        ((hfx_lim.comp ht_mono.tendsto_atTop).sub (hfx_lim.comp hl_mono.tendsto_atTop))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hfdiff
    filter_upwards [ht_mono.tendsto_atTop (Ici_mem_atTop N₁)] with i hi
    exact hstep_ico i hi
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((tendsto_zero_iff_norm_tendsto_zero.mp
    (hA3 t l ht_mono hl_mono hx_diff_lim)) (Iio_mem_nhds hε))
  have ht_big : 2 * ε ≤ ‖g (x (t i₀))‖ := by
    cases i₀ with
    | zero => exact (hpair_prop 0).2.2.1
    | succ i => exact (hpair_prop ((pair i).2 + 1)).2.2.1
  have hl_small : ‖g (x (l i₀))‖ < ε := by
    cases i₀ with
    | zero => exact (hpair_prop 0).2.2.2.1
    | succ i => exact (hpair_prop ((pair i).2 + 1)).2.2.2.1
  have htri : ‖g (x (t i₀))‖ - ‖g (x (l i₀))‖ ≤ ‖g (x (t i₀)) - g (x (l i₀))‖ :=
    norm_sub_norm_le _ _
  have hlt : ‖g (x (t i₀)) - g (x (l i₀))‖ < ε := hi₀ i₀ le_rfl
  linarith only [ht_big, hl_small, htri, hlt]

/-- Specialization of `PaperLib.Optimization.hilbert_arcs_tendsto_zero` for `ContDiff ℝ 1 f`
and exact global cubic-model minimizers `s k`. -/
theorem hilbert_arcs_tendsto_zero_of_isMin {f : X → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_bdd : BddBelow (Set.range f)) {B : ℕ → (X →L[ℝ] X)} {kappaB : ℝ} (hkappaB : 0 ≤ kappaB)
    (hB_bdd : ∀ k, ‖B k‖ ≤ kappaB) {phi : ℕ → X → ℝ} {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 ≤ c2)
    (hphi_lb : ∀ k v, c1 * ‖v‖ ≤ phi k v) (hphi_ub : ∀ k v, phi k v ≤ c2 * ‖v‖)
    {eta1 eta2 gamma1 gamma2 mu0 : ℝ} (heta1 : 0 < eta1) (heta12 : eta1 ≤ eta2) (heta2 : eta2 < 1)
    (hgamma1 : 0 < gamma1) (hgamma12 : gamma1 ≤ gamma2) (hgamma_sum : 2 < gamma1 + gamma2)
    (hmu0 : 0 < mu0) {x s : ℕ → X} {mu : ℕ → ℝ} (hx0 : mu 0 = mu0)
    (hs_min : ∀ k v,
      hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k) ≤
        hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) v)
    (hx_rec : ∀ k, x (k + 1) = arcsNextTheta (x k) (s k) eta1
      (arcsRatio f (x k) (hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    (hmu_rec : ∀ k, mu (k + 1) = arcsNextMu (mu k) gamma1 gamma2 eta1 eta2
      (arcsRatio f (x k) (hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k)) (s k)))
    (hA3 : ∀ t l : ℕ → ℕ, StrictMono t → StrictMono l →
      Filter.Tendsto (fun i ↦ x (t i) - x (l i)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun i ↦ ∇ f (x (t i)) - ∇ f (x (l i))) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ ‖∇ f (x k)‖) Filter.atTop (𝓝 0) :=
  hilbert_arcs_tendsto_zero (fun z ↦ (hf.differentiable one_ne_zero z).hasGradientAt)
    ((InnerProductSpace.toDual ℝ X).symm.continuous.comp (hf.continuous_fderiv one_ne_zero))
    hf_bdd hkappaB hB_bdd hc1 hc2 hphi_lb hphi_ub heta1 heta12 heta2 hgamma1 hgamma12 hgamma_sum
    hmu0 hx0 (fun k t _ ↦ hs_min k (-t • ∇ f (x k))) hx_rec hmu_rec hA3

end GlobalConvergence

section Witnesses

/-- **Ratio-sign sharpness witness**: on `ℝ` with `f x = x ^ 2`, `x = 1`, `g = 2`,
`B = 2 • id`, `phi v = |v|`, `mu = 1`, and global cubic-model minimizer `s = 1 - √3`, the signed
`PaperLib.Optimization.arcsRatio` exceeds `eta1 = 1 / 10` (accepting a strictly decreasing step),
whereas the unsigned ratio `(f x - f (x + s)) / m_k s` is strictly negative (`< 0 < eta1`). -/
private theorem exists_nonincreasing_arcs_rejection_witness :
    ∃ (f : ℝ → ℝ) (x g : ℝ) (B : ℝ →L[ℝ] ℝ) (phi : ℝ → ℝ) (mu eta1 s : ℝ),
      HasGradientAt f g x ∧ 0 < mu ∧ 0 < eta1 ∧ eta1 < 1 ∧
      (∀ v, phi v = ‖v‖) ∧
      (∀ v, hilbertCubicModel 0 g B phi mu s ≤ hilbertCubicModel 0 g B phi mu v) ∧
      hilbertCubicModel 0 g B phi mu s < 0 ∧
      eta1 < arcsRatio f x (hilbertCubicModel 0 g B phi mu s) s ∧
      (f x - f (x + s)) / hilbertCubicModel 0 g B phi mu s < 0 := by
  let f : ℝ → ℝ := fun z ↦ z ^ 2
  let x : ℝ := 1; let g : ℝ := 2; let B : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let phi : ℝ → ℝ := fun v ↦ ‖v‖; let mu : ℝ := 1; let eta1 : ℝ := 1 / 10
  let s : ℝ := 1 - Real.sqrt 3
  have hgrad : HasGradientAt f g x :=
    (by simpa [f] using (hasDerivAt_pow 2 (1 : ℝ)) : HasDerivAt f 2 1).hasGradientAt'
  have hs_sq_3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt_1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs_neg : s < 0 := by linarith
  have hs_quad : s ^ 2 = 2 * s + 2 := by dsimp only [s]; nlinarith [hs_sq_3]
  have hs_cub : s ^ 3 = 6 * s + 4 := by
    calc s ^ 3 = s * s ^ 2 := by ring
      _ = s * (2 * s + 2) := by rw [hs_quad]
      _ = 2 * s ^ 2 + 2 * s := by ring
      _ = 2 * (2 * s + 2) + 2 * s := by rw [hs_quad]
      _ = 6 * s + 4 := by ring
  have hm_eval : ∀ v : ℝ,
      hilbertCubicModel 0 g B phi mu v = 2 * v + v ^ 2 + (1 / 3 : ℝ) * |v| ^ 3 := fun v ↦ by
    simp only [hilbertCubicModel_def, g, B, phi, mu, zero_add, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    ring
  have hms : hilbertCubicModel 0 g B phi mu s = 2 * s + 2 / 3 := by
    rw [hm_eval s, abs_of_neg hs_neg, show (-s) ^ 3 = -s ^ 3 by ring, hs_quad, hs_cub]; ring
  have hms_neg : hilbertCubicModel 0 g B phi mu s < 0 := by
    rw [hms]
    have hsq3 : (4 : ℝ) / 3 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    dsimp only [s]; linarith
  have hmin : ∀ v : ℝ, hilbertCubicModel 0 g B phi mu s ≤ hilbertCubicModel 0 g B phi mu v := by
    intro v; rw [hm_eval v]
    by_cases hv : 0 ≤ v
    · rw [abs_of_nonneg hv]
      linarith [hms_neg, (by positivity : 0 ≤ 2 * v + v ^ 2 + (1 / 3 : ℝ) * v ^ 3)]
    · push Not at hv; rw [abs_of_neg hv, hms]
      have hms_poly : 2 * s + 2 / 3 = 2 * s + s ^ 2 - (1 / 3 : ℝ) * s ^ 3 := by
        linarith [hs_quad, hs_cub]
      have hdiff : 2 * v + v ^ 2 + (1 / 3 : ℝ) * (-v) ^ 3 - (2 * s + 2 / 3) =
          (v - s) ^ 2 * (3 - 2 * s - v) / 3 := by
        calc 2 * v + v ^ 2 + (1 / 3 : ℝ) * (-v) ^ 3 - (2 * s + 2 / 3)
            = 2 * v + v ^ 2 + (1 / 3 : ℝ) * (-v) ^ 3 - (2 * s + s ^ 2 - (1 / 3 : ℝ) * s ^ 3) := by
              rw [hms_poly]
          _ = (v - s) * (2 + 2 * s - s ^ 2) + (v - s) ^ 2 * (3 - 2 * s - v) / 3 := by ring
          _ = (v - s) ^ 2 * (3 - 2 * s - v) / 3 := by rw [hs_quad]; ring
      have hfac : 0 < 3 - 2 * s - v := by linarith [hs_neg, hv]
      linarith [hdiff, (by positivity : 0 ≤ (v - s) ^ 2 * (3 - 2 * s - v) / 3)]
  have hval : f x - f (x + s) = 4 * Real.sqrt 3 - 6 := by
    simp only [f, x, s]
    calc 1 ^ 2 - (1 + (1 - Real.sqrt 3)) ^ 2 = 4 * Real.sqrt 3 - 3 - Real.sqrt 3 ^ 2 := by ring
      _ = 4 * Real.sqrt 3 - 6 := by rw [hs_sq_3]; ring
  have hnum_pos : 0 < f x - f (x + s) := by
    have hsq3 : (3 : ℝ) / 2 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith [hval]
  have hratio_gt : eta1 < arcsRatio f x (hilbertCubicModel 0 g B phi mu s) s := by
    rw [arcsRatio_def, lt_div_iff₀ (by linarith [hms_neg] : 0 < -hilbertCubicModel 0 g B phi mu s),
      hval, hms]
    have hsq3 : (5 : ℝ) / 3 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 / 3)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    dsimp only [eta1, s]; linarith
  exact ⟨f, x, g, B, phi, mu, eta1, s, hgrad, by norm_num, by norm_num, by norm_num,
    fun _ ↦ rfl, hmin, hms_neg, hratio_gt, div_neg_of_pos_of_neg hnum_pos hms_neg⟩

/-- **Expansion-condition sharpness witness**: when `gamma1 = gamma2 = 1` (so `gamma1 + gamma2 = 2`
instead of `2 < gamma1 + gamma2`), on the quartic polynomial `f z = (z ^ 2 - 1) ^ 2` starting at
`x 0 = 1 / 2` with `mu0 = 3 / 8`, `B k = 0`, `phi k v = |v|`, and exact cubic-model minimizer
`s k = 2`, every step is rejected (`x k = 1 / 2`), `mu k = 3 / 8` remains constant, and
`‖gradient f (x k)‖ = 3 / 2` fails to converge to `0` (in `liminf` and `Tendsto`). -/
private theorem exists_nonexpanding_gamma_stagnation_witness :
    ∃ (f : ℝ → ℝ) (B : ℕ → (ℝ →L[ℝ] ℝ)) (phi : ℕ → ℝ → ℝ)
      (eta1 eta2 gamma1 gamma2 mu0 : ℝ) (x s : ℕ → ℝ) (mu : ℕ → ℝ),
      ContDiff ℝ 1 f ∧ BddBelow (Set.range f) ∧
      (∀ k, B k = 0) ∧ (∀ k v, phi k v = ‖v‖) ∧
      0 < eta1 ∧ eta1 ≤ eta2 ∧ eta2 < 1 ∧
      0 < gamma1 ∧ gamma1 ≤ gamma2 ∧ gamma1 + gamma2 = 2 ∧ 0 < mu0 ∧
      mu 0 = mu0 ∧
      (∀ k v,
        hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k) ≤
          hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) v) ∧
      (∀ k, x (k + 1) = arcsNextTheta (x k) (s k) eta1
        (arcsRatio f (x k) (hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k)) (s k))) ∧
      (∀ k, mu (k + 1) = arcsNextMu (mu k) gamma1 gamma2 eta1 eta2
        (arcsRatio f (x k) (hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k)) (s k))) ∧
      (∀ k, x k = x 0) ∧ (∀ k, mu k = mu0) ∧ ∇ f (x 0) ≠ 0 ∧
      Filter.liminf (fun k ↦ ‖∇ f (x k)‖) Filter.atTop ≠ 0 ∧
      ¬ Filter.Tendsto (fun k ↦ ‖∇ f (x k)‖) Filter.atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun z ↦ (z ^ 2 - 1) ^ 2
  let B : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ 0; let phi : ℕ → ℝ → ℝ := fun _ v ↦ ‖v‖
  let eta1 : ℝ := 1 / 4; let eta2 : ℝ := 1 / 2; let gamma1 : ℝ := 1; let gamma2 : ℝ := 1
  let mu0 : ℝ := 3 / 8; let x : ℕ → ℝ := fun _ ↦ 1 / 2; let s : ℕ → ℝ := fun _ ↦ 2
  let mu : ℕ → ℝ := fun _ ↦ 3 / 8
  have hf_cd : ContDiff ℝ 1 f := ((contDiff_id.pow 2).sub contDiff_const).pow 2
  have hf_bdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨z, rfl⟩; exact sq_nonneg _⟩
  have hgrad_formula : ∀ z : ℝ, ∇ f z = 4 * z * (z ^ 2 - 1) := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 - 1) ((2 : ℕ) * z ^ (2 - 1)) z :=
      (hasDerivAt_pow 2 z).sub_const 1
    exact ((h1.pow 2).congr_deriv (by norm_num; ring)).hasGradientAt'.gradient
  have hgrad_half : ∇ f (1 / 2 : ℝ) = -3 / 2 := by rw [hgrad_formula]; norm_num
  have hm_eval : ∀ v : ℝ,
      hilbertCubicModel 0 (-3 / 2 : ℝ) 0 (fun w ↦ ‖w‖) (3 / 8 : ℝ) v =
        -(3 / 2 : ℝ) * v + (1 / 8 : ℝ) * |v| ^ 3 := fun v ↦ by
    simp only [hilbertCubicModel_def, zero_add, zero_apply, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs]; ring
  have hm_2 : hilbertCubicModel 0 (-3 / 2 : ℝ) 0 (fun w ↦ ‖w‖) (3 / 8 : ℝ) 2 = -2 := by
    rw [hm_eval 2, abs_of_pos two_pos]; norm_num
  have hmin : ∀ k v, hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k) ≤
      hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) v := fun k v ↦ by
    dsimp only [x, B, phi, mu, s]; rw [hgrad_half, hm_2, hm_eval v]
    by_cases hv : 0 ≤ v
    · rw [abs_of_nonneg hv]
      have hfac : -(3 / 2 : ℝ) * v + (1 / 8 : ℝ) * v ^ 3 - (-2) =
          (1 / 8 : ℝ) * (v - 2) ^ 2 * (v + 4) := by ring
      linarith only [hfac, (by positivity : 0 ≤ (1 / 8 : ℝ) * (v - 2) ^ 2 * (v + 4))]
    · push Not at hv; rw [abs_of_neg hv]
      have hnv : 0 < -v := neg_pos.mpr hv
      have hrew : -(3 / 2 : ℝ) * v + (1 / 8 : ℝ) * (-v) ^ 3 =
          (3 / 2 : ℝ) * (-v) + (1 / 8 : ℝ) * (-v) ^ 3 := by ring
      linarith only [hrew, (by positivity : 0 ≤ (3 / 2 : ℝ) * (-v) + (1 / 8 : ℝ) * (-v) ^ 3)]
  have hratio_val : ∀ k,
      arcsRatio f (x k) (hilbertCubicModel 0 (∇ f (x k)) (B k) (phi k) (mu k) (s k)) (s k) =
        -27 / 2 := fun k ↦ by
    dsimp only [x, B, phi, mu, s]; rw [hgrad_half, hm_2, arcsRatio_def]; simp only [f]; norm_num
  have hgnorm : ∀ k, ‖∇ f (x k)‖ = 3 / 2 := fun k ↦ by
    dsimp only [x]; rw [hgrad_half, Real.norm_eq_abs]; norm_num
  refine ⟨f, B, phi, eta1, eta2, gamma1, gamma2, mu0, x, s, mu, hf_cd, hf_bdd, fun _ ↦ rfl,
    fun _ _ ↦ rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, hmin, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl,
    by rw [show x 0 = 1 / 2 from rfl, hgrad_half]; norm_num, ?_, ?_⟩
  · intro k; rw [hratio_val k, arcsNextTheta_of_lt (by norm_num [eta1])]
  · intro k; rw [hratio_val k, arcsNextMu_of_lt (by norm_num [eta1]) (by norm_num [eta2])]
    dsimp only [mu, gamma1, gamma2]; norm_num
  · simp only [hgnorm, Filter.liminf_const]; norm_num
  · simp only [hgnorm]; intro h; have h0 := tendsto_nhds_unique h tendsto_const_nhds; norm_num at h0

end Witnesses

end PaperLib.Optimization
