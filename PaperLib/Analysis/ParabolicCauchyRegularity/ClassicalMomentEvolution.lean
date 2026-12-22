/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedClassicalSolver
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts

/-!
# Classical Moment Evolution and Weighted Grönwall Estimates

This module establishes scaled smooth radial cutoffs on $\mathbb{R}^d$, the global $C^1_c$
divergence theorem, smooth nonnegative splittings of $C_c^\infty$ functions, uniform slab
diffusion bounds, global spatial integration-by-parts identities against exponentially bounded
$C^2$ weights, the time-integrated moment identity, and weighted $L^1_\gamma$ Grönwall estimates
for exponentially decaying classical solutions of divergence-form parabolic equations
$\partial_t w = \mathrm{div}_x(A(t, x) \nabla_x w)$. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.ParabolicCauchyRegularity.baseRadialBump`: unit smooth radial bump
  function on $\mathbb{R}^d$, equal to $1$ on $\overline{B}(0, 1)$ and supported in
  $\overline{B}(0, 2)$.
- `PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff`: scaled smooth radial cutoff
  $\zeta_R(x) = \zeta_1(R^{-1} x)$ on $\mathbb{R}^d$.

## Main results

- `PaperLib.Analysis.ParabolicCauchyRegularity.exists_bound_gradient_radialCutoff`: uniform
  $O(R^{-1})$ gradient bound for `radialCutoff R` on $\mathbb{R}^d$.
- `PaperLib.Analysis.ParabolicCauchyRegularity.pointwiseDiv_smul_apply`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.integral_pointwiseDiv_eq_zero_of_compactSupport`:
  product rule and global divergence theorem for $C^1_c(\mathbb{R}^d; \mathbb{R}^d)$.
- `PaperLib.Analysis.ParabolicCauchyRegularity.exists_smooth_pos_neg_approx`: nonnegative splitting
  $g = g_+ - g_-$ with $g_+ + g_- \le |g| + \varepsilon \psi$.
- `PaperLib.Analysis.ParabolicCauchyRegularity.exists_slab_A_bounds`: uniform bounds for a
  uniformly elliptic diffusion matrix along a continuous curve.
- `PaperLib.Analysis.ParabolicCauchyRegularity.integral_mul_pointwiseDiv_eq_neg_integral_inner`,
  `ClassicalExpDecaySolution.integral_mul_deriv_eq_neg_integral_inner`,
  `neg_integral_inner_eq_integral_pointwiseDiv_mul`: spatial IBP identities.
- `ClassicalExpDecaySolution.integral_sub_eq_neg_intervalIntegral_inner`:
  time-integrated moment identity on $[t_1, t_2] \subseteq [0, T_1]$.
- `ClassicalExpDecaySolution.integral_mul_le_exp_mul_init_of_nonneg`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.exists_classical_weightedL1_gronwall`:
  weighted Grönwall inequalities for nonnegative and signed solutions.

## References

- R. Bellman (1948), Trans. Amer. Math. Soc. 64, 21–44, doi:10.1090/s0002-9947-1948-0025667-5.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer (2010), doi:10.1007/978-0-387-70914-7.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), doi:10.1090/gsm/019.
- A. M. Il'in, A. S. Kalashnikov, O. A. Oleinik (1962), Russian Math. Surveys 17, 1–143,
  doi:10.1070/rm1962v017n03abeh004115.
- O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva (1968), AMS, doi:10.1090/mmono/023.
- G. M. Lieberman (1996), World Scientific, doi:10.1142/3302.
-/

public section

open MeasureTheory Filter Topology TopologicalSpace TauCeti.PDE
open scoped ENNReal NNReal ContDiff Distributions

namespace PaperLib.Analysis.ParabolicCauchyRegularity

variable {d m : ℕ}

/-! ### 1. Scaled radial cutoffs, $C^1_c$ divergence theorem, and signed splitting -/

/-- Fixed unit smooth radial bump function on $\mathbb{R}^d$, equal to $1$ on $\overline{B}(0,1)$
and supported in $\overline{B}(0,2)$. -/
noncomputable def baseRadialBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Scaled smooth radial cutoff $\zeta_R(x) = \zeta_1(R^{-1} x)$ on $\mathbb{R}^d$. -/
noncomputable def radialCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  baseRadialBump d (R⁻¹ • x)

/-- The scaled radial cutoff `radialCutoff R` is smooth ($C^\infty$) on $\mathbb{R}^d$. -/
lemma contDiff_radialCutoff (R : ℝ) : ContDiff ℝ ∞ (radialCutoff (d := d) R) :=
  (baseRadialBump d).contDiff.comp (contDiff_id.const_smul R⁻¹)

/-- The scaled radial cutoff `radialCutoff R` is everywhere nonnegative. -/
lemma radialCutoff_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ radialCutoff R x :=
  (baseRadialBump d).nonneg

/-- The scaled radial cutoff `radialCutoff R` is everywhere bounded above by $1$. -/
lemma radialCutoff_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : radialCutoff R x ≤ 1 :=
  (baseRadialBump d).le_one

/-- For $R > 0$, `radialCutoff R x = 1` whenever $\|x\| \le R$. -/
lemma radialCutoff_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ R) : radialCutoff R x = 1 :=
  (baseRadialBump d).one_of_mem_closedBall <| by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left hx (inv_pos.mpr hR).le).trans_eq (inv_mul_cancel₀ hR.ne')

/-- For $R > 0$, `radialCutoff R x = 0` whenever $\|x\| \ge 2 R$. -/
lemma radialCutoff_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 2 * R ≤ ‖x‖) : radialCutoff R x = 0 :=
  (baseRadialBump d).zero_of_le_dist <| by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact ((mul_le_mul_of_nonneg_left hx (inv_pos.mpr hR).le).trans_eq'
      (by field_simp [hR.ne']) : (2 : ℝ) ≤ R⁻¹ * ‖x‖)

/-- For $R > 0$, the topological support of `radialCutoff R` lies in $\overline{B}(0, 2 R)$. -/
lemma tsupport_radialCutoff_subset {R : ℝ} (hR : 0 < R) :
    tsupport (radialCutoff (d := d) R) ⊆ Metric.closedBall 0 (2 * R) :=
  closure_minimal (fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt; exact hx (radialCutoff_eq_zero_of_le_norm hR hlt.le))
    Metric.isClosed_closedBall

/-- For $R > 0$, `radialCutoff R` has compact support on $\mathbb{R}^d$. -/
lemma hasCompactSupport_radialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialCutoff (d := d) R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
    (subset_tsupport _ |>.trans (tsupport_radialCutoff_subset hR))

/-- Uniform $O(R^{-1})$ gradient bound for `radialCutoff R` on $\mathbb{R}^d$: there exists
$C_b \ge 0$ depending only on $d$ such that $\|\nabla (\zeta_R)(x)\| \le C_b / R$ for all $R > 0$
and $x \in \mathbb{R}^d$. -/
lemma exists_bound_gradient_radialCutoff (d : ℕ) :
    ∃ C_b ≥ 0, ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin d),
      ‖gradient (radialCutoff R) x‖ ≤ C_b / R := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2
    ).exists_bound_of_continuousOn
    ((baseRadialBump d).contDiff.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      ).norm.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun {R} hR x ↦ ?_⟩
  have hcomp : HasFDerivAt (radialCutoff R)
      ((fderiv ℝ (baseRadialBump d) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ _)) x :=
    (((baseRadialBump d).contDiff.differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul R⁻¹)
  rw [← (InnerProductSpace.toDual ℝ _).norm_map, toDual_gradient, hcomp.fderiv,
    show (fderiv ℝ (baseRadialBump d) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ _) =
      R⁻¹ • fderiv ℝ (baseRadialBump d) (R⁻¹ • x) from by ext v; simp,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hR).le
  by_cases hmem : R⁻¹ • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2
  · have hb := hC₀ (R⁻¹ • x) hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb; exact hb.trans (le_max_left _ _)
  · have hev : (baseRadialBump d : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 (R⁻¹ • x)] 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hmem] with y hy
      rw [Set.mem_compl_iff, Metric.mem_closedBall] at hy
      exact (baseRadialBump d).zero_of_le_dist (not_le.mp hy).le
    rw [hev.fderiv_eq]; simp

/-- Product rule for `pointwiseDiv`: $\mathrm{div}(\varphi F) = \langle \nabla \varphi, F
\rangle + \varphi \mathrm{div} F$. -/
theorem pointwiseDiv_smul_apply {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    pointwiseDiv (fun w ↦ φ w • F w) x =
      inner ℝ (gradient φ x) (F x) + φ x * pointwiseDiv F x := by
  change pointwiseDiv (φ • F) x = _
  rw [pointwiseDiv_eq_sum (hφ.smul hF), pointwiseDiv_eq_sum hF, Finset.mul_sum,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hFi : DifferentiableAt ℝ (fun w ↦ F w i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hF
  have hmul := hφ.hasFDerivAt.fun_mul hFi.hasFDerivAt
  have hfd : fderiv ℝ (fun w ↦ ((φ • F) w) i) x (EuclideanSpace.single i 1) =
      φ x * fderiv ℝ (fun w ↦ F w i) x (EuclideanSpace.single i 1) +
        F x i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [show (fun w ↦ ((φ • F) w) i) = fun w ↦ φ w * F w i from rfl, hmul.fderiv]
    simp [smul_eq_mul]
  rw [hfd, star_trivial, gradient_apply_eq_fderiv_single i]; ring

/-- The pointwise divergence `pointwiseDiv H` of a $C^1$ vector field $H$ on $\mathbb{R}^d$ is
continuous. -/
lemma continuous_pointwiseDiv_of_contDiff_one
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hH : ContDiff ℝ 1 H) :
    Continuous (fun v ↦ pointwiseDiv H v) := by
  rw [show (fun v ↦ pointwiseDiv H v) =
      fun v ↦ ∑ i : Fin d, fderiv ℝ (fun w ↦ H w i) v (EuclideanSpace.single i 1) from
    funext fun v ↦ pointwiseDiv_eq_sum (hH.differentiable one_ne_zero v)]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH).continuous_fderiv one_ne_zero).clm_apply
      continuous_const

/-- **Global divergence theorem** for $C^1_c(\mathbb{R}^d; \mathbb{R}^d)$ vector fields:
$\int_{\mathbb{R}^d} \mathrm{div} F = 0$. -/
theorem integral_pointwiseDiv_eq_zero_of_compactSupport
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x, pointwiseDiv F x = 0 := by
  have hdiv : HasCompactSupport (pointwiseDiv F) :=
    (hFc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] _ ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) T.toLinearMap) (by simp)
  exact ((hF.contDiffOn (s := (⊤ : Opens (EuclideanSpace ℝ (Fin d))))).hasWeakDivergenceOn
    (μ := volume)).integral_eq_zero (hF.continuous.integrable_of_hasCompactSupport hFc)
    ((continuous_pointwiseDiv_of_contDiff_one hF).integrable_of_hasCompactSupport hdiv)

/-- Smooth nonnegative splitting of $g \in C_c^\infty(\mathbb{R}^d)$ with an arbitrary parameter
$\varepsilon > 0$: $g = g_+ - g_-$ with $g_\pm \in C_c^\infty$, $g_\pm \ge 0$, and
$g_+ + g_- \le |g| + \varepsilon \psi$ for a fixed compactly supported cutoff $\psi$. -/
theorem exists_smooth_pos_neg_approx {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ gpos gneg : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ ∞ gpos ∧ HasCompactSupport gpos ∧ (∀ x, 0 ≤ gpos x) ∧
          ContDiff ℝ ∞ gneg ∧ HasCompactSupport gneg ∧ (∀ x, 0 ≤ gneg x) ∧
          (∀ x, g x = gpos x - gneg x) ∧
          (∀ x, gpos x + gneg x ≤ |g x| + ε * ψ x) := by
  obtain ⟨R₀, hR₀⟩ := hgc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : tsupport g ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  refine ⟨radialCutoff R, contDiff_radialCutoff R, hasCompactSupport_radialCutoff hR_pos,
    radialCutoff_nonneg R, radialCutoff_le_one R, fun {ε} hε ↦ ?_⟩
  let s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sqrt (g x ^ 2 + ε ^ 2)
  have hs_cd : ContDiff ℝ ∞ s := contDiff_iff_contDiffAt.mpr fun x ↦
    (Real.contDiffAt_sqrt (by positivity : g x ^ 2 + ε ^ 2 ≠ 0)).comp x
      ((hg.pow 2).add contDiff_const).contDiffAt
  let gpos : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ radialCutoff R x * ((s x + g x) / 2)
  let gneg : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ radialCutoff R x * ((s x - g x) / 2)
  have habs_le : ∀ x, |g x| ≤ s x := fun x ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hs_le : ∀ x, s x ≤ |g x| + ε := fun x ↦ by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |g x| + ε)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (g x), abs_nonneg (g x)])
  refine ⟨gpos, gneg,
    (contDiff_radialCutoff R).mul ((hs_cd.add hg).div_const 2),
    (hasCompactSupport_radialCutoff hR_pos).mul_right,
    fun x ↦ mul_nonneg (radialCutoff_nonneg R x) (by linarith [neg_abs_le (g x), habs_le x]),
    (contDiff_radialCutoff R).mul ((hs_cd.sub hg).div_const 2),
    (hasCompactSupport_radialCutoff hR_pos).mul_right,
    fun x ↦ mul_nonneg (radialCutoff_nonneg R x) (by linarith [le_abs_self (g x), habs_le x]),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ tsupport g
    · have h1 : radialCutoff R x = 1 := radialCutoff_eq_one_of_norm_le hR_pos (by
        have := hsupp hx; rwa [Metric.mem_closedBall, dist_zero_right] at this)
      simp only [gpos, gneg, h1, one_mul]; ring
    · simp only [gpos, gneg, image_eq_zero_of_notMem_tsupport hx]; ring
  · rw [show gpos x + gneg x = radialCutoff R x * s x by dsimp only [gpos, gneg]; ring]
    calc radialCutoff R x * s x ≤ radialCutoff R x * (|g x| + ε) :=
          mul_le_mul_of_nonneg_left (hs_le x) (radialCutoff_nonneg R x)
      _ ≤ 1 * |g x| + ε * radialCutoff R x := by
          rw [mul_add, mul_comm (radialCutoff R x) ε]
          exact add_le_add (mul_le_mul_of_nonneg_right (radialCutoff_le_one R x) (abs_nonneg _))
            le_rfl
      _ = |g x| + ε * radialCutoff R x := by rw [one_mul]

private lemma exists_rpow_le_mul_exp (γ β : ℝ) (_hγ : 0 ≤ γ) (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ r ≥ 1, r ^ γ ≤ C * Real.exp (β * r) := by
  set k : ℕ := ⌈γ⌉₊
  refine ⟨β⁻¹ ^ k * (k.factorial : ℝ), by positivity, fun r hr ↦ ?_⟩
  have h1 : r ^ γ ≤ r ^ k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hr (Nat.le_ceil γ)
  have h3 : (β * r) ^ k ≤ (k.factorial : ℝ) * Real.exp (β * r) := by
    rw [mul_comm (k.factorial : ℝ)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp (β * r) (by positivity) k)
  calc r ^ γ ≤ β⁻¹ ^ k * (β * r) ^ k :=
        h1.trans_eq (by rw [← mul_pow, inv_mul_cancel_left₀ hβ.ne'])
    _ ≤ β⁻¹ ^ k * (k.factorial : ℝ) * Real.exp (β * r) :=
        (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)

private lemma inner_toEuclideanLin_symm_local {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (M.toEuclideanLin y) = inner ℝ (M.toEuclideanLin x) y := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    conj_trivial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show M j i = M i j from congrFun (congrFun hM i) j]; ring

private lemma contDiff_one_toEuclideanLin_apply_local
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, ContDiff ℝ 1 (fun w ↦ M w i j)) (hV : ContDiff ℝ 1 V) :
    ContDiff ℝ 1 (fun w ↦ (M w).toEuclideanLin (V w)) := by
  rw [show (fun w ↦ (M w).toEuclideanLin (V w)) = fun w ↦
      ∑ i : Fin d, (∑ j : Fin d, M w i j * V w j) • EuclideanSpace.single i 1 from by
    ext w i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.single_apply]]
  exact ContDiff.sum fun i _ ↦ (ContDiff.sum fun j _ ↦
    (hM i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hV)).smul contDiff_const

/-! ### 2. Uniform slab diffusion bounds and global spatial integration by parts -/

private lemma abs_matrix_entry_le_of_opNorm {M : Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ}
    (hM : ∀ ξ, ‖M.toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖) (i j : Fin d) : |M i j| ≤ Lam := by
  rw [show M i j = inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (M.toEuclideanLin (EuclideanSpace.single j 1)) by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply]]
  have hns : ∀ k : Fin d, ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    fun k ↦ by simp [PiLp.norm_single]
  exact (abs_real_inner_le_norm _ _).trans <| by
    rw [hns i, one_mul]; simpa [hns j] using hM (EuclideanSpace.single j 1)

/-- Uniform operator-norm, entrywise, first spatial derivative, and $C^1$ regularity bounds for
a uniformly elliptic diffusion matrix family $A(y(t), \cdot)$ along any continuous curve
$y : [0, T_1] \to U$. -/
lemma exists_slab_A_bounds
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T₁ : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hA : IsUniformlyEllipticDiffusion U A)
    (hy_cont : ContinuousOn y (Set.Icc 0 T₁))
    (hy_mem : ∀ t ∈ Set.Icc 0 T₁, y t ∈ U) :
    ∃ Lam C_A : ℝ, 0 < Lam ∧ 0 ≤ C_A ∧
      (∀ t ∈ Set.Icc 0 T₁, ∀ v ξ, ‖(A (y t) v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖) ∧
      (∀ t ∈ Set.Icc 0 T₁, ∀ i j v, |A (y t) v i j| ≤ Lam) ∧
      (∀ t ∈ Set.Icc 0 T₁, ∀ i j v, ‖fderiv ℝ (fun w ↦ A (y t) w i j) v‖ ≤ C_A) ∧
      (∀ t ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A (y t) w i j)) := by
  have hK : IsCompact (y '' Set.Icc 0 T₁) := isCompact_Icc.image_of_continuousOn hy_cont
  have hKU : y '' Set.Icc 0 T₁ ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩; exact hy_mem t ht
  obtain ⟨Lam, hLam, hnorm⟩ := hA.norm_toEuclideanLin_le hKU hK
  obtain ⟨C_A, hCA, hderiv⟩ := hA.2.2.2 (y '' Set.Icc 0 T₁) hKU hK
  exact ⟨Lam, C_A, hLam, hCA,
    fun t ht v ξ ↦ hnorm (y t) ⟨t, ht, rfl⟩ v ξ,
    fun t ht i j v ↦ abs_matrix_entry_le_of_opNorm (hnorm (y t) ⟨t, ht, rfl⟩ v) i j,
    fun t ht i j v ↦ (hderiv i j (y t) ⟨t, ht, rfl⟩ v).1,
    fun t ht i j ↦ contDiffOn_univ.mp (((hA.2.1 i j).comp
      (contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ ∞
        (fun w : EuclideanSpace ℝ (Fin d) ↦ (y t, w)) Set.univ)
      fun w _ ↦ ⟨hy_mem t ht, trivial⟩).of_le (by simp))⟩

private lemma integrable_exp_neg_sub {c c' : ℝ} (hc' : c' < c)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v ↦ Real.exp (-(c - c') * japaneseBracket (v - x₀))) volume := by
  simpa [Real.rpow_zero] using
    integrable_japaneseBracket_rpow_mul_exp_neg (d := d) 0 (c - c') (sub_pos.mpr hc') x₀

private lemma integrable_mul_of_exp_bounds {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c c' C₁ C₂ : ℝ} (hc' : c' < c)
    (hC₁ : 0 ≤ C₁) (hφ_m : AEStronglyMeasurable φ volume)
    (hψ_m : AEStronglyMeasurable ψ volume)
    (hφ_bd : ∀ v, |φ v| ≤ C₁ * Real.exp (c' * japaneseBracket (v - x₀)))
    (hψ_bd : ∀ v, |ψ v| ≤ C₂ * Real.exp (-c * japaneseBracket (v - x₀))) :
    Integrable (fun v ↦ φ v * ψ v) volume := by
  refine Integrable.mono' ((integrable_exp_neg_sub hc' x₀).const_mul (C₁ * C₂))
    (hφ_m.mul hψ_m) (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |φ v| * |ψ v|
      ≤ (C₁ * Real.exp (c' * japaneseBracket (v - x₀))) *
          (C₂ * Real.exp (-c * japaneseBracket (v - x₀))) :=
        mul_le_mul (hφ_bd v) (hψ_bd v) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * Real.exp (-(c - c') * japaneseBracket (v - x₀)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

private lemma integrable_radialCutoff_mul {R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun v ↦ radialCutoff R v * f v) volume :=
  hf.bdd_mul (contDiff_radialCutoff R).continuous.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg R v)]
      exact radialCutoff_le_one R v)

private lemma norm_mul_inner_grad_radialCutoff_le
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R c c' C₁ C₂ C_b : ℝ}
    (hR : 0 < R) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂) (hCb : 0 ≤ C_b)
    (hgrad_cut : ∀ v : EuclideanSpace ℝ (Fin d), ‖gradient (radialCutoff R) v‖ ≤ C_b / R)
    (hφ_bd : ∀ v, |φ v| ≤ C₁ * Real.exp (c' * japaneseBracket (v - x₀)))
    (hV_bd : ∀ v, ‖V v‖ ≤ C₂ * Real.exp (-c * japaneseBracket (v - x₀)))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖φ v * inner ℝ (gradient (radialCutoff R) v) (V v)‖ ≤
      C₁ * (C_b / R) * C₂ * Real.exp (-(c - c') * japaneseBracket (v - x₀)) := by
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := (abs_real_inner_le_norm (gradient (radialCutoff R) v) (V v)).trans
    (mul_le_mul (hgrad_cut v) (hV_bd v) (norm_nonneg _) (by positivity))
  calc |φ v| * |inner ℝ (gradient (radialCutoff R) v) (V v)|
      ≤ (C₁ * Real.exp (c' * japaneseBracket (v - x₀))) *
          ((C_b / R) * (C₂ * Real.exp (-c * japaneseBracket (v - x₀)))) :=
        mul_le_mul (hφ_bd v) h1 (abs_nonneg _) (by positivity)
    _ = C₁ * (C_b / R) * C₂ * Real.exp (-(c - c') * japaneseBracket (v - x₀)) := by
        rw [show -(c - c') * japaneseBracket (v - x₀) =
          c' * japaneseBracket (v - x₀) + -c * japaneseBracket (v - x₀) by ring,
          Real.exp_add]; ring

private lemma integrable_mul_inner_grad_radialCutoff
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R c c' C₁ C₂ : ℝ} (hR : 0 < R) (hc' : c' < c)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hφ_c : Continuous φ) (hV_c : Continuous V)
    (hφ_bd : ∀ v, |φ v| ≤ C₁ * Real.exp (c' * japaneseBracket (v - x₀)))
    (hV_bd : ∀ v, ‖V v‖ ≤ C₂ * Real.exp (-c * japaneseBracket (v - x₀))) :
    Integrable (fun v ↦ φ v * inner ℝ (gradient (radialCutoff R) v) (V v)) volume := by
  obtain ⟨C_b, hCb_nn, hgrad_cut⟩ := exists_bound_gradient_radialCutoff d
  refine Integrable.mono' ((integrable_exp_neg_sub hc' x₀).const_mul (C₁ * (C_b / R) * C₂))
    ((hφ_c.mul (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      ((contDiff_radialCutoff R).continuous_fderiv (by simp))).inner hV_c)).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦
      norm_mul_inner_grad_radialCutoff_le hR hC₁ hC₂ hCb_nn (hgrad_cut hR) hφ_bd hV_bd v)

private lemma tendsto_integral_radialCutoff_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) :
    Tendsto (fun n : ℕ ↦ ∫ v, radialCutoff ((n : ℝ) + 1) v * f v) atTop (𝓝 (∫ v, f v)) :=
  tendsto_integral_of_dominated_convergence (fun v ↦ ‖f v‖)
    (fun _ ↦ ((contDiff_radialCutoff _).continuous.aestronglyMeasurable).mul
      hf.aestronglyMeasurable)
    hf.norm
    (fun _ ↦ Eventually.of_forall fun v ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg _ v)]
      exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ v))
    (Eventually.of_forall fun v ↦ tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨⌈‖v‖⌉₊, fun n hn ↦ by
        have hle : ‖v‖ ≤ (n : ℝ) + 1 :=
          (Nat.le_ceil ‖v‖).trans (by exact_mod_cast Nat.le_succ_of_le hn)
        dsimp only
        rw [radialCutoff_eq_one_of_norm_le (by positivity) hle, one_mul]⟩))

private lemma tendsto_integral_mul_inner_grad_radialCutoff_zero
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c c' C₁ C₂ : ℝ} (hc' : c' < c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hφ_bd : ∀ v, |φ v| ≤ C₁ * Real.exp (c' * japaneseBracket (v - x₀)))
    (hV_bd : ∀ v, ‖V v‖ ≤ C₂ * Real.exp (-c * japaneseBracket (v - x₀))) :
    Tendsto (fun n : ℕ ↦
      ∫ v, φ v * inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) (V v)) atTop (𝓝 0) := by
  obtain ⟨C_b, hCb_nn, hgrad_cut⟩ := exists_bound_gradient_radialCutoff d
  have hexp_int := integrable_exp_neg_sub hc' x₀
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
    (g := fun n : ℕ ↦
      (C₁ * C_b * C₂ * ∫ v, Real.exp (-(c - c') * japaneseBracket (v - x₀))) / ((n : ℝ) + 1))
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
  · set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    calc ‖∫ v, φ v * inner ℝ (gradient (radialCutoff R) v) (V v)‖
        ≤ ∫ v, ‖φ v * inner ℝ (gradient (radialCutoff R) v) (V v)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v, (C₁ * (C_b / R) * C₂) * Real.exp (-(c - c') * japaneseBracket (v - x₀)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hexp_int.const_mul _) (Eventually.of_forall fun v ↦
              norm_mul_inner_grad_radialCutoff_le hR hC₁ hC₂ hCb_nn (hgrad_cut hR) hφ_bd hV_bd v)
      _ = (C₁ * C_b * C₂ * ∫ v, Real.exp (-(c - c') * japaneseBracket (v - x₀))) / R := by
          rw [integral_const_mul]; ring
  · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := C₁ * C_b * C₂ *
        ∫ v, Real.exp (-(c - c') * japaneseBracket (v - x₀)))).mul hinv

private lemma integral_mul_pointwiseDiv_eq_neg_integral_inner_field
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c c' C₁ C₂ : ℝ}
    (hc' : c' < c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hφ_cd : ContDiff ℝ 2 φ)
    (hφ_val : ∀ v, |φ v| ≤ C₁ * Real.exp (c' * japaneseBracket (v - x₀)))
    (hφ_grad : ∀ v, ‖gradient φ v‖ ≤ C₁ * Real.exp (c' * japaneseBracket (v - x₀)))
    (hF_c1 : ContDiff ℝ 1 F)
    (hF_bd : ∀ v, ‖F v‖ ≤ C₂ * Real.exp (-c * japaneseBracket (v - x₀)))
    (hdiv_int : Integrable (fun v ↦ φ v * pointwiseDiv F v) volume) :
    ∫ v, φ v * pointwiseDiv F v = -∫ v, inner ℝ (gradient φ v) (F v) := by
  have hinn_int : Integrable (fun v ↦ inner ℝ (gradient φ v) (F v)) volume := by
    refine Integrable.mono' ((integrable_exp_neg_sub hc' x₀).const_mul (C₁ * C₂))
      ((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hφ_cd.continuous_fderiv (by simp))).inner hF_c1.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |inner ℝ (gradient φ v) (F v)| ≤ ‖gradient φ v‖ * ‖F v‖ := abs_real_inner_le_norm _ _
      _ ≤ (C₁ * Real.exp (c' * japaneseBracket (v - x₀))) *
            (C₂ * Real.exp (-c * japaneseBracket (v - x₀))) :=
          mul_le_mul (hφ_grad v) (hF_bd v) (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * Real.exp (-(c - c') * japaneseBracket (v - x₀)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  have hstep : ∀ n : ℕ,
      ∫ v, radialCutoff ((n : ℝ) + 1) v * (φ v * pointwiseDiv F v) =
        -(∫ v, radialCutoff ((n : ℝ) + 1) v * inner ℝ (gradient φ v) (F v)) -
          ∫ v, φ v * inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) (F v) := fun n ↦ by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hG_c1 : ContDiff ℝ 1 (fun v ↦ (radialCutoff R v * φ v) • F v) :=
      (((contDiff_radialCutoff R).of_le (by simp)).mul (hφ_cd.of_le one_le_two)).smul hF_c1
    have hG_cs : HasCompactSupport (fun v ↦ (radialCutoff R v * φ v) • F v) :=
      ((hasCompactSupport_radialCutoff hR).mul_right).smul_right
    have hdiv0 := integral_pointwiseDiv_eq_zero_of_compactSupport hG_c1 hG_cs
    have hdiv_eq : ∀ v, pointwiseDiv (fun w ↦ (radialCutoff R w * φ w) • F w) v =
        radialCutoff R v * (φ v * pointwiseDiv F v) +
          radialCutoff R v * inner ℝ (gradient φ v) (F v) +
          φ v * inner ℝ (gradient (radialCutoff R) v) (F v) := fun v ↦ by
      have hcut_d := (contDiff_radialCutoff R).differentiable (by simp) v
      have hφ_d := hφ_cd.differentiable (by simp) v
      have hmul_d : DifferentiableAt ℝ (fun w ↦ radialCutoff R w * φ w) v := hcut_d.mul hφ_d
      rw [pointwiseDiv_smul_apply hmul_d (hF_c1.differentiable one_ne_zero v)]
      have hgrad_prod : gradient (fun w ↦ radialCutoff R w * φ w) v =
          radialCutoff R v • gradient φ v + φ v • gradient (radialCutoff R) v := by
        apply (InnerProductSpace.toDual ℝ _).injective
        have hfd := (hcut_d.hasFDerivAt.mul hφ_d.hasFDerivAt).fderiv
        have heq : (fun w ↦ radialCutoff R w * φ w) = radialCutoff R * φ := rfl
        simp only [map_add, map_smul, toDual_gradient, heq, hfd]
      rw [hgrad_prod, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    have hi1 := integrable_radialCutoff_mul (R := R) hdiv_int
    have hi2 := integrable_radialCutoff_mul (R := R) hinn_int
    have hi12 : Integrable (fun v ↦ radialCutoff R v * (φ v * pointwiseDiv F v) +
        radialCutoff R v * inner ℝ (gradient φ v) (F v)) volume := hi1.add hi2
    have hi3 := integrable_mul_inner_grad_radialCutoff hR hc' hC₁ hC₂
      hφ_cd.continuous hF_c1.continuous hφ_val hF_bd
    simp_rw [hdiv_eq] at hdiv0
    rw [integral_add hi12 hi3, integral_add hi1 hi2] at hdiv0
    linarith
  have hrhs := (tendsto_integral_radialCutoff_mul hinn_int).neg.sub
    (tendsto_integral_mul_inner_grad_radialCutoff_zero hc' hC₁ hC₂ hφ_val hF_bd)
  rw [sub_zero] at hrhs
  exact tendsto_nhds_unique ((tendsto_integral_radialCutoff_mul hdiv_int).congr hstep) hrhs

/-- **First global spatial integration by parts** for a $C^1$ diffusion matrix $M$ with uniform
operator-norm bound $\Lambda$, a $C^2$ profile $w$ with exponentially decaying gradient, and an
exponentially bounded $C^2$ weight $\eta$ of growth rate $c' < c$:
$\int \eta \,\mathrm{div}(M \nabla w) = -\int \langle \nabla \eta, M \nabla w \rangle$. -/
theorem integral_mul_pointwiseDiv_eq_neg_integral_inner
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {w η : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c c' Lam C_w C_η : ℝ}
    (hc' : c' < c) (hLam : 0 ≤ Lam) (hCw : 0 ≤ C_w) (hCη : 0 ≤ C_η)
    (hM_op : ∀ v ξ, ‖(M v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hM_c1 : ∀ i j, ContDiff ℝ 1 (fun z ↦ M z i j))
    (hw_cd : ContDiff ℝ 2 w)
    (hw_grad : ∀ v, ‖gradient w v‖ ≤ C_w * Real.exp (-c * japaneseBracket (v - x₀)))
    (hη_cd : ContDiff ℝ 2 η)
    (hη_val : ∀ v, |η v| ≤ C_η * Real.exp (c' * japaneseBracket (v - x₀)))
    (hη_grad : ∀ v, ‖gradient η v‖ ≤ C_η * Real.exp (c' * japaneseBracket (v - x₀)))
    (hdiv_int : Integrable
      (fun v ↦ η v * pointwiseDiv (fun z ↦ (M z).toEuclideanLin (gradient w z)) v) volume) :
    ∫ v, η v * pointwiseDiv (fun z ↦ (M z).toEuclideanLin (gradient w z)) v =
      -∫ v, inner ℝ (gradient η v) ((M v).toEuclideanLin (gradient w v)) :=
  integral_mul_pointwiseDiv_eq_neg_integral_inner_field hc' hCη (mul_nonneg hLam hCw)
    hη_cd hη_val hη_grad
    (contDiff_one_toEuclideanLin_apply_local hM_c1
      ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hw_cd.fderiv_right (by norm_num))))
    (fun v ↦ (hM_op v _).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw_grad v) hLam))
    hdiv_int

/-- **First global spatial integration by parts** for a `ClassicalExpDecaySolution` against an
exponentially bounded $C^2$ weight $\eta$, assuming direct operator-norm and $C^1$ bounds on
the spatial diffusion slice $A(t, \cdot)$. -/
theorem ClassicalExpDecaySolution.integral_mul_deriv_eq_neg_integral_inner
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁_pos : 0 < T₁} {α : ℝ≥0} {hα : α ≤ 1}
    {a : Fin d → Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (S : ClassicalExpDecaySolution hα A g hT₁_pos a b x₀ c)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T₁)
    {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hA_op : ∀ v ξ, ‖(A t v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_c1 : ∀ i j, ContDiff ℝ 1 (fun w ↦ A t w i j))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} {c' C_η : ℝ}
    (hc' : c' < c) (hCη : 0 ≤ C_η) (hη_cd : ContDiff ℝ 2 η)
    (hη_val : ∀ x, |η x| ≤ C_η * Real.exp (c' * japaneseBracket (x - x₀)))
    (hη_grad : ∀ x, ‖gradient η x‖ ≤ C_η * Real.exp (c' * japaneseBracket (x - x₀))) :
    ∫ v, η v * deriv (fun s ↦ S.w s v) t =
      -∫ v, inner ℝ (gradient η v) ((A t v).toEuclideanLin (gradient (S.w t) v)) := by
  have ht_cc : t ∈ Set.Icc 0 T₁ := ⟨ht.1.le, ht.2.le⟩
  have hpde : ∀ v, deriv (fun s ↦ S.w s v) t =
      pointwiseDiv (fun z ↦ (A t z).toEuclideanLin (gradient (S.w t) z)) v :=
    S.hw_classical.2.2.2.2.2 t ht
  have hdt_cont : Continuous (fun v ↦ deriv (fun s ↦ S.w s v) t) := by
    have h_eq : (fun v ↦ deriv (fun s ↦ S.w s v) t) = fun v ↦
        Real.exp (-c * japaneseBracket (v - x₀)) * TauCeti.ParabolicC2HolderSpace.timeDerivL S.v
          (TauCeti.ParabolicSpaceTime.slabMk v ⟨t, ht_cc⟩) := funext fun v ↦
      ((S.hasDerivWithinAt_time v t ht_cc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
    rw [h_eq]
    exact (Real.continuous_exp.comp (continuous_const.mul
      (continuous_japaneseBracket.comp (continuous_id.sub continuous_const)))).mul
      ((TauCeti.ParabolicC2HolderSpace.timeDerivL S.v).continuous.comp
        (TauCeti.ParabolicSpaceTime.continuous_slabMk.comp (continuous_id.prodMk continuous_const)))
  have hdt_int : Integrable (fun v ↦ η v * deriv (fun s ↦ S.w s v) t) volume :=
    integrable_mul_of_exp_bounds hc' hCη hη_cd.continuous.aestronglyMeasurable
      hdt_cont.aestronglyMeasurable hη_val (S.abs_deriv_le t ht)
  simpa only [hpde] using integral_mul_pointwiseDiv_eq_neg_integral_inner hc' hLam
    S.decayBound_nonneg hCη hA_op hA_c1 (S.contDiff_two t ht_cc) (S.norm_gradient_le t ht_cc)
    hη_cd hη_val hη_grad (by simpa only [hpde] using hdt_int)

/-- **Second global spatial integration by parts** for a symmetric $C^1$ diffusion matrix $M$
with uniform operator-norm bound $\Lambda$, a $C^2$ exponentially decaying profile $w$, and an
exponentially bounded $C^2$ weight $\eta$ with exponentially bounded divergence
$\mathrm{div}(M \nabla \eta)$:
$-\int \langle \nabla \eta, M \nabla w \rangle = \int \mathrm{div}(M \nabla \eta) \, w$. -/
theorem neg_integral_inner_eq_integral_pointwiseDiv_mul
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {w η : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c c' Lam C_w C_η : ℝ}
    (hc' : c' < c) (hLam : 0 ≤ Lam) (hCw : 0 ≤ C_w) (hCη : 0 ≤ C_η)
    (hM_symm : ∀ v, (M v).IsSymm)
    (hM_op : ∀ v ξ, ‖(M v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hM_c1 : ∀ i j, ContDiff ℝ 1 (fun z ↦ M z i j))
    (hw_cd : ContDiff ℝ 2 w)
    (hw_val : ∀ v, |w v| ≤ C_w * Real.exp (-c * japaneseBracket (v - x₀)))
    (hw_grad : ∀ v, ‖gradient w v‖ ≤ C_w * Real.exp (-c * japaneseBracket (v - x₀)))
    (hη_cd : ContDiff ℝ 2 η)
    (hη_grad : ∀ x, ‖gradient η x‖ ≤ C_η * Real.exp (c' * japaneseBracket (x - x₀)))
    (hη_div : ∀ x, |pointwiseDiv (fun z ↦ (M z).toEuclideanLin (gradient η z)) x| ≤
      C_η * Real.exp (c' * japaneseBracket (x - x₀))) :
    -(∫ v, inner ℝ (gradient η v) ((M v).toEuclideanLin (gradient w v))) =
      ∫ v, pointwiseDiv (fun z ↦ (M z).toEuclideanLin (gradient η z)) v * w v := by
  set H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun v ↦ (M v).toEuclideanLin (gradient η v)
  have hH_c1 : ContDiff ℝ 1 H := contDiff_one_toEuclideanLin_apply_local hM_c1
    ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hη_cd.fderiv_right (by norm_num)))
  have hdiv_int : Integrable (fun v ↦ w v * pointwiseDiv H v) volume :=
    integrable_mul_of_exp_bounds (c := -c') (c' := -c) (by linarith) hCw
      hw_cd.continuous.aestronglyMeasurable
      (continuous_pointwiseDiv_of_contDiff_one hH_c1).aestronglyMeasurable hw_val
      (fun v ↦ by simpa only [neg_neg] using hη_div v)
  have hibp := integral_mul_pointwiseDiv_eq_neg_integral_inner_field (c := -c') (c' := -c)
    (by linarith) hCw (mul_nonneg hLam hCη) hw_cd hw_val hw_grad hH_c1
    (fun v ↦ (hM_op v _).trans (by
      simpa only [neg_neg, mul_assoc] using mul_le_mul_of_nonneg_left (hη_grad v) hLam))
    hdiv_int
  have hsymm : ∀ v, inner ℝ (gradient w v) (H v) =
      inner ℝ (gradient η v) ((M v).toEuclideanLin (gradient w v)) := fun v ↦ by
    dsimp only [H]; rw [inner_toEuclideanLin_symm_local (hM_symm v), real_inner_comm]
  simp_rw [hsymm, mul_comm (w _)] at hibp
  linarith

/-! ### 3. Time-integrated moment identity and classical Grönwall inequalities -/

private lemma continuous_classicalExpDecay_timeDeriv
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {T₁ : ℝ}
    {hT₁_pos : 0 < T₁} {α : ℝ≥0} {hα : α ≤ 1} {a b}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (S : ClassicalExpDecaySolution hα A g hT₁_pos a b x₀ c) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-c * japaneseBracket (p.2 - x₀)) * TauCeti.ParabolicC2HolderSpace.timeDerivL S.v
        (TauCeti.ParabolicSpaceTime.slabMk p.2 (Set.projIcc 0 T₁ hT₁_pos.le p.1))) :=
  (Real.continuous_exp.comp (continuous_const.mul
    (continuous_japaneseBracket.comp (continuous_snd.sub continuous_const)))).mul
    ((TauCeti.ParabolicC2HolderSpace.timeDerivL S.v).continuous.comp
      (TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
        (continuous_snd.prodMk ((continuous_projIcc (h := hT₁_pos.le)).comp continuous_fst))))

/-- **Time-integrated moment identity** for a `ClassicalExpDecaySolution` and a fixed
time-independent $C^2$ weight $\eta$ with exponential growth rate $c' < c$, assuming direct
uniform operator-norm and spatial $C^1$ bounds on $A$ over $[0, T_1]$. -/
theorem ClassicalExpDecaySolution.integral_sub_eq_neg_intervalIntegral_inner
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁_pos : 0 < T₁} {α : ℝ≥0} {hα : α ≤ 1}
    {a : Fin d → Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (S : ClassicalExpDecaySolution hα A g hT₁_pos a b x₀ c)
    {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hA_op : ∀ r ∈ Set.Icc 0 T₁, ∀ v ξ, ‖(A r v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_c1 : ∀ r ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A r w i j))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} {c' C_η : ℝ}
    (hc' : c' < c) (hCη : 0 ≤ C_η) (hη_cd : ContDiff ℝ 2 η)
    (hη_val : ∀ x, |η x| ≤ C_η * Real.exp (c' * japaneseBracket (x - x₀)))
    (hη_grad : ∀ x, ‖gradient η x‖ ≤ C_η * Real.exp (c' * japaneseBracket (x - x₀)))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T₁) :
    (∫ v, η v * S.w t₂ v) - (∫ v, η v * S.w t₁ v) =
      -∫ r in t₁..t₂, ∫ v, inner ℝ (gradient η v)
        ((A r v).toEuclideanLin (gradient (S.w r) v)) := by
  set D : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r v ↦
    Real.exp (-c * japaneseBracket (v - x₀)) * TauCeti.ParabolicC2HolderSpace.timeDerivL S.v
      (TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r))
  set C_D : ℝ := ‖TauCeti.ParabolicC2HolderSpace.timeDerivL S.v‖
  have hD_cont := continuous_classicalExpDecay_timeDeriv S
  have hD_bound : ∀ r v, |η v * D r v| ≤
      (C_η * C_D) * Real.exp (-(c - c') * japaneseBracket (v - x₀)) := fun r v ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htd : |TauCeti.ParabolicC2HolderSpace.timeDerivL S.v
        (TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r))| ≤ C_D := by
      simpa only [Real.norm_eq_abs] using
        (TauCeti.ParabolicC2HolderSpace.timeDerivL S.v).norm_apply_le _
    calc |η v| * (Real.exp (-c * japaneseBracket (v - x₀)) * _)
        ≤ (C_η * Real.exp (c' * japaneseBracket (v - x₀))) *
            (Real.exp (-c * japaneseBracket (v - x₀)) * C_D) :=
          mul_le_mul (hη_val v) (mul_le_mul_of_nonneg_left htd (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = (C_η * C_D) * Real.exp (-(c - c') * japaneseBracket (v - x₀)) := by
          rw [mul_comm (Real.exp (-c * _)) C_D, mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  have hw_int : ∀ t ∈ Set.Icc 0 T₁, Integrable (fun v ↦ η v * S.w t v) volume := fun t ht ↦
    integrable_mul_of_exp_bounds hc' hCη hη_cd.continuous.aestronglyMeasurable
      (S.contDiff_two t ht).continuous.aestronglyMeasurable hη_val (S.abs_w_le t ht)
  have hftc : ∀ v, η v * S.w t₂ v - η v * S.w t₁ v = ∫ r in t₁..t₂, η v * D r v := fun v ↦ by
    rw [← mul_sub, intervalIntegral.integral_const_mul]; congr 1
    have hcont_v : ContinuousOn (fun s ↦ S.w s v) (Set.Icc t₁ t₂) :=
      (S.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hderiv_v : ∀ r ∈ Set.Ioo t₁ t₂, HasDerivAt (fun s ↦ S.w s v) (D r v) r := fun r hr ↦ by
      have hr_oo : r ∈ Set.Ioo 0 T₁ := ⟨lt_of_le_of_lt ht₁ hr.1, lt_of_lt_of_le hr.2 ht₂⟩
      have hr_cc : r ∈ Set.Icc 0 T₁ := ⟨hr_oo.1.le, hr_oo.2.le⟩
      simpa only [D, Set.projIcc_of_mem hT₁_pos.le hr_cc] using
        (S.hasDerivWithinAt_time v r hr_cc).hasDerivAt (Icc_mem_nhds hr_oo.1 hr_oo.2)
    have hint_v : IntervalIntegrable (fun r ↦ D r v) volume t₁ t₂ :=
      (hD_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable t₁ t₂
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hcont_v hderiv_v hint_v).symm
  have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ η p.2 * D p.1 p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod volume) := by
    have hbd_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (C_η * C_D) * Real.exp (-(c - c') * japaneseBracket (p.2 - x₀)))
        ((volume.restrict (Set.Ioc t₁ t₂)).prod volume) :=
      (integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioc t₁ t₂))).mul_prod
        ((integrable_exp_neg_sub hc' x₀).const_mul (C_η * C_D)) |>.congr
          (Eventually.of_forall fun p ↦ by simp)
    exact Integrable.mono' hbd_int
      ((hη_cd.continuous.comp continuous_snd).mul hD_cont).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hD_bound p.1 p.2)
  have hswap : ∫ v, (∫ r in t₁..t₂, η v * D r v) = ∫ r in t₁..t₂, ∫ v, η v * D r v := by
    simp_rw [intervalIntegral.integral_of_le ht₁₂]; exact integral_integral_swap hprod_int.swap
  rw [← integral_sub (hw_int t₂ ⟨ht₁.trans ht₁₂, ht₂⟩) (hw_int t₁ ⟨ht₁, ht₁₂.trans ht₂⟩)]
  simp_rw [hftc]
  rw [hswap, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ r ∂volume, r ∈ Set.Ioo t₁ t₂ ↔ r ∈ Set.uIoc t₁ t₂ := by
    rw [Set.uIoc_of_le ht₁₂]
    filter_upwards [show ∀ᵐ r ∂volume, r ≠ t₂ by rw [ae_iff]; simp] with r hr
    exact ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, lt_of_le_of_ne h.2 hr⟩⟩
  filter_upwards [hae] with r hr hmem
  have hr_oo : r ∈ Set.Ioo 0 T₁ :=
    ⟨lt_of_le_of_lt ht₁ (hr.mpr hmem).1, lt_of_lt_of_le (hr.mpr hmem).2 ht₂⟩
  have hr_cc : r ∈ Set.Icc 0 T₁ := ⟨hr_oo.1.le, hr_oo.2.le⟩
  have heq_D : (fun v ↦ η v * D r v) = fun v ↦ η v * deriv (fun s ↦ S.w s v) r := funext fun v ↦ by
    rw [((S.hasDerivWithinAt_time v r hr_cc).hasDerivAt (Icc_mem_nhds hr_oo.1 hr_oo.2)).deriv]
    simp only [D, Set.projIcc_of_mem hT₁_pos.le hr_cc]
  rw [heq_D]
  exact S.integral_mul_deriv_eq_neg_integral_inner hr_oo hLam (hA_op r hr_cc) (hA_c1 r hr_cc)
    hc' hCη hη_cd hη_val hη_grad

/-- General weighted Grönwall inequality for a nonnegative `ClassicalExpDecaySolution` against a
nonnegative $C^2$ weight $\eta$ satisfying $|\mathrm{div}(A(r)\nabla\eta)| \le M_\eta \eta$,
assuming direct symmetry, operator-norm, spatial $C^1$, and temporal continuity bounds on
$A$ over $[0, T_1]$. -/
theorem ClassicalExpDecaySolution.integral_mul_le_exp_mul_init_of_nonneg
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁_pos : 0 < T₁} {α : ℝ≥0} {hα : α ≤ 1}
    {a : Fin d → Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (S : ClassicalExpDecaySolution hα A g hT₁_pos a b x₀ c)
    (hg_nn : ∀ x, 0 ≤ g x)
    {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hA_symm : ∀ r ∈ Set.Icc 0 T₁, ∀ v, (A r v).IsSymm)
    (hA_op : ∀ r ∈ Set.Icc 0 T₁, ∀ v ξ, ‖(A r v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_c1 : ∀ r ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A r w i j))
    (hA_cont_t : ∀ v i j, ContinuousOn (fun r ↦ A r v i j) (Set.Icc 0 T₁))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} {c' C_η M_η : ℝ}
    (hc' : c' < c) (hCη : 0 ≤ C_η) (hMη : 0 ≤ M_η) (hη_cd : ContDiff ℝ 2 η)
    (hη_nn : ∀ x, 0 ≤ η x)
    (hη_val : ∀ x, |η x| ≤ C_η * Real.exp (c' * japaneseBracket (x - x₀)))
    (hη_grad : ∀ x, ‖gradient η x‖ ≤ C_η * Real.exp (c' * japaneseBracket (x - x₀)))
    (hη_div_le : ∀ r ∈ Set.Icc 0 T₁, ∀ x,
      |pointwiseDiv (fun w ↦ (A r w).toEuclideanLin (gradient η w)) x| ≤ M_η * η x) :
    ∀ t ∈ Set.Icc 0 T₁, ∫ v, η v * S.w t v ≤ (∫ v, η v * g v) * Real.exp (M_η * t) := by
  have hw_nn : ∀ r x, 0 ≤ S.w r x := (S.nonneg_of_init_nonneg hg_nn).2
  have hexp_int := integrable_exp_neg_sub hc' x₀
  set Φ : ℝ → ℝ := fun r ↦ ∫ v, η v * S.w r v
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T₁) := fun t₀ ht₀ ↦
    continuousWithinAt_of_dominated
      (bound := fun v ↦ (C_η * S.decayBound) * Real.exp (-(c - c') * japaneseBracket (v - x₀)))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (hη_cd.continuous.mul (S.contDiff_two t ht).continuous).aestronglyMeasurable)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |η v| * |S.w t v|
            ≤ (C_η * Real.exp (c' * japaneseBracket (v - x₀))) *
                (S.decayBound * Real.exp (-c * japaneseBracket (v - x₀))) :=
              mul_le_mul (hη_val v) (S.abs_w_le t ht v) (abs_nonneg _) (by positivity)
          _ = C_η * S.decayBound * Real.exp (-(c - c') * japaneseBracket (v - x₀)) := by
              rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring)
      (hexp_int.const_mul (C_η * S.decayBound))
      (Eventually.of_forall fun v ↦ (continuous_const.mul
        (S.continuous.comp (continuous_id.prodMk continuous_const))).continuousWithinAt)
  have hΦ_gron : ∀ t ∈ Set.Icc 0 T₁, Φ t ≤ Φ 0 + M_η * ∫ r in (0 : ℝ)..t, Φ r := by
    intro t ht
    have hid := S.integral_sub_eq_neg_intervalIntegral_inner hLam hA_op hA_c1
      hc' hCη hη_cd hη_val hη_grad le_rfl ht.1 ht.2
    have hbound_r : ∀ r ∈ Set.Icc 0 t,
        -(∫ v, inner ℝ (gradient η v) ((A r v).toEuclideanLin (gradient (S.w r) v))) ≤
          M_η * Φ r := fun r hr ↦ by
      have hr_cc : r ∈ Set.Icc 0 T₁ := ⟨hr.1, hr.2.trans ht.2⟩
      have hdiv_exp : ∀ x, |pointwiseDiv (fun w ↦ (A r w).toEuclideanLin (gradient η w)) x| ≤
          (M_η * C_η) * Real.exp (c' * japaneseBracket (x - x₀)) := fun x ↦
        (hη_div_le r hr_cc x).trans (by
          rw [mul_assoc, ← abs_of_nonneg (hη_nn x)]
          exact mul_le_mul_of_nonneg_left (hη_val x) hMη)
      have hibp2 := neg_integral_inner_eq_integral_pointwiseDiv_mul
        hc' hLam S.decayBound_nonneg (by positivity : 0 ≤ max C_η (M_η * C_η))
        (hA_symm r hr_cc) (hA_op r hr_cc) (hA_c1 r hr_cc)
        (S.contDiff_two r hr_cc) (S.abs_w_le r hr_cc) (S.norm_gradient_le r hr_cc) hη_cd
        (fun x ↦ (hη_grad x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.exp_pos _).le))
        (fun x ↦ (hdiv_exp x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.exp_pos _).le))
      rw [hibp2]
      have hH_c1 := contDiff_one_toEuclideanLin_apply_local (hA_c1 r hr_cc)
        ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hη_cd.fderiv_right (by norm_num)))
      have hdiv_int := integrable_mul_of_exp_bounds hc' (mul_nonneg hMη hCη)
        (continuous_pointwiseDiv_of_contDiff_one hH_c1).aestronglyMeasurable
        (S.contDiff_two r hr_cc).continuous.aestronglyMeasurable hdiv_exp (S.abs_w_le r hr_cc)
      have hΦ_int : Integrable (fun v ↦ M_η * (η v * S.w r v)) volume :=
        (integrable_mul_of_exp_bounds hc' hCη hη_cd.continuous.aestronglyMeasurable
          (S.contDiff_two r hr_cc).continuous.aestronglyMeasurable
          hη_val (S.abs_w_le r hr_cc)).const_mul M_η
      calc ∫ v, pointwiseDiv (fun w ↦ (A r w).toEuclideanLin (gradient η w)) v * S.w r v
          ≤ ∫ v, M_η * (η v * S.w r v) :=
            integral_mono hdiv_int hΦ_int fun v ↦ by
              calc pointwiseDiv _ v * S.w r v
                  ≤ |pointwiseDiv _ v| * S.w r v :=
                    mul_le_mul_of_nonneg_right (le_abs_self _) (hw_nn r v)
                _ ≤ (M_η * η v) * S.w r v :=
                    mul_le_mul_of_nonneg_right (hη_div_le r hr_cc v) (hw_nn r v)
                _ = M_η * (η v * S.w r v) := mul_assoc _ _ _
        _ = M_η * Φ r := integral_const_mul _ _
    have hcont_lhs : IntervalIntegrable
        (fun r ↦ -(∫ v, inner ℝ (gradient η v) ((A r v).toEuclideanLin (gradient (S.w r) v))))
        volume 0 t := by
      have hG_cont : ContinuousOn (fun r ↦ ∫ v, inner ℝ (gradient η v)
          ((A r v).toEuclideanLin (gradient (S.w r) v))) (Set.Icc 0 T₁) := fun r₀ hr₀ ↦
        continuousWithinAt_of_dominated
          (bound := fun v ↦ (C_η * Lam * S.decayBound) *
            Real.exp (-(c - c') * japaneseBracket (v - x₀)))
          (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
            (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
              (hη_cd.continuous_fderiv (by simp))).inner
              (contDiff_one_toEuclideanLin_apply_local (hA_c1 r hr)
                ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
                  ((S.contDiff_two r hr).fderiv_right (by norm_num)))).continuous
              ).aestronglyMeasurable)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ Eventually.of_forall fun v ↦ by
            rw [Real.norm_eq_abs]
            calc |inner ℝ (gradient η v) ((A r v).toEuclideanLin (gradient (S.w r) v))|
                ≤ ‖gradient η v‖ * ‖(A r v).toEuclideanLin (gradient (S.w r) v)‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ (C_η * Real.exp (c' * japaneseBracket (v - x₀))) *
                    (Lam * (S.decayBound * Real.exp (-c * japaneseBracket (v - x₀)))) :=
                  mul_le_mul (hη_grad v) ((hA_op r hr v _).trans
                    (mul_le_mul_of_nonneg_left (S.norm_gradient_le r hr v) hLam))
                    (norm_nonneg _) (by positivity)
              _ = C_η * Lam * S.decayBound * Real.exp (-(c - c') * japaneseBracket (v - x₀)) := by
                  rw [← mul_assoc Lam S.decayBound, mul_mul_mul_comm, ← Real.exp_add]; ring_nf)
          (hexp_int.const_mul (C_η * Lam * S.decayBound))
          (Eventually.of_forall fun v ↦ by
            have hgr_cont_r : ContinuousOn (fun r ↦ gradient (S.w r) v) (Set.Icc 0 T₁) := by
              let gslab := fun r ↦
                TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r)
              have hgslab : Continuous gslab := TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
                (continuous_const.prodMk (continuous_projIcc (h := hT₁_pos.le)))
              have hct : Continuous (fun r ↦ Real.exp (-c * japaneseBracket (v - x₀)) •
                  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
                    (TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v (gslab r) +
                      (fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) v).smulRight
                        (S.v (gslab r)))) :=
                continuous_smul.comp (continuous_const.prodMk
                  ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
                    (continuous_add.comp
                      (((TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v).continuous.comp
                        hgslab).prodMk
                        (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin d)) ℝ
                          (fderiv ℝ (fun z ↦ -c * japaneseBracket (z - x₀)) v)).continuous).comp
                          ((TauCeti.ParabolicC2HolderSpace.valueL S.v).continuous.comp hgslab))))))
              refine hct.continuousOn.congr fun r hr ↦ ?_
              have hℓ_cd : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦
                  -c * japaneseBracket (z - x₀)) :=
                contDiff_const.mul (contDiff_japaneseBracket.comp (contDiff_id.sub contDiff_const))
              have hslice : S.w r = fun z ↦ Real.exp (-c * japaneseBracket (z - x₀)) *
                  S.v (TauCeti.ParabolicSpaceTime.slabMk z ⟨r, hr⟩) := funext fun z ↦ by
                rw [S.w_def, Set.projIcc_of_mem hT₁_pos.le hr]
              have hfd := (TauCeti.ParabolicC2HolderSpace.hasFDerivAt_exp_smul
                (hℓ_cd.differentiable (by simp) v) S.v ⟨r, hr⟩).fderiv
              simp only [smul_eq_mul] at hfd
              apply (InnerProductSpace.toDual ℝ _).injective
              simp only [map_smul, toDual_gradient, hslice, hfd,
                LinearIsometryEquiv.apply_symm_apply, gslab, Set.projIcc_of_mem hT₁_pos.le hr]
            have hAv_cont : ContinuousOn (fun r ↦ (A r v).toEuclideanLin (gradient (S.w r) v))
                (Set.Icc 0 T₁) := by
              rw [show (fun r ↦ (A r v).toEuclideanLin (gradient (S.w r) v)) = fun r ↦
                  ∑ i : Fin d, (∑ j : Fin d, A r v i j * gradient (S.w r) v j) •
                    EuclideanSpace.single i 1 from funext fun r ↦ by
                ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                  Finset.sum_apply, Pi.single_apply]]
              exact continuousOn_finsetSum Finset.univ fun i _ ↦
                (continuousOn_finsetSum Finset.univ fun j _ ↦ (hA_cont_t v i j).mul
                  ((EuclideanSpace.proj j).continuous.comp_continuousOn hgr_cont_r)).smul
                  continuousOn_const
            exact (continuousOn_const.inner hAv_cont) r₀ hr₀)
      exact (hG_cont.neg.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hle_int := intervalIntegral.integral_mono_on ht.1 hcont_lhs
      (((hΦ_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1).const_mul
        M_η) hbound_r
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hle_int
    change Φ t - Φ 0 = _ at hid; linarith
  intro t ht
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hΦ_cont.integrableOn_Icc hMη
    ((ae_restrict_mem measurableSet_Icc).mono hΦ_gron) ht (hΦ_gron t ht)
  have h0 : Φ 0 = ∫ v, η v * g v :=
    integral_congr_ae (Eventually.of_forall fun v ↦ by dsimp only; rw [S.w_zero])
  simpa only [Φ, h0, sub_zero] using hres

private lemma deriv_bounds_japaneseBracket_rpow {γ : ℝ} (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun z ↦ japaneseBracket z ^ γ) x‖ ≤ γ * japaneseBracket x ^ γ ∧
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ japaneseBracket z ^ γ)) x‖ ≤
      (γ * |γ - 1| + 2 * γ) * japaneseBracket x ^ γ := by
  have hjb_ge : 1 ≤ japaneseBracket x := one_le_japaneseBracket x
  have hjb_pos : 0 < japaneseBracket x := japaneseBracket_pos x
  have hfd1 : ∀ z : EuclideanSpace ℝ (Fin d), fderiv ℝ (fun w ↦ japaneseBracket w ^ γ) z =
      (γ * japaneseBracket z ^ (γ - 1)) • fderiv ℝ japaneseBracket z := fun z ↦
    ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl (japaneseBracket_pos z).ne')).comp_hasFDerivAt z
      (contDiff_japaneseBracket.differentiable (by simp) z).hasFDerivAt).fderiv
  have h1 : ‖gradient (fun z ↦ japaneseBracket z ^ γ) x‖ ≤ γ * japaneseBracket x ^ γ := by
    rw [← (InnerProductSpace.toDual ℝ _).norm_map, toDual_gradient, hfd1 x, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hγ (Real.rpow_nonneg hjb_pos.le _))]
    calc γ * japaneseBracket x ^ (γ - 1) * ‖fderiv ℝ japaneseBracket x‖
        ≤ γ * japaneseBracket x ^ (γ - 1) * 1 :=
          mul_le_mul_of_nonneg_left (norm_fderiv_japaneseBracket_le x) (by positivity)
      _ ≤ γ * japaneseBracket x ^ γ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hjb_ge (by linarith)) hγ
  have h2 : ‖fderiv ℝ (fderiv ℝ (fun z ↦ japaneseBracket z ^ γ)) x‖ ≤
      (γ * |γ - 1| + 2 * γ) * japaneseBracket x ^ γ := by
    rw [show fderiv ℝ (fun w ↦ japaneseBracket w ^ γ) = fun z ↦
        (γ * japaneseBracket z ^ (γ - 1)) • fderiv ℝ japaneseBracket z from funext hfd1]
    have hsc : HasFDerivAt (fun z ↦ γ * japaneseBracket z ^ (γ - 1))
        ((γ * ((γ - 1) * japaneseBracket x ^ (γ - 1 - 1))) • fderiv ℝ japaneseBracket x) x := by
      have ha : HasFDerivAt (fun z ↦ japaneseBracket z ^ (γ - 1))
          (((γ - 1) * japaneseBracket x ^ (γ - 1 - 1)) • fderiv ℝ japaneseBracket x) x :=
        (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hjb_pos.ne')).comp_hasFDerivAt x
          (contDiff_japaneseBracket.differentiable (by simp) x).hasFDerivAt
      simpa only [smul_smul] using ha.const_mul γ
    have hvec : HasFDerivAt (fderiv ℝ japaneseBracket)
        (fderiv ℝ (fderiv ℝ japaneseBracket) x) x :=
      ((contDiff_japaneseBracket.fderiv_right (m := 1) (by simp)).differentiable
        one_ne_zero x).hasFDerivAt
    have heq_fn : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (γ * japaneseBracket z ^ (γ - 1)) • fderiv ℝ japaneseBracket z) =
        (fun z : EuclideanSpace ℝ (Fin d) ↦ γ * japaneseBracket z ^ (γ - 1)) •
          fderiv ℝ japaneseBracket := by ext z v; simp
    rw [heq_fn, (hsc.smul hvec).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      Real.norm_eq_abs]
    have hfk : ∀ v : EuclideanSpace ℝ (Fin d), |fderiv ℝ japaneseBracket x v| ≤ ‖v‖ := fun v ↦ by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_of_le_one_left (norm_nonneg v) (norm_fderiv_japaneseBracket_le x))
    have hff : ‖fderiv ℝ (fderiv ℝ japaneseBracket) x h k‖ ≤ 2 * ‖h‖ * ‖k‖ :=
      (ContinuousLinearMap.le_opNorm _ k).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right
          (norm_fderiv_fderiv_japaneseBracket_le x) (norm_nonneg h))) (norm_nonneg k))
    have ha : |γ * japaneseBracket x ^ (γ - 1) * fderiv ℝ (fderiv ℝ japaneseBracket) x h k| ≤
        2 * γ * japaneseBracket x ^ γ * ‖h‖ * ‖k‖ := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hγ (Real.rpow_nonneg hjb_pos.le _)),
        ← Real.norm_eq_abs]
      calc γ * japaneseBracket x ^ (γ - 1) * ‖fderiv ℝ (fderiv ℝ japaneseBracket) x h k‖
          ≤ (γ * japaneseBracket x ^ γ) * (2 * ‖h‖ * ‖k‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hjb_ge (by linarith)) hγ) hff (norm_nonneg _)
              (by positivity)
        _ = 2 * γ * japaneseBracket x ^ γ * ‖h‖ * ‖k‖ := by ring
    have hb : |γ * ((γ - 1) * japaneseBracket x ^ (γ - 1 - 1)) * fderiv ℝ japaneseBracket x h *
        fderiv ℝ japaneseBracket x k| ≤ γ * |γ - 1| * japaneseBracket x ^ γ * ‖h‖ * ‖k‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hγ,
        abs_of_nonneg (Real.rpow_nonneg hjb_pos.le _)]
      calc γ * (|γ - 1| * japaneseBracket x ^ (γ - 1 - 1)) *
              |fderiv ℝ japaneseBracket x h| * |fderiv ℝ japaneseBracket x k|
          ≤ γ * (|γ - 1| * japaneseBracket x ^ γ) * ‖h‖ * ‖k‖ := by
            have := Real.rpow_le_rpow_of_exponent_le hjb_ge (by linarith : γ - 1 - 1 ≤ γ)
            have := hfk h; have := hfk k; gcongr
        _ = γ * |γ - 1| * japaneseBracket x ^ γ * ‖h‖ * ‖k‖ := by ring
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  exact ⟨h1, h2⟩

/-- Pointwise bound on $|\mathrm{div}(M(\cdot)\nabla\eta)(x)|$ in terms of entrywise bounds on
$M(x)$ and $D M(x)$ together with the first and second derivative bounds on $\eta$ at $x$. -/
lemma abs_pointwiseDiv_toEuclideanLin_gradient_le
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} {Lam C_A B₁ B₂ : ℝ}
    (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A)
    (hM_c1 : ∀ i j, ContDiff ℝ 1 (fun w ↦ M w i j)) (hη_cd : ContDiff ℝ 2 η)
    {x : EuclideanSpace ℝ (Fin d)}
    (hM_val : ∀ i j, |M x i j| ≤ Lam)
    (hM_der : ∀ i j, ‖fderiv ℝ (fun w ↦ M w i j) x‖ ≤ C_A)
    (hB₁ : ‖gradient η x‖ ≤ B₁) (hB₂ : ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ B₂) :
    |pointwiseDiv (fun w ↦ (M w).toEuclideanLin (gradient η w)) x| ≤
      (d : ℝ) ^ 2 * Lam * B₂ + (d : ℝ) ^ 2 * C_A * B₁ := by
  have hns : ∀ i : Fin d, ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    fun i ↦ by simp [PiLp.norm_single]
  rw [pointwiseDiv_toEuclideanLin_gradient_eq hM_c1 hη_cd x]
  have h1 : |∑ i : Fin d, ∑ j : Fin d, M x i j *
      fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      (d : ℝ) ^ 2 * Lam * B₂ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      calc ∑ i : Fin d, |∑ j : Fin d, M x i j *
              fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
          ≤ ∑ _i : Fin d, (d : ℝ) * (Lam * B₂) := Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <| by
              calc ∑ j : Fin d, |M x i j * fderiv ℝ (fderiv ℝ η) x
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
                  ≤ ∑ _j : Fin d, Lam * B₂ := Finset.sum_le_sum fun j _ ↦ by
                    rw [abs_mul]
                    have hff : |fderiv ℝ (fderiv ℝ η) x
                        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ B₂ := by
                      rw [← Real.norm_eq_abs]
                      exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
                        rw [hns j, mul_one]
                        exact (ContinuousLinearMap.le_opNorm _ _).trans (by
                          rw [hns i, mul_one]; exact hB₂)
                    exact mul_le_mul (hM_val i j) hff (abs_nonneg _) hLam
                _ = (d : ℝ) * (Lam * B₂) := by simp
        _ = (d : ℝ) ^ 2 * Lam * B₂ := by simp; ring
  have hfd_le : ‖fderiv ℝ η x‖ ≤ B₁ := by
    rwa [← (InnerProductSpace.toDual ℝ _).norm_map, toDual_gradient] at hB₁
  have h2 : |∑ j : Fin d, (∑ i : Fin d, fderiv ℝ (fun w ↦ M w i j) x (EuclideanSpace.single i 1)) *
      fderiv ℝ η x (EuclideanSpace.single j 1)| ≤ (d : ℝ) ^ 2 * C_A * B₁ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      calc ∑ j : Fin d, |(∑ i : Fin d, fderiv ℝ (fun w ↦ M w i j) x (EuclideanSpace.single i 1)) *
              fderiv ℝ η x (EuclideanSpace.single j 1)|
          ≤ ∑ _j : Fin d, ((d : ℝ) * C_A) * B₁ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            have hfj : |fderiv ℝ η x (EuclideanSpace.single j 1)| ≤ B₁ := by
              rw [← Real.norm_eq_abs]
              exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hns j, mul_one]; exact hfd_le)
            have hsum_i : |∑ i : Fin d, fderiv ℝ (fun w ↦ M w i j) x
                (EuclideanSpace.single i 1)| ≤ (d : ℝ) * C_A :=
              (Finset.abs_sum_le_sum_abs _ _).trans <| by
                calc ∑ i : Fin d, |fderiv ℝ (fun w ↦ M w i j) x (EuclideanSpace.single i 1)|
                    ≤ ∑ _i : Fin d, C_A := Finset.sum_le_sum fun i _ ↦ by
                      rw [← Real.norm_eq_abs]
                      exact (ContinuousLinearMap.le_opNorm _ _).trans
                        (by rw [hns i, mul_one]; exact hM_der i j)
                  _ = (d : ℝ) * C_A := by simp
            exact mul_le_mul hsum_i hfj (abs_nonneg _) (by positivity)
        _ = (d : ℝ) ^ 2 * C_A * B₁ := by simp; ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- $L^2$-energy uniqueness for exponentially decaying classical solutions sharing a weight
center $x_0$ and decay rate $c > 0$: if $g = g_1 - g_2$ and the diffusion matrix $A(r, v)$ is
positive semidefinite, $C^1$ in space, and uniformly bounded in operator norm on $[0, T_1]$, then
$S.w = S_1.w - S_2.w$ everywhere on $[0, T_1] \times \mathbb{R}^d$. -/
private lemma classicalExpDecay_eq_sub_of_init_eq_sub
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {g g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁_pos : 0 < T₁} {α α₁ α₂ : ℝ≥0} {hα : α ≤ 1} {hα₁ : α₁ ≤ 1} {hα₂ : α₂ ≤ 1}
    {a : Fin d → Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {a₁ : Fin d → Fin d →
      TauCeti.HolderSpace α₁
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {a₂ : Fin d → Fin d →
      TauCeti.HolderSpace α₂
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b₁ : Fin d →
      TauCeti.HolderSpace α₁
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b₂ : Fin d →
      TauCeti.HolderSpace α₂
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c)
    (S : ClassicalExpDecaySolution hα A g hT₁_pos a b x₀ c)
    (S₁ : ClassicalExpDecaySolution hα₁ A g₁ hT₁_pos a₁ b₁ x₀ c)
    (S₂ : ClassicalExpDecaySolution hα₂ A g₂ hT₁_pos a₂ b₂ x₀ c)
    (hinit : ∀ x, g x = g₁ x - g₂ x)
    {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hA_nn : ∀ r ∈ Set.Icc 0 T₁, ∀ v ξ, 0 ≤ inner ℝ ξ ((A r v).toEuclideanLin ξ))
    (hA_op : ∀ r ∈ Set.Icc 0 T₁, ∀ v ξ, ‖(A r v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_c1 : ∀ r ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A r w i j))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    ∀ v, S.w t v = S₁.w t v - S₂.w t v := by
  let z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r v ↦ S.w r v - (S₁.w r v - S₂.w r v)
  let Mz : ℝ := ‖TauCeti.ParabolicC2HolderSpace.valueL S.v‖ +
    ‖TauCeti.ParabolicC2HolderSpace.valueL S₁.v‖ + ‖TauCeti.ParabolicC2HolderSpace.valueL S₂.v‖
  let Mg : ℝ := S.decayBound + S₁.decayBound + S₂.decayBound
  have hMz_nn : 0 ≤ Mz := by positivity
  have hMg_nn : 0 ≤ Mg := by
    linarith [S.decayBound_nonneg, S₁.decayBound_nonneg, S₂.decayBound_nonneg]
  have hz0 : ∀ v, z 0 v = 0 := fun v ↦ by
    dsimp only [z]; rw [S.w_zero, S₁.w_zero, S₂.w_zero, hinit v, sub_self]
  have hz_cd : ∀ r ∈ Set.Icc 0 T₁, ContDiff ℝ 2 (z r) := fun r hr ↦
    (S.contDiff_two r hr).sub ((S₁.contDiff_two r hr).sub (S₂.contDiff_two r hr))
  have hw_glob : ∀ {α' : ℝ≥0} {hα' : α' ≤ 1} {g' a' b'}
      (S' : ClassicalExpDecaySolution hα' A g' hT₁_pos a' b' x₀ c) r v,
      |S'.w r v| ≤ ‖TauCeti.ParabolicC2HolderSpace.valueL S'.v‖ *
        Real.exp (-c * japaneseBracket (v - x₀)) := fun S' r v ↦ by
    rw [S'.w_def, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm
        (TauCeti.ParabolicC2HolderSpace.valueL S'.v)
        (TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r)))
      (Real.exp_pos _).le
  have hz_val_all : ∀ r v, |z r v| ≤ Mz * Real.exp (-c * japaneseBracket (v - x₀)) := fun r v ↦
    (abs_sub _ _).trans ((add_le_add le_rfl (abs_sub _ _)).trans
      ((add_le_add (hw_glob S r v) (add_le_add (hw_glob S₁ r v) (hw_glob S₂ r v))).trans_eq
        (by dsimp only [Mz]; ring)))
  have hz_grad_eq : ∀ r ∈ Set.Icc 0 T₁, ∀ v,
      gradient (z r) v = gradient (S.w r) v - (gradient (S₁.w r) v - gradient (S₂.w r) v) := by
    intro r hr v; apply (InnerProductSpace.toDual ℝ _).injective
    have hd := (((S.contDiff_two r hr).differentiable (by simp) v).hasFDerivAt.sub
      (((S₁.contDiff_two r hr).differentiable (by simp) v).hasFDerivAt.sub
        ((S₂.contDiff_two r hr).differentiable (by simp) v).hasFDerivAt)).fderiv
    simp only [map_sub, toDual_gradient]; exact hd
  have hz_grad : ∀ r ∈ Set.Icc 0 T₁, ∀ v,
      ‖gradient (z r) v‖ ≤ Mg * Real.exp (-c * japaneseBracket (v - x₀)) := fun r hr v ↦ by
    rw [hz_grad_eq r hr v]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_sub_le _ _)).trans
      ((add_le_add (S.norm_gradient_le r hr v)
        (add_le_add (S₁.norm_gradient_le r hr v) (S₂.norm_gradient_le r hr v))).trans_eq
        (by dsimp only [Mg]; ring)))
  let td : ∀ {α' : ℝ≥0} {hα' : α' ≤ 1} {g' a' b'},
      ClassicalExpDecaySolution hα' A g' hT₁_pos a' b' x₀ c →
      ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun S' r v ↦
    Real.exp (-c * japaneseBracket (v - x₀)) * TauCeti.ParabolicC2HolderSpace.timeDerivL S'.v
      (TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r))
  let D : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r v ↦ td S r v - (td S₁ r v - td S₂ r v)
  let C_D : ℝ := ‖TauCeti.ParabolicC2HolderSpace.timeDerivL S.v‖ +
    ‖TauCeti.ParabolicC2HolderSpace.timeDerivL S₁.v‖ +
    ‖TauCeti.ParabolicC2HolderSpace.timeDerivL S₂.v‖
  have hCD_nn : 0 ≤ C_D := by positivity
  have hD_bd : ∀ r v, |D r v| ≤ C_D * Real.exp (-c * japaneseBracket (v - x₀)) := fun r v ↦ by
    let q := TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r)
    have hb : ∀ {α' : ℝ≥0} {hα' : α' ≤ 1} {g' a' b'}
        (S' : ClassicalExpDecaySolution hα' A g' hT₁_pos a' b' x₀ c),
        |TauCeti.ParabolicC2HolderSpace.timeDerivL S'.v q| ≤
          ‖TauCeti.ParabolicC2HolderSpace.timeDerivL S'.v‖ := fun S' ↦ by
      simpa only [Real.norm_eq_abs] using
        (TauCeti.ParabolicC2HolderSpace.timeDerivL S'.v).norm_apply_le q
    rw [show D r v = Real.exp (-c * japaneseBracket (v - x₀)) *
        (TauCeti.ParabolicC2HolderSpace.timeDerivL S.v q -
          (TauCeti.ParabolicC2HolderSpace.timeDerivL S₁.v q -
            TauCeti.ParabolicC2HolderSpace.timeDerivL S₂.v q)) by dsimp only [D, td]; ring,
      abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ((add_le_add le_rfl (abs_sub _ _)).trans
      ((add_le_add (hb S) (add_le_add (hb S₁) (hb S₂))).trans_eq (by dsimp only [C_D]; ring))))
      (Real.exp_pos _).le
  have hexp2 := integrable_exp_neg_sub (by linarith : -c < c) x₀
  have hcont_z : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ z p.1 p.2) :=
    S.continuous.sub (S₁.continuous.sub S₂.continuous)
  have hcont_D : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ D p.1 p.2) :=
    (continuous_classicalExpDecay_timeDeriv S).sub
      ((continuous_classicalExpDecay_timeDeriv S₁).sub (continuous_classicalExpDecay_timeDeriv S₂))
  have hz_deriv : ∀ r ∈ Set.Ioo 0 T₁, ∀ v, HasDerivAt (fun s ↦ z s v) (D r v) r := fun r hr v ↦ by
    have hr_cc : r ∈ Set.Icc 0 T₁ := ⟨hr.1.le, hr.2.le⟩
    have hd := ((S.hasDerivWithinAt_time v r hr_cc).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).fun_sub
      (((S₁.hasDerivWithinAt_time v r hr_cc).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).fun_sub
        ((S₂.hasDerivWithinAt_time v r hr_cc).hasDerivAt (Icc_mem_nhds hr.1 hr.2)))
    simpa only [D, td, Set.projIcc_of_mem hT₁_pos.le hr_cc] using hd
  have hftc : ∀ v, z t v ^ 2 = ∫ r in (0 : ℝ)..t, 2 * z r v * D r v := fun v ↦ by
    have hct : ContinuousOn (fun s ↦ z s v ^ 2) (Set.Icc 0 t) :=
      ((hcont_z.comp (continuous_id.prodMk continuous_const)).pow 2).continuousOn
    have hdv : ∀ r ∈ Set.Ioo 0 t, HasDerivAt (fun s ↦ z s v ^ 2) (2 * z r v * D r v) r :=
      fun r hr ↦ by
        simpa [Pi.pow_apply, mul_assoc] using (hz_deriv r ⟨hr.1, hr.2.trans_le ht.2⟩ v).fun_pow 2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hct hdv
      (((continuous_const.mul (hcont_z.comp (continuous_id.prodMk continuous_const))).mul
        (hcont_D.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 t)
    rw [hz0 v, zero_pow two_ne_zero, sub_zero] at h; exact h.symm
  have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ 2 * z p.1 p.2 * D p.1 p.2)
      ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
    have hbd_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (2 * Mz * C_D) * Real.exp (-(c - -c) * japaneseBracket (p.2 - x₀)))
        ((volume.restrict (Set.Ioc 0 t)).prod volume) :=
      ((integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioc 0 t))).mul_prod
        (hexp2.const_mul (2 * Mz * C_D))).congr
        (Eventually.of_forall fun p ↦ by simp only [one_mul])
    refine Integrable.mono' hbd_int
      ((continuous_const.mul hcont_z).mul hcont_D).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    calc 2 * |z p.1 p.2| * |D p.1 p.2|
        ≤ 2 * (Mz * Real.exp (-c * japaneseBracket (p.2 - x₀))) *
            (C_D * Real.exp (-c * japaneseBracket (p.2 - x₀))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hz_val_all p.1 p.2) (by positivity))
            (hD_bd p.1 p.2) (abs_nonneg _) (by positivity)
      _ = (2 * Mz * C_D) * Real.exp (-(c - -c) * japaneseBracket (p.2 - x₀)) := by
          rw [show -(c - -c) * japaneseBracket (p.2 - x₀) =
            -c * japaneseBracket (p.2 - x₀) + -c * japaneseBracket (p.2 - x₀) by ring,
            Real.exp_add]; ring
  have hswap : ∫ v, z t v ^ 2 = ∫ r in (0 : ℝ)..t, ∫ v, 2 * z r v * D r v := by
    simp_rw [hftc, intervalIntegral.integral_of_le ht.1]
    exact integral_integral_swap hprod_int.swap
  have hslice_nonpos : ∀ r ∈ Set.Ioo 0 t, ∫ v, 2 * z r v * D r v ≤ 0 := fun r hr ↦ by
    have hr_oo : r ∈ Set.Ioo 0 T₁ := ⟨hr.1, hr.2.trans_le ht.2⟩
    have hr_cc : r ∈ Set.Icc 0 T₁ := ⟨hr_oo.1.le, hr_oo.2.le⟩
    have hpde_z : ∀ v, D r v =
        pointwiseDiv (fun w ↦ (A r w).toEuclideanLin (gradient (z r) w)) v := fun v ↦ by
      have hdv : D r v = deriv (fun s ↦ S.w s v) r -
          (deriv (fun s ↦ S₁.w s v) r - deriv (fun s ↦ S₂.w s v) r) := by
        rw [((S.hasDerivWithinAt_time v r hr_cc).hasDerivAt (Icc_mem_nhds hr_oo.1 hr_oo.2)).deriv,
          ((S₁.hasDerivWithinAt_time v r hr_cc).hasDerivAt (Icc_mem_nhds hr_oo.1 hr_oo.2)).deriv,
          ((S₂.hasDerivWithinAt_time v r hr_cc).hasDerivAt (Icc_mem_nhds hr_oo.1 hr_oo.2)).deriv]
        simp only [D, td, Set.projIcc_of_mem hT₁_pos.le hr_cc]
      have hw_pde : ∀ {α' : ℝ≥0} {hα' : α' ≤ 1} {g' a' b'}
          (S' : ClassicalExpDecaySolution hα' A g' hT₁_pos a' b' x₀ c),
          deriv (fun s ↦ S'.w s v) r =
            pointwiseDiv (fun w ↦ (A r w).toEuclideanLin (gradient (S'.w r) w)) v := by
        intro α' hα' g' a' b' S'
        have hw_fun : ∀ s, (fun x ↦ Real.exp (-c * japaneseBracket (x - x₀)) *
            S'.v (TauCeti.ParabolicSpaceTime.slabMk x
              (Set.projIcc 0 T₁ hT₁_pos.le s))) = S'.w s :=
          fun s ↦ funext fun x ↦ (S'.w_def s x).symm
        simpa only [hw_fun, ClassicalExpDecaySolution.w_def] using
          S'.hw_classical.2.2.2.2.2 r hr_oo v
      rw [hdv, hw_pde S, hw_pde S₁, hw_pde S₂]
      have hG_diff : ∀ {α' : ℝ≥0} {hα' : α' ≤ 1} {g' a' b'}
          (S' : ClassicalExpDecaySolution hα' A g' hT₁_pos a' b' x₀ c),
          DifferentiableAt ℝ (fun w ↦ (A r w).toEuclideanLin (gradient (S'.w r) w)) v :=
        fun S' ↦ (contDiff_one_toEuclideanLin_apply_local (hA_c1 r hr_cc)
          ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
            ((S'.contDiff_two r hr_cc).fderiv_right (by norm_num)))).differentiable one_ne_zero v
      have hlin : (fun w ↦ (A r w).toEuclideanLin (gradient (z r) w)) =
          (fun w ↦ (A r w).toEuclideanLin (gradient (S.w r) w)) -
            ((fun w ↦ (A r w).toEuclideanLin (gradient (S₁.w r) w)) -
              (fun w ↦ (A r w).toEuclideanLin (gradient (S₂.w r) w))) := funext fun w ↦ by
        simp only [Pi.sub_apply]; rw [hz_grad_eq r hr_cc w, map_sub, map_sub]
      have hfd := ((hG_diff S).hasFDerivAt.sub
        ((hG_diff S₁).hasFDerivAt.sub (hG_diff S₂).hasFDerivAt)).fderiv
      rw [hlin, pointwiseDiv_apply, pointwiseDiv_apply, pointwiseDiv_apply, pointwiseDiv_apply,
        hfd]
      simp only [ContinuousLinearMap.toLinearMap_sub, map_sub]
    have hdiv_int : Integrable (fun v ↦ z r v *
        pointwiseDiv (fun w ↦ (A r w).toEuclideanLin (gradient (z r) w)) v) volume := by
      simp_rw [← hpde_z]
      exact integrable_mul_of_exp_bounds (by linarith : -c < c) hMz_nn
        (hz_cd r hr_cc).continuous.aestronglyMeasurable
        (hcont_D.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (hz_val_all r) (hD_bd r)
    have hibp := integral_mul_pointwiseDiv_eq_neg_integral_inner (by linarith : -c < c)
      hLam (le_trans hMg_nn (le_max_left Mg Mz)) (le_trans hMz_nn (le_max_right Mg Mz))
      (hA_op r hr_cc) (hA_c1 r hr_cc) (hz_cd r hr_cc)
      (fun v ↦ (hz_grad r hr_cc v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.exp_pos _).le))
      (hz_cd r hr_cc)
      (fun v ↦ (hz_val_all r v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_pos _).le))
      (fun v ↦ (hz_grad r hr_cc v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.exp_pos _).le))
      hdiv_int
    have hneg : ∫ v, z r v * D r v ≤ 0 := by
      simp_rw [hpde_z]; rw [hibp, neg_nonpos]
      exact integral_nonneg fun v ↦ hA_nn r hr_cc v (gradient (z r) v)
    calc ∫ v, 2 * z r v * D r v = ∫ v, 2 * (z r v * D r v) := by congr 1; ext v; ring
      _ = 2 * ∫ v, z r v * D r v := integral_const_mul _ _
      _ ≤ 0 := by linarith
  have hE_nonpos : ∫ v, z t v ^ 2 ≤ 0 := by
    rw [hswap, intervalIntegral.integral_of_le ht.1]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ r ∂volume, r ≠ t by rw [ae_iff]; simp)] with r hr hne'
    exact hslice_nonpos r ⟨hr.1, lt_of_le_of_ne hr.2 hne'⟩
  have hz2_int : Integrable (fun v ↦ z t v ^ 2) volume := by
    simpa only [sq] using integrable_mul_of_exp_bounds (by linarith : -c < c) hMz_nn
      (hz_cd t ht).continuous.aestronglyMeasurable (hz_cd t ht).continuous.aestronglyMeasurable
      (hz_val_all t) (hz_val_all t)
  have hae0 : (fun v ↦ z t v ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun v ↦ sq_nonneg _) hz2_int).mp
      (le_antisymm hE_nonpos (integral_nonneg fun v ↦ sq_nonneg _))
  intro v
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (congrFun (((hz_cd t ht).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae0) v))

/-- **Uniform weighted $L^1_\gamma$ Grönwall estimate** for any `ClassicalExpDecaySolution` with
smooth compactly supported (possibly signed) initial data $g$, assuming direct uniform
parabolicity, symmetry, operator-norm, $C^1$, and continuity bounds on the diffusion matrix
family $A(t, \cdot)$ over $[0, T_1]$. The growth exponent $M_\gamma \ge 0$ depends only on
$(d, \gamma, \Lambda, C_A)$, not on $g, x_0, c, \alpha$. -/
theorem exists_classical_weightedL1_gronwall
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T₁ lam Lam₀ Lam C_A : ℝ} (hT₁_pos : 0 < T₁) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A)
    (a₀ : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
    (b₀ : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
    (ha_parab : TauCeti.ParabolicC2HolderSpace.IsUniformlyParabolic a₀ lam Lam₀)
    (ha_apply : ∀ i j
      (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁),
      a₀ i j p = A (TauCeti.ParabolicSpaceTime.slabTime p : ℝ)
        (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space i j)
    (hb_apply : ∀ j
      (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁),
      b₀ j p = ∑ i : Fin d,
        fderiv ℝ (fun w ↦ A (TauCeti.ParabolicSpaceTime.slabTime p : ℝ) w i j)
          (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (EuclideanSpace.single i 1))
    (hA_symm : ∀ r ∈ Set.Icc 0 T₁, ∀ v, (A r v).IsSymm)
    (hA_op : ∀ r ∈ Set.Icc 0 T₁, ∀ v ξ, ‖(A r v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_der : ∀ r ∈ Set.Icc 0 T₁, ∀ i j v, ‖fderiv ℝ (fun w ↦ A r w i j) v‖ ≤ C_A)
    (hA_c1 : ∀ r ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A r w i j))
    (hA_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j)
      (Set.Icc 0 T₁ ×ˢ Set.univ))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ M_γ ≥ 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ {α : ℝ≥0} {hα : α ≤ 1}
      {a : Fin d → Fin d →
        TauCeti.HolderSpace α
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {b : Fin d →
        TauCeti.HolderSpace α
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}, 0 < c →
      ∀ (S : ClassicalExpDecaySolution hα A g hT₁_pos a b x₀ c),
      ∀ t ∈ Set.Icc 0 T₁,
        ∫ v, japaneseBracket v ^ γ * |S.w t v| ≤
          Real.exp (M_γ * t) * ∫ v, japaneseBracket v ^ γ * |g v| := by
  have hA_val : ∀ r ∈ Set.Icc 0 T₁, ∀ i j v, |A r v i j| ≤ Lam :=
    fun r hr i j v ↦ abs_matrix_entry_le_of_opNorm (hA_op r hr v) i j
  have hA_cont_t : ∀ v i j, ContinuousOn (fun r ↦ A r v i j) (Set.Icc 0 T₁) := fun v i j ↦
    (hA_cont i j).comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hr, trivial⟩
  have hA_c1_oo : ∀ r ∈ Set.Ioo 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A r w i j) :=
    fun r hr ↦ hA_c1 r ⟨hr.1.le, hr.2.le⟩
  have hA_nn : ∀ r ∈ Set.Icc 0 T₁, ∀ v ξ, 0 ≤ inner ℝ ξ ((A r v).toEuclideanLin ξ) := by
    intro r hr v ξ
    have hq := ha_parab.nonneg_quadraticForm (TauCeti.ParabolicSpaceTime.slabMk v ⟨r, hr⟩) ξ
    have heq : (Matrix.of fun i j ↦
        a₀ i j (TauCeti.ParabolicSpaceTime.slabMk v ⟨r, hr⟩)).toQuadraticForm' ξ =
        inner ℝ ξ ((A r v).toEuclideanLin ξ) := by
      simp [Matrix.toQuadraticForm'_apply, PiLp.inner_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, ha_apply, mul_comm]
    rwa [heq] at hq
  set M_γ : ℝ := (d : ℝ) ^ 2 * Lam * (γ * |γ - 1| + 2 * γ) + (d : ℝ) ^ 2 * C_A * γ
  have hMγ : 0 ≤ M_γ := by positivity
  have hη_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket z ^ γ) :=
    (contDiff_iff_contDiffAt.mpr fun x ↦ (Real.contDiffAt_rpow_const_of_ne
      (japaneseBracket_pos x).ne').comp x contDiff_japaneseBracket.contDiffAt).of_le (by simp)
  have hdiv_le : ∀ r ∈ Set.Icc 0 T₁, ∀ x : EuclideanSpace ℝ (Fin d),
      |pointwiseDiv (fun w ↦ (A r w).toEuclideanLin
          (gradient (fun z ↦ japaneseBracket z ^ γ) w)) x| ≤ M_γ * japaneseBracket x ^ γ :=
    fun r hr x ↦ by
      have ⟨hg1, hg2⟩ := deriv_bounds_japaneseBracket_rpow hγ x
      exact (abs_pointwiseDiv_toEuclideanLin_gradient_le hLam hCA
        (hA_c1 r hr) hη_cd (hA_val r hr · · x) (hA_der r hr · · x) hg1 hg2).trans_eq
        (by simp only [M_γ]; ring)
  have hnonneg_case : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ≥0} {hα : α ≤ 1}
      {a b x₀ c} (hc : 0 < c) (S : ClassicalExpDecaySolution hα A g hT₁_pos a b x₀ c),
      (∀ x, 0 ≤ g x) → ∀ t ∈ Set.Icc 0 T₁,
        ∫ v, japaneseBracket v ^ γ * S.w t v ≤
          Real.exp (M_γ * t) * ∫ v, japaneseBracket v ^ γ * g v := by
    intro g α hα a b x₀ c hc S hg_nn t ht
    obtain ⟨C_r, hCr, hr_le⟩ := exists_rpow_le_mul_exp γ (c / 2) hγ (by positivity)
    have hpow_nn : 0 ≤ (√2 * japaneseBracket x₀) ^ γ :=
      Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (japaneseBracket_nonneg x₀)) γ
    set C_η : ℝ := max 1 γ * ((√2 * japaneseBracket x₀) ^ γ * C_r)
    have hjb_exp : ∀ k x, k ≤ max 1 γ → k * japaneseBracket x ^ γ ≤
        C_η * Real.exp ((c / 2) * japaneseBracket (x - x₀)) := fun k x hk ↦ by
      have h1 : japaneseBracket x ^ γ ≤ ((√2 * japaneseBracket x₀) ^ γ * C_r) *
          Real.exp ((c / 2) * japaneseBracket (x - x₀)) :=
        (japaneseBracket_rpow_le_mul_sub hγ x x₀).trans
          ((mul_le_mul_of_nonneg_left (hr_le _ (one_le_japaneseBracket _)) hpow_nn).trans_eq
            (by ring))
      rw [show C_η * Real.exp ((c / 2) * japaneseBracket (x - x₀)) = max 1 γ *
        (((√2 * japaneseBracket x₀) ^ γ * C_r) * Real.exp ((c / 2) * japaneseBracket (x - x₀)))
        by dsimp only [C_η]; ring]
      exact mul_le_mul hk h1 (Real.rpow_nonneg (japaneseBracket_nonneg x) γ) (by positivity)
    simpa only [mul_comm] using S.integral_mul_le_exp_mul_init_of_nonneg hg_nn hLam hA_symm
      hA_op hA_c1 hA_cont_t (η := fun z ↦ japaneseBracket z ^ γ) (c' := c / 2) (C_η := C_η)
      (M_η := M_γ) (by linarith) (by positivity) hMγ hη_cd
      (fun x ↦ Real.rpow_nonneg (japaneseBracket_nonneg x) γ)
      (fun x ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg x) γ), ← one_mul (_ ^ γ)]
        exact hjb_exp 1 x (le_max_left _ _))
      (fun x ↦ (deriv_bounds_japaneseBracket_rpow hγ x).1.trans (hjb_exp γ x (le_max_right _ _)))
      hdiv_le t ht
  refine ⟨M_γ, hMγ, fun {g} hg hgc {α hα a b x₀ c} hc S t ht ↦ ?_⟩
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_nn, _, hsplit⟩ := exists_smooth_pos_neg_approx hg hgc
  have hint_cc : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f → HasCompactSupport f →
      Integrable (fun v ↦ japaneseBracket v ^ γ * f v) volume := fun hf hfc ↦
    ((continuous_japaneseBracket_rpow γ).mul hf).integrable_of_hasCompactSupport hfc.mul_left
  have hψ_int := hint_cc hψ_cd.continuous hψ_cs
  have hbound_eps : ∀ {ε : ℝ}, 0 < ε →
      ∫ v, japaneseBracket v ^ γ * |S.w t v| ≤ Real.exp (M_γ * t) *
        ((∫ v, japaneseBracket v ^ γ * |g v|) + ε * ∫ v, japaneseBracket v ^ γ * ψ v) := by
    intro ε hε
    obtain ⟨gpos, gneg, hgpos_cd, hgpos_cs, hgpos_nn, hgneg_cd, hgneg_cs, hgneg_nn, hsub, hsum⟩ :=
      hsplit hε
    obtain ⟨S₁⟩ := exists_classicalExpDecaySolution_of_coeffs (α := (1 / 2 : ℝ≥0))
      (by norm_num) (by norm_num) hT₁_pos hlam a₀ b₀ ha_parab ha_apply hb_apply hA_c1_oo
      hgpos_cd hgpos_cs x₀ hc
    obtain ⟨S₂⟩ := exists_classicalExpDecaySolution_of_coeffs (α := (1 / 2 : ℝ≥0))
      (by norm_num) (by norm_num) hT₁_pos hlam a₀ b₀ ha_parab ha_apply hb_apply hA_c1_oo
      hgneg_cd hgneg_cs x₀ hc
    have heq := classicalExpDecay_eq_sub_of_init_eq_sub hc S S₁ S₂ hsub hLam hA_nn hA_op hA_c1 ht
    have hpos_int : Integrable (fun v ↦ japaneseBracket v ^ γ * S₁.w t v) volume :=
      memWeightedL1_iff.mp (S₁.memWeightedSpaceL γ hγ t ht).1
    have hneg_int : Integrable (fun v ↦ japaneseBracket v ^ γ * S₂.w t v) volume :=
      memWeightedL1_iff.mp (S₂.memWeightedSpaceL γ hγ t ht).1
    have habs_int : Integrable (fun v ↦ japaneseBracket v ^ γ * |S.w t v|) volume :=
      (memWeightedL1_iff.mp (S.memWeightedSpaceL γ hγ t ht).1).norm.congr (Eventually.of_forall
        fun v ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)])
    have hg_abs_int := hint_cc hg.continuous.abs hgc.abs
    have hgpos_int := hint_cc hgpos_cd.continuous hgpos_cs
    have hgneg_int := hint_cc hgneg_cd.continuous hgneg_cs
    have hgsum_int : Integrable (fun v ↦ japaneseBracket v ^ γ * (gpos v + gneg v)) volume :=
      (hgpos_int.add hgneg_int).congr (Eventually.of_forall fun v ↦ by simp; ring)
    calc ∫ v, japaneseBracket v ^ γ * |S.w t v|
        ≤ ∫ v, (japaneseBracket v ^ γ * S₁.w t v + japaneseBracket v ^ γ * S₂.w t v) :=
          integral_mono habs_int (hpos_int.add hneg_int) fun v ↦ by
            rw [← mul_add, heq v]
            refine mul_le_mul_of_nonneg_left ((abs_sub (S₁.w t v) (S₂.w t v)).trans_eq ?_)
              (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
            rw [abs_of_nonneg ((S₁.nonneg_of_init_nonneg hgpos_nn).2 t v),
              abs_of_nonneg ((S₂.nonneg_of_init_nonneg hgneg_nn).2 t v)]
      _ = (∫ v, japaneseBracket v ^ γ * S₁.w t v) + (∫ v, japaneseBracket v ^ γ * S₂.w t v) :=
          integral_add hpos_int hneg_int
      _ ≤ Real.exp (M_γ * t) * (∫ v, japaneseBracket v ^ γ * gpos v) +
            Real.exp (M_γ * t) * (∫ v, japaneseBracket v ^ γ * gneg v) :=
          add_le_add (hnonneg_case hc S₁ hgpos_nn t ht) (hnonneg_case hc S₂ hgneg_nn t ht)
      _ = Real.exp (M_γ * t) * ∫ v, japaneseBracket v ^ γ * (gpos v + gneg v) := by
          rw [← mul_add, ← integral_add hgpos_int hgneg_int]
          congr 1; exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
      _ ≤ Real.exp (M_γ * t) *
            ∫ v, (japaneseBracket v ^ γ * |g v| + ε * (japaneseBracket v ^ γ * ψ v)) :=
          mul_le_mul_of_nonneg_left (integral_mono hgsum_int (hg_abs_int.add (hψ_int.const_mul ε))
            fun v ↦ (mul_le_mul_of_nonneg_left (hsum v)
              (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)).trans_eq (by ring))
            (Real.exp_pos _).le
      _ = Real.exp (M_γ * t) *
            ((∫ v, japaneseBracket v ^ γ * |g v|) + ε * ∫ v, japaneseBracket v ^ γ * ψ v) := by
          rw [integral_add hg_abs_int (hψ_int.const_mul ε), integral_const_mul]
  by_contra hlt; push Not at hlt
  set diff := (∫ v, japaneseBracket v ^ γ * |S.w t v|) -
    Real.exp (M_γ * t) * ∫ v, japaneseBracket v ^ γ * |g v|
  set Iψ := ∫ v, japaneseBracket v ^ γ * ψ v
  have hdiff : 0 < diff := sub_pos.mpr hlt
  have hIψ : 0 ≤ Iψ := integral_nonneg fun v ↦
    mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (hψ_nn v)
  have hbd := hbound_eps (by positivity : 0 < diff / (2 * Real.exp (M_γ * t) * (Iψ + 1)))
  have hrem : Real.exp (M_γ * t) * (diff / (2 * Real.exp (M_γ * t) * (Iψ + 1)) * Iψ) ≤ diff / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity)) (Real.exp_pos _).le).trans_eq (by field_simp)
  linarith

end PaperLib.Analysis.ParabolicCauchyRegularity
