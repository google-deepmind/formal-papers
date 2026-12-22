module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import PaperLib.Analysis.Wave.SphericalMean
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polyharmonic Liouville Theorems and Pizzetti's Spherical-Mean Identity

Establishes the classical, smooth polyharmonic, and distributional polyharmonic Liouville theorems
under polynomial growth on Euclidean spaces under standard Lean axioms, following Pizzetti (1909)
and Martinazzi (2009), *Math. Z.* 263, 307–329, Theorem 5.

For $u : \mathbb{R}^n \to \mathbb{R}$ ($n \ge 1$) continuous with $|u(x)| \le C(1 + \|x\|^d)$ and
satisfying $\int_{\mathbb{R}^n} (\Delta^m \varphi)(x)\,u(x)\,dx = 0$ for all smooth compactly
supported test functions $\varphi$ ($m \ge 1$), $u$ coincides everywhere with a multivariate
polynomial of total degree at most $d$.

## Main declarations

* `InnerProductSpace.HarmonicOnNhd.abs_fderiv_apply_le_of_abs_le`: sharp ball-mean-value
  directional derivative bound $|Df(x_0)v| \le (2n/R) M \|v\|$ on $B(x_0, 2R)$.
* `InnerProductSpace.HarmonicOnNhd.eq_const_of_bounded`,
  `InnerProductSpace.HarmonicOnNhd.eq_zero_of_tendsto_zero`,
  `InnerProductSpace.HarmonicOnNhd.eq_zero_of_abs_le_inv_one_add_norm`: classical bounded and
  decaying harmonic Liouville corollaries.
* `InnerProductSpace.HarmonicOnNhd.iteratedFDeriv_eq_zero_of_growth`,
  `InnerProductSpace.exists_mvPolynomial_of_iteratedFDeriv_eq_zero`,
  `InnerProductSpace.exists_mvPolynomial_of_harmonicOnNhd_growth`: vanishing $(d + 1)$-th Fréchet
  derivative and polynomial-growth harmonic Liouville theorem.
* `InnerProductSpace.pizzettiCoeff`, `InnerProductSpace.pizzettiCoeff_def`,
  `InnerProductSpace.pizzettiCoeff_zero`, `InnerProductSpace.pizzettiCoeff_succ`,
  `InnerProductSpace.pizzettiCoeff_eq_inv_prod`, `InnerProductSpace.pizzettiCoeff_pos`,
  `InnerProductSpace.pizzettiCoeff_ne_zero`,
  `InnerProductSpace.sphericalMean_eq_sum_pizzettiCoeff`: Pizzetti coefficients and exact finite
  spherical-mean expansion for $C^{2m}$ functions with $\Delta^m u = 0$.
* `InnerProductSpace.iteratedLaplacian_pred_eq_zero_of_growth_lt`,
  `InnerProductSpace.iteratedLaplacian_pred_growth_of_growth_le`: Vandermonde radius-rescaling
  estimates on $\Delta^{m - 1} u$.
* `InnerProductSpace.laplacian_mvPolynomial_eval`,
  `InnerProductSpace.iteratedLaplacian_mvPolynomial_eval`,
  `InnerProductSpace.laplacian_norm_pow_mul_mvPolynomial_eval`,
  `InnerProductSpace.exists_mvPolynomial_iteratedLaplacian_eq`: algebraic-analytic Laplacian
  bridge, Almansi–Euler identity on radial powers times homogeneous harmonic polynomials, and
  degree-bounded polynomial right-inverse of $\Delta^k$.
* `InnerProductSpace.exists_mvPolynomial_of_polyharmonicOnNhd_growth`: smooth polyharmonic
  Liouville theorem under polynomial growth.
* `InnerProductSpace.integral_iteratedLaplacian_mul_eq_zero_of_polyharmonicOnNhd`,
  `InnerProductSpace.exists_mvPolynomial_of_distributional_polyharmonic_growth`,
  `InnerProductSpace.exists_mvPolynomial_of_signed_distributional_polyharmonic_growth`:
  distributional polyharmonic Liouville theorem via mollification and finite-dimensional subspace
  closure.
* `InnerProductSpace.biharmonic_norm_sq_distributional_witness`: non-vacuity and degree-sharpness
  witness $u(x) = \|x\|^2$ for $m = 2, d = 2$.

## References

* Ali Hyder, Quôc Anh Ngô, *On the Hang-Yang conjecture for GJMS equations on $\mathbb S^n$*,
  arXiv:2307.05401 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace InnerProductSpace

open ContinuousLinearMap Filter Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Topology

/-! ### 1. Harmonic Polynomial-Growth Liouville Theorem -/

private lemma one_add_pow_le_two_pow_mul {a : ℝ} (ha : 0 ≤ a) (d : ℕ) :
    (1 + a) ^ d ≤ (2 : ℝ) ^ d * (1 + a ^ d) := by
  have h1 : 1 + a ≤ 2 * max 1 a := by
    rcases le_total 1 a with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (max 1 a) ^ d ≤ 1 + a ^ d := by
    rcases le_total 1 a with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ha d]
  calc (1 + a) ^ d ≤ (2 * max 1 a) ^ d := pow_le_pow_left₀ (by positivity) h1 d
    _ = (2 : ℝ) ^ d * (max 1 a) ^ d := mul_pow 2 (max 1 a) d
    _ ≤ (2 : ℝ) ^ d * (1 + a ^ d) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ ?_⟩
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, by omega⟩) h
  simp at h0

/-- Sharp ball-mean-value directional derivative estimate: if `u : EuclideanSpace ℝ (Fin n) → ℝ`
(`1 ≤ n`) is harmonic on a neighborhood of `ball x₀ (2 * R)` (`0 < R`) and satisfies `|u y| ≤ M`
on `ball x₀ (2 * R)`, then `|fderiv ℝ u x₀ v| ≤ (2 * n / R) * M * ‖v‖` for every `v`. -/
theorem HarmonicOnNhd.abs_fderiv_apply_le_of_abs_le {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ (2 * R))) (hR : 0 < R)
    (hM : ∀ y ∈ ball x₀ (2 * R), |u y| ≤ M) (v : EuclideanSpace ℝ (Fin n)) :
    |fderiv ℝ u x₀ v| ≤ (2 * (n : ℝ) / R) * M * ‖v‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (mem_ball_self (by positivity)))
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  suffices hunit : |fderiv ℝ u x₀ w| ≤ (2 * (n : ℝ) / R) * M by
    have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, hvn.ne']
    conv_lhs => rw [hv_eq]
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hvn, mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right hunit hvn.le
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  set vol₁ : ℝ := μ.real (ball 0 1)
  have hvol₁ : 0 < vol₁ :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hquot : ∀ t ∈ Ioo (0 : ℝ) R,
      |(u (x₀ + t • w) - u x₀) / t| ≤
        (2 * M / R ^ n) * (((R + t) ^ n - R ^ n) / t) := by
    intro t ⟨ht0, htR⟩
    have hdist_tw : dist (x₀ + t • w) x₀ = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_of_nonneg ht0.le]
    have hcb₀ : closedBall x₀ R ⊆ ball x₀ (2 * R) := closedBall_subset_ball (by linarith)
    have hcb₁ : closedBall (x₀ + t • w) R ⊆ ball x₀ (2 * R) := fun y hy ↦ by
      rw [mem_closedBall] at hy; rw [mem_ball]
      linarith [dist_triangle y (x₀ + t • w) x₀]
    have hu₀ : HarmonicOnNhd u (closedBall x₀ R) := hu.mono hcb₀
    have hu₁ : HarmonicOnNhd u (closedBall (x₀ + t • w) R) := hu.mono hcb₁
    have hdiff : (R ^ n * vol₁) * (u (x₀ + t • w) - u x₀) =
        (∫ y in ball (x₀ + t • w) R \ ball x₀ R, u y ∂μ) -
          ∫ y in ball x₀ R \ ball (x₀ + t • w) R, u y ∂μ := by
      have hm₀ := hu₀.setIntegral_ball_eq (μ := μ)
      have hm₁ := hu₁.setIntegral_ball_eq (μ := μ)
      rw [μ.addHaar_real_ball_of_pos x₀ hR, finrank_euclideanSpace_fin, smul_eq_mul] at hm₀
      rw [μ.addHaar_real_ball_of_pos (x₀ + t • w) hR, finrank_euclideanSpace_fin,
        smul_eq_mul] at hm₁
      have hi₁ : IntegrableOn u (ball (x₀ + t • w) R) μ :=
        (hu₁.contDiffOn.continuousOn.integrableOn_compact
          (isCompact_closedBall _ R)).mono_set ball_subset_closedBall
      have hi₀ : IntegrableOn u (ball x₀ R) μ :=
        (hu₀.contDiffOn.continuousOn.integrableOn_compact
          (isCompact_closedBall _ R)).mono_set ball_subset_closedBall
      have hs₁ := integral_inter_add_sdiff (measurableSet_ball (x := x₀) (ε := R)) hi₁
      have hs₀ := integral_inter_add_sdiff (measurableSet_ball (x := x₀ + t • w) (ε := R)) hi₀
      rw [inter_comm] at hs₀
      linarith [hm₀, hm₁, hs₀, hs₁]
    have hshell : ∀ a b : EuclideanSpace ℝ (Fin n), closedBall a R ⊆ ball x₀ (2 * R) →
        |∫ y in ball a R \ ball b R, u y ∂μ| ≤ M * (((R + dist a b) ^ n - R ^ n) * vol₁) := by
      intro a b hcb
      have hb_int := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := ball a R \ ball b R)
        (measure_lt_top_of_subset sdiff_subset measure_ball_lt_top.ne)
        (f := u) (C := M) fun y hy ↦ by
          rw [Real.norm_eq_abs]
          exact hM y (ball_subset_closedBall.trans hcb hy.1)
      rw [Real.norm_eq_abs] at hb_int
      refine hb_int.trans ?_
      gcongr
      simpa [finrank_euclideanSpace_fin] using μ.addHaar_real_ball_sdiff_ball_le a b hR
    have htot : R ^ n * vol₁ * |u (x₀ + t • w) - u x₀| ≤
        2 * M * ((R + t) ^ n - R ^ n) * vol₁ := by
      have habs : |R ^ n * vol₁ * (u (x₀ + t • w) - u x₀)| ≤
          |∫ y in ball (x₀ + t • w) R \ ball x₀ R, u y ∂μ| +
            |∫ y in ball x₀ R \ ball (x₀ + t • w) R, u y ∂μ| := hdiff ▸ abs_sub _ _
      rw [abs_mul, abs_of_pos (by positivity)] at habs
      have hb₁ := hshell (x₀ + t • w) x₀ hcb₁
      have hb₀ := hshell x₀ (x₀ + t • w) hcb₀
      rw [dist_comm x₀, hdist_tw] at hb₀
      rw [hdist_tw] at hb₁
      linarith
    have hRn : 0 < R ^ n := pow_pos hR n
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    have htot' : |u (x₀ + t • w) - u x₀| ≤ (2 * M / R ^ n) * ((R + t) ^ n - R ^ n) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hRn]
      nlinarith
    exact htot'.trans_eq (by field_simp [ht0.ne'])
  have hderiv_lhs : HasDerivAt (fun t : ℝ ↦ u (x₀ + t • w)) (fderiv ℝ u x₀ w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
    have h2 : HasFDerivAt u (fderiv ℝ u x₀) (x₀ + (0 : ℝ) • w) := by
      simpa using (hu x₀ (mem_ball_self (by positivity))).analyticAt.differentiableAt.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hlim_lhs : Tendsto (fun t : ℝ ↦ |(u (x₀ + t • w) - u x₀) / t|)
      (𝓝[>] 0) (𝓝 |fderiv ℝ u x₀ w|) := by
    have h := hderiv_lhs.tendsto_slope_zero_right
    have heq : (fun t : ℝ ↦ t⁻¹ • (u (x₀ + (0 + t) • w) - u (x₀ + (0 : ℝ) • w))) =
        fun t : ℝ ↦ (u (x₀ + t • w) - u x₀) / t := by ext t; simp [div_eq_inv_mul]
    rw [heq] at h
    exact h.abs
  have hderiv_rhs : HasDerivAt (fun t : ℝ ↦ (R + t) ^ n) ((n : ℝ) * R ^ (n - 1)) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_add R).fun_pow n using 1
    ring
  have hlim_rhs : Tendsto (fun t : ℝ ↦ (2 * M / R ^ n) * (((R + t) ^ n - R ^ n) / t))
      (𝓝[>] 0) (𝓝 ((2 * (n : ℝ) / R) * M)) := by
    have h := hderiv_rhs.tendsto_slope_zero_right
    have heq : (fun t : ℝ ↦ t⁻¹ • ((R + (0 + t)) ^ n - (R + 0) ^ n)) =
        fun t : ℝ ↦ ((R + t) ^ n - R ^ n) / t := by ext t; simp [div_eq_inv_mul]
    rw [heq] at h
    have hmul := h.const_mul (2 * M / R ^ n)
    have htarget : (2 * M / R ^ n) * ((n : ℝ) * R ^ (n - 1)) = (2 * (n : ℝ) / R) * M := by
      have hRn : R ^ n = R ^ (n - 1) * R := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      have hR1 : R ^ (n - 1) ≠ 0 := pow_ne_zero _ hR.ne'
      rw [hRn]
      field_simp [hR.ne', hR1]
    rwa [htarget] at hmul
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (eventually_of_mem (Ioo_mem_nhdsGT hR) hquot)

/-- Classical Liouville theorem for bounded harmonic functions: a real-valued function harmonic on
a neighborhood of all of `E` and globally bounded is constant. -/
theorem HarmonicOnNhd.eq_const_of_bounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} (hu : HarmonicOnNhd u Set.univ) (hbdd : ∃ M : ℝ, ∀ x, |u x| ≤ M)
    (x : E) : u x = u 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hfderiv : ∀ y : E, fderiv ℝ u y = 0 := by
    intro y
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    set K : ℝ := 2 ^ Module.finrank ℝ E * (Module.finrank ℝ E : ℝ) * M
    have hK1 : K + 1 ≠ 0 := by positivity
    set ρ : ℝ := (K + 1) / ε
    have hρ : 0 < ρ := by positivity
    have hbd := (hu.mono (subset_univ (ball y (2 * ρ)))).norm_fderiv_le_of_norm_le
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using hM z) hρ
    calc ‖fderiv ℝ u y‖ ≤ 2 ^ Module.finrank ℝ E * (Module.finrank ℝ E : ℝ) / ρ * M := hbd
      _ = K / ρ := by dsimp [K]; ring
      _ ≤ (K + 1) / ρ := by gcongr; linarith
      _ = ε := by dsimp [ρ]; field_simp [hε.ne', hK1]
  have hdiff : Differentiable ℝ u := fun y ↦ (hu y trivial).analyticAt.differentiableAt
  exact Convex.is_const_of_fderivWithin_eq_zero convex_univ hdiff.differentiableOn
    (fun y _ ↦ by rw [fderivWithin_univ, hfderiv y]) trivial trivial

/-- Decaying harmonic Liouville corollary: a harmonic function on a nontrivial finite-dimensional
real inner product space that tends to `0` along the cobounded filter vanishes identically. -/
theorem HarmonicOnNhd.eq_zero_of_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {u : E → ℝ} (hu : HarmonicOnNhd u Set.univ)
    (hlim : Tendsto u (Bornology.cobounded E) (𝓝 0)) : u = 0 := by
  have h1 : {x : E | |u x| ≤ 1} ∈ Bornology.cobounded E := by
    have h0 : Tendsto (fun x ↦ |u x|) (Bornology.cobounded E) (𝓝 0) := by simpa using hlim.abs
    exact h0.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : E)).mp (Bornology.isBounded_compl_iff.mpr h1)
  have hcont : Continuous u := (contDiffOn_univ.mp hu.contDiffOn).continuous
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) R₀).exists_bound_of_continuousOn
    (fun x _ ↦ hcont.continuousAt.continuousWithinAt)
  have hglob : ∀ x : E, |u x| ≤ max C₀ 1 := fun x ↦ by
    by_cases hx : x ∈ closedBall (0 : E) R₀
    · have hx_abs : |u x| ≤ C₀ := by simpa [Real.norm_eq_abs] using hC₀ x hx
      exact hx_abs.trans (le_max_left C₀ 1)
    · have hx1 : |u x| ≤ 1 := by
        by_contra hnot
        exact hx (hR₀ hnot)
      exact hx1.trans (le_max_right C₀ 1)
  have hconst : u = fun _ ↦ u 0 := funext fun x ↦ hu.eq_const_of_bounded ⟨max C₀ 1, hglob⟩ x
  have hc0 : u 0 = 0 := tendsto_nhds_unique tendsto_const_nhds (hconst ▸ hlim)
  ext x
  rw [congr_fun hconst x, hc0, Pi.zero_apply]

/-- Inverse-norm decay Liouville corollary: a harmonic function on `E` satisfying
`|u x| ≤ C * (1 + ‖x‖)⁻¹` vanishes identically. -/
theorem HarmonicOnNhd.eq_zero_of_abs_le_inv_one_add_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {u : E → ℝ} (hu : HarmonicOnNhd u Set.univ)
    (hdec : ∃ C : ℝ, ∀ x, |u x| ≤ C * (1 + ‖x‖)⁻¹) : u = 0 := by
  obtain ⟨C, hC⟩ := hdec
  refine hu.eq_zero_of_tendsto_zero ?_
  have hrhs : Tendsto (fun x : E ↦ C * (1 + ‖x‖)⁻¹) (Bornology.cobounded E) (𝓝 0) := by
    have hinv : Tendsto (fun x : E ↦ (1 + ‖x‖)⁻¹) (Bornology.cobounded E) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_norm_cobounded_atTop)
    simpa using hinv.const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ by simpa [Real.norm_eq_abs] using hC x) hrhs

/-- If a harmonic function `u : E → ℝ` on a finite-dimensional real inner product space has
polynomial growth of degree `d`, then its `(d + 1)`-th iterated Fréchet derivative vanishes
identically. -/
theorem HarmonicOnNhd.iteratedFDeriv_eq_zero_of_growth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {u : E → ℝ} (hu : HarmonicOnNhd u Set.univ)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ d)) :
    iteratedFDeriv ℝ (d + 1) u = 0 := by
  induction d generalizing u with
  | zero =>
    obtain ⟨C, _, hC⟩ := hgrowth
    have hconst : ∀ x, u x = u 0 :=
      hu.eq_const_of_bounded ⟨2 * C, fun x ↦ (hC x).trans_eq (by simp [pow_zero]; ring)⟩
    rw [funext hconst, iteratedFDeriv_succ_const 0 (u 0)]
  | succ d ih =>
    obtain ⟨C, hC0, hC⟩ := hgrowth
    set K : ℝ := 2 ^ Module.finrank ℝ E * (Module.finrank ℝ E : ℝ) *
      (C * (1 + (3 : ℝ) ^ (d + 1))) * (2 : ℝ) ^ d
    have hK_bd : ∀ x : E, ‖fderiv ℝ u x‖ ≤ K * (1 + ‖x‖ ^ d) := fun x ↦ by
      set ρ : ℝ := 1 + ‖x‖
      have hρ : 0 < ρ := by positivity
      have hM : ∀ y ∈ ball x (2 * ρ), ‖u y‖ ≤ C * (1 + (3 : ℝ) ^ (d + 1)) * ρ ^ (d + 1) := by
        intro y hy
        have hd_yx : ‖y - x‖ < 2 * ρ := by simpa [dist_eq_norm] using hy
        have hy_norm : ‖y‖ ≤ 3 * ρ := by
          have htri := norm_le_insert' y x
          dsimp [ρ] at hd_yx ⊢
          linarith
        have h1 : 1 ≤ ρ ^ (d + 1) := one_le_pow₀ (by dsimp [ρ]; linarith [norm_nonneg x])
        have h2 : ‖y‖ ^ (d + 1) ≤ (3 : ℝ) ^ (d + 1) * ρ ^ (d + 1) :=
          (pow_le_pow_left₀ (norm_nonneg y) hy_norm (d + 1)).trans_eq (mul_pow 3 ρ (d + 1))
        rw [Real.norm_eq_abs]
        calc |u y| ≤ C * (1 + ‖y‖ ^ (d + 1)) := hC y
          _ ≤ C * (ρ ^ (d + 1) + (3 : ℝ) ^ (d + 1) * ρ ^ (d + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) hC0
          _ = C * (1 + (3 : ℝ) ^ (d + 1)) * ρ ^ (d + 1) := by ring
      have hbd := (hu.mono (subset_univ (ball x (2 * ρ)))).norm_fderiv_le_of_norm_le hM hρ
      have hpow : ρ ^ (d + 1) / ρ = ρ ^ d := by rw [pow_succ, mul_div_cancel_right₀ _ hρ.ne']
      calc ‖fderiv ℝ u x‖
          ≤ 2 ^ Module.finrank ℝ E * (Module.finrank ℝ E : ℝ) / ρ *
              (C * (1 + (3 : ℝ) ^ (d + 1)) * ρ ^ (d + 1)) := hbd
        _ = 2 ^ Module.finrank ℝ E * (Module.finrank ℝ E : ℝ) *
              (C * (1 + (3 : ℝ) ^ (d + 1))) * (ρ ^ (d + 1) / ρ) := by ring
        _ = 2 ^ Module.finrank ℝ E * (Module.finrank ℝ E : ℝ) *
              (C * (1 + (3 : ℝ) ^ (d + 1))) * ρ ^ d := by rw [hpow]
        _ ≤ 2 ^ Module.finrank ℝ E * (Module.finrank ℝ E : ℝ) *
              (C * (1 + (3 : ℝ) ^ (d + 1))) * ((2 : ℝ) ^ d * (1 + ‖x‖ ^ d)) := by
            gcongr; exact one_add_pow_le_two_pow_mul (norm_nonneg x) d
        _ = K * (1 + ‖x‖ ^ d) := by dsimp [K]; ring
    have hsmooth : ContDiff ℝ ∞ u := (hu.analyticOnNhd).contDiff
    ext x m
    simp only [Pi.zero_apply, zero_apply]
    rw [iteratedFDeriv_succ_apply_right]
    set v : E := m (Fin.last (d + 1))
    set ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hf_cd : ContDiff ℝ (d + 1 : ℕ) (fderiv ℝ u) :=
      hsmooth.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    have hev := ev.iteratedFDeriv_comp_left (hf_cd.contDiffAt (x := x)) le_rfl
    have hzero : iteratedFDeriv ℝ (d + 1) (fun y ↦ fderiv ℝ u y v) = 0 := by
      refine ih (hu.fderiv_apply v) ⟨K * ‖v‖, by positivity, fun y ↦ ?_⟩
      calc |fderiv ℝ u y v| ≤ ‖fderiv ℝ u y‖ * ‖v‖ := by
            simpa [Real.norm_eq_abs] using (fderiv ℝ u y).le_opNorm v
        _ ≤ K * (1 + ‖y‖ ^ d) * ‖v‖ := mul_le_mul_of_nonneg_right (hK_bd y) (norm_nonneg v)
        _ = K * ‖v‖ * (1 + ‖y‖ ^ d) := by ring
    have happ := congr_arg (fun T ↦ T (Fin.init m)) (congr_fun hzero x)
    have hcomp : ev ∘ fderiv ℝ u = fun y ↦ fderiv ℝ u y v := rfl
    rw [hcomp] at hev
    simpa [ev, hev] using happ

/-- Polynomial characterization of vanishing `(d + 1)`-th Fréchet derivative: if
`u : EuclideanSpace ℝ (Fin n) → ℝ` is `C^{d + 1}` and `iteratedFDeriv ℝ (d + 1) u = 0`, then `u`
is evaluation of a multivariate polynomial of total degree at most `d`. -/
theorem exists_mvPolynomial_of_iteratedFDeriv_eq_zero {n d : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (d + 1 : ℕ) u)
    (hzero : iteratedFDeriv ℝ (d + 1) u = 0) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
      ∀ x, u x = MvPolynomial.eval (fun i ↦ x i) p := by
  induction d generalizing u with
  | zero =>
    have hfderiv : ∀ x, fderiv ℝ u x = 0 := fun x ↦ by
      ext v
      have h1 := congr_arg (fun T ↦ T ![v]) (congr_fun hzero x)
      simpa [iteratedFDeriv_one_apply] using h1
    have hconst : ∀ x, u x = u 0 := fun x ↦
      Convex.is_const_of_fderivWithin_eq_zero convex_univ
        (hu.differentiable one_ne_zero).differentiableOn
        (fun y _ ↦ by rw [fderivWithin_univ, hfderiv y]) trivial trivial
    exact ⟨MvPolynomial.C (u 0), by simp, fun x ↦ by simp [hconst x]⟩
  | succ d ih =>
    set e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    have hg : ∀ i : Fin n, ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
        ∀ y, fderiv ℝ u y (e i) = MvPolynomial.eval (fun j ↦ y j) p := fun i ↦ by
      set ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (e i)
      have hf_cd : ContDiff ℝ (d + 1 : ℕ) (fderiv ℝ u) :=
        hu.fderiv_right (by exact_mod_cast le_rfl)
      have hgi_zero : iteratedFDeriv ℝ (d + 1) (fun y ↦ fderiv ℝ u y (e i)) = 0 := by
        ext y m
        have hev := ev.iteratedFDeriv_comp_left (hf_cd.contDiffAt (x := y)) le_rfl
        have hcomp : ev ∘ fderiv ℝ u = fun z ↦ fderiv ℝ u z (e i) := rfl
        rw [hcomp] at hev
        have hlast := congr_arg (fun T ↦ T (Fin.snoc m (e i))) (congr_fun hzero y)
        rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last] at hlast
        simpa [ev, hev] using hlast
      exact ih (ev.contDiff.comp hf_cd) hgi_zero
    choose p hp_deg hp_eval using hg
    let P : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.C (u 0) +
        ∑ i : Fin n, MvPolynomial.X i *
          ∑ k ∈ Finset.range (d + 1),
            MvPolynomial.C (((k : ℝ) + 1)⁻¹) * MvPolynomial.homogeneousComponent k (p i)
    refine ⟨P, ?_, ?_⟩
    · rw [← MvPolynomial.mem_restrictTotalDegree (Fin n) (R := ℝ) (d + 1)]
      refine Submodule.add_mem _ (by simp [MvPolynomial.mem_restrictTotalDegree]) ?_
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [MvPolynomial.mem_restrictTotalDegree]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree = 1 :=
        MvPolynomial.totalDegree_X i
      have hsum : (∑ k ∈ Finset.range (d + 1),
          MvPolynomial.C (((k : ℝ) + 1)⁻¹) *
            MvPolynomial.homogeneousComponent k (p i)).totalDegree ≤ d := by
        rw [← MvPolynomial.mem_restrictTotalDegree (Fin n) (R := ℝ) d]
        refine Submodule.sum_mem _ fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [MvPolynomial.mem_restrictTotalDegree]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hC : (MvPolynomial.C (((k : ℝ) + 1)⁻¹) :
            MvPolynomial (Fin n) ℝ).totalDegree = 0 := MvPolynomial.totalDegree_C _
        have hhc := (MvPolynomial.homogeneousComponent_isHomogeneous k (p i)).totalDegree_le
        omega
      omega
    · intro x
      have hdiff : Differentiable ℝ u := hu.differentiable (by positivity)
      have hx_sum : x = ∑ i : Fin n, x i • e i := by
        ext j
        simp [e, Pi.single_apply]
      have hray_u : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ u (s • x)) (fderiv ℝ u (t • x) x) t :=
        fun t ↦ (hdiff (t • x)).hasFDerivAt.comp_hasDerivAt t <| by
          simpa using (hasDerivAt_id t).smul_const x
      have hray_P_eq : (fun s : ℝ ↦ MvPolynomial.eval (fun j ↦ (s • x) j) P) = fun s ↦
          u 0 + ∑ i : Fin n, ∑ k ∈ Finset.range (d + 1),
            ((k : ℝ) + 1)⁻¹ * s ^ (k + 1) *
              (x i * MvPolynomial.eval (fun j ↦ x j)
                (MvPolynomial.homogeneousComponent k (p i))) := by
        ext s
        simp only [P, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hsmul : (fun j : Fin n ↦ (s • x) j) = s • (fun j : Fin n ↦ x j) := by ext j; simp
        rw [hsmul, (MvPolynomial.homogeneousComponent_isHomogeneous k (p i)).eval_smul]
        simp only [PiLp.smul_apply, smul_eq_mul, pow_succ']
        ring
      have hray_P : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (fun j ↦ (s • x) j) P)
            (fderiv ℝ u (t • x) x) t := by
        intro t
        have hf_sum : fderiv ℝ u (t • x) x =
            ∑ i : Fin n, ∑ k ∈ Finset.range (d + 1),
              t ^ k * (x i * MvPolynomial.eval (fun j ↦ x j)
                (MvPolynomial.homogeneousComponent k (p i))) := by
          have hx_app : fderiv ℝ u (t • x) x = fderiv ℝ u (t • x) (∑ i : Fin n, x i • e i) :=
            congr_arg _ hx_sum
          rw [hx_app, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, hp_eval i (t • x)]
          have hp_decomp : p i = ∑ k ∈ Finset.range (d + 1),
              MvPolynomial.homogeneousComponent k (p i) := by
            have h := (MvPolynomial.sum_homogeneousComponent (p i)).symm
            have hsub : Finset.range ((p i).totalDegree + 1) ⊆ Finset.range (d + 1) :=
              Finset.range_mono (Nat.succ_le_succ (hp_deg i))
            exact h.trans <| Finset.sum_subset hsub fun k _ hk_not ↦
              MvPolynomial.homogeneousComponent_eq_zero k (p i) (by simp at hk_not; omega)
          conv_lhs => rw [hp_decomp]
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsmul : (fun j : Fin n ↦ (t • x) j) = t • (fun j : Fin n ↦ x j) := by ext j; simp
          rw [hsmul, (MvPolynomial.homogeneousComponent_isHomogeneous k (p i)).eval_smul]
          ring
        rw [hray_P_eq, hf_sum]
        have hsum_d : HasDerivAt
            (fun s : ℝ ↦ ∑ i : Fin n, ∑ k ∈ Finset.range (d + 1),
              ((k : ℝ) + 1)⁻¹ * s ^ (k + 1) *
                (x i * MvPolynomial.eval (fun j ↦ x j)
                  (MvPolynomial.homogeneousComponent k (p i))))
            (∑ i : Fin n, ∑ k ∈ Finset.range (d + 1),
              t ^ k * (x i * MvPolynomial.eval (fun j ↦ x j)
                (MvPolynomial.homogeneousComponent k (p i)))) t := by
          refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
          have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) (((k : ℝ) + 1) * t ^ k) t := by
            convert hasDerivAt_pow (k + 1) t using 1; push_cast; rfl
          have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
          convert (hpow.const_mul (((k : ℝ) + 1)⁻¹)).mul_const _ using 1
          field_simp [hk0]
        simpa using (hasDerivAt_const t (u 0)).fun_add hsum_d
      have hd0 : ∀ t : ℝ, HasDerivAt
          (fun s : ℝ ↦ u (s • x) - MvPolynomial.eval (fun j ↦ (s • x) j) P) 0 t :=
        fun t ↦ by simpa using (hray_u t).fun_sub (hray_P t)
      have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hd0 t).differentiableAt)
        fun t ↦ (hd0 t).deriv
      have h10 := hconst 1 0
      have hP0 :
          MvPolynomial.eval (fun j : Fin n ↦ (0 : EuclideanSpace ℝ (Fin n)) j) P = u 0 := by
        have := congr_fun hray_P_eq 0
        simpa [zero_pow (by omega : _ + 1 ≠ 0)] using this
      rw [one_smul, zero_smul, hP0, sub_self] at h10
      exact sub_eq_zero.mp h10

/-- Harmonic polynomial-growth Liouville theorem: any harmonic function on
`EuclideanSpace ℝ (Fin n)` with `|u x| ≤ C * (1 + ‖x‖ ^ d)` is evaluation of a multivariate
polynomial of total degree at most `d`. -/
theorem exists_mvPolynomial_of_harmonicOnNhd_growth {n d : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd u Set.univ)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ d)) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
      ∀ x, u x = MvPolynomial.eval (fun i ↦ x i) p :=
  exists_mvPolynomial_of_iteratedFDeriv_eq_zero
    ((hu.analyticOnNhd).contDiff) (hu.iteratedFDeriv_eq_zero_of_growth hgrowth)

/-! ### 2. Pizzetti Spherical-Mean Identity and Smooth Polyharmonic Liouville Theorem -/

/-- The Pizzetti coefficient `c_{n,j} = ∏_{k=0}^{j-1} ((2k + 2)(2k + n))⁻¹` appearing in the exact
spherical-mean expansion of polyharmonic functions in dimension `n`. -/
def pizzettiCoeff (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => pizzettiCoeff n j / ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + (n : ℝ)))

/-- Base value of `pizzettiCoeff`: `pizzettiCoeff n 0 = 1`. -/
@[simp, grind =]
theorem pizzettiCoeff_zero (n : ℕ) : pizzettiCoeff n 0 = 1 := by
  rw [pizzettiCoeff]

/-- Recurrence relation for `pizzettiCoeff`. -/
@[simp, grind =]
theorem pizzettiCoeff_succ (n j : ℕ) :
    pizzettiCoeff n (j + 1) =
      pizzettiCoeff n j / ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + (n : ℝ))) := by
  rw [pizzettiCoeff]

/-- Explicit inverse-product formula for `pizzettiCoeff n j`. -/
theorem pizzettiCoeff_eq_inv_prod (n j : ℕ) :
    pizzettiCoeff n j =
      (∏ k ∈ Finset.range j, ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + (n : ℝ))))⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pizzettiCoeff_succ, ih, Finset.prod_range_succ, mul_inv, div_eq_mul_inv]

/-- Unapplied definitional characterization of `pizzettiCoeff n`. -/
theorem pizzettiCoeff_def (n : ℕ) :
    pizzettiCoeff n =
      fun j ↦ (∏ k ∈ Finset.range j, ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + (n : ℝ))))⁻¹ :=
  funext (pizzettiCoeff_eq_inv_prod n)

/-- In positive dimension `1 ≤ n`, every Pizzetti coefficient is strictly positive. -/
theorem pizzettiCoeff_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 0 < pizzettiCoeff n j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pizzettiCoeff_succ]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos ih (by positivity)

/-- In positive dimension `1 ≤ n`, every Pizzetti coefficient is nonzero. -/
theorem pizzettiCoeff_ne_zero {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : pizzettiCoeff n j ≠ 0 :=
  (pizzettiCoeff_pos hn j).ne'

/-- Pizzetti's spherical-mean identity for polyharmonic functions: if `1 ≤ n`,
`u : EuclideanSpace ℝ (Fin n) → ℝ` is `C^{2m}` and satisfies `iteratedLaplacian m u = 0`, then
its spherical mean at center `x` and radius `r` is the finite polynomial in `r^2` with
coefficients `pizzettiCoeff n j * iteratedLaplacian j u x`. -/
theorem sphericalMean_eq_sum_pizzettiCoeff {m n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (2 * m : ℕ) u)
    (hΔ : iteratedLaplacian m u = 0) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    TauCeti.sphericalMean u r x =
      ∑ j ∈ Finset.range m, pizzettiCoeff n j * r ^ (2 * j) * iteratedLaplacian j u x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  induction m generalizing u r with
  | zero =>
    rw [iteratedLaplacian_zero] at hΔ
    simp [hΔ]
  | succ m ih =>
    have hu2 : ContDiff ℝ 2 u := hu.of_le (by exact_mod_cast (show 2 ≤ 2 * (m + 1) by omega))
    have hu1 : ContDiff ℝ 1 u := hu2.of_le (by norm_num)
    have hΔu_cd : ContDiff ℝ (2 * m : ℕ) (Δ u) :=
      hu.laplacian (by exact_mod_cast (show 2 * m + 2 ≤ 2 * (m + 1) by omega))
    have hΔu_van : iteratedLaplacian m (Δ u) = 0 := by rwa [← iteratedLaplacian_succ']
    have hih : ∀ s : ℝ, TauCeti.sphericalMean (Δ u) s x =
        ∑ k ∈ Finset.range m,
          pizzettiCoeff n k * s ^ (2 * k) * iteratedLaplacian (k + 1) u x := fun s ↦ by
      simpa [iteratedLaplacian_succ'] using ih hΔu_cd hΔu_van s
    set φ : ℝ → ℝ := fun s ↦ TauCeti.sphericalMean u s x
    set P : ℝ → ℝ := fun s ↦
      ∑ j ∈ Finset.range (m + 1), pizzettiCoeff n j * s ^ (2 * j) * iteratedLaplacian j u x
    set Q : ℝ → ℝ := fun s ↦
      ∑ k ∈ Finset.range m,
        pizzettiCoeff n (k + 1) * (2 * (k : ℝ) + 2) * s ^ (2 * k + 1) *
          iteratedLaplacian (k + 1) u x
    have hP_deriv : ∀ s : ℝ, HasDerivAt P (Q s) s := by
      intro s
      have hP_eq : P = fun t ↦ u x + ∑ k ∈ Finset.range m,
          pizzettiCoeff n (k + 1) * t ^ (2 * k + 2) * iteratedLaplacian (k + 1) u x := by
        ext t
        dsimp [P]
        rw [Finset.sum_range_succ']
        simp only [pizzettiCoeff_zero, mul_zero, pow_zero, one_mul, iteratedLaplacian_zero,
          mul_add, mul_one]
        ring
      rw [hP_eq]
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range m,
          pizzettiCoeff n (k + 1) * t ^ (2 * k + 2) * iteratedLaplacian (k + 1) u x) (Q s) s := by
        dsimp [Q]
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 2))
            ((2 * (k : ℝ) + 2) * s ^ (2 * k + 1)) s := by
          convert hasDerivAt_pow (2 * k + 2) s using 1; push_cast; rfl
        convert (hpow.const_mul (pizzettiCoeff n (k + 1))).mul_const
          (iteratedLaplacian (k + 1) u x) using 1
        ring
      simpa using (hasDerivAt_const s (u x)).fun_add hsum
    have hQ_pow_deriv : ∀ s : ℝ, HasDerivAt (fun t ↦ t ^ (n - 1) * Q t)
        (s ^ (n - 1) * TauCeti.sphericalMean (Δ u) s x) s := by
      intro s
      have hQ_eq : (fun t : ℝ ↦ t ^ (n - 1) * Q t) = fun t ↦
          ∑ k ∈ Finset.range m,
            pizzettiCoeff n (k + 1) * (2 * (k : ℝ) + 2) * t ^ (2 * k + n) *
              iteratedLaplacian (k + 1) u x := by
        ext t
        dsimp [Q]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : n - 1 + (2 * k + 1) = 2 * k + n := by omega
        calc t ^ (n - 1) * (pizzettiCoeff n (k + 1) * (2 * (k : ℝ) + 2) * t ^ (2 * k + 1) *
              iteratedLaplacian (k + 1) u x)
            = pizzettiCoeff n (k + 1) * (2 * (k : ℝ) + 2) * (t ^ (n - 1) * t ^ (2 * k + 1)) *
                iteratedLaplacian (k + 1) u x := by ring
          _ = pizzettiCoeff n (k + 1) * (2 * (k : ℝ) + 2) * t ^ (2 * k + n) *
                iteratedLaplacian (k + 1) u x := by rw [← pow_add, hexp]
      rw [hQ_eq, hih s, Finset.mul_sum]
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + n))
          ((2 * (k : ℝ) + (n : ℝ)) * s ^ (2 * k + n - 1)) s := by
        convert hasDerivAt_pow (2 * k + n) s using 1; push_cast; rfl
      have hcoeff : pizzettiCoeff n (k + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + (n : ℝ)) =
          pizzettiCoeff n k := by
        rw [pizzettiCoeff_succ]
        have hpos : (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + (n : ℝ)) ≠ 0 := by
          have : (0 : ℝ) < n := by exact_mod_cast hn
          positivity
        field_simp [hpos]
      have hexp : 2 * k + n - 1 = (n - 1) + 2 * k := by omega
      convert (hpow.const_mul (pizzettiCoeff n (k + 1) * (2 * (k : ℝ) + 2))).mul_const
        (iteratedLaplacian (k + 1) u x) using 1
      rw [hexp, pow_add, ← hcoeff]
      ring
    have hφ_pow_deriv : ∀ s : ℝ, HasDerivAt (fun t ↦ t ^ (n - 1) * deriv φ t)
        (s ^ (n - 1) * TauCeti.sphericalMean (Δ u) s x) s := fun s ↦ by
      simpa [φ, finrank_euclideanSpace_fin, smul_eq_mul] using
        TauCeti.hasDerivAt_pow_mul_deriv_sphericalMean hu2 x s
    have h0_φ : deriv φ 0 = 0 := by
      dsimp [φ]
      rw [TauCeti.deriv_sphericalMean hu1 0 x, TauCeti.radialDerivSphericalMean_zero_radius hu1 x]
    have h0_Q : Q 0 = 0 := by
      dsimp [Q]
      simp [zero_pow (by omega : 2 * _ + 1 ≠ 0)]
    have hdiff1 : ∀ s : ℝ, s ^ (n - 1) * deriv φ s - s ^ (n - 1) * Q s = 0 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun t ↦ t ^ (n - 1) * deriv φ t - t ^ (n - 1) * Q t) 0 s :=
        fun s ↦ by simpa using (hφ_pow_deriv s).fun_sub (hQ_pow_deriv s)
      have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
        fun s ↦ (hd s).deriv
      exact fun s ↦ by simpa [h0_φ, h0_Q] using hconst s 0
    have hderiv_eq : ∀ s : ℝ, HasDerivAt φ (Q s) s := by
      intro s
      have hφs : HasDerivAt φ (deriv φ s) s := by
        have h := TauCeti.hasDerivAt_sphericalMean hu1 s x
        rwa [← TauCeti.deriv_sphericalMean hu1 s x] at h
      suffices deriv φ s = Q s by rwa [this] at hφs
      by_cases hs : s = 0
      · subst hs; rw [h0_φ, h0_Q]
      · have h := hdiff1 s
        rw [← mul_sub, mul_eq_zero] at h
        exact sub_eq_zero.mp (h.resolve_left (pow_ne_zero _ hs))
    have hd2 : ∀ s : ℝ, HasDerivAt (fun t ↦ φ t - P t) 0 s :=
      fun s ↦ by simpa using (hderiv_eq s).fun_sub (hP_deriv s)
    have hconst2 := is_const_of_deriv_eq_zero (fun s ↦ (hd2 s).differentiableAt)
      fun s ↦ (hd2 s).deriv
    have h0_φv : φ 0 = u x := TauCeti.sphericalMean_zero_radius u x
    have h0_Pv : P 0 = u x := by
      dsimp [P]
      rw [Finset.sum_range_succ']
      simp [zero_pow (by omega : 2 * (_ + 1) ≠ 0)]
    exact sub_eq_zero.mp (by simpa [h0_φv, h0_Pv] using hconst2 r 0)

private lemma abs_sphericalMean_le_of_abs_le {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {r M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ y : EuclideanSpace ℝ (Fin n), ‖y - x‖ ≤ |r| → |u y| ≤ M) :
    |TauCeti.sphericalMean u r x| ≤ M := by
  rw [TauCeti.sphericalMean_eq_integral, smul_eq_mul, abs_mul]
  set μS := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hμ_nn : 0 ≤ μS.real univ := measureReal_nonneg
  rw [abs_of_nonneg (inv_nonneg.mpr hμ_nn)]
  have hint : |∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (x + r • (θ : _)) ∂μS| ≤
      M * μS.real univ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (f := fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u (x + r • (θ : _))) (C := M)
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs]
        refine hM _ ?_
        have hθ : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
        simp [norm_smul, hθ])
  by_cases h0 : μS.real univ = 0
  · simp [h0, hM0]
  · exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hμ_nn)).trans_eq (by field_simp [h0])

private lemma abs_iteratedLaplacian_pred_le_of_radius {m n d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (2 * m : ℕ) u)
    (hΔ : iteratedLaplacian m u = 0) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (R : ℝ), 1 + ‖x‖ ≤ R →
      |iteratedLaplacian (m - 1) u x| ≤ K * R ^ d / R ^ (2 * (m - 1)) := by
  let v : Fin m → ℝ := fun i ↦ ((i : ℝ) + 1) ^ 2
  let V : Matrix (Fin m) (Fin m) ℝ := Matrix.vandermonde v
  have hdet : V.det ≠ 0 := by
    refine (Matrix.det_vandermonde_eq_zero_iff (v := v)).not.mpr ?_
    rintro ⟨i, j, hij, hne⟩
    apply hne
    ext
    have hi0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have heq : (i : ℝ) + 1 = (j : ℝ) + 1 := by nlinarith [hij]
    exact_mod_cast add_right_cancel heq
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  let j_last : Fin m := ⟨m - 1, by omega⟩
  let S : ℝ := ∑ i : Fin m, |V⁻¹ j_last i|
  let c : ℝ := pizzettiCoeff n (m - 1)
  have hc_pos : 0 < c := pizzettiCoeff_pos hn (m - 1)
  let K : ℝ := c⁻¹ * S * (C * (1 + ((m : ℝ) + 1) ^ d))
  refine ⟨K, by positivity, fun x R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [norm_nonneg x]
  let w : Fin m → ℝ := fun j ↦ pizzettiCoeff n j * R ^ (2 * (j : ℕ)) * iteratedLaplacian j u x
  let b : Fin m → ℝ := fun i ↦ TauCeti.sphericalMean u (((i : ℝ) + 1) * R) x
  have hVw : V.mulVec w = b := by
    ext i
    dsimp [V, b, w, v, Matrix.mulVec, dotProduct]
    rw [sphericalMean_eq_sum_pizzettiCoeff hn hu hΔ x (((i : ℝ) + 1) * R),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← pow_mul]
    ring
  have hw_eq : w = V⁻¹.mulVec b := by
    rw [← hVw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hw_last : pizzettiCoeff n (m - 1) * R ^ (2 * (m - 1)) * iteratedLaplacian (m - 1) u x =
      ∑ i : Fin m, V⁻¹ j_last i * b i := by
    simpa [w, j_last, Matrix.mulVec, dotProduct] using congr_fun hw_eq j_last
  have hb_bd : ∀ i : Fin m, |b i| ≤ C * (1 + ((m : ℝ) + 1) ^ d) * R ^ d := by
    intro i
    dsimp [b]
    refine abs_sphericalMean_le_of_abs_le (by positivity) fun y hy ↦ ?_
    have hi_le : (i : ℝ) + 1 ≤ m := by exact_mod_cast (show (i : ℕ) + 1 ≤ m from i.isLt)
    rw [abs_of_nonneg (by positivity)] at hy
    have hy_norm : ‖y‖ ≤ ((m : ℝ) + 1) * R := by
      have htri := norm_le_insert' y x
      have hir : ((i : ℝ) + 1) * R ≤ (m : ℝ) * R := mul_le_mul_of_nonneg_right hi_le hR_pos.le
      linarith
    have h1 : 1 ≤ R ^ d := one_le_pow₀ (by linarith [norm_nonneg x])
    have h2 : ‖y‖ ^ d ≤ ((m : ℝ) + 1) ^ d * R ^ d :=
      (pow_le_pow_left₀ (norm_nonneg y) hy_norm d).trans_eq (mul_pow _ R d)
    calc |u y| ≤ C * (1 + ‖y‖ ^ d) := hC y
      _ ≤ C * (R ^ d + ((m : ℝ) + 1) ^ d * R ^ d) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
      _ = C * (1 + ((m : ℝ) + 1) ^ d) * R ^ d := by ring
  have hsum_bd : |c * R ^ (2 * (m - 1)) * iteratedLaplacian (m - 1) u x| ≤
      S * (C * (1 + ((m : ℝ) + 1) ^ d) * R ^ d) := by
    dsimp [c]
    rw [hw_last]
    calc |∑ i : Fin m, V⁻¹ j_last i * b i|
        ≤ ∑ i : Fin m, |V⁻¹ j_last i * b i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |V⁻¹ j_last i| * |b i| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin m, |V⁻¹ j_last i| * (C * (1 + ((m : ℝ) + 1) ^ d) * R ^ d) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb_bd i) (abs_nonneg _)
      _ = S * (C * (1 + ((m : ℝ) + 1) ^ d) * R ^ d) := by dsimp [S]; rw [← Finset.sum_mul]
  have hR_pow : 0 < R ^ (2 * (m - 1)) := pow_pos hR_pos _
  rw [abs_mul, abs_of_pos (mul_pos hc_pos hR_pow)] at hsum_bd
  rw [le_div_iff₀ hR_pow]
  refine le_of_mul_le_mul_left ?_ hc_pos
  calc c * (|iteratedLaplacian (m - 1) u x| * R ^ (2 * (m - 1)))
      = c * R ^ (2 * (m - 1)) * |iteratedLaplacian (m - 1) u x| := by ring
    _ ≤ S * (C * (1 + ((m : ℝ) + 1) ^ d) * R ^ d) := hsum_bd
    _ = c * (K * R ^ d) := by dsimp [K]; field_simp [hc_pos.ne']

/-- Vandermonde order-reduction vanishing lemma: if `u` is `C^{2m}` with
`iteratedLaplacian m u = 0` and polynomial growth of degree `d < 2 * (m - 1)`, then
`iteratedLaplacian (m - 1) u = 0`. -/
theorem iteratedLaplacian_pred_eq_zero_of_growth_lt {m n d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (2 * m : ℕ) u)
    (hΔ : iteratedLaplacian m u = 0)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ d))
    (hd : d < 2 * (m - 1)) :
    iteratedLaplacian (m - 1) u = 0 := by
  obtain ⟨C, hC0, hC⟩ := hgrowth
  obtain ⟨K, hK0, hK⟩ := abs_iteratedLaplacian_pred_le_of_radius hn hm hu hΔ hC0 hC
  ext x
  rw [Pi.zero_apply, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  set R : ℝ := max (1 + ‖x‖) ((K + 1) / ε)
  have hR1 : 1 + ‖x‖ ≤ R := le_max_left _ _
  have hR_ge1 : 1 ≤ R := by linarith [norm_nonneg x]
  have hR_pos : 0 < R := by linarith
  have hexp : 2 * (m - 1) = d + (2 * (m - 1) - d) := by omega
  have hR_pow : R ≤ R ^ (2 * (m - 1) - d) := le_self_pow₀ hR_ge1 (by omega)
  have hRd_ne : R ^ d ≠ 0 := pow_ne_zero d hR_pos.ne'
  have hK1_ne : K + 1 ≠ 0 := by positivity
  calc |iteratedLaplacian (m - 1) u x|
      ≤ K * R ^ d / R ^ (2 * (m - 1)) := hK x R hR1
    _ = K * R ^ d / (R ^ d * R ^ (2 * (m - 1) - d)) := by
        have hpow_eq : R ^ (2 * (m - 1)) = R ^ d * R ^ (2 * (m - 1) - d) := by
          conv_lhs => rw [hexp, pow_add]
        rw [hpow_eq]
    _ = K / R ^ (2 * (m - 1) - d) := by
        have hRk_ne : R ^ (2 * (m - 1) - d) ≠ 0 := pow_ne_zero _ hR_pos.ne'
        field_simp [hRd_ne, hRk_ne]
    _ ≤ K / R := div_le_div_of_nonneg_left hK0 hR_pos hR_pow
    _ ≤ (K + 1) / R := by gcongr; linarith
    _ ≤ (K + 1) / ((K + 1) / ε) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)
    _ = ε := by field_simp [hε.ne', hK1_ne]

/-- Vandermonde order-reduction growth bound: if `u` is `C^{2m}` with `iteratedLaplacian m u = 0`
and polynomial growth of degree `d ≥ 2 * (m - 1)`, then `iteratedLaplacian (m - 1) u` has
polynomial growth of degree `d - 2 * (m - 1)`. -/
theorem iteratedLaplacian_pred_growth_of_growth_le {m n d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (2 * m : ℕ) u)
    (hΔ : iteratedLaplacian m u = 0)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ d))
    (hd : 2 * (m - 1) ≤ d) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ x, |iteratedLaplacian (m - 1) u x| ≤ C' * (1 + ‖x‖ ^ (d - 2 * (m - 1))) := by
  obtain ⟨C, hC0, hC⟩ := hgrowth
  obtain ⟨K, hK0, hK⟩ := abs_iteratedLaplacian_pred_le_of_radius hn hm hu hΔ hC0 hC
  refine ⟨K * (2 : ℝ) ^ (d - 2 * (m - 1)), by positivity, fun x ↦ ?_⟩
  set R : ℝ := 1 + ‖x‖
  have hR_pos : 0 < R := by positivity
  have hexp : d = 2 * (m - 1) + (d - 2 * (m - 1)) := by omega
  calc |iteratedLaplacian (m - 1) u x|
      ≤ K * R ^ d / R ^ (2 * (m - 1)) := hK x R le_rfl
    _ = K * (R ^ (2 * (m - 1)) * R ^ (d - 2 * (m - 1))) / R ^ (2 * (m - 1)) := by
        conv_lhs => rw [hexp, pow_add]
    _ = K * R ^ (d - 2 * (m - 1)) := by
        have hne : R ^ (2 * (m - 1)) ≠ 0 := pow_ne_zero _ hR_pos.ne'
        field_simp [hne]
    _ ≤ K * ((2 : ℝ) ^ (d - 2 * (m - 1)) * (1 + ‖x‖ ^ (d - 2 * (m - 1)))) :=
        mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow_mul (norm_nonneg x) _) hK0
    _ = K * (2 : ℝ) ^ (d - 2 * (m - 1)) * (1 + ‖x‖ ^ (d - 2 * (m - 1))) := by ring

private lemma contDiff_mvPolynomial_eval {n : ℕ} {r : WithTop ℕ∞} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    have hcoord : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    simpa [map_mul] using hp.mul hcoord

private lemma fderiv_mvPolynomial_eval_single {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) p) x
        (EuclideanSpace.single j 1) =
      MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i)
        (MvPolynomial.C a)) = fun _ ↦ a := by ext y; simp
    rw [hc]
    simp
  | add p q hp hq =>
    have hadd : (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) (p + q)) =
        (fun y ↦ MvPolynomial.eval (fun i ↦ y i) p) +
          fun y ↦ MvPolynomial.eval (fun i ↦ y i) q := by ext y; simp
    have hdp : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) p) x :=
      (contDiff_mvPolynomial_eval (r := 1) p).differentiable one_ne_zero x
    have hdq : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) q) x :=
      (contDiff_mvPolynomial_eval (r := 1) q).differentiable one_ne_zero x
    rw [hadd, fderiv_add hdp hdq]
    simp [hp, hq]
  | mul_X p i hp =>
    have hmul : (fun y : EuclideanSpace ℝ (Fin n) ↦
          MvPolynomial.eval (fun k ↦ y k) (p * MvPolynomial.X i)) =
        (fun y ↦ MvPolynomial.eval (fun k ↦ y k) p) *
          fun y : EuclideanSpace ℝ (Fin n) ↦ y i := by ext y; simp
    have hdp : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun k ↦ y k) p) x :=
      (contDiff_mvPolynomial_eval (r := 1) p).differentiable one_ne_zero x
    have hdi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hproj : (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then 1 else 0 := by simp
    rw [hmul, (hdp.hasFDerivAt.mul hdi).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hproj, hp, map_mul, Derivation.leibniz,
      map_add, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs with hij
    · subst hij; simp [mul_comm]
    · simp

/-- Analytical-algebraic Laplacian compatibility: the Euclidean Laplacian of multivariate
polynomial evaluation equals evaluation of `MvPolynomial.laplacian`. -/
theorem laplacian_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) p) x =
      MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.laplacian p) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb : ∀ j : Fin n, b j = EuclideanSpace.single j 1 := fun j ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  have hdf : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) p)) x :=
    ((contDiff_mvPolynomial_eval (r := 2) p).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf, MvPolynomial.laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ MvPolynomial.eval (fun i ↦ z i) p) y (b j)) =
      fun y ↦ MvPolynomial.eval (fun i ↦ y i) (MvPolynomial.pderiv j p) := by
    ext y; rw [hb j, fderiv_mvPolynomial_eval_single]
  rw [h1, hb j, fderiv_mvPolynomial_eval_single]

/-- Iterated analytical-algebraic Laplacian compatibility on `EuclideanSpace ℝ (Fin n)`. -/
theorem iteratedLaplacian_mvPolynomial_eval {n : ℕ} (k : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iteratedLaplacian k
        (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) p) x =
      MvPolynomial.eval (fun i ↦ x i) ((MvPolynomial.laplacian)^[k] p) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedLaplacian_succ, funext ih, laplacian_mvPolynomial_eval,
      Function.iterate_succ_apply']

/-- Almansi–Euler Laplacian identity: if `q : MvPolynomial (Fin n) ℝ` is homogeneous of degree `k`
with `MvPolynomial.laplacian q = 0`, then for every `j ≥ 1`,
`Δ (‖x‖ ^ (2 * j) * q(x)) = 2 * j * (2 * j - 2 + n + 2 * k) * ‖x‖ ^ (2 * j - 2) * q(x)`. -/
theorem laplacian_norm_pow_mul_mvPolynomial_eval {n k j : ℕ} (hj : 1 ≤ j)
    {q : MvPolynomial (Fin n) ℝ} (hq_hom : q.IsHomogeneous k)
    (hq_harm : MvPolynomial.laplacian q = 0) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖y‖ ^ (2 * j) * MvPolynomial.eval (fun i ↦ y i) q) x =
      (2 * (j : ℝ) * (2 * (j : ℝ) - 2 + (n : ℝ) + 2 * (k : ℝ))) *
        ‖x‖ ^ (2 * j - 2) * MvPolynomial.eval (fun i ↦ x i) q := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  have hnorm_sq : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ^ 2 = MvPolynomial.eval (fun i ↦ y i) (MvPolynomial.normSq (Fin n) ℝ) := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, MvPolynomial.eval_normSq]
    simp [Real.norm_eq_abs, sq_abs]
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖y‖ ^ (2 * (r + 1)) * MvPolynomial.eval (fun i ↦ y i) q) =
      fun y ↦ MvPolynomial.eval (fun i ↦ y i) (MvPolynomial.normSq (Fin n) ℝ ^ (r + 1) * q) := by
    ext y; rw [pow_mul, hnorm_sq y, map_mul, map_pow]
  rw [hfun, laplacian_mvPolynomial_eval,
    MvPolynomial.laplacian_normSq_pow_mul hq_hom hq_harm r]
  have hsub : 2 * (r + 1) - 2 = 2 * r := by omega
  rw [hsub, pow_mul, hnorm_sq x, nsmul_eq_mul, map_mul, map_mul, map_pow, map_natCast]
  simp only [Fintype.card_fin]
  push_cast
  ring

/-- Polynomial right-inverse of `iteratedLaplacian`: in dimension `1 ≤ n`, every multivariate
polynomial `q` of total degree at most `e` has a polynomial preimage `Q` under
`iteratedLaplacian r` of total degree at most `e + 2 * r`. -/
theorem exists_mvPolynomial_iteratedLaplacian_eq {n e : ℕ} (hn : 1 ≤ n) (r : ℕ)
    {q : MvPolynomial (Fin n) ℝ} (hq : q.totalDegree ≤ e) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ e + 2 * r ∧
      iteratedLaplacian r
        (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) Q) =
        fun x ↦ MvPolynomial.eval (fun i ↦ x i) q := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  suffices halg : ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ e + 2 * r ∧
      (MvPolynomial.laplacian)^[r] Q = q by
    obtain ⟨Q, hQdeg, hQeq⟩ := halg
    exact ⟨Q, hQdeg, funext fun x ↦ by rw [iteratedLaplacian_mvPolynomial_eval, hQeq]⟩
  induction r with
  | zero => exact ⟨q, by simpa using hq, rfl⟩
  | succ r ih =>
    obtain ⟨Q₀, hQ₀deg, hQ₀eq⟩ := ih
    have hpre : ∀ l : ℕ, ∃ P : MvPolynomial (Fin n) ℝ, P.IsHomogeneous l ∧
        MvPolynomial.laplacian (MvPolynomial.normSq (Fin n) ℝ * P) =
          MvPolynomial.homogeneousComponent l Q₀ := fun l ↦
      MvPolynomial.exists_laplacian_normSq_mul_eq
        (MvPolynomial.homogeneousComponent_isHomogeneous l Q₀)
    choose P hP_hom hP_lap using hpre
    let Q : MvPolynomial (Fin n) ℝ :=
      ∑ l ∈ Finset.range (e + 2 * r + 1), MvPolynomial.normSq (Fin n) ℝ * P l
    refine ⟨Q, ?_, ?_⟩
    · rw [← MvPolynomial.mem_restrictTotalDegree (Fin n) (R := ℝ) (e + 2 * (r + 1))]
      refine Submodule.sum_mem _ fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hhom : (MvPolynomial.normSq (Fin n) ℝ * P l).IsHomogeneous (2 + l) :=
        (MvPolynomial.isHomogeneous_normSq (Fin n) ℝ).mul (hP_hom l)
      exact hhom.totalDegree_le.trans (by omega)
    · rw [Function.iterate_succ_apply, ← hQ₀eq]
      congr 1
      dsimp [Q]
      rw [map_sum]
      simp_rw [hP_lap]
      have h := MvPolynomial.sum_homogeneousComponent Q₀
      have hsub : Finset.range (Q₀.totalDegree + 1) ⊆ Finset.range (e + 2 * r + 1) :=
        Finset.range_mono (Nat.succ_le_succ hQ₀deg)
      exact (Finset.sum_subset hsub fun l _ hl_not ↦
        MvPolynomial.homogeneousComponent_eq_zero l Q₀ (by simp at hl_not; omega)).symm.trans h

private lemma mvPolynomial_eval_growth {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        |MvPolynomial.eval (fun i ↦ x i) p| ≤ C * (1 + ‖x‖ ^ d) := by
  classical
  let C : ℝ := ∑ m ∈ p.support, |p.coeff m|
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  rw [MvPolynomial.eval_eq]
  calc |∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, x i ^ m i|
      ≤ ∑ m ∈ p.support, |p.coeff m * ∏ i ∈ m.support, x i ^ m i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ p.support, |p.coeff m| * (1 + ‖x‖ ^ d) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hm_deg : (∑ i ∈ m.support, m i) ≤ d :=
          (MvPolynomial.le_totalDegree hm).trans hp
        have hprod : ∏ i ∈ m.support, |x i ^ m i| ≤ ‖x‖ ^ (∑ i ∈ m.support, m i) := by
          calc ∏ i ∈ m.support, |x i ^ m i|
              = ∏ i ∈ m.support, |x i| ^ m i := by simp_rw [abs_pow]
            _ ≤ ∏ i ∈ m.support, ‖x‖ ^ m i := by
                gcongr with i
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
            _ = ‖x‖ ^ (∑ i ∈ m.support, m i) :=
                Finset.prod_pow_eq_pow_sum m.support (fun i ↦ m i) ‖x‖
        refine hprod.trans ?_
        rcases le_total ‖x‖ 1 with hx1 | hx1
        · linarith [pow_le_one₀ (norm_nonneg x) hx1 (n := ∑ i ∈ m.support, m i),
            pow_nonneg (norm_nonneg x) d]
        · linarith [pow_le_pow_right₀ hx1 hm_deg]
    _ = C * (1 + ‖x‖ ^ d) := by dsimp [C]; rw [← Finset.sum_mul]

/-- Smooth polyharmonic Liouville theorem: if `1 ≤ n`, `1 ≤ m`, `u : EuclideanSpace ℝ (Fin n) → ℝ`
satisfies `PolyharmonicOnNhd m u Set.univ`, and `|u x| ≤ C * (1 + ‖x‖ ^ d)`, then `u` is
evaluation of a multivariate polynomial of total degree at most `d`. -/
theorem exists_mvPolynomial_of_polyharmonicOnNhd_growth {m n d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : PolyharmonicOnNhd m u Set.univ)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ d)) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
      ∀ x, u x = MvPolynomial.eval (fun i ↦ x i) p := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k generalizing u with
  | zero =>
    rw [polyharmonicOnNhd_one_iff_harmonicOnNhd] at hu
    exact exists_mvPolynomial_of_harmonicOnNhd_growth hu hgrowth
  | succ k ih =>
    have hu_cd : ContDiff ℝ (2 * (k + 2) : ℕ) u := contDiffOn_univ.mp hu.contDiffOn
    have hu_cd1 : ContDiff ℝ (2 * (k + 1) : ℕ) u :=
      hu_cd.of_le (by exact_mod_cast (show 2 * (k + 1) ≤ 2 * (k + 2) by omega))
    have hu_van : iteratedLaplacian (k + 2) u = 0 :=
      funext fun x ↦ (hu x trivial).iteratedLaplacian_eq_zero
    by_cases hd : d < 2 * (k + 1)
    · have hpred_van : iteratedLaplacian (k + 1) u = 0 :=
        iteratedLaplacian_pred_eq_zero_of_growth_lt hn (by omega) hu_cd hu_van hgrowth hd
      have hu_poly : PolyharmonicOnNhd (k + 1) u Set.univ := fun x _ ↦
        ⟨hu_cd1.contDiffAt, by simp [hpred_van]⟩
      exact ih hgrowth hu_poly
    · push Not at hd
      have hw_growth := iteratedLaplacian_pred_growth_of_growth_le hn (by omega) hu_cd hu_van
        hgrowth hd
      have hw_harm : HarmonicOnNhd (iteratedLaplacian (k + 1) u) Set.univ := by
        rw [← polyharmonicOnNhd_one_iff_harmonicOnNhd]
        have hu' : PolyharmonicOnNhd (1 + (k + 1)) u Set.univ := by
          rwa [show 1 + (k + 1) = k + 2 by omega]
        exact hu'.iteratedLaplacian
      obtain ⟨q, hq_deg, hq_eval⟩ := exists_mvPolynomial_of_harmonicOnNhd_growth hw_harm hw_growth
      obtain ⟨Q, hQ_deg, hQ_lap⟩ := exists_mvPolynomial_iteratedLaplacian_eq hn (k + 1) hq_deg
      have hQ_deg' : Q.totalDegree ≤ d := hQ_deg.trans (by omega)
      set fQ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ MvPolynomial.eval (fun i ↦ x i) Q
      set v : EuclideanSpace ℝ (Fin n) → ℝ := u - fQ
      have hv_cd : ContDiff ℝ (2 * (k + 1) : ℕ) v := hu_cd1.sub (contDiff_mvPolynomial_eval Q)
      have hv_poly : PolyharmonicOnNhd (k + 1) v Set.univ := fun x _ ↦ by
        refine ⟨hv_cd.contDiffAt, ?_⟩
        have hsub := iteratedLaplacian_sub_nhds (m := k + 1) (f₁ := u) (f₂ := fQ) (x := x)
          hu_cd1.contDiffAt (contDiff_mvPolynomial_eval Q).contDiffAt
        exact hsub.trans (Eventually.of_forall fun y ↦ by simp [hQ_lap, ← hq_eval y])
      obtain ⟨Cu, hCu0, hCu⟩ := hgrowth
      obtain ⟨CQ, hCQ0, hCQ⟩ := mvPolynomial_eval_growth hQ_deg'
      have hv_growth : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x, |v x| ≤ C' * (1 + ‖x‖ ^ d) :=
        ⟨Cu + CQ, by positivity, fun x ↦
          (abs_sub _ _).trans ((add_le_add (hCu x) (hCQ x)).trans_eq (by ring))⟩
      obtain ⟨P₀, hP₀_deg, hP₀_eval⟩ := ih hv_growth hv_poly
      refine ⟨P₀ + Q, (MvPolynomial.totalDegree_add P₀ Q).trans (max_le hP₀_deg hQ_deg'),
        fun x ↦ ?_⟩
      have hvx : u x - fQ x = MvPolynomial.eval (fun i ↦ x i) P₀ := hP₀_eval x
      rw [map_add]
      dsimp [fQ] at hvx
      linarith

/-! ### 3. Distributional Polyharmonic Liouville Theorem and Sharpness Witness -/

private lemma hasCompactSupport_iteratedLaplacian {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (iteratedLaplacian m φ) := by
  induction m with
  | zero => simpa using hc
  | succ m ih => rw [iteratedLaplacian_succ]; exact ih.laplacian

private lemma iteratedLaplacian_convolution_right {n j : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyIntegrable f volume)
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) :
    iteratedLaplacian j (f ⋆[lsmul ℝ ℝ, volume] g) =
      f ⋆[lsmul ℝ ℝ, volume] iteratedLaplacian j g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedLaplacian_succ, ih, iteratedLaplacian_succ]
    have hcj : HasCompactSupport (iteratedLaplacian j g) :=
      hasCompactSupport_iteratedLaplacian hcg
    have hgj : ContDiff ℝ 2 (iteratedLaplacian j g) :=
      hg.iteratedLaplacian (WithTop.coe_le_coe.mpr le_top)
    exact hcj.laplacian_convolution_right (lsmul ℝ ℝ) hf hgj

/-- Every classical `m`-polyharmonic function on `EuclideanSpace ℝ (Fin n)` satisfies the
distributional polyharmonic identity against smooth compactly supported test functions. -/
theorem integral_iteratedLaplacian_mul_eq_zero_of_polyharmonicOnNhd {m n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : PolyharmonicOnNhd m u Set.univ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, iteratedLaplacian m φ x * u x = 0 := by
  induction m generalizing u with
  | zero =>
    have hu0 : ∀ x, u x = 0 := fun x ↦ (polyharmonicAt_zero_iff.mp (hu x trivial)).self_of_nhds
    simp [hu0]
  | succ m ih =>
    have hu2 : ContDiffOn ℝ 2 u (⊤ : Opens (EuclideanSpace ℝ (Fin n))) :=
      hu.contDiffOn.of_le (by exact_mod_cast (show 2 ≤ 2 * (m + 1) by omega))
    let ψ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
      ⟨iteratedLaplacian m φ, hφ.iteratedLaplacian (WithTop.coe_le_coe.mpr le_top),
        hasCompactSupport_iteratedLaplacian hc, subset_univ _⟩
    have hgreen := hu2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    simp only [smul_eq_mul] at hgreen
    have hstep : (fun x ↦ iteratedLaplacian (m + 1) φ x * u x) =
        fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x := by
      ext x; rw [iteratedLaplacian_succ]; rfl
    rw [hstep, hgreen]
    exact ih hu.laplacian

/-- Distributional polyharmonic Liouville theorem: if `1 ≤ n`, `1 ≤ m`,
`u : EuclideanSpace ℝ (Fin n) → ℝ` is continuous with polynomial growth of degree `d` and
`∫ x, iteratedLaplacian m φ x * u x = 0` for every smooth compactly supported test function `φ`,
then `u` coincides everywhere with a multivariate polynomial of total degree at most `d`. -/
theorem exists_mvPolynomial_of_distributional_polyharmonic_growth
    {m n d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ d))
    (hdist : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, iteratedLaplacian m φ x * u x = 0) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
      ∀ x, u x = MvPolynomial.eval (fun i ↦ x i) p := by
  obtain ⟨C, hC0, hC⟩ := hgrowth
  have hu_loc : LocallyIntegrable u volume := hu_cont.locallyIntegrable
  set φs : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ContDiffBump.shrinking (R := 1) zero_lt_one
  set U : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k ↦ (φs k).normed volume ⋆[lsmul ℝ ℝ, volume] u
  have hflip : ∀ k : ℕ, U k = u ⋆[lsmul ℝ ℝ, volume] (φs k).normed volume := by
    intro k
    have hlsmul : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ :=
      ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a
    rw [← convolution_flip]
    simp [U, hlsmul]
  have hU_poly : ∀ k : ℕ, PolyharmonicOnNhd m (U k) Set.univ := by
    intro k
    set ρ : EuclideanSpace ℝ (Fin n) → ℝ := (φs k).normed volume
    have hρ_cd : ContDiff ℝ ∞ ρ := (φs k).contDiff_normed
    have hρ_cs : HasCompactSupport ρ := (φs k).hasCompactSupport_normed
    have hUk_cd : ContDiff ℝ ∞ (U k) :=
      hρ_cs.contDiff_convolution_left (lsmul ℝ ℝ) hρ_cd hu_loc
    have hUk_van : iteratedLaplacian m (U k) = 0 := by
      rw [hflip k, iteratedLaplacian_convolution_right hu_loc hρ_cs hρ_cd]
      ext x
      rw [Pi.zero_apply, convolution_def]
      set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ρ (x - y)
      have hψ_cd : ContDiff ℝ ∞ ψ := hρ_cd.comp (contDiff_const.sub contDiff_id)
      have hψ_supp_sub : tsupport ψ ⊆ closedBall x (φs k).rOut := by
        refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
        have hy' : x - y ∈ Function.support ρ := hy
        rw [(φs k).support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm] at hy'
        exact mem_closedBall'.mpr hy'.le
      have hψ_cs : HasCompactSupport ψ :=
        (isCompact_closedBall x (φs k).rOut).of_isClosed_subset (isClosed_tsupport ψ) hψ_supp_sub
      have hψ_lap : ∀ y, iteratedLaplacian m ψ y = iteratedLaplacian m ρ (x - y) := by
        have hcomp : ψ = (fun s ↦ ρ (s + x)) ∘
            (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))) := by
          ext y; simp [ψ, neg_add_eq_sub]
        intro y
        rw [hcomp, iteratedLaplacian_comp_linearIsometryEquiv_right,
          iteratedLaplacian_comp_add_right]
        simp [neg_add_eq_sub]
      rw [← hdist ψ hψ_cd hψ_cs]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [lsmul_apply, smul_eq_mul, hψ_lap y]
      ring
    exact fun x _ ↦
      ⟨(hUk_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, by simp [hUk_van]⟩
  have hU_growth : ∀ k : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x, |U k x| ≤ C' * (1 + ‖x‖ ^ d) := by
    intro k
    set ρ : EuclideanSpace ℝ (Fin n) → ℝ := (φs k).normed volume
    have hrOut : (φs k).rOut ≤ 1 := by
      rw [ContDiffBump.rOut_shrinking]
      exact div_le_self zero_le_one (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    let C' : ℝ := C * (1 + (2 : ℝ) ^ d)
    refine ⟨C', by positivity, fun x ↦ ?_⟩
    dsimp [U]
    rw [convolution_def]
    have hint_prod : Integrable (fun y ↦ ρ y * u (x - y)) volume :=
      (φs k).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        ((φs k).contDiff_normed (n := 0)).continuous hu_loc x
    have hpt : ∀ y, |ρ y * u (x - y)| ≤ ρ y * (C' * (1 + ‖x‖ ^ d)) := by
      intro y
      rw [abs_mul, abs_of_nonneg ((φs k).nonneg_normed y)]
      by_cases hy : y ∈ Function.support ρ
      · refine mul_le_mul_of_nonneg_left ?_ ((φs k).nonneg_normed y)
        rw [(φs k).support_normed_eq, mem_ball_zero_iff] at hy
        have hy1 : ‖y‖ ≤ 1 := hy.le.trans hrOut
        have hxy : ‖x - y‖ ≤ 1 + ‖x‖ := by linarith [norm_sub_le x y]
        have hpow : ‖x - y‖ ^ d ≤ (2 : ℝ) ^ d * (1 + ‖x‖ ^ d) :=
          (pow_le_pow_left₀ (norm_nonneg _) hxy d).trans
            (one_add_pow_le_two_pow_mul (norm_nonneg x) d)
        calc |u (x - y)| ≤ C * (1 + ‖x - y‖ ^ d) := hC (x - y)
          _ ≤ C * (1 + (2 : ℝ) ^ d * (1 + ‖x‖ ^ d)) :=
              mul_le_mul_of_nonneg_left (by linarith) hC0
          _ ≤ C * ((1 + ‖x‖ ^ d) + (2 : ℝ) ^ d * (1 + ‖x‖ ^ d)) := by
              gcongr; linarith [pow_nonneg (norm_nonneg x) d]
          _ = C' * (1 + ‖x‖ ^ d) := by dsimp [C']; ring
      · have hy0 : (φs k).normed volume y = 0 := Function.notMem_support.mp hy
        rw [hy0, zero_mul]
        exact mul_nonneg ((φs k).nonneg_normed y) (by positivity)
    calc |∫ y, (lsmul ℝ ℝ) (ρ y) (u (x - y))|
        ≤ ∫ y, |ρ y * u (x - y)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ ρ y * u (x - y))
      _ ≤ ∫ y, ρ y * (C' * (1 + ‖x‖ ^ d)) :=
          integral_mono hint_prod.norm ((φs k).integrable_normed.mul_const _) hpt
      _ = (∫ y, ρ y) * (C' * (1 + ‖x‖ ^ d)) := integral_mul_const _ _
      _ = C' * (1 + ‖x‖ ^ d) := by rw [(φs k).integral_normed, one_mul]
  let evalMap : MvPolynomial.restrictTotalDegree (Fin n) ℝ d →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) → ℝ) :=
    { toFun := fun p x ↦ MvPolynomial.eval (fun i ↦ x i) p.val
      map_add' := fun p q ↦ by ext x; simp
      map_smul' := fun c p ↦ by ext x; simp }
  have : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :=
    FiniteDimensional.of_finrank_pos <| by
      rw [TauCeti.finrank_restrictTotalDegree]
      exact Nat.choose_pos (by simp)
  have hclosed : IsClosed (LinearMap.range evalMap : Set (EuclideanSpace ℝ (Fin n) → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional (LinearMap.range evalMap)
  have hU_mem : ∀ k : ℕ, U k ∈ LinearMap.range evalMap := fun k ↦ by
    obtain ⟨p, hp_deg, hp_eval⟩ :=
      exists_mvPolynomial_of_polyharmonicOnNhd_growth hn hm (hU_poly k) (hU_growth k)
    exact ⟨⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) d p).mpr hp_deg⟩,
      funext fun x ↦ (hp_eval x).symm⟩
  have hlim : Tendsto U atTop (𝓝 u) :=
    tendsto_pi_nhds.mpr fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hu_cont x
  obtain ⟨⟨p, hp_mem⟩, hp_eq⟩ := hclosed.mem_of_tendsto hlim (Eventually.of_forall hU_mem)
  exact ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) d p).mp hp_mem,
    fun x ↦ (congr_fun hp_eq x).symm⟩

/-- Signed distributional polyharmonic Liouville variant for `(-Δ)^m u = 0` in the sense of
distributions (`(-1)^m * iteratedLaplacian m φ x * u x`). -/
theorem exists_mvPolynomial_of_signed_distributional_polyharmonic_growth
    {m n d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ d))
    (hdist : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (-1 : ℝ) ^ m * iteratedLaplacian m φ x * u x = 0) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
      ∀ x, u x = MvPolynomial.eval (fun i ↦ x i) p := by
  refine exists_mvPolynomial_of_distributional_polyharmonic_growth hn hm hu_cont hgrowth
    fun φ hφ hc ↦ ?_
  have h := hdist φ hφ hc
  have hpull : (∫ x, (-1 : ℝ) ^ m * iteratedLaplacian m φ x * u x) =
      (-1 : ℝ) ^ m * ∫ x, iteratedLaplacian m φ x * u x := by
    simp_rw [mul_assoc]; exact integral_const_mul _ _
  rw [hpull, mul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero m (by norm_num))

/-- Non-vacuity and degree-sharpness witness for the distributional polyharmonic Liouville
theorem: in dimension `n ≥ 1`, `u(x) = ‖x‖ ^ 2` is continuous with quadratic growth, satisfies the
distributional biharmonic equation (`m = 2`), equals evaluation of `MvPolynomial.normSq (Fin n) ℝ`
of total degree `2`, is not harmonic on `Set.univ`, and cannot be represented by any polynomial of
total degree at most `1`. -/
theorem biharmonic_norm_sq_distributional_witness {n : ℕ} (hn : 1 ≤ n) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
    Continuous u ∧
      (∀ x, |u x| ≤ 1 * (1 + ‖x‖ ^ 2)) ∧
      (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, iteratedLaplacian 2 φ x * u x = 0) ∧
      (MvPolynomial.normSq (Fin n) ℝ).totalDegree = 2 ∧
      (∀ x, u x = MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.normSq (Fin n) ℝ)) ∧
      ¬ HarmonicOnNhd u Set.univ ∧
      ¬ ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 1 ∧
        ∀ x, u x = MvPolynomial.eval (fun i ↦ x i) p := by
  intro u
  have hu_poly : PolyharmonicOnNhd 2 u Set.univ := fun x _ ↦ by
    refine ⟨(contDiff_norm_sq ℝ).contDiffAt, ?_⟩
    have h1 : Δ u = fun _ ↦ 2 * (n : ℝ) := by
      ext y; dsimp [u]; rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    refine Eventually.of_forall fun y ↦ ?_
    rw [iteratedLaplacian_succ, iteratedLaplacian_one, h1]
    exact (harmonicAt_const (2 * (n : ℝ)) (x := y)).2.self_of_nhds
  refine ⟨continuous_norm.pow 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp [u]; rw [abs_of_nonneg (sq_nonneg ‖x‖)]; linarith
  · exact fun _ hφ hc ↦ integral_iteratedLaplacian_mul_eq_zero_of_polyharmonicOnNhd hu_poly hφ hc
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact (MvPolynomial.isHomogeneous_normSq (Fin n) ℝ).totalDegree
      (MvPolynomial.normSq_ne_zero (Fin n) ℝ)
  · intro x
    dsimp [u]
    rw [EuclideanSpace.norm_sq_eq, MvPolynomial.eval_normSq]
    simp [Real.norm_eq_abs, sq_abs]
  · intro hharm
    have h0 : Δ u 0 = 0 := (hharm 0 trivial).2.self_of_nhds
    dsimp [u] at h0
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin] at h0
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  · rintro ⟨p, hp_deg, hp_eval⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
    have hval : ∀ t : ℝ, t ^ 2 = MvPolynomial.eval (fun i ↦ (t • e0) i) p := fun t ↦ by
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have ht : u (t • e0) = t ^ 2 := by
        dsimp [u]; rw [norm_smul, he0, mul_one, Real.norm_eq_abs, sq_abs]
      rw [← ht, hp_eval (t • e0)]
    have hp_decomp : p = MvPolynomial.homogeneousComponent 0 p +
        MvPolynomial.homogeneousComponent 1 p := by
      have h := (MvPolynomial.sum_homogeneousComponent p).symm
      have hsub : Finset.range (p.totalDegree + 1) ⊆ Finset.range 2 :=
        Finset.range_mono (Nat.succ_le_succ hp_deg)
      have h2 := h.trans <| Finset.sum_subset hsub fun k _ hk_not ↦
        MvPolynomial.homogeneousComponent_eq_zero k p (by simp at hk_not; omega)
      simpa [Finset.sum_range_succ] using h2
    have hlin : ∀ t : ℝ, MvPolynomial.eval (fun i ↦ (t • e0) i) p =
        MvPolynomial.eval (fun i ↦ e0 i) (MvPolynomial.homogeneousComponent 0 p) +
          t * MvPolynomial.eval (fun i ↦ e0 i)
            (MvPolynomial.homogeneousComponent 1 p) := fun t ↦ by
      have hsmul : (fun i ↦ (t • e0) i) = t • (fun i ↦ e0 i) := by ext i; simp
      conv_lhs => rw [hp_decomp]
      rw [map_add, hsmul,
        (MvPolynomial.homogeneousComponent_isHomogeneous 0 p).eval_smul,
        (MvPolynomial.homogeneousComponent_isHomogeneous 1 p).eval_smul]
      simp
    linarith [(hval 0).trans (hlin 0), (hval 1).trans (hlin 1), (hval (-1)).trans (hlin (-1))]

end InnerProductSpace

end
