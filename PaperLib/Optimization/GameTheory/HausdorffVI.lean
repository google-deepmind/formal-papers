/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Hausdorff Domain Stability for Variational Inequalities and Metric Projections

This module develops quantitative stability theory for Stampacchia variational inequalities and
Hilbert metric projections under Hausdorff perturbations of convex constraint sets in real inner
product spaces:

1. **Domain-perturbation stability of strongly monotone VIs**: for a `κ`-strongly monotone operator
   `F` on `Ω` and solutions `x₁ ∈ SOL(K₁, F)`, `x₂ ∈ SOL(K₂, F)` with `K₁, K₂ ⊆ Ω`, we establish
   the point-to-set distance estimate
   `κ * ‖x₁ - x₂‖ ^ 2 ≤ ‖F x₁‖ * Metric.infDist x₂ K₁ + ‖F x₂‖ * Metric.infDist x₁ K₂`, the
   quantitative Hausdorff bound `‖x₁ - x₂‖ ≤ Real.sqrt (2 * M * Metric.hausdorffDist K₁ K₂ / κ)`
   under `‖F x‖ ≤ M`, filter/sequential convergence of VI solutions under Hausdorff convergence on
   compact `Ω`, and uniform `ε`-`δ` Hausdorff continuity.
2. **Quantitative Hilbert metric projection perturbation and product projections**: specializing
   domain stability to `y ↦ y - z` yields the two-sided projection perturbation inequality
   `‖p₁ - p₂‖ ^ 2 ≤ ‖z - p₂‖ * Metric.infDist p₁ K₂ + ‖z - p₁‖ * Metric.infDist p₂ K₁`, the nested
   bound `‖p₁ - p₂‖ ^ 2 ≤ ‖z - p₁‖ * Metric.infDist p₂ K₁` for `K₁ ⊆ K₂`, the explicit square-root
   Hausdorff bound
   `‖p₁ - p₂‖ ≤ Metric.hausdorffDist K₁ K₂ +`
   `Real.sqrt (‖z - p₂‖ * Metric.hausdorffDist K₁ K₂)`, and coordinatewise decomposition of
   `GameTheory.hilbertProjection` on `GameTheory.piLpStrategySet`.
3. **Quadratic programming, polyhedron, hyperplane, and halfspace projections**: we prove the
   Pythagorean projection inequality, the equivalence between `p = hilbertProjection K ... z` and
   unique minimization of `y ↦ ‖z - y‖ ^ 2` on `K` (covering polyhedral quadratic programs bridged
   directly to `TauCeti.polyhedron` and `TauCeti.IsConvexPolyhedron`), and exact closed-form
   projection formulas onto affine hyperplanes `{x | inner ℝ b x = c}` and closed halfspaces
   `{x | inner ℝ b x ≤ c}`.
4. **Explicit examples and square-root sharpness**: explicit hyperplane projection on
   `EuclideanSpace ℝ (Fin 2)`, one-dimensional Hausdorff stability examples on `[0, 1 - h]`
   versus `[0, 1]` for `F = id` and `F = fun y ↦ y - 1`, and a clipped unit-disk family
   `clippedUnitDisk h` in `EuclideanSpace ℝ (Fin 2)` at exact Hausdorff distance `h` from
   `Metric.closedBall 0 1` whose projections separate by at least `(1 / 2) * Real.sqrt h`,
   demonstrating sharpness of the square-root Hausdorff scaling.

## Main definitions

- `GameTheory.clippedUnitDisk`: clipped unit closed disk
  `{x ∈ Metric.closedBall 0 1 | x 0 ≤ 1 - h}` in `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `GameTheory.mul_norm_sub_sq_le_infDist_of_isVariationalInequalitySol`,
  `GameTheory.mul_norm_sub_sq_le_hausdorffDist_of_isVariationalInequalitySol`,
  `GameTheory.norm_sub_le_sqrt_hausdorffDist_of_isVariationalInequalitySol`,
  `GameTheory.tendsto_isVariationalInequalitySol_of_tendsto_hausdorffDist`,
  `GameTheory.exists_hausdorffDist_lt_imp_norm_sub_le_of_isVariationalInequalitySol`: quantitative
  and topological domain-perturbation stability of strongly monotone variational inequalities.
- `GameTheory.norm_hilbertProjection_sub_sq_le_infDist`,
  `GameTheory.norm_hilbertProjection_sub_sq_le_infDist_of_subset`,
  `GameTheory.norm_hilbertProjection_sub_le_infDist_add_sqrt_of_subset`,
  `GameTheory.norm_hilbertProjection_sub_le_hausdorffDist_add_sqrt_of_subset`,
  `GameTheory.norm_hilbertProjection_sub_sq_le_hausdorffDist`,
  `GameTheory.isComplete_piLpStrategySet_of_isComplete`,
  `GameTheory.hilbertProjection_piLpStrategySet`,
  `GameTheory.hilbertProjection_piLpStrategySet_apply_of_isComplete`: metric projection perturbation
  bounds under point-to-set and Hausdorff distances and product projection decomposition on
  `PiLp 2 E`.
- `GameTheory.norm_sub_hilbertProjection_sq_add_le`,
  `GameTheory.eq_hilbertProjection_iff_isMinOn_norm_sq`,
  `GameTheory.innerPolyhedron_eq_tauCeti_polyhedron`,
  `GameTheory.isConvexPolyhedron_innerPolyhedron`, `GameTheory.convex_polyhedron`,
  `GameTheory.isClosed_polyhedron`, `GameTheory.isComplete_polyhedron`,
  `GameTheory.hilbertProjection_hyperplane`, `GameTheory.hilbertProjection_halfspace`: quadratic
  programming characterization, polyhedral bridges, and closed-form hyperplane and halfspace metric
  projections.
- `GameTheory.hilbertProjection_hyperplane_diag_zero`, `GameTheory.hausdorffDist_Icc_zero_sub_one`,
  `GameTheory.tendsto_isVariationalInequalitySol_Icc_id`,
  `GameTheory.hausdorffDist_clippedUnitDisk_closedBall`,
  `GameTheory.sqrt_le_norm_hilbertProjection_clippedUnitDisk_sub`,
  `GameTheory.not_exists_linear_hausdorffDist_bound_hilbertProjection`: explicit examples on
  `EuclideanSpace ℝ (Fin 2)` and `ℝ` and square-root sharpness of projection perturbation.

## References

- J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer,
  New York, 2000, `doi:10.1007/978-1-4612-1394-9`.
- D. S. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Society for Industrial and Applied Mathematics, Philadelphia, 2000,
  `doi:10.1137/1.9780898719451`.
- S. Dafermos, *Sensitivity Analysis in Variational Inequalities*, Mathematics of Operations
  Research **13** (1988), no. 3, 421–434, `doi:10.1287/moor.13.3.421`.
- A. Shapiro, *Existence and Differentiability of Metric Projections in Hilbert Spaces*, SIAM
  Journal on Optimization **4** (1994), no. 1, 130–141, `doi:10.1137/0804006`.
* Gehui Xu, Guanpu Chen, Hongsheng Qi, Yiguang Hong, *Efficient algorithm for approximating Nash
  equilibrium of distributed aggregative games*, arXiv:2108.12142 (2021) (source licensed under
  CC0 1.0).
-/

public section

open Filter Set Topology

namespace GameTheory

/-! ### Domain-Perturbation Stability of Strongly Monotone Variational Inequalities -/

section DomainStabilityVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_le_norm_mul_infDist_of_vi {K : Set E} {F : E → E} {x z : E}
    (hx : IsVariationalInequalitySol K F x) :
    inner ℝ (F x) (x - z) ≤ ‖F x‖ * Metric.infDist z K := by
  rcases eq_or_lt_of_le (norm_nonneg (F x)) with h0 | hpos
  · have hFx : F x = 0 := norm_eq_zero.mp h0.symm
    simp [hFx]
  · rw [← div_le_iff₀' hpos, Metric.le_infDist ⟨x, hx.mem⟩]
    intro y hy
    rw [div_le_iff₀' hpos]
    have hvi : inner ℝ (F x) (x - y) ≤ 0 := by
      have h := hx.inner_nonneg hy
      rw [show y - x = -(x - y) by abel, inner_neg_right] at h
      linarith
    have hsplit : x - z = (x - y) + (y - z) := by abel
    have hcs : inner ℝ (F x) (y - z) ≤ ‖F x‖ * dist z y := by
      rw [dist_eq_norm, norm_sub_rev]
      exact real_inner_le_norm (F x) (y - z)
    rw [hsplit, inner_add_right]
    linarith

/-- Quantitative point-to-set domain-perturbation estimate for strongly monotone variational
inequalities: if `F` is `κ`-strongly monotone on `Ω`, `K₁, K₂ ⊆ Ω`, and `x₁ ∈ SOL(K₁, F)`,
`x₂ ∈ SOL(K₂, F)`, then
`κ * ‖x₁ - x₂‖ ^ 2 ≤ ‖F x₁‖ * Metric.infDist x₂ K₁ + ‖F x₂‖ * Metric.infDist x₁ K₂`. -/
theorem mul_norm_sub_sq_le_infDist_of_isVariationalInequalitySol {K₁ K₂ Ω : Set E} {F : E → E}
    {κ : ℝ} {x₁ x₂ : E} (hK₁ : K₁ ⊆ Ω) (hK₂ : K₂ ⊆ Ω)
    (hstrong : IsStronglyMonotoneOperatorOn Ω κ F)
    (hx₁ : IsVariationalInequalitySol K₁ F x₁) (hx₂ : IsVariationalInequalitySol K₂ F x₂) :
    κ * ‖x₁ - x₂‖ ^ 2 ≤ ‖F x₁‖ * Metric.infDist x₂ K₁ + ‖F x₂‖ * Metric.infDist x₁ K₂ := by
  have hstr := hstrong x₁ (hK₁ hx₁.mem) x₂ (hK₂ hx₂.mem)
  have h₁ := inner_le_norm_mul_infDist_of_vi (z := x₂) hx₁
  have h₂ := inner_le_norm_mul_infDist_of_vi (z := x₁) hx₂
  have hrew : inner ℝ (F x₁ - F x₂) (x₁ - x₂) =
      inner ℝ (F x₁) (x₁ - x₂) + inner ℝ (F x₂) (x₂ - x₁) := by
    rw [inner_sub_left, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right]
    ring
  linarith

/-- Quantitative Hausdorff stability bound (quadratic form) for strongly monotone variational
inequalities: under `‖F x‖ ≤ M` on `Ω` and `Metric.hausdorffEDist K₁ K₂ ≠ ⊤`,
`κ * ‖x₁ - x₂‖ ^ 2 ≤ 2 * M * Metric.hausdorffDist K₁ K₂`. -/
theorem mul_norm_sub_sq_le_hausdorffDist_of_isVariationalInequalitySol {K₁ K₂ Ω : Set E}
    {F : E → E} {κ M : ℝ} {x₁ x₂ : E} (hK₁ : K₁ ⊆ Ω) (hK₂ : K₂ ⊆ Ω)
    (hstrong : IsStronglyMonotoneOperatorOn Ω κ F)
    (hM : ∀ x ∈ Ω, ‖F x‖ ≤ M) (hfin : Metric.hausdorffEDist K₁ K₂ ≠ ⊤)
    (hx₁ : IsVariationalInequalitySol K₁ F x₁) (hx₂ : IsVariationalInequalitySol K₂ F x₂) :
    κ * ‖x₁ - x₂‖ ^ 2 ≤ 2 * M * Metric.hausdorffDist K₁ K₂ := by
  have hinf₁ : Metric.infDist x₁ K₂ ≤ Metric.hausdorffDist K₁ K₂ :=
    Metric.infDist_le_hausdorffDist_of_mem hx₁.mem hfin
  have hinf₂ : Metric.infDist x₂ K₁ ≤ Metric.hausdorffDist K₁ K₂ := by
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hx₂.mem (by rwa [Metric.hausdorffEDist_comm])
  have hF₁ : ‖F x₁‖ ≤ M := hM x₁ (hK₁ hx₁.mem)
  have hF₂ : ‖F x₂‖ ≤ M := hM x₂ (hK₂ hx₂.mem)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (F x₁)) hF₁
  have hbase := mul_norm_sub_sq_le_infDist_of_isVariationalInequalitySol hK₁ hK₂ hstrong hx₁ hx₂
  have hm₁ : ‖F x₁‖ * Metric.infDist x₂ K₁ ≤ M * Metric.hausdorffDist K₁ K₂ :=
    mul_le_mul hF₁ hinf₂ Metric.infDist_nonneg hM0
  have hm₂ : ‖F x₂‖ * Metric.infDist x₁ K₂ ≤ M * Metric.hausdorffDist K₁ K₂ :=
    mul_le_mul hF₂ hinf₁ Metric.infDist_nonneg hM0
  linarith

/-- Quantitative square-root Hausdorff stability bound for strongly monotone variational
inequalities: for `0 < κ`, `‖F x‖ ≤ M` on `Ω`, and `Metric.hausdorffEDist K₁ K₂ ≠ ⊤`,
`‖x₁ - x₂‖ ≤ Real.sqrt (2 * M * Metric.hausdorffDist K₁ K₂ / κ)`. -/
theorem norm_sub_le_sqrt_hausdorffDist_of_isVariationalInequalitySol {K₁ K₂ Ω : Set E}
    {F : E → E} {κ M : ℝ} {x₁ x₂ : E} (hK₁ : K₁ ⊆ Ω) (hK₂ : K₂ ⊆ Ω) (hκ : 0 < κ)
    (hstrong : IsStronglyMonotoneOperatorOn Ω κ F)
    (hM : ∀ x ∈ Ω, ‖F x‖ ≤ M) (hfin : Metric.hausdorffEDist K₁ K₂ ≠ ⊤)
    (hx₁ : IsVariationalInequalitySol K₁ F x₁) (hx₂ : IsVariationalInequalitySol K₂ F x₂) :
    ‖x₁ - x₂‖ ≤ Real.sqrt (2 * M * Metric.hausdorffDist K₁ K₂ / κ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀' hκ]
  exact mul_norm_sub_sq_le_hausdorffDist_of_isVariationalInequalitySol
    hK₁ hK₂ hstrong hM hfin hx₁ hx₂

/-- Convergence of solutions of strongly monotone variational inequalities under Hausdorff
convergence of constraint subsets of a compact domain `Ω`. -/
theorem tendsto_isVariationalInequalitySol_of_tendsto_hausdorffDist {ι : Type*} {l : Filter ι}
    {Ω K₀ : Set E} {K : ι → Set E} {F : E → E} {κ : ℝ} {x : ι → E} {x₀ : E}
    (hΩ : IsCompact Ω) (hcont : ContinuousOn F Ω) (hκ : 0 < κ)
    (hstrong : IsStronglyMonotoneOperatorOn Ω κ F)
    (hK : ∀ m, K m ⊆ Ω) (hK₀ : K₀ ⊆ Ω)
    (hH : Tendsto (fun m ↦ Metric.hausdorffDist (K m) K₀) l (𝓝 0))
    (hx : ∀ m, IsVariationalInequalitySol (K m) F (x m))
    (hx₀ : IsVariationalInequalitySol K₀ F x₀) :
    Tendsto x l (𝓝 x₀) := by
  obtain ⟨M, hM⟩ := hΩ.exists_bound_of_continuousOn hcont
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun m ↦ Real.sqrt (2 * M * Metric.hausdorffDist (K m) K₀ / κ))
      (fun m ↦ norm_nonneg (x m - x₀)) (fun m ↦ ?_) ?_
  · have hfin : Metric.hausdorffEDist (K m) K₀ ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        ⟨x m, (hx m).mem⟩ ⟨x₀, hx₀.mem⟩ (hΩ.isBounded.subset (hK m)) (hΩ.isBounded.subset hK₀)
    exact norm_sub_le_sqrt_hausdorffDist_of_isVariationalInequalitySol
      (hK m) hK₀ hκ hstrong hM hfin (hx m) hx₀
  · have hrhs : Tendsto (fun m ↦ Real.sqrt (2 * M * Metric.hausdorffDist (K m) K₀ / κ)) l
        (𝓝 (Real.sqrt (2 * M * 0 / κ))) :=
      (((hH.const_mul (2 * M)).div_const κ).sqrt)
    simpa only [mul_zero, zero_div, Real.sqrt_zero] using hrhs

/-- Uniform `ε`-`δ` Hausdorff continuity of strongly monotone variational inequality solutions over
subsets of a compact domain `Ω`: for every `ε > 0`, there exists `η > 0` such that any two
solutions on subsets `K₁, K₂ ⊆ Ω` with `Metric.hausdorffDist K₁ K₂ < η` satisfy `‖x₁ - x₂‖ ≤ ε`. -/
theorem exists_hausdorffDist_lt_imp_norm_sub_le_of_isVariationalInequalitySol {Ω : Set E}
    {F : E → E} {κ : ℝ} (hΩ : IsCompact Ω) (hcont : ContinuousOn F Ω) (hκ : 0 < κ)
    (hstrong : IsStronglyMonotoneOperatorOn Ω κ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {K₁ K₂ : Set E}, K₁ ⊆ Ω → K₂ ⊆ Ω → Metric.hausdorffDist K₁ K₂ < η →
      ∀ {x₁ x₂ : E}, IsVariationalInequalitySol K₁ F x₁ → IsVariationalInequalitySol K₂ F x₂ →
        ‖x₁ - x₂‖ ≤ ε := by
  obtain ⟨M, hM⟩ := hΩ.exists_bound_of_continuousOn hcont
  let M' : ℝ := max M 1
  have h2M'_pos : 0 < 2 * M' := mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right M 1))
  have hM' : ∀ x ∈ Ω, ‖F x‖ ≤ M' := fun x hx ↦ (hM x hx).trans (le_max_left M 1)
  refine ⟨κ * ε ^ 2 / (2 * M'), div_pos (mul_pos hκ (sq_pos_of_pos hε)) h2M'_pos,
    fun {K₁ K₂} hK₁ hK₂ hH {x₁ x₂} hx₁ hx₂ ↦ ?_⟩
  have hfin : Metric.hausdorffEDist K₁ K₂ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨_, hx₁.mem⟩ ⟨_, hx₂.mem⟩ (hΩ.isBounded.subset hK₁) (hΩ.isBounded.subset hK₂)
  have hsq : κ * ‖x₁ - x₂‖ ^ 2 ≤ 2 * M' * Metric.hausdorffDist K₁ K₂ :=
    mul_norm_sub_sq_le_hausdorffDist_of_isVariationalInequalitySol hK₁ hK₂ hstrong hM' hfin hx₁ hx₂
  have hlt : 2 * M' * Metric.hausdorffDist K₁ K₂ < κ * ε ^ 2 := by
    calc 2 * M' * Metric.hausdorffDist K₁ K₂
        < 2 * M' * (κ * ε ^ 2 / (2 * M')) := mul_lt_mul_of_pos_left hH h2M'_pos
      _ = κ * ε ^ 2 := mul_div_cancel₀ _ h2M'_pos.ne'
  have hnorm_sq : ‖x₁ - x₂‖ ^ 2 ≤ ε ^ 2 := by nlinarith
  nlinarith [norm_nonneg (x₁ - x₂)]

end DomainStabilityVI

/-! ### Quantitative Hilbert Projection Perturbation and Product Projections -/

section ProjectionPerturbationAndProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-sided point-to-set perturbation estimate for `GameTheory.hilbertProjection` onto nonempty
complete convex sets `K₁` and `K₂`. -/
theorem norm_hilbertProjection_sub_sq_le_infDist {K₁ K₂ : Set E}
    (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁)
    (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂) (z : E) :
    ‖hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ ^ 2 ≤
      ‖z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ *
          Metric.infDist (hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z) K₂ +
        ‖z - hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z‖ *
          Metric.infDist (hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z) K₁ := by
  have hvi₁ : IsVariationalInequalitySol K₁ (fun y ↦ y - z)
      (hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z) :=
    (isUniqueParametricVISol_sub_id_hilbertProjection hne₁ hcomp₁ hconv₁).isParametricVISol z
  have hvi₂ : IsVariationalInequalitySol K₂ (fun y ↦ y - z)
      (hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z) :=
    (isUniqueParametricVISol_sub_id_hilbertProjection hne₂ hcomp₂ hconv₂).isParametricVISol z
  have hstr : IsStronglyMonotoneOperatorOn Set.univ 1 (fun y : E ↦ y - z) := fun u _ v _ ↦ by
    rw [show (u - z) - (v - z) = u - v by abel, real_inner_self_eq_norm_sq, one_mul]
  have h := mul_norm_sub_sq_le_infDist_of_isVariationalInequalitySol
    (subset_univ K₁) (subset_univ K₂) hstr hvi₁ hvi₂
  rw [one_mul, norm_sub_rev (hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z) z,
    norm_sub_rev (hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z) z] at h
  linarith

/-- Nested point-to-set perturbation estimate for `GameTheory.hilbertProjection`: when `K₁ ⊆ K₂`,
`‖p₁ - p₂‖ ^ 2 ≤ ‖z - p₁‖ * Metric.infDist p₂ K₁`. -/
theorem norm_hilbertProjection_sub_sq_le_infDist_of_subset {K₁ K₂ : Set E} (hsub : K₁ ⊆ K₂)
    (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁)
    (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂) (z : E) :
    ‖hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ ^ 2 ≤
      ‖z - hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z‖ *
        Metric.infDist (hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z) K₁ := by
  have h := norm_hilbertProjection_sub_sq_le_infDist hne₁ hcomp₁ hconv₁ hne₂ hcomp₂ hconv₂ z
  have h0 : Metric.infDist (hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z) K₂ = 0 :=
    Metric.infDist_zero_of_mem (hsub (hilbertProjection_mem K₁ hne₁ hcomp₁ hconv₁ z))
  rwa [h0, mul_zero, zero_add] at h

/-- Explicit square-root point-to-set projection perturbation bound when `K₁ ⊆ K₂`, expressed in
terms of the outer residual `‖z - p₂‖`:
`‖p₁ - p₂‖ ≤ Metric.infDist p₂ K₁ + Real.sqrt (‖z - p₂‖ * Metric.infDist p₂ K₁)`. -/
theorem norm_hilbertProjection_sub_le_infDist_add_sqrt_of_subset {K₁ K₂ : Set E} (hsub : K₁ ⊆ K₂)
    (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁)
    (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂) (z : E) :
    ‖hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ ≤
      Metric.infDist (hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z) K₁ +
        Real.sqrt (‖z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ *
          Metric.infDist (hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z) K₁) := by
  set p₁ := hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z
  set p₂ := hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z
  set d := Metric.infDist p₂ K₁
  set t := ‖p₁ - p₂‖
  set a := ‖z - p₂‖
  set s := Real.sqrt (a * d)
  have hd : 0 ≤ d := Metric.infDist_nonneg
  have ha : 0 ≤ a := norm_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = a * d := Real.sq_sqrt (mul_nonneg ha hd)
  have htri : ‖z - p₁‖ ≤ a + t := by
    have heq : z - p₁ = (z - p₂) + (p₂ - p₁) := by abel
    rw [heq]
    calc ‖(z - p₂) + (p₂ - p₁)‖ ≤ ‖z - p₂‖ + ‖p₂ - p₁‖ := norm_add_le _ _
      _ = a + t := by rw [norm_sub_rev p₂ p₁]
  have hsq : t ^ 2 ≤ (a + t) * d :=
    (norm_hilbertProjection_sub_sq_le_infDist_of_subset hsub hne₁ hcomp₁ hconv₁ hne₂ hcomp₂ hconv₂
      z).trans (mul_le_mul_of_nonneg_right htri hd)
  nlinarith [hs, hs_sq, hsq]

/-- Quantitative Hausdorff perturbation bound for `GameTheory.hilbertProjection` when `K₁ ⊆ K₂` and
`Metric.hausdorffEDist K₁ K₂ ≠ ⊤`:
`‖p₁ - p₂‖ ≤ Metric.hausdorffDist K₁ K₂ + Real.sqrt (‖z - p₂‖ * Metric.hausdorffDist K₁ K₂)`. -/
theorem norm_hilbertProjection_sub_le_hausdorffDist_add_sqrt_of_subset {K₁ K₂ : Set E}
    (hsub : K₁ ⊆ K₂) (hfin : Metric.hausdorffEDist K₁ K₂ ≠ ⊤)
    (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁)
    (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂) (z : E) :
    ‖hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ ≤
      Metric.hausdorffDist K₁ K₂ +
        Real.sqrt (‖z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ *
          Metric.hausdorffDist K₁ K₂) := by
  have hd_le : Metric.infDist (hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z) K₁ ≤
      Metric.hausdorffDist K₁ K₂ := by
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem
      (hilbertProjection_mem K₂ hne₂ hcomp₂ hconv₂ z) (by rwa [Metric.hausdorffEDist_comm])
  have hbase := norm_hilbertProjection_sub_le_infDist_add_sqrt_of_subset
    hsub hne₁ hcomp₁ hconv₁ hne₂ hcomp₂ hconv₂ z
  have hsqrt : Real.sqrt (‖z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ *
        Metric.infDist (hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z) K₁) ≤
      Real.sqrt (‖z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ * Metric.hausdorffDist K₁ K₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd_le (norm_nonneg _))
  linarith

/-- Symmetric quadratic Hausdorff perturbation bound for `GameTheory.hilbertProjection` onto
arbitrary nonempty complete convex sets `K₁, K₂` with `Metric.hausdorffEDist K₁ K₂ ≠ ⊤`. -/
theorem norm_hilbertProjection_sub_sq_le_hausdorffDist {K₁ K₂ : Set E}
    (hfin : Metric.hausdorffEDist K₁ K₂ ≠ ⊤)
    (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁)
    (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂) (z : E) :
    ‖hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ ^ 2 ≤
      (‖z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z‖ +
          ‖z - hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z‖) *
        Metric.hausdorffDist K₁ K₂ := by
  have h₁ : Metric.infDist (hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z) K₂ ≤
      Metric.hausdorffDist K₁ K₂ :=
    Metric.infDist_le_hausdorffDist_of_mem (hilbertProjection_mem K₁ hne₁ hcomp₁ hconv₁ z) hfin
  have h₂ : Metric.infDist (hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z) K₁ ≤
      Metric.hausdorffDist K₁ K₂ := by
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem
      (hilbertProjection_mem K₂ hne₂ hcomp₂ hconv₂ z) (by rwa [Metric.hausdorffEDist_comm])
  have hbase := norm_hilbertProjection_sub_sq_le_infDist hne₁ hcomp₁ hconv₁ hne₂ hcomp₂ hconv₂ z
  have hm₁ := mul_le_mul_of_nonneg_left h₁
    (norm_nonneg (z - hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z))
  have hm₂ := mul_le_mul_of_nonneg_left h₂
    (norm_nonneg (z - hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z))
  linarith

section ProductProjection

variable {ι : Type*} {F : ι → Type*}

/-- Completeness of `GameTheory.piLpStrategySet S` when each factor `S i` is complete (without
requiring completeness of the ambient spaces `F i`). -/
theorem isComplete_piLpStrategySet_of_isComplete [∀ i, UniformSpace (F i)] {S : ∀ i, Set (F i)}
    (hcomp : ∀ i, IsComplete (S i)) : IsComplete (piLpStrategySet S) := by
  intro f hf hS
  have hf_of : Cauchy (f.map (WithLp.ofLp (p := 2))) :=
    hf.map (PiLp.uniformContinuous_ofLp 2 F)
  have hcoord : ∀ i, ∃ y ∈ S i, f.map (fun x : PiLp 2 F ↦ x i) ≤ 𝓝 y := fun i ↦ by
    have hci : Cauchy (f.map (fun x : PiLp 2 F ↦ x i)) :=
      hf_of.map (Pi.uniformContinuous_proj F i)
    have hSi : f.map (fun x : PiLp 2 F ↦ x i) ≤ 𝓟 (S i) := by
      rw [Filter.le_principal_iff] at hS ⊢
      exact Filter.mem_map.mpr (Filter.mem_of_superset hS fun x (hx : x ∈ piLpStrategySet S) ↦ hx i)
    exact hcomp i _ hci hSi
  choose y hyS hy_lim using hcoord
  refine ⟨WithLp.toLp 2 y, hyS, ?_⟩
  have hpi : f.map (WithLp.ofLp (p := 2)) ≤ 𝓝 y := by
    rw [nhds_pi, Filter.le_pi]
    exact hy_lim
  have hto := (PiLp.continuous_toLp 2 F).continuousAt (x := y)
  have hcomp_lim : (f.map (WithLp.ofLp (p := 2))).map (WithLp.toLp 2) ≤ 𝓝 (WithLp.toLp 2 y) :=
    (Filter.map_mono hpi).trans hto
  simpa only [Filter.map_map, Function.comp_def, WithLp.toLp_ofLp, Filter.map_id'] using hcomp_lim

/-- Full product decomposition of `GameTheory.hilbertProjection` onto `GameTheory.piLpStrategySet S`
over a finite index type `ι`. -/
theorem hilbertProjection_piLpStrategySet [Fintype ι] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℝ (F i)] {S : ∀ i, Set (F i)}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i)) (hconv : ∀ i, Convex ℝ (S i))
    (z : PiLp 2 F) :
    hilbertProjection (piLpStrategySet S) (nonempty_piLpStrategySet hne)
        (isComplete_piLpStrategySet_of_isComplete hcomp) (convex_piLpStrategySet hconv) z =
      WithLp.toLp 2 (fun i ↦ hilbertProjection (S i) (hne i) (hcomp i) (hconv i) (z i)) := by
  symm
  rw [eq_hilbertProjection_iff]
  refine ⟨fun i ↦ hilbertProjection_mem (S i) (hne i) (hcomp i) (hconv i) (z i), fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  exact Finset.sum_nonpos fun i _ ↦
    inner_hilbertProjection_le_zero (hne i) (hcomp i) (hconv i) (z i) (hy i)

/-- Coordinatewise formula for `GameTheory.hilbertProjection` onto `GameTheory.piLpStrategySet S`:
`(hilbertProjection (piLpStrategySet S) ... z) i = hilbertProjection (S i) ... (z i)`. -/
theorem hilbertProjection_piLpStrategySet_apply_of_isComplete [Fintype ι]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)] {S : ∀ i, Set (F i)}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i)) (hconv : ∀ i, Convex ℝ (S i))
    (z : PiLp 2 F) (i : ι) :
    hilbertProjection (piLpStrategySet S) (nonempty_piLpStrategySet hne)
        (isComplete_piLpStrategySet_of_isComplete hcomp) (convex_piLpStrategySet hconv) z i =
      hilbertProjection (S i) (hne i) (hcomp i) (hconv i) (z i) :=
  congrArg (fun v : PiLp 2 F ↦ v i) (hilbertProjection_piLpStrategySet hne hcomp hconv z)

end ProductProjection

end ProjectionPerturbationAndProduct

/-! ### Quadratic Programming, Polyhedron, Hyperplane, and Halfspace Projections -/

section QuadraticProgrammingAndHyperplane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pythagorean inequality for `GameTheory.hilbertProjection` onto a nonempty complete convex set
`K`: `‖z - p‖ ^ 2 + ‖y - p‖ ^ 2 ≤ ‖z - y‖ ^ 2` for every `y ∈ K`. -/
theorem norm_sub_hilbertProjection_sq_add_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) {y : E} (hy : y ∈ K) :
    ‖z - hilbertProjection K hne hcomp hconv z‖ ^ 2 +
        ‖y - hilbertProjection K hne hcomp hconv z‖ ^ 2 ≤
      ‖z - y‖ ^ 2 := by
  set p := hilbertProjection K hne hcomp hconv z
  have hle : inner ℝ (z - p) (y - p) ≤ 0 := inner_hilbertProjection_le_zero hne hcomp hconv z hy
  have hsplit : z - y = (z - p) - (y - p) := by abel
  have hexp : ‖(z - p) - (y - p)‖ ^ 2 =
      ‖z - p‖ ^ 2 - 2 * inner ℝ (z - p) (y - p) + ‖y - p‖ ^ 2 := norm_sub_sq_real (z - p) (y - p)
  rw [← hsplit] at hexp
  linarith

/-- Quadratic programming characterization of `GameTheory.hilbertProjection`: for any nonempty
complete convex set `K`, `p = hilbertProjection K hne hcomp hconv z` if and only if `p ∈ K` and `p`
minimizes `y ↦ ‖z - y‖ ^ 2` on `K`. -/
theorem eq_hilbertProjection_iff_isMinOn_norm_sq {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {z p : E} :
    p = hilbertProjection K hne hcomp hconv z ↔ p ∈ K ∧ IsMinOn (fun y ↦ ‖z - y‖ ^ 2) K p := by
  refine ⟨?_, fun ⟨hp, hmin⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨hilbertProjection_mem K hne hcomp hconv z, fun y hy ↦ ?_⟩
    have hpyth := norm_sub_hilbertProjection_sq_add_le hne hcomp hconv z hy
    have hsq : 0 ≤ ‖y - hilbertProjection K hne hcomp hconv z‖ ^ 2 := sq_nonneg _
    change ‖z - hilbertProjection K hne hcomp hconv z‖ ^ 2 ≤ ‖z - y‖ ^ 2
    linarith
  · set q := hilbertProjection K hne hcomp hconv z
    have hle : ‖z - p‖ ^ 2 ≤ ‖z - q‖ ^ 2 := hmin (hilbertProjection_mem K hne hcomp hconv z)
    have hpyth : ‖z - q‖ ^ 2 + ‖p - q‖ ^ 2 ≤ ‖z - p‖ ^ 2 :=
      norm_sub_hilbertProjection_sq_add_le hne hcomp hconv z hp
    have h0 : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Any halfspace intersection `{y : E | ∀ j, inner ℝ (B j) y ≤ b j}` coincides with the
canonical dual polyhedron `TauCeti.polyhedron (fun j ↦ -(innerSL ℝ (B j) : E →ₗ[ℝ] ℝ)) (-b)`. -/
theorem innerPolyhedron_eq_tauCeti_polyhedron {ι : Type*} (B : ι → E) (b : ι → ℝ) :
    {y : E | ∀ j, inner ℝ (B j) y ≤ b j} =
      TauCeti.polyhedron (fun j ↦ -(innerSL ℝ (B j) : E →ₗ[ℝ] ℝ)) (-b) := by
  ext y
  simp [TauCeti.mem_polyhedron]

/-- Any finite halfspace intersection `{y : E | ∀ j, inner ℝ (B j) y ≤ b j}` is a canonical
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_innerPolyhedron {ι : Type*} [Finite ι] (B : ι → E) (b : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {y : E | ∀ j, inner ℝ (B j) y ≤ b j} := by
  let g : ι → (E →ᴬ[ℝ] ℝ) := fun j ↦
    { toFun := fun y ↦ inner ℝ (B j) y - b j
      linear := (innerSL ℝ (B j) : E →ₗ[ℝ] ℝ)
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, inner_add_right, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
        ring
      cont := (continuous_const.inner continuous_id).sub continuous_const }
  have heq : {y : E | ∀ j, inner ℝ (B j) y ≤ b j} = {y : E | ∀ j, g j y ≤ 0} := by
    ext y
    simp [g]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Any intersection of closed halfspaces `{y : E | ∀ j, inner ℝ (B j) y ≤ b j}` (over an
arbitrary index type `ι`, not necessarily finite) is convex over `ℝ`. -/
theorem convex_polyhedron {ι : Type*} (B : ι → E) (b : ι → ℝ) :
    Convex ℝ {y : E | ∀ j, inner ℝ (B j) y ≤ b j} := by
  rw [innerPolyhedron_eq_tauCeti_polyhedron]
  exact TauCeti.convex_polyhedron

/-- Any intersection of closed halfspaces `{y : E | ∀ j, inner ℝ (B j) y ≤ b j}` (over an
arbitrary index type `ι`, not necessarily finite) is closed. -/
theorem isClosed_polyhedron {ι : Type*} (B : ι → E) (b : ι → ℝ) :
    IsClosed {y : E | ∀ j, inner ℝ (B j) y ≤ b j} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- In a complete real inner product space, any intersection of closed halfspaces
`{y : E | ∀ j, inner ℝ (B j) y ≤ b j}` (over an arbitrary index type `ι`, not necessarily
finite) is complete. -/
theorem isComplete_polyhedron [CompleteSpace E] {ι : Type*} (B : ι → E) (b : ι → ℝ) :
    IsComplete {y : E | ∀ j, inner ℝ (B j) y ≤ b j} :=
  (isClosed_polyhedron B b).isComplete

/-- For any nonzero normal `b : E` and offset `c : ℝ`, the hyperplane `{x | inner ℝ b x = c}` is
nonempty. -/
theorem nonempty_hyperplane {b : E} (hb : b ≠ 0) (c : ℝ) :
    {x : E | inner ℝ b x = c}.Nonempty := by
  refine ⟨(c / ‖b‖ ^ 2) • b, ?_⟩
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  simp only [Set.mem_ofPred_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ c hb2]

/-- Every hyperplane `{x : E | inner ℝ b x = c}` is closed. -/
theorem isClosed_hyperplane (b : E) (c : ℝ) : IsClosed {x : E | inner ℝ b x = c} :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- In a complete real inner product space, every hyperplane `{x : E | inner ℝ b x = c}` is
complete. -/
theorem isComplete_hyperplane [CompleteSpace E] (b : E) (c : ℝ) :
    IsComplete {x : E | inner ℝ b x = c} :=
  (isClosed_hyperplane b c).isComplete

/-- Every hyperplane `{x : E | inner ℝ b x = c}` is convex over `ℝ`. -/
theorem convex_hyperplane (b : E) (c : ℝ) : Convex ℝ {x : E | inner ℝ b x = c} := by
  intro x hx y hy u v _ _ huv
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy, ← add_mul, huv,
    one_mul]

/-- Closed-form Hilbert metric projection onto an affine hyperplane `{x : E | inner ℝ b x = c}`
for nonzero `b : E` in a complete real inner product space:
`hilbertProjection H ... x₀ = x₀ + ((c - inner ℝ b x₀) / ‖b‖ ^ 2) • b`. -/
theorem hilbertProjection_hyperplane [CompleteSpace E] {b : E} (hb : b ≠ 0) (c : ℝ) (x₀ : E) :
    hilbertProjection {x : E | inner ℝ b x = c} (nonempty_hyperplane hb c)
        (isComplete_hyperplane b c) (convex_hyperplane b c) x₀ =
      x₀ + ((c - inner ℝ b x₀) / ‖b‖ ^ 2) • b := by
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  symm
  rw [eq_hilbertProjection_iff]
  have hmem : inner ℝ b (x₀ + ((c - inner ℝ b x₀) / ‖b‖ ^ 2) • b) = c := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hb2]
    ring
  refine ⟨hmem, fun y hy ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hy
  have hsub : x₀ - (x₀ + ((c - inner ℝ b x₀) / ‖b‖ ^ 2) • b) =
      -(((c - inner ℝ b x₀) / ‖b‖ ^ 2) • b) := by abel
  rw [hsub, inner_neg_left, real_inner_smul_left, inner_sub_right, hy, hmem, sub_self, mul_zero,
    neg_zero]

/-- For any nonzero normal `b : E` and offset `c : ℝ`, the closed halfspace
`{x : E | inner ℝ b x ≤ c}` is nonempty. -/
theorem nonempty_halfspace {b : E} (hb : b ≠ 0) (c : ℝ) :
    {x : E | inner ℝ b x ≤ c}.Nonempty :=
  let ⟨x, hx⟩ := nonempty_hyperplane hb c
  ⟨x, le_of_eq hx⟩

/-- Every closed halfspace `{x : E | inner ℝ b x ≤ c}` is closed. -/
theorem isClosed_halfspace (b : E) (c : ℝ) : IsClosed {x : E | inner ℝ b x ≤ c} :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- In a complete real inner product space, every closed halfspace `{x : E | inner ℝ b x ≤ c}` is
complete. -/
theorem isComplete_halfspace [CompleteSpace E] (b : E) (c : ℝ) :
    IsComplete {x : E | inner ℝ b x ≤ c} :=
  (isClosed_halfspace b c).isComplete

/-- Every closed halfspace `{x : E | inner ℝ b x ≤ c}` is convex over `ℝ`. -/
theorem convex_halfspace (b : E) (c : ℝ) : Convex ℝ {x : E | inner ℝ b x ≤ c} := by
  intro x hx y hy u v hu hv huv
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hx' := mul_le_mul_of_nonneg_left hx hu
  have hy' := mul_le_mul_of_nonneg_left hy hv
  have hsum : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith

/-- Closed-form Hilbert metric projection onto a closed halfspace `{x : E | inner ℝ b x ≤ c}` for
nonzero `b : E` in a complete real inner product space:
`hilbertProjection H≤ ... x₀ = x₀ - (max 0 (inner ℝ b x₀ - c) / ‖b‖ ^ 2) • b`. -/
theorem hilbertProjection_halfspace [CompleteSpace E] {b : E} (hb : b ≠ 0) (c : ℝ) (x₀ : E) :
    hilbertProjection {x : E | inner ℝ b x ≤ c} (nonempty_halfspace hb c)
        (isComplete_halfspace b c) (convex_halfspace b c) x₀ =
      x₀ - (max 0 (inner ℝ b x₀ - c) / ‖b‖ ^ 2) • b := by
  by_cases hle : inner ℝ b x₀ ≤ c
  · have hmax : max 0 (inner ℝ b x₀ - c) = 0 := max_eq_left (sub_nonpos.mpr hle)
    rw [hmax, zero_div, zero_smul, sub_zero]
    exact hilbertProjection_eq_self (nonempty_halfspace hb c) (isComplete_halfspace b c)
      (convex_halfspace b c) hle
  · push Not at hle
    have hb2_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
    have hmax : max 0 (inner ℝ b x₀ - c) = inner ℝ b x₀ - c :=
      max_eq_right (sub_pos.mpr hle).le
    rw [hmax]
    symm
    rw [eq_hilbertProjection_iff]
    have hmem : inner ℝ b (x₀ - ((inner ℝ b x₀ - c) / ‖b‖ ^ 2) • b) = c := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hb2_pos.ne']
      ring
    refine ⟨le_of_eq hmem, fun y hy ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at hy
    have hsub : x₀ - (x₀ - ((inner ℝ b x₀ - c) / ‖b‖ ^ 2) • b) =
        ((inner ℝ b x₀ - c) / ‖b‖ ^ 2) • b := by abel
    rw [hsub, real_inner_smul_left, inner_sub_right, hmem]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_pos.mpr hle).le hb2_pos.le) (sub_nonpos.mpr hy)

end QuadraticProgrammingAndHyperplane

/-! ### Explicit Examples and Square-Root Sharpness -/

section HausdorffVIExamples

/-- Explicit hyperplane projection on `EuclideanSpace ℝ (Fin 2)`: the Hilbert projection of `0`
onto `{x | inner ℝ (1, 1) x = 1}` equals `(1 / 2, 1 / 2)`. -/
theorem hilbertProjection_hyperplane_diag_zero :
    hilbertProjection
        {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (WithLp.toLp 2 ![1, 1]) x = 1}
        (nonempty_hyperplane
          (by
            intro h
            have h0 : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) 0 =
                (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
            norm_num at h0) 1)
        (isComplete_hyperplane (WithLp.toLp 2 ![1, 1]) 1)
        (convex_hyperplane (WithLp.toLp 2 ![1, 1]) 1) 0 =
      WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  have hne : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
    norm_num at h0
  rw [hilbertProjection_hyperplane hne 1 0]
  have hnorm : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  rw [inner_zero_right, sub_zero, zero_add, hnorm]
  ext i
  fin_cases i <;> norm_num

/-- Exact Hausdorff distance between `[0, 1 - h]` and `[0, 1]` for `0 ≤ h ≤ 1`. -/
theorem hausdorffDist_Icc_zero_sub_one {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Metric.hausdorffDist (Set.Icc (0 : ℝ) (1 - h)) (Set.Icc 0 1) = h := by
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_mem_dist h0
      (fun x hx ↦ ⟨x, ⟨hx.1, by linarith [hx.2]⟩, by simp [h0]⟩) fun y hy ↦ ?_
    by_cases hyle : y ≤ 1 - h
    · exact ⟨y, ⟨hy.1, hyle⟩, by simp [h0]⟩
    · refine ⟨1 - h, ⟨by linarith, le_rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [hy.2]
  · have hne₁ : (Set.Icc (0 : ℝ) (1 - h)).Nonempty := ⟨0, le_rfl, by linarith⟩
    have hne₂ : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    have hfin : Metric.hausdorffEDist (Set.Icc (0 : ℝ) 1) (Set.Icc 0 (1 - h)) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₂ hne₁
        (Metric.isBounded_Icc 0 1) (Metric.isBounded_Icc 0 (1 - h))
    have hinf : h ≤ Metric.infDist (1 : ℝ) (Set.Icc 0 (1 - h)) := by
      rw [Metric.le_infDist hne₁]
      intro x hx
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.2])]
      linarith [hx.2]
    rw [Metric.hausdorffDist_comm]
    exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem ⟨zero_le_one, le_rfl⟩ hfin)

/-- For any `0 ≤ a`, `0` is the unique solution of `VI([0, a], id)` on `ℝ`. -/
theorem isVariationalInequalitySol_Icc_id_iff {a x : ℝ} (ha : 0 ≤ a) :
    IsVariationalInequalitySol (Set.Icc (0 : ℝ) a) id x ↔ x = 0 := by
  refine ⟨fun ⟨hx, hvi⟩ ↦ ?_, ?_⟩
  · have h0 := hvi 0 ⟨le_rfl, ha⟩
    simp only [id_eq, zero_sub, RCLike.inner_apply, conj_trivial] at h0
    nlinarith [hx.1]
  · rintro rfl
    exact ⟨⟨le_rfl, ha⟩, fun _ _ ↦ by simp⟩

/-- Sequential Hausdorff VI stability on `[0, 1 - 1 / (m + 1)]` versus `[0, 1]` with `F = id`:
any sequence of solutions `x m ∈ SOL([0, 1 - 1 / (m + 1)], id)` converges to the solution
`0 ∈ SOL([0, 1], id)`. -/
theorem tendsto_isVariationalInequalitySol_Icc_id {x : ℕ → ℝ}
    (hx : ∀ m : ℕ,
      IsVariationalInequalitySol (Set.Icc (0 : ℝ) (1 - 1 / ((m : ℝ) + 1))) id (x m)) :
    Tendsto x atTop (𝓝 0) := by
  have hstrong : IsStronglyMonotoneOperatorOn (Set.Icc (0 : ℝ) 1) 1 id := fun u _ v _ ↦ by
    simp only [id_eq, real_inner_self_eq_norm_sq, one_mul, le_rfl]
  have hK : ∀ m : ℕ, Set.Icc (0 : ℝ) (1 - 1 / ((m : ℝ) + 1)) ⊆ Set.Icc 0 1 := fun m y hy ↦
    ⟨hy.1, by linarith [hy.2, Nat.one_div_pos_of_nat (α := ℝ) (n := m)]⟩
  have hH : Tendsto (fun m : ℕ ↦
      Metric.hausdorffDist (Set.Icc (0 : ℝ) (1 - 1 / ((m : ℝ) + 1))) (Set.Icc 0 1))
      atTop (𝓝 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ ?_
    have h0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    have h1 : 1 / ((m : ℝ) + 1) ≤ (1 : ℝ) :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    exact (hausdorffDist_Icc_zero_sub_one h0 h1).symm
  exact tendsto_isVariationalInequalitySol_of_tendsto_hausdorffDist
    isCompact_Icc continuousOn_id one_pos hstrong hK subset_rfl hH hx
    ((isVariationalInequalitySol_Icc_id_iff zero_le_one).mpr rfl)

/-- Moving-solution VI example on `[0, 1 - h]` with `F(y) = y - 1` (`0 ≤ h ≤ 1`): the unique
solution is `1 - h`, separating by `h = Metric.hausdorffDist [0, 1 - h] [0, 1]` from the
solution `1` on `[0, 1]`. -/
theorem isVariationalInequalitySol_Icc_sub_one_iff {h x : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    IsVariationalInequalitySol (Set.Icc (0 : ℝ) (1 - h)) (fun y ↦ y - 1) x ↔ x = 1 - h := by
  refine ⟨fun ⟨hx, hvi⟩ ↦ ?_, ?_⟩
  · have htop := hvi (1 - h) ⟨by linarith, le_rfl⟩
    simp only [RCLike.inner_apply, conj_trivial] at htop
    nlinarith [hx.2]
  · rintro rfl
    refine ⟨⟨by linarith, le_rfl⟩, fun y hy ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [hy.2]

/-- The clipped unit disk `{x ∈ Metric.closedBall 0 1 | x 0 ≤ 1 - h}` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def clippedUnitDisk (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | x 0 ≤ 1 - h}

/-- Definitional equality for `GameTheory.clippedUnitDisk`. -/
theorem clippedUnitDisk_def (h : ℝ) :
    clippedUnitDisk h =
      {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | x 0 ≤ 1 - h} :=
  rfl

/-- Membership characterization for `GameTheory.clippedUnitDisk`. -/
@[simp, grind =]
theorem mem_clippedUnitDisk_iff {h : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ clippedUnitDisk h ↔ ‖x‖ ≤ 1 ∧ x 0 ≤ 1 - h := by
  simp only [clippedUnitDisk, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]

/-- `clippedUnitDisk h` is a subset of the unit closed ball. -/
theorem clippedUnitDisk_subset_closedBall (h : ℝ) :
    clippedUnitDisk h ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  fun _ hx ↦ hx.1

/-- For `h ≤ 1`, `clippedUnitDisk h` contains `0` and is therefore nonempty. -/
theorem nonempty_clippedUnitDisk {h : ℝ} (h1 : h ≤ 1) : (clippedUnitDisk h).Nonempty :=
  ⟨0, mem_clippedUnitDisk_iff.mpr ⟨by simp, by simp [sub_nonneg.mpr h1]⟩⟩

/-- `clippedUnitDisk h` is complete in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isComplete_clippedUnitDisk (h : ℝ) : IsComplete (clippedUnitDisk h) := by
  have hclosed : IsClosed (clippedUnitDisk h) :=
    Metric.isClosed_closedBall.inter <|
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const
  exact hclosed.isComplete

/-- `clippedUnitDisk h` is convex over `ℝ`. -/
theorem convex_clippedUnitDisk (h : ℝ) : Convex ℝ (clippedUnitDisk h) := by
  have hhalf : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 1 - h} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have hx' := mul_le_mul_of_nonneg_left hx hu
    have hy' := mul_le_mul_of_nonneg_left hy hv
    have hsum : u * (1 - h) + v * (1 - h) = 1 - h := by rw [← add_mul, huv, one_mul]
    linarith
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter hhalf

/-- Exact Hausdorff distance between `clippedUnitDisk h` and `Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)` for `0 ≤ h ≤ 1`. -/
theorem hausdorffDist_clippedUnitDisk_closedBall {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Metric.hausdorffDist (clippedUnitDisk h) (Metric.closedBall 0 1) = h := by
  refine le_antisymm ?_ ?_
  -- Step 1: upper bound `hausdorffDist ≤ h` by clamping `y 0` to `1 - h`.
  · refine Metric.hausdorffDist_le_of_mem_dist h0
      (fun x hx ↦ ⟨x, hx.1, by simp [h0]⟩) fun y hy ↦ ?_
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    by_cases hyle : y 0 ≤ 1 - h
    · exact ⟨y, mem_clippedUnitDisk_iff.mpr ⟨hy_norm, hyle⟩, by simp [h0]⟩
    · push Not at hyle
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - h, y 1]
      have hx_norm_sq : ‖x‖ ^ 2 ≤ 1 := by
        have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hy_sq ⊢
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [hyle]
      have hx_norm : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
      have hx_mem : x ∈ clippedUnitDisk h := mem_clippedUnitDisk_iff.mpr ⟨hx_norm, by simp [x]⟩
      have hy0_le : y 0 ≤ 1 := by
        have hle : |y 0| ≤ ‖y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) y 0
        exact (le_abs_self (y 0)).trans (hle.trans hy_norm)
      refine ⟨x, hx_mem, ?_⟩
      have hdist_sq : dist y x ^ 2 = (y 0 - (1 - h)) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [x]
      have hdist_eq : dist y x = y 0 - (1 - h) := by
        nlinarith [dist_nonneg (x := y) (y := x)]
      linarith
  -- Step 2: lower bound `h ≤ hausdorffDist` using `(1, 0) ∈ closedBall 0 1`.
  · have hne₁ := nonempty_clippedUnitDisk h1
    have hne₂ : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hfin : Metric.hausdorffEDist (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (clippedUnitDisk h) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₂ hne₁
        Metric.isBounded_closedBall (Metric.isBounded_closedBall.subset
          (clippedUnitDisk_subset_closedBall h))
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [e₀, Metric.mem_closedBall, dist_zero_right]
    have hinf : h ≤ Metric.infDist e₀ (clippedUnitDisk h) := by
      rw [Metric.le_infDist hne₁]
      intro x hx
      have hx0 : x 0 ≤ 1 - h := (mem_clippedUnitDisk_iff.mp hx).2
      have hcoord : |(e₀ - x) 0| ≤ ‖e₀ - x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (e₀ - x) 0
      have he0 : (e₀ - x) 0 = 1 - x 0 := by simp [e₀]
      rw [dist_eq_norm]
      have h1x : h ≤ 1 - x 0 := by linarith
      exact h1x.trans ((le_abs_self _).trans (by rwa [← he0]))
    rw [Metric.hausdorffDist_comm]
    exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem he₀ hfin)

/-- Exact Hilbert metric projection of `z = (2, √(h (2 - h)))` onto `clippedUnitDisk h` for
`0 ≤ h ≤ 1`, attaining the chord corner `(1 - h, √(h (2 - h)))`. -/
theorem hilbertProjection_clippedUnitDisk_eq {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    hilbertProjection (clippedUnitDisk h) (nonempty_clippedUnitDisk h1)
        (isComplete_clippedUnitDisk h) (convex_clippedUnitDisk h)
        (WithLp.toLp 2 ![2, Real.sqrt (h * (2 - h))]) =
      WithLp.toLp 2 ![1 - h, Real.sqrt (h * (2 - h))] := by
  set s := Real.sqrt (h * (2 - h))
  have hs_sq : s ^ 2 = h * (2 - h) := Real.sq_sqrt (mul_nonneg h0 (by linarith))
  symm
  rw [eq_hilbertProjection_iff]
  have hp_norm_sq : ‖(WithLp.toLp 2 ![1 - h, s] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hs_sq]
  have hp_norm : ‖(WithLp.toLp 2 ![1 - h, s] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1 - h, s] : EuclideanSpace ℝ (Fin 2))]
  refine ⟨mem_clippedUnitDisk_iff.mpr ⟨hp_norm, by simp⟩, fun y hy ↦ ?_⟩
  have hy0 : y 0 ≤ 1 - h := (mem_clippedUnitDisk_iff.mp hy).2
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  nlinarith [h0, hy0]

/-- Exact Hilbert metric projection onto `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` for
any point `z` with `1 ≤ ‖z‖`: `hilbertProjection (closedBall 0 1) ... z = ‖z‖⁻¹ • z`. -/
theorem hilbertProjection_unitDisk_eq {z : EuclideanSpace ℝ (Fin 2)} (hz : 1 ≤ ‖z‖) :
    hilbertProjection (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩
        Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1) z =
      ‖z‖⁻¹ • z := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le one_pos hz
  symm
  rw [eq_hilbertProjection_iff
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1)]
  have hp_norm : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  refine ⟨by simp [Metric.mem_closedBall, dist_zero_right, hp_norm], fun y hy ↦ ?_⟩
  have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hsub : z - ‖z‖⁻¹ • z = (‖z‖ - 1) • (‖z‖⁻¹ • z) := by
    rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
  rw [hsub, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hp_norm, one_pow]
  have hcs : inner ℝ (‖z‖⁻¹ • z) y ≤ 1 := by
    calc inner ℝ (‖z‖⁻¹ • z) y ≤ ‖‖z‖⁻¹ • z‖ * ‖y‖ := real_inner_le_norm _ _
      _ = ‖y‖ := by rw [hp_norm, one_mul]
      _ ≤ 1 := hy_norm
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) (sub_nonpos.mpr hcs)

private lemma norm_sq_sharpnessPoint {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ‖(WithLp.toLp 2 ![2, Real.sqrt (h * (2 - h))] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      4 + h * (2 - h) := by
  have hs_sq : Real.sqrt (h * (2 - h)) ^ 2 = h * (2 - h) :=
    Real.sq_sqrt (mul_nonneg h0 (by linarith))
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [hs_sq]

/-- Sharpness of the square-root Hausdorff scaling for Hilbert projections: for every `0 ≤ h ≤ 1`,
at `z = (2, √(h (2 - h)))` (whose distance to `Metric.closedBall 0 1` is at most `2`), the
projections onto `clippedUnitDisk h` and `Metric.closedBall 0 1` (at exact Hausdorff distance `h`)
separate by at least `(1 / 2) * Real.sqrt h`. -/
theorem sqrt_le_norm_hilbertProjection_clippedUnitDisk_sub {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, Real.sqrt (h * (2 - h))]
    let p₁ := hilbertProjection (clippedUnitDisk h) (nonempty_clippedUnitDisk h1)
      (isComplete_clippedUnitDisk h) (convex_clippedUnitDisk h) z
    let p₂ := hilbertProjection (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1) z
    (1 / 2) * Real.sqrt h ≤ ‖p₁ - p₂‖ ∧ ‖z - p₂‖ ≤ 2 := by
  intro z p₁ p₂
  set s := Real.sqrt (h * (2 - h))
  -- Step 1: bound `2 ≤ ‖z‖ ≤ 3` and compute the two explicit projections.
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hz_sq : ‖z‖ ^ 2 = 4 + h * (2 - h) := norm_sq_sharpnessPoint h0 h1
  have hz_ge2 : 2 ≤ ‖z‖ :=
    by nlinarith [norm_nonneg z, mul_nonneg h0 (sub_nonneg.mpr (by linarith : h ≤ 2))]
  have hz_le3 : ‖z‖ ≤ 3 := by nlinarith [norm_nonneg z]
  have hp₁ : p₁ = WithLp.toLp 2 ![1 - h, s] := hilbertProjection_clippedUnitDisk_eq h0 h1
  have hp₂ : p₂ = ‖z‖⁻¹ • z := hilbertProjection_unitDisk_eq (by linarith)
  constructor
  -- Step 2: bound `‖p₁ - p₂‖` from below via its second coordinate.
  · have hcoord : |(p₁ - p₂) 1| ≤ ‖p₁ - p₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (p₁ - p₂) 1
    have hdiff1 : (p₁ - p₂) 1 = s * (1 - ‖z‖⁻¹) := by
      rw [hp₁, hp₂]
      change (![1 - h, s] : Fin 2 → ℝ) 1 - ‖z‖⁻¹ * (![2, s] : Fin 2 → ℝ) 1 = s * (1 - ‖z‖⁻¹)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    have hinv_le : ‖z‖⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos hz_ge2
    have hs_ge : Real.sqrt h ≤ s := Real.sqrt_le_sqrt (by nlinarith)
    have h12 : (1 / 2) * Real.sqrt h ≤ s * (1 - ‖z‖⁻¹) := by nlinarith [hs_nonneg]
    exact h12.trans ((le_abs_self _).trans (by rwa [← hdiff1]))
  -- Step 3: bound the radial residual `‖z - p₂‖ = ‖z‖ - 1 ≤ 2`.
  · have hsub : z - p₂ = (‖z‖ - 1) • (‖z‖⁻¹ • z) := by
      rw [hp₂, sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith : ‖z‖ ≠ 0), one_smul]
    have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ ‖z‖)),
        inv_mul_cancel₀ (by linarith : ‖z‖ ≠ 0)]
    rw [hsub, norm_smul, hunit, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

/-- No linear Hausdorff-distance bound `C * Metric.hausdorffDist K₁ K₂` can hold uniformly for
Hilbert metric projections over `z ∈ Metric.closedBall 0 3` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_linear_hausdorffDist_bound_hilbertProjection (C : ℝ) :
    ∃ h : ℝ, ∃ _ : 0 < h, ∃ h1 : h ≤ 1, ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3,
      C * Metric.hausdorffDist (clippedUnitDisk h) (Metric.closedBall 0 1) <
        ‖hilbertProjection (clippedUnitDisk h) (nonempty_clippedUnitDisk h1)
            (isComplete_clippedUnitDisk h) (convex_clippedUnitDisk h) z -
          hilbertProjection (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
            ⟨0, Metric.mem_closedBall_self zero_le_one⟩
            Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1) z‖ := by
  -- Step 1: choose `h = (4 * max C 1 + 1)⁻² ∈ (0, 1]` and verify `z ∈ closedBall 0 3`.
  let M : ℝ := max C 1
  have hM : 1 ≤ M := le_max_right C 1
  let h : ℝ := 1 / (4 * M + 1) ^ 2
  have hden_pos : 0 < 4 * M + 1 := by linarith
  have h0 : 0 < h := by positivity
  have h1 : h ≤ 1 := div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, Real.sqrt (h * (2 - h))]
  have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz_sq : ‖z‖ ^ 2 = 4 + h * (2 - h) := norm_sq_sharpnessPoint h0.le h1
    nlinarith [norm_nonneg z]
  -- Step 2: compare `C * h` against the square-root separation lower bound `(1 / 2) * √h`.
  refine ⟨h, h0, h1, z, hz_mem, ?_⟩
  rw [hausdorffDist_clippedUnitDisk_closedBall h0.le h1]
  have hlb := (sqrt_le_norm_hilbertProjection_clippedUnitDisk_sub h0.le h1).1
  have hsqrt_h : Real.sqrt h = 1 / (4 * M + 1) := by
    dsimp only [h]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hden_pos.le]
  have hC_le : C ≤ M := le_max_left C 1
  have hstrict : C * h < (1 / 2) * Real.sqrt h := by
    rw [hsqrt_h]
    have hMh : M * h < (1 / 2) * (1 / (4 * M + 1)) := by
      dsimp only [h]
      have hpos2 : 0 < (4 * M + 1) ^ 2 := sq_pos_of_pos hden_pos
      rw [mul_one_div, one_div_mul_one_div, div_lt_div_iff₀ hpos2 (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_right hC_le h0.le).trans_lt hMh
  exact hstrict.trans_le hlb

end HausdorffVIExamples

end GameTheory
