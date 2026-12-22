module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Finite-Dimensional Variational Tikhonov Regularization with Varying Penalty Operators

This module develops generalized variational Tikhonov regularization with a quadratic fidelity term
and a normed-space linear penalty operator (covering $\ell^1$, $\ell^r$, Euclidean, and general
normed-space regularizers), together with uniform coercivity, regularization convergence, and
stability for sequences of converging penalty operators $D_k \to D_0$ sharing a common kernel.

For a forward operator `K : X →L[ℝ] Y`, a penalty operator `D : X →L[ℝ] Z` into an arbitrary real
normed space `Z`, target data `y : Y`, and regularization parameter `α : ℝ`, the variational
Tikhonov objective is
\[
  J_{D, y, \alpha}(x) = \frac{1}{2} \|K x - y\|^2 + \alpha \|D x\|,
\]
and a `$D$-minimizing solution` (`ContinuousLinearMap.IsPenaltyMinSol`) is an exact solution
`K x = y` minimizing `‖D ·‖` over `{u | K u = y}`.

When `X` is a finite-dimensional real inner product space, we prove subspace coercivity lower
bounds on any subspace disjoint from `ker A` and on `(ker D)ᗮ`, derive full coercivity and
cocompact growth of `K.variationalTikhonovObj D y α` under `ker K ⊓ ker D = ⊥` and `0 < α`,
establish existence of $D$-minimizing solutions and global variational minimizers, prove a
Hilbert-space midpoint strict-convexity inequality yielding uniqueness for injective `K`, lift
coercivity uniformly to operator-norm convergent penalty sequences `D_k → D_0` with common kernel
`V`, prove regularization convergence (`δ_k → 0`, `α_k → 0`, `δ_k^2 / α_k → 0`) and fixed-`α`
stability (`y_k → y`, `D_k → D_0`), and provide concrete positive and non-coercive sharpness
witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* Objective and $D$-minimizing solutions: `variationalTikhonovObj`, `variationalTikhonovObj_def`,
  `variationalTikhonovObj_nonneg`, `continuous_variationalTikhonovObj`,
  `convexOn_variationalTikhonovObj`, `IsPenaltyMinSol`, `isPenaltyMinSol_def`,
  `isPenaltyMinSol_iff`, `isPenaltyMinSol_iff_eq_sInf`, `norm_penalty_eq_of_isPenaltyMinSol`.
* Subspace lower bounds and coercivity: `exists_pos_mul_norm_le_of_disjoint_ker`,
  `exists_pos_mul_norm_proj_ker_orthogonal_le`, `exists_norm_le_of_variationalTikhonovObj_le`,
  `tendsto_variationalTikhonovObj_cocompact`, `tendsto_variationalTikhonovObj_of_tendsto_norm`.
* Existence and uniqueness: `exists_isPenaltyMinSol`, `exists_isMinOn_variationalTikhonovObj`,
  `variationalTikhonovObj_midpoint_le`, `isPenaltyMinSol_unique_of_injective`,
  `isMinOn_variationalTikhonovObj_unique_of_injective`,
  `existsUnique_isPenaltyMinSol_of_injective`,
  `existsUnique_isMinOn_variationalTikhonovObj_of_injective`.
* Uniform coercivity, convergence, stability, and witnesses:
  `exists_uniform_pos_mul_norm_proj_le`, `exists_norm_le_of_uniform_ker_of_tendsto`,
  `limsup_variationalTikhonovObj_eq_top_of_limsup_norm_eq_top`,
  `variationalTikhonov_convergence_subseq`, `variationalTikhonov_convergence_of_subseq`,
  `variationalTikhonov_convergence_of_unique`, `variationalTikhonovObj_le_two_mul_add`,
  `variationalTikhonov_stability_subseq`, `variationalTikhonov_stability_of_subseq`,
  `variationalTikhonov_stability_of_unique`, `exists_variationalTikhonov_finTwo_positive_witness`,
  `exists_variationalTikhonov_finTwo_noncoercive_witness`.

## References

* Davide Bianchi, Davide Evangelista, Stefano Aleotti, Marco Donatelli, Elena Loli Piccolomini,
  et al., *A data-dependent regularization method based on the graph Laplacian*,
  arXiv:2312.16936 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace ContinuousLinearMap

/-! ### 1. Variational Tikhonov Objective and Penalty-Minimizing Solutions -/

section Basic

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The generalized variational Tikhonov objective with quadratic fidelity term `(1/2) ‖K x - y‖²`
and normed-space linear penalty `α * ‖D x‖`. -/
noncomputable def variationalTikhonovObj (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (α : ℝ)
    (x : X) : ℝ :=
  (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 + α * ‖D x‖

/-- Definitional expansion of `ContinuousLinearMap.variationalTikhonovObj`. -/
theorem variationalTikhonovObj_def (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (α : ℝ) (x : X) :
    K.variationalTikhonovObj D y α x = (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 + α * ‖D x‖ := rfl

@[simp, grind =]
theorem variationalTikhonovObj_zero_param (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (x : X) :
    K.variationalTikhonovObj D y 0 x = (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 := by
  simp [variationalTikhonovObj_def]

@[simp, grind =]
theorem variationalTikhonovObj_zero_penalty (K : X →L[ℝ] Y) (y : Y) (α : ℝ) (x : X) :
    K.variationalTikhonovObj (0 : X →L[ℝ] Z) y α x = (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 := by
  simp [variationalTikhonovObj_def]

@[simp, grind =]
theorem variationalTikhonovObj_zero_op (D : X →L[ℝ] Z) (y : Y) (α : ℝ) (x : X) :
    (0 : X →L[ℝ] Y).variationalTikhonovObj D y α x = (1 / 2 : ℝ) * ‖y‖ ^ 2 + α * ‖D x‖ := by
  simp [variationalTikhonovObj_def]

/-- For `0 ≤ α`, the variational Tikhonov objective is everywhere nonnegative. -/
theorem variationalTikhonovObj_nonneg (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) {α : ℝ}
    (hα : 0 ≤ α) (x : X) : 0 ≤ K.variationalTikhonovObj D y α x := by
  rw [variationalTikhonovObj_def]
  positivity

/-- The variational Tikhonov objective is continuous on `X`. -/
theorem continuous_variationalTikhonovObj (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (α : ℝ) :
    Continuous (K.variationalTikhonovObj D y α) := by
  change Continuous fun x : X ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 + α * ‖D x‖
  fun_prop

/-- For `0 ≤ α`, the variational Tikhonov objective is convex on `Set.univ`. -/
theorem convexOn_variationalTikhonovObj (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) {α : ℝ}
    (hα : 0 ≤ α) : ConvexOn ℝ Set.univ (K.variationalTikhonovObj D y α) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, variationalTikhonovObj_def]
  have hlin : K (a • x₁ + b • x₂) - y = a • (K x₁ - y) + b • (K x₂ - y) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    calc a • K x₁ + b • K x₂ - y = a • K x₁ + b • K x₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • K x₁ - a • y + (b • K x₂ - b • y) := by rw [add_smul]; abel
  have hK : ‖K (a • x₁ + b • x₂) - y‖ ≤ a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖ := by
    rw [hlin]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hKsq : ‖K (a • x₁ + b • x₂) - y‖ ^ 2 ≤ a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hK 2
    have hdiff : a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 -
        (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2 = a * b * (‖K x₁ - y‖ - ‖K x₂ - y‖) ^ 2 := by
      have : a = 1 - b := by linarith
      rw [this]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖K x₁ - y‖ - ‖K x₂ - y‖))]
  have hD : ‖D (a • x₁ + b • x₂)‖ ≤ a * ‖D x₁‖ + b * ‖D x₂‖ := by
    rw [map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  nlinarith

/-- Predicate expressing that `x` is a `D`-minimizing solution to the linear equation `K x = y`. -/
def IsPenaltyMinSol (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (x : X) : Prop :=
  K x = y ∧ ∀ u : X, K u = y → ‖D x‖ ≤ ‖D u‖

/-- Definitional characterization of `ContinuousLinearMap.IsPenaltyMinSol`. -/
theorem isPenaltyMinSol_def (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (x : X) :
    K.IsPenaltyMinSol D y x ↔ K x = y ∧ ∀ u : X, K u = y → ‖D x‖ ≤ ‖D u‖ := Iff.rfl

@[simp, grind =]
theorem isPenaltyMinSol_iff (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (x : X) :
    K.IsPenaltyMinSol D y x ↔ K x = y ∧ ∀ u : X, K u = y → ‖D x‖ ≤ ‖D u‖ := Iff.rfl

/-- Characterization of `D`-minimizing solutions via the infimum of `‖D u‖` over `{u | K u = y}`. -/
theorem isPenaltyMinSol_iff_eq_sInf (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (x : X) :
    K.IsPenaltyMinSol D y x ↔
      K x = y ∧ ‖D x‖ = sInf ((fun u : X ↦ ‖D u‖) '' {u : X | K u = y}) := by
  constructor
  · rintro ⟨hx, hmin⟩
    have hleast : IsLeast ((fun u : X ↦ ‖D u‖) '' {u : X | K u = y}) ‖D x‖ :=
      ⟨⟨x, hx, rfl⟩, fun _ ⟨u, hu, h⟩ ↦ h ▸ hmin u hu⟩
    exact ⟨hx, hleast.csInf_eq.symm⟩
  · rintro ⟨hx, hinf⟩
    refine ⟨hx, fun u hu ↦ hinf ▸ csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨u, hu, rfl⟩⟩

/-- Any two `D`-minimizing solutions of `K x = y` have equal penalty norm `‖D x‖`. -/
theorem norm_penalty_eq_of_isPenaltyMinSol (K : X →L[ℝ] Y) {D : X →L[ℝ] Z} {y : Y} {x₁ x₂ : X}
    (h₁ : K.IsPenaltyMinSol D y x₁) (h₂ : K.IsPenaltyMinSol D y x₂) : ‖D x₁‖ = ‖D x₂‖ :=
  le_antisymm (h₁.2 x₂ h₂.1) (h₂.2 x₁ h₁.1)

/-- If `K` is injective, any two `D`-minimizing solutions of `K x = y` coincide. -/
theorem isPenaltyMinSol_unique_of_injective (K : X →L[ℝ] Y) {D : X →L[ℝ] Z} {y : Y} {x₁ x₂ : X}
    (hK : Function.Injective K) (h₁ : K.IsPenaltyMinSol D y x₁) (h₂ : K.IsPenaltyMinSol D y x₂) :
    x₁ = x₂ :=
  hK (h₁.1.trans h₂.1.symm)

/-- If `K` is injective and `y` lies in the range of `K`, then there exists a unique `D`-minimizing
solution of `K x = y`. -/
theorem existsUnique_isPenaltyMinSol_of_injective (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) {y : Y}
    (hK : Function.Injective K) (hy : ∃ x_gt : X, K x_gt = y) :
    ∃! x_sol : X, K.IsPenaltyMinSol D y x_sol := by
  obtain ⟨x₀, hx₀⟩ := hy
  exact ⟨x₀, ⟨hx₀, fun u hu ↦ by rw [hK (hu.trans hx₀.symm)]⟩, fun u hu ↦ hK (hu.1.trans hx₀.symm)⟩

/-- Comparison inequality relating the variational Tikhonov objectives for two pairs `(D₁, y₁)` and
`(D₂, y₂)` at the same nonnegative parameter `α`. -/
theorem variationalTikhonovObj_le_two_mul_add (K : X →L[ℝ] Y) (D₁ D₂ : X →L[ℝ] Z) (y₁ y₂ : Y)
    {α : ℝ} (hα : 0 ≤ α) (x : X) :
    K.variationalTikhonovObj D₁ y₁ α x ≤
      2 * K.variationalTikhonovObj D₂ y₂ α x + ‖y₁ - y₂‖ ^ 2 + α * ‖(D₁ - D₂) x‖ := by
  rw [variationalTikhonovObj_def, variationalTikhonovObj_def]
  have hY : ‖K x - y₁‖ ≤ ‖K x - y₂‖ + ‖y₁ - y₂‖ := by
    calc ‖K x - y₁‖ = ‖(K x - y₂) + (y₂ - y₁)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖K x - y₂‖ + ‖y₂ - y₁‖ := norm_add_le _ _
      _ = ‖K x - y₂‖ + ‖y₁ - y₂‖ := by rw [norm_sub_rev y₂ y₁]
  have hYsq : ‖K x - y₁‖ ^ 2 ≤ 2 * ‖K x - y₂‖ ^ 2 + 2 * ‖y₁ - y₂‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hY 2
    nlinarith [sq_nonneg (‖K x - y₂‖ - ‖y₁ - y₂‖)]
  have hZ : ‖D₁ x‖ ≤ ‖D₂ x‖ + ‖(D₁ - D₂) x‖ := by
    simpa [sub_apply] using norm_add_le (D₂ x) ((D₁ - D₂) x)
  nlinarith [mul_nonneg hα (norm_nonneg (D₂ x))]

end Basic

/-! ### 2. Hilbert-Space Midpoint Inequality and Uniqueness for Injective Forward Operators -/

section Midpoint

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Hilbert-space midpoint convexity inequality with explicit quadratic residual gap
`(1 / 8) * ‖K (x₁ - x₂)‖ ^ 2`. -/
theorem variationalTikhonovObj_midpoint_le (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) {α : ℝ}
    (hα : 0 ≤ α) (x₁ x₂ : X) :
    K.variationalTikhonovObj D y α ((1 / 2 : ℝ) • (x₁ + x₂)) + (1 / 8 : ℝ) * ‖K (x₁ - x₂)‖ ^ 2 ≤
      (1 / 2 : ℝ) * (K.variationalTikhonovObj D y α x₁ + K.variationalTikhonovObj D y α x₂) := by
  rw [variationalTikhonovObj_def, variationalTikhonovObj_def, variationalTikhonovObj_def]
  have hmid : K ((1 / 2 : ℝ) • (x₁ + x₂)) - y = (1 / 2 : ℝ) • ((K x₁ - y) + (K x₂ - y)) := by
    rw [map_smul, map_add, smul_add, smul_add, smul_sub, smul_sub]
    conv_lhs => rw [show y = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y by rw [← add_smul]; norm_num]
    abel
  have hdiff : K (x₁ - x₂) = (K x₁ - y) - (K x₂ - y) := by rw [map_sub]; abel
  have hpara : ‖(K x₁ - y) + (K x₂ - y)‖ ^ 2 + ‖(K x₁ - y) - (K x₂ - y)‖ ^ 2 =
      2 * (‖K x₁ - y‖ ^ 2 + ‖K x₂ - y‖ ^ 2) := by
    simpa [two_mul] using parallelogram_law_with_norm ℝ (K x₁ - y) (K x₂ - y)
  have hfid : (1 / 2 : ℝ) * ‖K ((1 / 2 : ℝ) • (x₁ + x₂)) - y‖ ^ 2 +
      (1 / 8 : ℝ) * ‖K (x₁ - x₂)‖ ^ 2 =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖K x₁ - y‖ ^ 2 + (1 / 2 : ℝ) * ‖K x₂ - y‖ ^ 2) := by
    rw [hmid, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    linarith
  have hpen : ‖D ((1 / 2 : ℝ) • (x₁ + x₂))‖ ≤ (1 / 2 : ℝ) * (‖D x₁‖ + ‖D x₂‖) := by
    rw [map_smul, map_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  nlinarith

/-- If `K` is injective into an inner product space `Y` and `0 ≤ α`, then any two global
minimizers of `K.variationalTikhonovObj D y α` coincide. -/
theorem isMinOn_variationalTikhonovObj_unique_of_injective (K : X →L[ℝ] Y) {D : X →L[ℝ] Z}
    {y : Y} {α : ℝ} {x₁ x₂ : X} (hK : Function.Injective K) (hα : 0 ≤ α)
    (h₁ : IsMinOn (K.variationalTikhonovObj D y α) Set.univ x₁)
    (h₂ : IsMinOn (K.variationalTikhonovObj D y α) Set.univ x₂) : x₁ = x₂ := by
  have hmid := K.variationalTikhonovObj_midpoint_le D y hα x₁ x₂
  have hm₁ : K.variationalTikhonovObj D y α x₁ ≤
      K.variationalTikhonovObj D y α ((1 / 2 : ℝ) • (x₁ + x₂)) := h₁ (mem_univ _)
  have hm₂ : K.variationalTikhonovObj D y α x₂ ≤
      K.variationalTikhonovObj D y α ((1 / 2 : ℝ) • (x₁ + x₂)) := h₂ (mem_univ _)
  have hnorm : ‖K (x₁ - x₂)‖ = 0 := by
    nlinarith [norm_nonneg (K (x₁ - x₂)), sq_nonneg ‖K (x₁ - x₂)‖]
  have hsub : K (x₁ - x₂) = 0 := norm_eq_zero.mp hnorm
  rw [map_sub, sub_eq_zero] at hsub
  exact hK hsub

end Midpoint

/-! ### 3. Finite-Dimensional Subspace Coercivity and Coercivity of the Objective -/

section SubspaceLowerBound

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- On a finite-dimensional real normed space `X`, any continuous linear map `A : X →L[ℝ] W` whose
kernel meets a subspace `V` trivially is bounded below on `V` by a positive multiple of the norm. -/
theorem exists_pos_mul_norm_le_of_disjoint_ker (A : X →L[ℝ] W) {V : Submodule ℝ X}
    (hker : LinearMap.ker (A : X →ₗ[ℝ] W) ⊓ V = ⊥) :
    ∃ γ > 0, ∀ v ∈ V, γ * ‖v‖ ≤ ‖A v‖ := by
  let f : V →ₗ[ℝ] W := (A : X →ₗ[ℝ] W).comp V.subtype
  have hf_ker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv_inf : (v : X) ∈ LinearMap.ker (A : X →ₗ[ℝ] W) ⊓ V :=
      ⟨LinearMap.mem_ker.mp hv, v.property⟩
    rw [hker, Submodule.mem_bot] at hv_inf
    exact Subtype.ext hv_inf
  obtain ⟨c, hc_pos, hc⟩ := f.exists_antilipschitzWith hf_ker
  refine ⟨(c : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr hc_pos), fun v hv ↦ ?_⟩
  have hbound : ‖(⟨v, hv⟩ : V)‖ ≤ (c : ℝ) * ‖f ⟨v, hv⟩‖ := by
    simpa [dist_zero_right] using hc.le_mul_dist ⟨v, hv⟩ 0
  have hbound' : ‖v‖ ≤ (c : ℝ) * ‖A v‖ := by simpa [f] using hbound
  have hc_real : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc_pos
  rw [inv_mul_le_iff₀ hc_real]
  exact hbound'

end SubspaceLowerBound

private lemma fidelity_penalty_bounds_of_obj_le {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (K : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) {α M : ℝ} (hα : 0 < α) {x : X}
    (hx : K.variationalTikhonovObj D y α x ≤ M) :
    ‖K x - y‖ ≤ 2 * max M 0 + 1 ∧ ‖D x‖ ≤ max M 0 / α := by
  rw [variationalTikhonovObj_def] at hx
  have hM' : M ≤ max M 0 := le_max_left M 0
  have hsq : ‖K x - y‖ ^ 2 ≤ 2 * max M 0 := by
    have : 0 ≤ α * ‖D x‖ := mul_nonneg hα.le (norm_nonneg _)
    linarith
  refine ⟨by nlinarith [sq_nonneg (‖K x - y‖ - 1 / 2)], ?_⟩
  rw [le_div_iff₀ hα]
  have : 0 ≤ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 := by positivity
  linarith

section Coercivity

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma apply_eq_apply_starProjection_orthogonal {V : Submodule ℝ X} {A : X →L[ℝ] Z}
    (hA : LinearMap.ker (A : X →ₗ[ℝ] Z) = V) (x : X) : A x = A (Vᗮ.starProjection x) := by
  have hv : A (V.starProjection x) = 0 :=
    LinearMap.mem_ker.mp (hA.symm ▸ V.starProjection_apply_mem x)
  conv_lhs => rw [← V.starProjection_add_starProjection_orthogonal x]
  rw [map_add, hv, zero_add]

/-- Every continuous linear map `D : X →L[ℝ] Z` out of a finite-dimensional real inner product
space satisfies a positive coercivity lower bound on `(ker D)ᗮ`. -/
theorem exists_pos_mul_norm_proj_ker_orthogonal_le (D : X →L[ℝ] Z) :
    ∃ γ > 0, ∀ x : X, γ * ‖(LinearMap.ker (D : X →ₗ[ℝ] Z))ᗮ.starProjection x‖ ≤ ‖D x‖ := by
  let V := LinearMap.ker (D : X →ₗ[ℝ] Z)
  obtain ⟨γ, hγ, hbound⟩ :=
    D.exists_pos_mul_norm_le_of_disjoint_ker (Submodule.inf_orthogonal_eq_bot V)
  refine ⟨γ, hγ, fun x ↦ ?_⟩
  rw [apply_eq_apply_starProjection_orthogonal (A := D) (V := V) rfl x]
  exact hbound (Vᗮ.starProjection x) (Vᗮ.starProjection_apply_mem x)

private lemma norm_le_of_ker_orthogonal_bound (K : X →L[ℝ] Y) (V : Submodule ℝ X) (y : Y)
    {γK γD d : ℝ} (hγK_pos : 0 < γK) (hγD_pos : 0 < γD)
    (hγK : ∀ v ∈ V, γK * ‖v‖ ≤ ‖K v‖) {x : X} (hγD : γD * ‖Vᗮ.starProjection x‖ ≤ d) :
    ‖x‖ ≤ γK⁻¹ * (‖K x - y‖ + ‖y‖) + (γK⁻¹ * ‖K‖ + 1) * γD⁻¹ * d := by
  let u := V.starProjection x
  let w := Vᗮ.starProjection x
  have hdecomp : u + w = x := V.starProjection_add_starProjection_orthogonal x
  have hw : ‖w‖ ≤ γD⁻¹ * d := by rw [inv_mul_eq_div, le_div_iff₀' hγD_pos]; exact hγD
  have hKu : K u = (K x - y) + y - K w := by
    have hKx : K u + K w = K x := by rw [← map_add, hdecomp]
    rw [eq_sub_of_add_eq hKx, sub_add_cancel]
  have hKu_norm : ‖K u‖ ≤ ‖K x - y‖ + ‖y‖ + ‖K‖ * ‖w‖ := by
    rw [hKu]
    have h1 := norm_sub_le ((K x - y) + y) (K w)
    have h2 := norm_add_le (K x - y) y
    linarith [K.le_opNorm w]
  have hu : ‖u‖ ≤ γK⁻¹ * (‖K x - y‖ + ‖y‖ + ‖K‖ * ‖w‖) := by
    rw [inv_mul_eq_div, le_div_iff₀' hγK_pos]
    exact (hγK u (V.starProjection_apply_mem x)).trans hKu_norm
  have hcoeff : 0 ≤ γK⁻¹ * ‖K‖ + 1 := by positivity
  calc ‖x‖ = ‖u + w‖ := by rw [hdecomp]
    _ ≤ ‖u‖ + ‖w‖ := norm_add_le u w
    _ ≤ γK⁻¹ * (‖K x - y‖ + ‖y‖) + (γK⁻¹ * ‖K‖ + 1) * ‖w‖ := by linarith
    _ ≤ γK⁻¹ * (‖K x - y‖ + ‖y‖) + (γK⁻¹ * ‖K‖ + 1) * (γD⁻¹ * d) := by
        linarith [mul_le_mul_of_nonneg_left hw hcoeff]
    _ = γK⁻¹ * (‖K x - y‖ + ‖y‖) + (γK⁻¹ * ‖K‖ + 1) * γD⁻¹ * d := by ring

/-- Sublevel sets of `K.variationalTikhonovObj D y α` are bounded whenever
`ker K ⊓ ker D = ⊥` and `0 < α`. -/
theorem exists_norm_le_of_variationalTikhonovObj_le (K : X →L[ℝ] Y) {D : X →L[ℝ] Z} (y : Y)
    {α : ℝ} (hker : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ LinearMap.ker (D : X →ₗ[ℝ] Z) = ⊥)
    (hα : 0 < α) (M : ℝ) :
    ∃ R : ℝ, ∀ x : X, K.variationalTikhonovObj D y α x ≤ M → ‖x‖ ≤ R := by
  let V := LinearMap.ker (D : X →ₗ[ℝ] Z)
  obtain ⟨γK, hγK_pos, hγK⟩ := K.exists_pos_mul_norm_le_of_disjoint_ker hker
  obtain ⟨γD, hγD_pos, hγD⟩ := D.exists_pos_mul_norm_proj_ker_orthogonal_le
  let M' := max M 0
  refine ⟨γK⁻¹ * (2 * M' + 1 + ‖y‖) + (γK⁻¹ * ‖K‖ + 1) * γD⁻¹ * (M' / α), fun x hx ↦ ?_⟩
  obtain ⟨hfid, hpen⟩ := fidelity_penalty_bounds_of_obj_le K D y hα hx
  have hbase := norm_le_of_ker_orthogonal_bound K V y hγK_pos hγD_pos hγK (hγD x)
  have h1 := mul_le_mul_of_nonneg_left (by linarith : ‖K x - y‖ + ‖y‖ ≤ 2 * M' + 1 + ‖y‖)
    (inv_nonneg.mpr hγK_pos.le)
  have h2 := mul_le_mul_of_nonneg_left hpen (by positivity : 0 ≤ (γK⁻¹ * ‖K‖ + 1) * γD⁻¹)
  linarith

/-- Cocompact coercivity: under `ker K ⊓ ker D = ⊥` and `0 < α`,
`K.variationalTikhonovObj D y α` tends to `+∞` along `Filter.cocompact X`. -/
theorem tendsto_variationalTikhonovObj_cocompact (K : X →L[ℝ] Y) {D : X →L[ℝ] Z} (y : Y)
    {α : ℝ} (hker : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ LinearMap.ker (D : X →ₗ[ℝ] Z) = ⊥)
    (hα : 0 < α) :
    Tendsto (K.variationalTikhonovObj D y α) (cocompact X) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨R, hR⟩ := K.exists_norm_le_of_variationalTikhonovObj_le y hker hα M
  filter_upwards [(tendsto_norm_cocompact_atTop (E := X)).eventually
    (eventually_ge_atTop (R + 1))] with x hx
  by_contra hlt; push Not at hlt; linarith [hR x hlt.le]

/-- Sequential coercivity: if `‖x k‖ → +∞` along a filter `l`, then under `ker K ⊓ ker D = ⊥` and
`0 < α`, `K.variationalTikhonovObj D y α (x k) → +∞` along `l`. -/
theorem tendsto_variationalTikhonovObj_of_tendsto_norm (K : X →L[ℝ] Y) {D : X →L[ℝ] Z} (y : Y)
    {α : ℝ} {ι : Type*} {l : Filter ι} {x : ι → X}
    (hker : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ LinearMap.ker (D : X →ₗ[ℝ] Z) = ⊥) (hα : 0 < α)
    (hx : Tendsto (fun k ↦ ‖x k‖) l atTop) :
    Tendsto (fun k ↦ K.variationalTikhonovObj D y α (x k)) l atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨R, hR⟩ := K.exists_norm_le_of_variationalTikhonovObj_le y hker hα M
  filter_upwards [hx.eventually (eventually_ge_atTop (R + 1))] with k hk
  by_contra hlt; push Not at hlt; linarith [hR (x k) hlt.le]

/-- Existence of a `D`-minimizing solution when `y ∈ range K` and `ker K ⊓ ker D = ⊥`. -/
theorem exists_isPenaltyMinSol (K : X →L[ℝ] Y) {D : X →L[ℝ] Z} {y : Y}
    (hy : ∃ x_gt : X, K x_gt = y)
    (hker : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ LinearMap.ker (D : X →ₗ[ℝ] Z) = ⊥) :
    ∃ x_sol : X, K.IsPenaltyMinSol D y x_sol := by
  obtain ⟨x₀, hx₀⟩ := hy
  let S : Set X := {x : X | K x = y ∧ ‖D x‖ ≤ ‖D x₀‖}
  have hS_closed : IsClosed S :=
    (isClosed_singleton.preimage K.continuous).inter
      (isClosed_Iic.preimage (continuous_norm.comp D.continuous))
  have hS_bdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := K.exists_norm_le_of_variationalTikhonovObj_le y hker zero_lt_one ‖D x₀‖
    refine (Metric.isBounded_closedBall (x := (0 : X)) (r := R)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR x (by rw [variationalTikhonovObj_def, hx.1, sub_self, norm_zero]; simpa using hx.2)
  obtain ⟨x_sol, hx_sol_mem, hx_sol_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd).exists_isMinOn ⟨x₀, hx₀, le_rfl⟩
      (continuous_norm.comp D.continuous).continuousOn
  refine ⟨x_sol, hx_sol_mem.1, fun u hu ↦ ?_⟩
  by_cases hle : ‖D u‖ ≤ ‖D x₀‖
  · exact hx_sol_min ⟨hu, hle⟩
  · push Not at hle; exact (hx_sol_min ⟨hx₀, le_rfl⟩).trans hle.le

/-- Existence of a global minimizer of `K.variationalTikhonovObj D y α` when
`ker K ⊓ ker D = ⊥` and `0 < α`. -/
theorem exists_isMinOn_variationalTikhonovObj (K : X →L[ℝ] Y) {D : X →L[ℝ] Z} (y : Y) {α : ℝ}
    (hker : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ LinearMap.ker (D : X →ₗ[ℝ] Z) = ⊥) (hα : 0 < α) :
    ∃ x_min : X, IsMinOn (K.variationalTikhonovObj D y α) Set.univ x_min := by
  obtain ⟨x_min, hx_min⟩ := (K.continuous_variationalTikhonovObj D y α).exists_forall_le
    (K.tendsto_variationalTikhonovObj_cocompact y hker hα)
  exact ⟨x_min, fun u _ ↦ hx_min u⟩

end Coercivity

section UniqueExistence

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Existence and uniqueness of a global minimizer of `K.variationalTikhonovObj D y α` when `K` is
injective into an inner product space `Y` and `0 < α`. -/
theorem existsUnique_isMinOn_variationalTikhonovObj_of_injective (K : X →L[ℝ] Y) (D : X →L[ℝ] Z)
    (y : Y) {α : ℝ} (hK : Function.Injective K) (hα : 0 < α) :
    ∃! x_min : X, IsMinOn (K.variationalTikhonovObj D y α) Set.univ x_min := by
  have hker : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ LinearMap.ker (D : X →ₗ[ℝ] Z) = ⊥ := by
    rw [LinearMap.ker_eq_bot.mpr hK, bot_inf_eq]
  obtain ⟨x_min, hx_min⟩ := K.exists_isMinOn_variationalTikhonovObj y hker hα
  exact ⟨x_min, hx_min, fun u hu ↦
    K.isMinOn_variationalTikhonovObj_unique_of_injective hK hα.le hu hx_min⟩

end UniqueExistence

/-! ### 5. Uniform Coercivity for Converging Penalty Operators -/

section UniformCoercivity

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Uniform coercivity lower bound on `Vᗮ` for a sequence of penalty operators `D k → D₀` sharing
a common kernel `V`. -/
theorem exists_uniform_pos_mul_norm_proj_le {V : Submodule ℝ X} {D : ℕ → X →L[ℝ] Z}
    {D₀ : X →L[ℝ] Z} (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀)) :
    ∃ γ > 0, ∀ k : ℕ, ∀ x : X, γ * ‖Vᗮ.starProjection x‖ ≤ ‖D k x‖ := by
  have hdisj_sub : ∀ (A : X →L[ℝ] Z), LinearMap.ker (A : X →ₗ[ℝ] Z) = V →
      ∃ γ > 0, ∀ x : X, γ * ‖Vᗮ.starProjection x‖ ≤ ‖A x‖ := fun A hA ↦ by
    have hdisj : LinearMap.ker (A : X →ₗ[ℝ] Z) ⊓ Vᗮ = ⊥ := hA ▸ Submodule.inf_orthogonal_eq_bot V
    obtain ⟨γ, hγ_pos, hγ⟩ := A.exists_pos_mul_norm_le_of_disjoint_ker hdisj
    exact ⟨γ, hγ_pos, fun x ↦ by
      rw [apply_eq_apply_starProjection_orthogonal hA x]
      exact hγ (Vᗮ.starProjection x) (Vᗮ.starProjection_apply_mem x)⟩
  obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := hdisj_sub D₀ hker₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hD (γ₀ / 2) (half_pos hγ₀_pos)
  have hfin : ∃ γf > 0, ∀ k < N, ∀ x : X, γf * ‖Vᗮ.starProjection x‖ ≤ ‖D k x‖ := by
    clear hN
    induction N with
    | zero => exact ⟨1, zero_lt_one, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    | succ n ih =>
      obtain ⟨γf, hγf_pos, hγf⟩ := ih
      obtain ⟨γn, hγn_pos, hγn⟩ := hdisj_sub (D n) (hker n)
      refine ⟨min γf γn, lt_min hγf_pos hγn_pos, fun k hk x ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hγf k hlt x)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (hγn x)
  obtain ⟨γf, hγf_pos, hγf⟩ := hfin
  refine ⟨min (γ₀ / 2) γf, lt_min (half_pos hγ₀_pos) hγf_pos, fun k x ↦ ?_⟩
  by_cases hk : k < N
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (hγf k hk x)
  · push Not at hk
    let w := Vᗮ.starProjection x
    have hDkx := apply_eq_apply_starProjection_orthogonal (hker k) x
    have hD₀x := apply_eq_apply_starProjection_orthogonal hker₀ x
    have hdist : ‖D k - D₀‖ < γ₀ / 2 := by simpa [dist_eq_norm] using hN k hk
    have hdiff : ‖D₀ w - D k w‖ ≤ (γ₀ / 2) * ‖w‖ := by
      calc ‖D₀ w - D k w‖ = ‖(D k - D₀) w‖ := by rw [sub_apply, norm_sub_rev]
        _ ≤ ‖D k - D₀‖ * ‖w‖ := (D k - D₀).le_opNorm w
        _ ≤ (γ₀ / 2) * ‖w‖ := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg w)
    have htri : ‖D₀ w‖ ≤ ‖D k w‖ + ‖D₀ w - D k w‖ := by
      have h := norm_add_le (D₀ w - D k w) (D k w); rw [sub_add_cancel] at h; linarith
    have h0 : γ₀ * ‖w‖ ≤ ‖D₀ w‖ := by rw [← hD₀x]; exact hγ₀ x
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (by rw [hDkx]; linarith)

/-- Uniform norm bound for a sequence `x : ℕ → X` whose forward residuals `‖K (x k) - y‖` and
varying penalties `‖D k (x k)‖` are bounded, under `D k → D₀` with common kernel `V` disjoint from
`ker K`. -/
theorem exists_norm_le_of_uniform_ker_of_tendsto (K : X →L[ℝ] Y) {V : Submodule ℝ X}
    {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z} {y : Y} {x : ℕ → X}
    (hkerK : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ V = ⊥)
    (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀))
    (hK : ∃ C₁ : ℝ, ∀ k, ‖K (x k) - y‖ ≤ C₁) (hDx : ∃ C₂ : ℝ, ∀ k, ‖D k (x k)‖ ≤ C₂) :
    ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R := by
  obtain ⟨γK, hγK_pos, hγK⟩ := K.exists_pos_mul_norm_le_of_disjoint_ker hkerK
  obtain ⟨γD, hγD_pos, hγD⟩ := exists_uniform_pos_mul_norm_proj_le hker hker₀ hD
  obtain ⟨C₁, hC₁⟩ := hK
  obtain ⟨C₂, hC₂⟩ := hDx
  refine ⟨γK⁻¹ * (C₁ + ‖y‖) + (γK⁻¹ * ‖K‖ + 1) * γD⁻¹ * C₂, fun k ↦ ?_⟩
  have hbase := norm_le_of_ker_orthogonal_bound K V y hγK_pos hγD_pos hγK (hγD k (x k))
  have h1 := mul_le_mul_of_nonneg_left (by linarith [hC₁ k] : ‖K (x k) - y‖ + ‖y‖ ≤ C₁ + ‖y‖)
    (inv_nonneg.mpr hγK_pos.le)
  have h2 := mul_le_mul_of_nonneg_left (hC₂ k) (by positivity : 0 ≤ (γK⁻¹ * ‖K‖ + 1) * γD⁻¹)
  linarith

private lemma exists_le_of_eventually_le_nat {f : ℕ → ℝ} {M : ℝ}
    (h : ∀ᶠ k in atTop, f k ≤ M) : ∃ M' : ℝ, ∀ k, f k ≤ M' := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨max M ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f),
    fun k ↦ ?_⟩
  by_cases hk : k < N
  · exact (Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))).trans (le_max_right _ _)
  · exact (hN k (not_lt.mp hk)).trans (le_max_left _ _)

private lemma exists_norm_le_of_uniform_variationalTikhonovObj_le (K : X →L[ℝ] Y)
    {V : Submodule ℝ X} {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z} {y : Y} {α M : ℝ} {x : ℕ → X}
    (hkerK : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ V = ⊥)
    (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀)) (hα : 0 < α)
    (hobj : ∀ k, K.variationalTikhonovObj (D k) y α (x k) ≤ M) :
    ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R :=
  K.exists_norm_le_of_uniform_ker_of_tendsto hkerK hker hker₀ hD
    ⟨2 * max M 0 + 1, fun k ↦ (fidelity_penalty_bounds_of_obj_le K (D k) y hα (hobj k)).1⟩
    ⟨max M 0 / α, fun k ↦ (fidelity_penalty_bounds_of_obj_le K (D k) y hα (hobj k)).2⟩

/-- Uniform `limsup` coercivity for varying penalty operators `D k → D₀` with common kernel `V`
disjoint from `ker K`: if `limsup ‖x k‖ = ⊤` in `EReal`, then `limsup J_{D_k, y, α}(x k) = ⊤`. -/
theorem limsup_variationalTikhonovObj_eq_top_of_limsup_norm_eq_top (K : X →L[ℝ] Y)
    {V : Submodule ℝ X} {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z} (y : Y) {α : ℝ} {x : ℕ → X}
    (hkerK : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ V = ⊥)
    (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀)) (hα : 0 < α)
    (hx : Filter.limsup (fun k ↦ (‖x k‖ : EReal)) atTop = ⊤) :
    Filter.limsup (fun k ↦ (K.variationalTikhonovObj (D k) y α (x k) : EReal)) atTop = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  by_contra hle
  push Not at hle
  have hlt := lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr (lt_add_one M))
  have hev : ∀ᶠ k in atTop, K.variationalTikhonovObj (D k) y α (x k) ≤ M + 1 :=
    (eventually_lt_of_limsup_lt hlt).mono fun k hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
  obtain ⟨M', hM'⟩ := exists_le_of_eventually_le_nat hev
  obtain ⟨R, hR⟩ :=
    exists_norm_le_of_uniform_variationalTikhonovObj_le K hkerK hker hker₀ hD hα hM'
  have hlim_le : Filter.limsup (fun k ↦ (‖x k‖ : EReal)) atTop ≤ (R : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hR k))
  rw [hx] at hlim_le
  exact (EReal.coe_lt_top R).not_ge hlim_le

end UniformCoercivity

/-! ### 6. Regularization Convergence and Fixed-Parameter Stability -/

section SubseqHelpers

private lemma tendsto_clm_apply {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z}
    {x : ℕ → X} {x₀ : X} (hD : Tendsto D atTop (𝓝 D₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ D k (x k)) atTop (𝓝 (D₀ x₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun k ↦ ‖D k - D₀‖ * ‖x k‖ + ‖D₀ (x k) - D₀ x₀‖) atTop (𝓝 0) := by
    have hD_zero : Tendsto (fun k ↦ ‖D k - D₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hD
    have hx_norm : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ‖x₀‖) := hx.norm
    have hD₀x : Tendsto (fun k ↦ ‖D₀ (x k) - D₀ x₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((D₀.continuous.tendsto x₀).comp hx)
    simpa using (hD_zero.mul hx_norm).add hD₀x
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) h1
  calc ‖D k (x k) - D₀ x₀‖
      = ‖(D k - D₀) (x k) + (D₀ (x k) - D₀ x₀)‖ := by
        simp [sub_apply]
    _ ≤ ‖(D k - D₀) (x k)‖ + ‖D₀ (x k) - D₀ x₀‖ := norm_add_le _ _
    _ ≤ ‖D k - D₀‖ * ‖x k‖ + ‖D₀ (x k) - D₀ x₀‖ := by linarith [(D k - D₀).le_opNorm (x k)]

private lemma exists_subseq_of_norm_le {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] {x : ℕ → X} (hbdd : ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (a : X), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  obtain ⟨R, hR⟩ := hbdd
  have hmem : ∀ k, x k ∈ Metric.closedBall (0 : X) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR k
  obtain ⟨a, -, φ, hφ, hconv⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : X)) (r := R)) hmem
  exact ⟨φ, a, hφ, hconv⟩

private lemma tendsto_of_bounded_of_subseq_eq {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] {x : ℕ → X} {a : X}
    (hbdd : ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R)
    (hsub : ∀ (φ : ℕ → ℕ) (b : X), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 b) → b = a) :
    Tendsto x atTop (𝓝 a) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨η, b, hη_mono, hconv⟩ :=
    exists_subseq_of_norm_le (x := x ∘ ψ) ⟨R, fun j ↦ hR (ψ j)⟩
  rw [hsub (ψ ∘ η) b (hψ_mono.comp hη_mono) hconv] at hconv
  have hge : ε ≤ 0 := ge_of_tendsto' (tendsto_iff_dist_tendsto_zero.mp hconv) fun j ↦ hψ (η j)
  linarith

private lemma variationalTikhonov_optimality_bounds {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (K : X →L[ℝ] Y) {D : ℕ → X →L[ℝ] Z} {y : Y} {yδ : ℕ → Y}
    {δ α : ℕ → ℝ} {x : ℕ → X} (hnoise : ∀ k, ‖yδ k - y‖ ≤ δ k) (hα_pos : ∀ k, 0 < α k)
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yδ k) (α k)) Set.univ (x k))
    {u : X} (hu : K u = y) (k : ℕ) :
    ‖K (x k) - yδ k‖ ^ 2 ≤ δ k ^ 2 + 2 * α k * ‖D k u‖ ∧
      ‖D k (x k)‖ ≤ (1 / 2 : ℝ) * (δ k ^ 2 / α k) + ‖D k u‖ := by
  have hopt : K.variationalTikhonovObj (D k) (yδ k) (α k) (x k) ≤
      K.variationalTikhonovObj (D k) (yδ k) (α k) u := hmin k (mem_univ u)
  rw [variationalTikhonovObj_def, variationalTikhonovObj_def, hu] at hopt
  have hy_sq : ‖y - yδ k‖ ^ 2 ≤ δ k ^ 2 := by
    rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) (hnoise k) 2
  have hcomb : (1 / 2 : ℝ) * ‖K (x k) - yδ k‖ ^ 2 + α k * ‖D k (x k)‖ ≤
      (1 / 2 : ℝ) * δ k ^ 2 + α k * ‖D k u‖ := by linarith
  refine ⟨by nlinarith [mul_nonneg (hα_pos k).le (norm_nonneg (D k (x k)))], ?_⟩
  have hαk := hα_pos k
  have h1 : α k * ‖D k (x k)‖ ≤ (1 / 2 : ℝ) * δ k ^ 2 + α k * ‖D k u‖ := by
    nlinarith [sq_nonneg ‖K (x k) - yδ k‖]
  have heq : α k * ((1 / 2 : ℝ) * (δ k ^ 2 / α k) + ‖D k u‖) =
      (1 / 2 : ℝ) * δ k ^ 2 + α k * ‖D k u‖ := by field_simp [hαk.ne']
  exact le_of_mul_le_mul_left (by linarith) hαk

private lemma tendsto_apply_of_variationalTikhonov_convergence {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (K : X →L[ℝ] Y) {D : ℕ → X →L[ℝ] Z}
    {D₀ : X →L[ℝ] Z} {y : Y} {yδ : ℕ → Y} {δ α : ℕ → ℝ} {x : ℕ → X}
    (hD : Tendsto D atTop (𝓝 D₀)) (hy : ∃ x_gt : X, K x_gt = y)
    (hnoise : ∀ k, ‖yδ k - y‖ ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα : Tendsto α atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yδ k) (α k)) Set.univ (x k)) :
    Tendsto (fun k ↦ K (x k)) atTop (𝓝 y) := by
  obtain ⟨u, hu⟩ := hy
  have hDu := (tendsto_clm_apply hD (x := fun _ ↦ u) tendsto_const_nhds).norm
  have hrhs : Tendsto (fun k ↦ δ k ^ 2 + 2 * α k * ‖D k u‖) atTop (𝓝 0) := by
    simpa using (hδ.pow 2).add ((hα.const_mul 2).mul hDu)
  have hfid_sq : Tendsto (fun k ↦ ‖K (x k) - yδ k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _)
      (fun k ↦ (variationalTikhonov_optimality_bounds K hnoise hα_pos hmin hu k).1) hrhs
  have hfid : Tendsto (fun k ↦ ‖K (x k) - yδ k‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖K (x k) - yδ k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hfid_sq
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hfid.add hδ)
  calc ‖K (x k) - y‖ = ‖(K (x k) - yδ k) + (yδ k - y)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖K (x k) - yδ k‖ + ‖yδ k - y‖ := norm_add_le _ _
    _ ≤ ‖K (x k) - yδ k‖ + δ k := by linarith [hnoise k]

end SubseqHelpers

section ConvergenceStability

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Every convergent subsequence of variational Tikhonov minimizers under `D k → D₀`, `δ k → 0`,
`α k → 0`, and `δ k ^ 2 / α k → 0` converges to a `D₀`-minimizing solution `x_sol`, with penalty
norms converging to `‖D₀ x_sol‖`. -/
theorem variationalTikhonov_convergence_of_subseq (K : X →L[ℝ] Y) {D : ℕ → X →L[ℝ] Z}
    {D₀ : X →L[ℝ] Z} {y : Y} {yδ : ℕ → Y} {δ α : ℕ → ℝ} {x : ℕ → X} {φ : ℕ → ℕ} {x_sol : X}
    (hD : Tendsto D atTop (𝓝 D₀)) (hy : ∃ x_gt : X, K x_gt = y)
    (hnoise : ∀ k, ‖yδ k - y‖ ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ 2 / α k) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yδ k) (α k)) Set.univ (x k))
    (hφ : StrictMono φ) (hconv : Tendsto (x ∘ φ) atTop (𝓝 x_sol)) :
    K.IsPenaltyMinSol D₀ y x_sol ∧
      Tendsto (fun j ↦ ‖D (φ j) (x (φ j))‖) atTop (𝓝 ‖D₀ x_sol‖) := by
  have hD_sub : Tendsto (D ∘ φ) atTop (𝓝 D₀) := hD.comp hφ.tendsto_atTop
  have hpen_conv : Tendsto (fun j ↦ ‖D (φ j) (x (φ j))‖) atTop (𝓝 ‖D₀ x_sol‖) :=
    (tendsto_clm_apply hD_sub hconv).norm
  have hKx_y := tendsto_apply_of_variationalTikhonov_convergence K hD hy hnoise hδ hα_pos hα hmin
  have hKx_sol : K x_sol = y :=
    tendsto_nhds_unique ((K.continuous.tendsto x_sol).comp hconv) (hKx_y.comp hφ.tendsto_atTop)
  refine ⟨⟨hKx_sol, fun u hu ↦ ?_⟩, hpen_conv⟩
  have hrhs : Tendsto (fun j ↦ (1 / 2 : ℝ) * (δ (φ j) ^ 2 / α (φ j)) + ‖D (φ j) u‖)
      atTop (𝓝 ‖D₀ u‖) := by
    have h1 : Tendsto (fun j ↦ (1 / 2 : ℝ) * (δ (φ j) ^ 2 / α (φ j))) atTop (𝓝 0) := by
      simpa using (hδα.comp hφ.tendsto_atTop).const_mul (1 / 2 : ℝ)
    simpa using h1.add (tendsto_clm_apply hD_sub (x := fun _ ↦ u) tendsto_const_nhds).norm
  exact le_of_tendsto_of_tendsto hpen_conv hrhs (Eventually.of_forall fun j ↦
    (variationalTikhonov_optimality_bounds K hnoise hα_pos hmin hu (φ j)).2)

private lemma tendsto_variationalTikhonovObj_apply (K : X →L[ℝ] Y) {D : ℕ → X →L[ℝ] Z}
    {D₀ : X →L[ℝ] Z} {y : Y} {yk : ℕ → Y} {α : ℝ} {x : ℕ → X} {x₀ : X}
    (hD : Tendsto D atTop (𝓝 D₀)) (hy : Tendsto yk atTop (𝓝 y)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun j ↦ K.variationalTikhonovObj (D j) (yk j) α (x j))
      atTop (𝓝 (K.variationalTikhonovObj D₀ y α x₀)) := by
  have hfid : Tendsto (fun j ↦ (1 / 2 : ℝ) * ‖K (x j) - yk j‖ ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖K x₀ - y‖ ^ 2)) :=
    ((((K.continuous.tendsto x₀).comp hx).sub hy).norm.pow 2).const_mul (1 / 2 : ℝ)
  have hpen := (tendsto_clm_apply hD hx).norm.const_mul α
  simpa only [variationalTikhonovObj_def] using hfid.add hpen

/-- Every convergent subsequence of variational Tikhonov minimizers under `D k → D₀` and `yk → y`
at a fixed parameter `α` converges to a global minimizer of `K.variationalTikhonovObj D₀ y α`. -/
theorem variationalTikhonov_stability_of_subseq (K : X →L[ℝ] Y) {D : ℕ → X →L[ℝ] Z}
    {D₀ : X →L[ℝ] Z} {y : Y} {yk : ℕ → Y} {α : ℝ} {x : ℕ → X} {φ : ℕ → ℕ} {xStar : X}
    (hD : Tendsto D atTop (𝓝 D₀)) (hy : Tendsto yk atTop (𝓝 y))
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yk k) α) Set.univ (x k))
    (hφ : StrictMono φ) (hconv : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    IsMinOn (K.variationalTikhonovObj D₀ y α) Set.univ xStar := fun u _ ↦
  le_of_tendsto_of_tendsto
    (tendsto_variationalTikhonovObj_apply K (hD.comp hφ.tendsto_atTop) (hy.comp hφ.tendsto_atTop)
      hconv)
    (tendsto_variationalTikhonovObj_apply K (hD.comp hφ.tendsto_atTop) (hy.comp hφ.tendsto_atTop)
      (x := fun _ ↦ u) tendsto_const_nhds)
    (Eventually.of_forall fun j ↦ hmin (φ j) (mem_univ u))

end ConvergenceStability

section ConvergenceStabilityFiniteDim

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma exists_norm_le_of_variationalTikhonov_convergence (K : X →L[ℝ] Y)
    {V : Submodule ℝ X} {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z} {y : Y} {yδ : ℕ → Y}
    {δ α : ℕ → ℝ} {x : ℕ → X}
    (hkerK : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ V = ⊥)
    (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀))
    (hy : ∃ x_gt : X, K x_gt = y) (hnoise : ∀ k, ‖yδ k - y‖ ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ 2 / α k) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yδ k) (α k)) Set.univ (x k)) :
    ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R := by
  obtain ⟨u, hu⟩ := hy
  have hKx_y :=
    tendsto_apply_of_variationalTikhonov_convergence K hD ⟨u, hu⟩ hnoise hδ hα_pos hα hmin
  have hK_bdd : ∃ C₁ : ℝ, ∀ k, ‖K (x k) - y‖ ≤ C₁ :=
    exists_le_of_eventually_le_nat
      ((tendsto_iff_norm_sub_tendsto_zero.mp hKx_y).eventually (Iic_mem_nhds zero_lt_one))
  have hrhs : Tendsto (fun k ↦ (1 / 2 : ℝ) * (δ k ^ 2 / α k) + ‖D k u‖) atTop (𝓝 ‖D₀ u‖) := by
    have h1 : Tendsto (fun k ↦ (1 / 2 : ℝ) * (δ k ^ 2 / α k)) atTop (𝓝 0) := by
      simpa using hδα.const_mul (1 / 2 : ℝ)
    simpa using h1.add (tendsto_clm_apply hD (x := fun _ ↦ u) tendsto_const_nhds).norm
  obtain ⟨C₂, hC₂⟩ :=
    exists_le_of_eventually_le_nat (hrhs.eventually (Iic_mem_nhds (lt_add_one ‖D₀ u‖)))
  exact K.exists_norm_le_of_uniform_ker_of_tendsto hkerK hker hker₀ hD hK_bdd
    ⟨C₂, fun k ↦ (variationalTikhonov_optimality_bounds K hnoise hα_pos hmin hu k).2.trans (hC₂ k)⟩

/-- Subsequential compactness for variational Tikhonov regularization with varying penalty
operators `D k → D₀` sharing a common kernel `V` disjoint from `ker K`: the minimizer sequence
`x` is bounded and admits a convergent subsequence. -/
theorem variationalTikhonov_convergence_subseq (K : X →L[ℝ] Y) {V : Submodule ℝ X}
    {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z} {y : Y} {yδ : ℕ → Y} {δ α : ℕ → ℝ} {x : ℕ → X}
    (hkerK : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ V = ⊥)
    (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀))
    (hy : ∃ x_gt : X, K x_gt = y) (hnoise : ∀ k, ‖yδ k - y‖ ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ 2 / α k) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yδ k) (α k)) Set.univ (x k)) :
    ∃ (φ : ℕ → ℕ) (x_sol : X), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x_sol) :=
  exists_subseq_of_norm_le <| exists_norm_le_of_variationalTikhonov_convergence K hkerK hker hker₀
    hD hy hnoise hδ hα_pos hα hδα hmin

/-- Full-sequence regularization convergence: when the `D₀`-minimizing solution `x_sol` is unique,
the entire sequence of variational minimizers satisfies `x k → x_sol` and
`‖D k (x k)‖ → ‖D₀ x_sol‖`. -/
theorem variationalTikhonov_convergence_of_unique (K : X →L[ℝ] Y) {V : Submodule ℝ X}
    {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z} {y : Y} {yδ : ℕ → Y} {δ α : ℕ → ℝ} {x : ℕ → X}
    {x_sol : X} (hkerK : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ V = ⊥)
    (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀))
    (hnoise : ∀ k, ‖yδ k - y‖ ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ 2 / α k) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yδ k) (α k)) Set.univ (x k))
    (hx_sol : K.IsPenaltyMinSol D₀ y x_sol)
    (huniq : ∀ u : X, K.IsPenaltyMinSol D₀ y u → u = x_sol) :
    Tendsto x atTop (𝓝 x_sol) ∧ Tendsto (fun k ↦ ‖D k (x k)‖) atTop (𝓝 ‖D₀ x_sol‖) := by
  have hy : ∃ x_gt : X, K x_gt = y := ⟨x_sol, hx_sol.1⟩
  have hbdd := exists_norm_le_of_variationalTikhonov_convergence K hkerK hker hker₀ hD hy
    hnoise hδ hα_pos hα hδα hmin
  have hx_tend : Tendsto x atTop (𝓝 x_sol) :=
    tendsto_of_bounded_of_subseq_eq hbdd fun φ b hφ hconv ↦
      huniq b (K.variationalTikhonov_convergence_of_subseq hD hy hnoise hδ hα_pos hα hδα hmin
        hφ hconv).1
  exact ⟨hx_tend, (tendsto_clm_apply hD hx_tend).norm⟩

private lemma exists_norm_le_of_variationalTikhonov_stability (K : X →L[ℝ] Y)
    {V : Submodule ℝ X} {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z} {y : Y} {yk : ℕ → Y}
    {α : ℝ} {x : ℕ → X} (hkerK : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ V = ⊥)
    (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀))
    (hy : Tendsto yk atTop (𝓝 y)) (hα : 0 < α)
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yk k) α) Set.univ (x k)) :
    ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R := by
  have hrhs_tend : Tendsto (fun k ↦ ‖yk k‖ ^ 2 + ‖y - yk k‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) := by
    have hz : Tendsto (fun k ↦ ‖y - yk k‖) atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := y)).sub hy).norm
    have h2 : Tendsto (fun k ↦ ‖y - yk k‖ ^ 2) atTop (𝓝 0) := by simpa using hz.pow 2
    simpa only [add_zero] using (hy.norm.pow 2).add h2
  obtain ⟨M, hM⟩ :=
    exists_le_of_eventually_le_nat (hrhs_tend.eventually (Iic_mem_nhds (lt_add_one (‖y‖ ^ 2))))
  refine exists_norm_le_of_uniform_variationalTikhonovObj_le K (y := y) hkerK hker hker₀ hD hα
    (M := M) fun k ↦ ?_
  have hcomp := K.variationalTikhonovObj_le_two_mul_add (D k) (D k) y (yk k) hα.le (x k)
  have h0 : K.variationalTikhonovObj (D k) (yk k) α (x k) ≤
      K.variationalTikhonovObj (D k) (yk k) α 0 := hmin k (mem_univ (0 : X))
  have hzero : K.variationalTikhonovObj (D k) (yk k) α 0 = (1 / 2 : ℝ) * ‖yk k‖ ^ 2 := by
    simp [variationalTikhonovObj_def]
  rw [sub_self, zero_apply, norm_zero, mul_zero, add_zero] at hcomp
  linarith [hM k]

/-- Subsequential stability at a fixed parameter `0 < α`: under `D k → D₀` with common kernel `V`
disjoint from `ker K` and `yk → y`, the minimizer sequence is bounded and admits a convergent
subsequence. -/
theorem variationalTikhonov_stability_subseq (K : X →L[ℝ] Y) {V : Submodule ℝ X}
    {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z} {y : Y} {yk : ℕ → Y} {α : ℝ} {x : ℕ → X}
    (hkerK : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ V = ⊥)
    (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀))
    (hy : Tendsto yk atTop (𝓝 y)) (hα : 0 < α)
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yk k) α) Set.univ (x k)) :
    ∃ (φ : ℕ → ℕ) (xStar : X), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) :=
  exists_subseq_of_norm_le <| exists_norm_le_of_variationalTikhonov_stability K hkerK hker hker₀ hD
    hy hα hmin

/-- Full-sequence stability at a fixed parameter `0 < α`: when `K.variationalTikhonovObj D₀ y α`
has a unique global minimizer `xStar`, the entire sequence of perturbed minimizers converges to
`xStar`. -/
theorem variationalTikhonov_stability_of_unique (K : X →L[ℝ] Y) {V : Submodule ℝ X}
    {D : ℕ → X →L[ℝ] Z} {D₀ : X →L[ℝ] Z} {y : Y} {yk : ℕ → Y} {α : ℝ} {x : ℕ → X}
    {xStar : X} (hkerK : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ V = ⊥)
    (hker : ∀ k, LinearMap.ker (D k : X →ₗ[ℝ] Z) = V)
    (hker₀ : LinearMap.ker (D₀ : X →ₗ[ℝ] Z) = V) (hD : Tendsto D atTop (𝓝 D₀))
    (hy : Tendsto yk atTop (𝓝 y)) (hα : 0 < α)
    (hmin : ∀ k, IsMinOn (K.variationalTikhonovObj (D k) (yk k) α) Set.univ (x k))
    (huniq : ∀ u : X, IsMinOn (K.variationalTikhonovObj D₀ y α) Set.univ u → u = xStar) :
    Tendsto x atTop (𝓝 xStar) := by
  have hbdd := exists_norm_le_of_variationalTikhonov_stability K hkerK hker hker₀ hD hy hα hmin
  exact tendsto_of_bounded_of_subseq_eq hbdd fun φ b hφ hconv ↦
    huniq b (K.variationalTikhonov_stability_of_subseq hD hy hmin hφ hconv)

end ConvergenceStabilityFiniteDim

/-! ### 7. Positive and Non-Coercive Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private noncomputable def finTwoCoordProj (j : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = j then x j else 0
      map_add' := fun x y ↦ by ext i; by_cases h : i = j <;> simp [h]
      map_smul' := fun c x ↦ by ext i; by_cases h : i = j <;> simp [h] }

private lemma finTwoCoordProj_apply (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    finTwoCoordProj j x i = if i = j then x j else 0 := rfl

/-- Positive nontrivial witness on `EuclideanSpace ℝ (Fin 2)`: the complementary coordinate
projections `K(x₀, x₁) = (x₀, 0)` and `D(x₀, x₁) = (0, x₁)` are both non-injective yet satisfy
`ker K ⊓ ker D = ⊥`; for `y = !₂[1, 0]`, `!₂[1, 0]` is a `D`-minimizing solution, `!₂[1, 1]` is
not, and the variational objective with `α = 1` admits a global minimizer. -/
theorem exists_variationalTikhonov_finTwo_positive_witness :
    ∃ (K D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      ¬ Function.Injective K ∧ ¬ Function.Injective D ∧
      LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊓
        LinearMap.ker (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊥ ∧
      K.IsPenaltyMinSol D !₂[1, 0] !₂[1, 0] ∧
      ¬ K.IsPenaltyMinSol D !₂[1, 0] !₂[1, 1] ∧
      ∃ x_min : EuclideanSpace ℝ (Fin 2),
        IsMinOn (K.variationalTikhonovObj D !₂[1, 0] 1) Set.univ x_min := by
  let K := finTwoCoordProj 0; let D := finTwoCoordProj 1
  have hK_ninj : ¬ Function.Injective K := fun hinj ↦ by
    have heq : K !₂[0, 1] = K !₂[0, 0] := by ext i; fin_cases i <;> simp [K, finTwoCoordProj_apply]
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hinj heq); norm_num at h
  have hD_ninj : ¬ Function.Injective D := fun hinj ↦ by
    have heq : D !₂[1, 0] = D !₂[0, 0] := by ext i; fin_cases i <;> simp [D, finTwoCoordProj_apply]
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hinj heq); norm_num at h
  have hker : LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊓
      LinearMap.ker (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x ⟨hxK, hxD⟩
    have h0 : x 0 = 0 := by
      simpa [K, finTwoCoordProj_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (LinearMap.mem_ker.mp hxK)
    have h1 : x 1 = 0 := by
      simpa [D, finTwoCoordProj_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (LinearMap.mem_ker.mp hxD)
    ext i; fin_cases i <;> simp [h0, h1]
  have hK10 : K !₂[1, 0] = !₂[1, 0] := by ext i; fin_cases i <;> simp [K, finTwoCoordProj_apply]
  have hD10 : D !₂[1, 0] = 0 := by ext i; fin_cases i <;> simp [D, finTwoCoordProj_apply]
  have hsol : K.IsPenaltyMinSol D !₂[1, 0] !₂[1, 0] :=
    ⟨hK10, fun u _ ↦ by rw [hD10, norm_zero]; exact norm_nonneg _⟩
  have hnsol : ¬ K.IsPenaltyMinSol D !₂[1, 0] !₂[1, 1] := fun h ↦ by
    have hle := h.2 !₂[1, 0] hK10; rw [hD10, norm_zero] at hle
    have hzero : D !₂[1, 1] = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    simp [D, finTwoCoordProj_apply] at h1
  exact ⟨K, D, hK_ninj, hD_ninj, hker, hsol, hnsol,
    K.exists_isMinOn_variationalTikhonovObj !₂[1, 0] hker zero_lt_one⟩

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 2)`: taking `D = K` for the coordinate
projection `K(x₀, x₁) = (x₀, 0)` violates `ker K ⊓ ker D = ⊥`, and the variational Tikhonov
objective fails both sublevel boundedness and cocompact coercivity. -/
theorem exists_variationalTikhonov_finTwo_noncoercive_witness :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊓
        LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ ⊥ ∧
      ¬ Tendsto (K.variationalTikhonovObj K !₂[1, 0] 1)
        (cocompact (EuclideanSpace ℝ (Fin 2))) atTop ∧
      ¬ (∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        K.variationalTikhonovObj K !₂[1, 0] 1 x ≤ 1 → ‖x‖ ≤ R) := by
  let K := finTwoCoordProj 0
  have hker_ne : LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊓
      LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ ⊥ := by
    intro hbot
    have hmem : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈
        LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [K, finTwoCoordProj_apply]
    have hbot_mem : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ (⊥ : Submodule ℝ _) :=
      hbot ▸ ⟨hmem, hmem⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ((Submodule.mem_bot ℝ).mp hbot_mem)
    norm_num at h1
  have hunbdd : ¬ (∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      K.variationalTikhonovObj K !₂[1, 0] 1 x ≤ 1 → ‖x‖ ≤ R) := by
    rintro ⟨R, hR⟩
    let t : ℝ := max R 0 + 1; let x : EuclideanSpace ℝ (Fin 2) := !₂[0, t]
    have hKx : K x = 0 := by ext i; fin_cases i <;> simp [K, x, finTwoCoordProj_apply]
    have hynorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hobj : K.variationalTikhonovObj K !₂[1, 0] 1 x ≤ 1 := by
      rw [variationalTikhonovObj_def, hKx, zero_sub, norm_neg, hynorm, norm_zero]; norm_num
    have hxnorm : ‖x‖ = t := by
      have ht : 0 ≤ t := by positivity
      rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two, Real.sqrt_sq ht]
    have hle := hR x hobj; rw [hxnorm] at hle; linarith [le_max_left R 0]
  have hncoerc : ¬ Tendsto (K.variationalTikhonovObj K !₂[1, 0] 1)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop := fun ht ↦ by
    have hev : {x : EuclideanSpace ℝ (Fin 2) | (2 : ℝ) ≤ K.variationalTikhonovObj K !₂[1, 0] 1 x} ∈
        cocompact (EuclideanSpace ℝ (Fin 2)) := ht.eventually (eventually_ge_atTop 2)
    obtain ⟨s, hs_compact, hs_sub⟩ := Filter.mem_cocompact.mp hev
    obtain ⟨R, hR⟩ := hs_compact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    refine hunbdd ⟨R, fun x hx ↦ ?_⟩
    have hxs : x ∈ s := by
      by_contra hnot
      have hge : (2 : ℝ) ≤ K.variationalTikhonovObj K !₂[1, 0] 1 x := hs_sub hnot
      linarith
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hxs
  exact ⟨K, hker_ne, hncoerc, hunbdd⟩

end Witness

end ContinuousLinearMap

