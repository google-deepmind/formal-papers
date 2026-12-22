/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.StrongSmooth

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Arbitrary-Step Gradient Contraction, Finite-Step Residuals, and Optimal Step Size

Coordinate-free contraction bounds for fixed-step gradient descent at arbitrary nonnegative step
sizes `t ≥ 0`, finite-step iterate and fixed-point residual bounds, global minimization of both the
contraction factor and the residual envelope at `t⋆ = 2 / (m + M)`, and Euclidean symmetric
quadratic Hessian specializations on `EuclideanSpace ℝ d`.

## Main declarations

* `Optimization.gradStepContraction`, `Optimization.gradStepContraction_def`,
  `Optimization.gradStepContraction_zero`, `Optimization.gradStepContraction_nonneg`,
  `Optimization.gradStepContraction_eq_one_sub_mul_of_le_two_div`,
  `Optimization.gradStepContraction_eq_mul_sub_one_of_two_div_le`,
  `Optimization.gradStepContraction_lt_one_iff`, `Optimization.gradStepContraction_le_one_iff`:
  worst-case linear contraction factor `max |1 - t * m| |1 - t * M|`, its two-piece closed forms,
  and strict/nonexpansive step-size interval characterizations.
* `Optimization.norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad`,
  `Optimization.lipschitzWith_gradStep_of_nonneg`: arbitrary nonnegative step-size gradient
  contraction and `LipschitzWith` formulation on any real inner product space `E`.
* `Optimization.gradStepIter`, `Optimization.gradStepIter_def`, `Optimization.gradStepIter_zero`,
  `Optimization.gradStepIter_succ`, `Optimization.gradStepIter_fixed`,
  `Optimization.gradStepResidualFactor`, `Optimization.gradStepResidualFactor_def`,
  `Optimization.gradStepResidualFactor_nonneg`, `Optimization.gradStepResidualFactor_succ`,
  `Optimization.norm_gradStepIter_sub_fixed_le`, `Optimization.norm_gradStepIter_succ_sub_le`,
  `Optimization.norm_gradStepIter_sub_pred_le`,
  `Optimization.norm_gradStepIter_sub_pred_le_of_isMin`: fixed-step gradient-descent iterates,
  finite-step distance contraction toward a stationary point, and finite-step consecutive residual
  bounds.
* `Optimization.div_sub_add_le_gradStepContraction`, `Optimization.gradStepContraction_two_div_add`,
  `Optimization.gradStepResidualFactor_two_div_add`,
  `Optimization.gradStepResidualFactor_two_div_add_le`,
  `Optimization.gradStepResidualFactor_two_div_add_mul_le`,
  `Optimization.norm_gradStepIter_two_div_add_sub_fixed_le`,
  `Optimization.norm_gradStepIter_two_div_add_sub_pred_le`: global optimality of the step size
  `t⋆ = 2 / (m + M)` for both the contraction rate and the finite-step residual factor.
* `Optimization.norm_toEuclideanLin_le_of_isSymm`,
  `Optimization.hasFDerivAt_quadratic_toEuclideanLin`,
  `Optimization.strongConvexOn_quadratic_toEuclideanLin`,
  `Optimization.hasLipschitzGrad_quadratic_toEuclideanLin`,
  `Optimization.norm_gradStep_sub_le_of_quadratic_toEuclideanLin`,
  `Optimization.norm_gradStepIter_sub_fixed_le_of_quadratic_toEuclideanLin`,
  `Optimization.norm_gradStepIter_sub_pred_le_of_quadratic_toEuclideanLin`,
  `Optimization.norm_gradStepIter_two_div_add_sub_pred_le_of_quadratic_toEuclideanLin`: Euclidean
  quadratic Hessian specializations for symmetric `P : Matrix d d ℝ`.
* `Optimization.gradStepIter_half_sq_real_eq`,
  `Optimization.exists_real_half_sq_gradResidual_tightness`: closed-form iterate formula and
  tightness/divergence results on `ℝ`.

## References

* Vinit Ranjan, Bartolomeo Stellato, *Verification of first-order methods for parametric
  quadratic optimization*, arXiv:2403.03331 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace Optimization

open TauCeti

/-! ### Scalar contraction factor `gradStepContraction` -/

section ContractionFactor

/-- Worst-case linear gradient-step contraction factor `max |1 - t * m| |1 - t * M|` for strong
convexity modulus `m`, gradient Lipschitz constant `M`, and step size `t`. -/
@[expose] def gradStepContraction (m M t : ℝ) : ℝ :=
  max |1 - t * m| |1 - t * M|

/-- Defining formula for `Optimization.gradStepContraction`. -/
theorem gradStepContraction_def (m M t : ℝ) :
    gradStepContraction m M t = max |1 - t * m| |1 - t * M| :=
  rfl

/-- At zero step size `t = 0`, the gradient-step contraction factor equals `1`. -/
@[simp, grind =]
theorem gradStepContraction_zero (m M : ℝ) : gradStepContraction m M 0 = 1 := by
  simp [gradStepContraction_def]

/-- `Optimization.gradStepContraction m M t` is always nonnegative. -/
@[simp]
theorem gradStepContraction_nonneg (m M t : ℝ) : 0 ≤ gradStepContraction m M t :=
  le_max_of_le_left (abs_nonneg _)

/-- Piecewise evaluation of `Optimization.gradStepContraction` on `[0, 2 / (m + M)]`: when
`0 ≤ m ≤ M` and `0 ≤ t ≤ 2 / (m + M)`, `gradStepContraction m M t = 1 - t * m`. -/
theorem gradStepContraction_eq_one_sub_mul_of_le_two_div {m M t : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M)
    (ht0 : 0 ≤ t) (ht : t ≤ 2 / (m + M)) :
    gradStepContraction m M t = 1 - t * m := by
  have htm : t * m ≤ t * M := mul_le_mul_of_nonneg_left hmM ht0
  have hsum_le : t * (m + M) ≤ 2 := by
    by_cases hsum : m + M = 0
    · have hm0 : m = 0 := by linarith
      have hM0 : M = 0 := by linarith
      simp [hm0, hM0]
    · have hpos : 0 < m + M := lt_of_le_of_ne (add_nonneg hm (hm.trans hmM)) (Ne.symm hsum)
      exact (le_div_iff₀ hpos).1 ht
  have h1m : 0 ≤ 1 - t * m := by nlinarith
  have habs_M : |1 - t * M| ≤ 1 - t * m := abs_le.2 ⟨by nlinarith, by linarith⟩
  rw [gradStepContraction_def, abs_of_nonneg h1m]
  exact max_eq_left habs_M

/-- Piecewise evaluation of `Optimization.gradStepContraction` on `[2 / (m + M), +∞)`: when
`0 ≤ m ≤ M`, `0 < M` (guarding `2 / (m + M)` against `m = M = 0`), and `2 / (m + M) ≤ t`,
`gradStepContraction m M t = t * M - 1`. -/
theorem gradStepContraction_eq_mul_sub_one_of_two_div_le {m M t : ℝ} (hm : 0 ≤ m) (hM : 0 < M)
    (hmM : m ≤ M) (ht : 2 / (m + M) ≤ t) :
    gradStepContraction m M t = t * M - 1 := by
  have hsum_pos : 0 < m + M := add_pos_of_nonneg_of_pos hm hM
  have ht_pos : 0 < t := (div_pos two_pos hsum_pos).trans_le ht
  have hsum_ge : 2 ≤ t * (m + M) := (div_le_iff₀ hsum_pos).1 ht
  have htm : t * m ≤ t * M := mul_le_mul_of_nonneg_left hmM ht_pos.le
  have hM1 : 0 ≤ t * M - 1 := by nlinarith
  have habs_M : |1 - t * M| = t * M - 1 := by
    rw [abs_sub_comm, abs_of_nonneg hM1]
  have habs_m : |1 - t * m| ≤ t * M - 1 := abs_le.2 ⟨by linarith, by nlinarith⟩
  rw [gradStepContraction_def, habs_M]
  exact max_eq_right habs_m

/-- Strict contraction characterization: for `0 < m ≤ M`, `gradStepContraction m M t < 1` if and
only if `0 < t` and `t < 2 / M` (holds for all `t : ℝ`, including `t ≤ 0`). -/
theorem gradStepContraction_lt_one_iff {m M t : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    gradStepContraction m M t < 1 ↔ 0 < t ∧ t < 2 / M := by
  have hM : 0 < M := hm.trans_le hmM
  rw [gradStepContraction_def, max_lt_iff, abs_lt, abs_lt]
  constructor
  · intro ⟨⟨_, htm_pos⟩, ⟨htM_lt, _⟩⟩
    have ht0 : 0 < t := (mul_pos_iff_of_pos_right hm).1 (by linarith)
    have htM : t < 2 / M := (lt_div_iff₀ hM).2 (by linarith)
    exact ⟨ht0, htM⟩
  · intro ⟨ht0, htM⟩
    have htm_pos : 0 < t * m := mul_pos ht0 hm
    have htM_lt : t * M < 2 := (lt_div_iff₀ hM).1 htM
    have htm_le : t * m ≤ t * M := mul_le_mul_of_nonneg_left hmM ht0.le
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Nonexpansive step-size characterization: for `0 < m ≤ M`, `gradStepContraction m M t ≤ 1` if
and only if `0 ≤ t` and `t ≤ 2 / M`. -/
theorem gradStepContraction_le_one_iff {m M t : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    gradStepContraction m M t ≤ 1 ↔ 0 ≤ t ∧ t ≤ 2 / M := by
  have hM : 0 < M := hm.trans_le hmM
  rw [gradStepContraction_def, max_le_iff, abs_le, abs_le]
  constructor
  · intro ⟨⟨_, htm_nn⟩, ⟨htM_le, _⟩⟩
    have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by linarith) hm
    have htM : t ≤ 2 / M := (le_div_iff₀ hM).2 (by linarith)
    exact ⟨ht0, htM⟩
  · intro ⟨ht0, htM⟩
    have htm_nn : 0 ≤ t * m := mul_nonneg ht0 hm.le
    have htM_le : t * M ≤ 2 := (le_div_iff₀ hM).1 htM
    have htm_le : t * m ≤ t * M := mul_le_mul_of_nonneg_left hmM ht0
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end ContractionFactor

/-! ### Arbitrary nonnegative step-size gradient contraction -/

section ArbitraryStepContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Arbitrary nonnegative step-size gradient contraction:** for `0 < m`, `0 < M`, an
`m`-strongly convex potential `f` on `Set.univ` with `M`-Lipschitz gradient `g`, any step size
`0 ≤ t`, and all `x, y : E`,
`‖(x - t • g x) - (y - t • g y)‖ ≤ gradStepContraction m M t * ‖x - y‖`. -/
theorem norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad {m M t : ℝ} {f : E → ℝ}
    {g : E → E} (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad M f g) (ht : 0 ≤ t) (x y : E) :
    ‖(x - t • g x) - (y - t • g y)‖ ≤ gradStepContraction m M t * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hnt : Nontrivial E := ⟨⟨x, y, hxy⟩⟩
    have hmM : m ≤ M := hf.le_of_hasLipschitzGrad hsmooth
    rcases le_total t (2 / (m + M)) with ht_le | hle_t
    · have hbase := norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
        hm hM hf hsmooth ht ht_le x y
      rw [gradStepContraction_eq_one_sub_mul_of_le_two_div hm.le hmM ht ht_le]
      simpa only [mul_comm t m] using hbase
    · have hsum_pos : 0 < m + M := add_pos hm hM
      have hsum_ge : 2 ≤ t * (m + M) := (div_le_iff₀ hsum_pos).1 hle_t
      have hnest := nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hm hM hf hsmooth x y
      have hnest_mul : m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 ≤
          (m + M) * ⟪g x - g y, x - y⟫_ℝ := by
        have hmul := mul_le_mul_of_nonneg_left hnest hsum_pos.le
        have hne : m + M ≠ 0 := hsum_pos.ne'
        have hlhs : (m + M) * (m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2) =
            m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 := by
          field_simp
        rwa [hlhs] at hmul
      have hlip_sq : ‖g x - g y‖ ^ 2 ≤ M ^ 2 * ‖x - y‖ ^ 2 := by
        have hlip := hsmooth.lipschitz x y
        have hnn : 0 ≤ M * ‖x - y‖ := mul_nonneg hM.le (norm_nonneg _)
        nlinarith [norm_nonneg (g x - g y)]
      have hstep_eq : (x - t • g x) - (y - t • g y) = (x - y) - t • (g x - g y) := by
        rw [smul_sub]
        abel
      have hexp : ‖(x - t • g x) - (y - t • g y)‖ ^ 2 =
          ‖x - y‖ ^ 2 - 2 * t * ⟪g x - g y, x - y⟫_ℝ + t ^ 2 * ‖g x - g y‖ ^ 2 := by
        rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht, real_inner_smul_right,
          real_inner_comm, mul_pow]
        ring
      have hterm1 : 0 ≤ t * (t * (m + M) - 2) * (M ^ 2 * ‖x - y‖ ^ 2 - ‖g x - g y‖ ^ 2) :=
        mul_nonneg (mul_nonneg ht (sub_nonneg.2 hsum_ge)) (sub_nonneg.2 hlip_sq)
      have hterm2 : 0 ≤ 2 * t * ((m + M) * ⟪g x - g y, x - y⟫_ℝ -
          (m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2)) :=
        mul_nonneg (mul_nonneg two_pos.le ht) (sub_nonneg.2 hnest_mul)
      have hdiff_mul : (m + M) * (‖(x - t • g x) - (y - t • g y)‖ ^ 2) ≤
          (m + M) * ((t * M - 1) ^ 2 * ‖x - y‖ ^ 2) := by
        rw [hexp]
        linarith
      have hsq : ‖(x - t • g x) - (y - t • g y)‖ ^ 2 ≤ (t * M - 1) ^ 2 * ‖x - y‖ ^ 2 :=
        le_of_mul_le_mul_left hdiff_mul hsum_pos
      have htM_ge : 0 ≤ t * M - 1 := by nlinarith
      have hrhs_nn : 0 ≤ (t * M - 1) * ‖x - y‖ := mul_nonneg htM_ge (norm_nonneg _)
      have hnorm : ‖(x - t • g x) - (y - t • g y)‖ ≤ (t * M - 1) * ‖x - y‖ :=
        (sq_le_sq₀ (norm_nonneg _) hrhs_nn).1 (by simpa [mul_pow] using hsq)
      rwa [gradStepContraction_eq_mul_sub_one_of_two_div_le hm.le hM hmM hle_t]

/-- `LipschitzWith` formulation of
`Optimization.norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad` for every step size
`0 ≤ t`. -/
theorem lipschitzWith_gradStep_of_nonneg {m M t : ℝ} {f : E → ℝ} {g : E → E} (hm : 0 < m)
    (hM : 0 < M) (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad M f g) (ht : 0 ≤ t) :
    LipschitzWith (Real.toNNReal (gradStepContraction m M t)) (fun x ↦ x - t • g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (gradStepContraction_nonneg m M t)]
  exact norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad hm hM hf hsmooth ht x y

end ArbitraryStepContraction

/-! ### Fixed-step gradient iterates and finite-step residual bounds -/

section GradientIter

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Fixed-step gradient-descent iterates `z^{k} = (id - t • g)^{[k]} z₀` on a real module `E`. -/
@[expose] def gradStepIter (g : E → E) (t : ℝ) (z₀ : E) (k : ℕ) : E :=
  Nat.iterate (fun z ↦ z - t • g z) k z₀

/-- Definitional formula for `Optimization.gradStepIter`. -/
theorem gradStepIter_def (g : E → E) (t : ℝ) (z₀ : E) (k : ℕ) :
    gradStepIter g t z₀ k = (fun z ↦ z - t • g z)^[k] z₀ :=
  rfl

/-- At `k = 0`, `Optimization.gradStepIter` returns the initial point `z₀`. -/
@[simp, grind =]
theorem gradStepIter_zero (g : E → E) (t : ℝ) (z₀ : E) :
    gradStepIter g t z₀ 0 = z₀ :=
  rfl

/-- Successor recurrence `gradStepIter g t z₀ (k + 1) = gradStepIter g t z₀ k - t • g (...)`. -/
@[simp, grind =]
theorem gradStepIter_succ (g : E → E) (t : ℝ) (z₀ : E) (k : ℕ) :
    gradStepIter g t z₀ (k + 1) =
      gradStepIter g t z₀ k - t • g (gradStepIter g t z₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Any zero `g zStar = 0` is a fixed point of every iterate `gradStepIter g t zStar k`. -/
theorem gradStepIter_fixed {g : E → E} {zStar : E} (hz : g zStar = 0) (t : ℝ) (k : ℕ) :
    gradStepIter g t zStar k = zStar := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gradStepIter_succ, ih, hz, smul_zero, sub_zero]

end Module

/-- Finite-step fixed-point residual envelope factor
`gradStepContraction m M t ^ (k - 1) * (1 + gradStepContraction m M t)`. -/
@[expose] def gradStepResidualFactor (m M t : ℝ) (k : ℕ) : ℝ :=
  gradStepContraction m M t ^ (k - 1) * (1 + gradStepContraction m M t)

/-- Defining formula for `Optimization.gradStepResidualFactor`. -/
theorem gradStepResidualFactor_def (m M t : ℝ) (k : ℕ) :
    gradStepResidualFactor m M t k =
      gradStepContraction m M t ^ (k - 1) * (1 + gradStepContraction m M t) :=
  rfl

/-- `Optimization.gradStepResidualFactor m M t k` is always nonnegative. -/
@[simp]
theorem gradStepResidualFactor_nonneg (m M t : ℝ) (k : ℕ) :
    0 ≤ gradStepResidualFactor m M t k := by
  have hnn : 0 ≤ gradStepContraction m M t := gradStepContraction_nonneg m M t
  rw [gradStepResidualFactor_def]
  positivity

/-- Successor evaluation of `Optimization.gradStepResidualFactor` at `k + 1` (eliminating `ℕ`
subtraction). -/
@[simp, grind =]
theorem gradStepResidualFactor_succ (m M t : ℝ) (k : ℕ) :
    gradStepResidualFactor m M t (k + 1) =
      gradStepContraction m M t ^ k * (1 + gradStepContraction m M t) := by
  simp [gradStepResidualFactor_def]

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Finite-step fixed-point distance contraction:** for `0 < m`, `0 < M`,
`StrongConvexOn univ m f`, `HasLipschitzGrad M f g`, `g zStar = 0`, and `0 ≤ t`,
`‖gradStepIter g t z₀ k - zStar‖ ≤ gradStepContraction m M t ^ k * ‖z₀ - zStar‖`. -/
theorem norm_gradStepIter_sub_fixed_le {m M t : ℝ} {f : E → ℝ} {g : E → E} (hm : 0 < m)
    (hM : 0 < M) (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad M f g)
    {zStar : E} (hz : g zStar = 0) (ht : 0 ≤ t) (z₀ : E) (k : ℕ) :
    ‖gradStepIter g t z₀ k - zStar‖ ≤ gradStepContraction m M t ^ k * ‖z₀ - zStar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad
      hm hM hf hsmooth ht (gradStepIter g t z₀ k) zStar
    rw [hz, smul_zero, sub_zero, ← gradStepIter_succ] at hstep
    have hmul := mul_le_mul_of_nonneg_left ih (gradStepContraction_nonneg m M t)
    calc
      ‖gradStepIter g t z₀ (k + 1) - zStar‖
          ≤ gradStepContraction m M t * ‖gradStepIter g t z₀ k - zStar‖ := hstep
      _ ≤ gradStepContraction m M t * (gradStepContraction m M t ^ k * ‖z₀ - zStar‖) := hmul
      _ = gradStepContraction m M t ^ (k + 1) * ‖z₀ - zStar‖ := by rw [pow_succ', mul_assoc]

/-- **Successor fixed-point residual bound:** for `0 < m`, `0 < M`, `StrongConvexOn univ m f`,
`HasLipschitzGrad M f g`, `g zStar = 0`, `0 ≤ t`, and `k : ℕ`,
`‖gradStepIter g t z₀ (k + 1) - gradStepIter g t z₀ k‖ ≤`
`gradStepResidualFactor m M t (k + 1) * ‖z₀ - zStar‖`. -/
theorem norm_gradStepIter_succ_sub_le {m M t : ℝ} {f : E → ℝ} {g : E → E} (hm : 0 < m)
    (hM : 0 < M) (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad M f g)
    {zStar : E} (hz : g zStar = 0) (ht : 0 ≤ t) (z₀ : E) (k : ℕ) :
    ‖gradStepIter g t z₀ (k + 1) - gradStepIter g t z₀ k‖ ≤
      gradStepResidualFactor m M t (k + 1) * ‖z₀ - zStar‖ := by
  have htri : ‖gradStepIter g t z₀ (k + 1) - gradStepIter g t z₀ k‖ ≤
      ‖gradStepIter g t z₀ (k + 1) - zStar‖ + ‖gradStepIter g t z₀ k - zStar‖ := by
    have hdiff : gradStepIter g t z₀ (k + 1) - gradStepIter g t z₀ k =
        (gradStepIter g t z₀ (k + 1) - zStar) - (gradStepIter g t z₀ k - zStar) := by
      abel
    rw [hdiff]
    exact norm_sub_le _ _
  have hstep := norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad
    hm hM hf hsmooth ht (gradStepIter g t z₀ k) zStar
  rw [hz, smul_zero, sub_zero, ← gradStepIter_succ] at hstep
  have hfixed := norm_gradStepIter_sub_fixed_le hm hM hf hsmooth hz ht z₀ k
  have h1c : 0 ≤ 1 + gradStepContraction m M t := by
    linarith [gradStepContraction_nonneg m M t]
  have hmul := mul_le_mul_of_nonneg_left hfixed h1c
  calc
    ‖gradStepIter g t z₀ (k + 1) - gradStepIter g t z₀ k‖
        ≤ ‖gradStepIter g t z₀ (k + 1) - zStar‖ + ‖gradStepIter g t z₀ k - zStar‖ := htri
    _ ≤ (1 + gradStepContraction m M t) * ‖gradStepIter g t z₀ k - zStar‖ := by linarith
    _ ≤ (1 + gradStepContraction m M t) * (gradStepContraction m M t ^ k * ‖z₀ - zStar‖) := hmul
    _ = gradStepResidualFactor m M t (k + 1) * ‖z₀ - zStar‖ := by
        rw [gradStepResidualFactor_succ]
        ring

/-- **Finite-step fixed-point residual bound:** for `0 < m`, `0 < M`, `StrongConvexOn univ m f`,
`HasLipschitzGrad M f g`, `g zStar = 0`, `0 ≤ t`, and every `k : ℕ`,
`‖gradStepIter g t z₀ k - gradStepIter g t z₀ (k - 1)‖ ≤`
`gradStepResidualFactor m M t k * ‖z₀ - zStar‖` (holding unconditionally at `k = 0` as well as
for `1 ≤ k`). -/
theorem norm_gradStepIter_sub_pred_le {m M t : ℝ} {f : E → ℝ} {g : E → E} (hm : 0 < m)
    (hM : 0 < M) (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad M f g)
    {zStar : E} (hz : g zStar = 0) (ht : 0 ≤ t) (z₀ : E) (k : ℕ) :
    ‖gradStepIter g t z₀ k - gradStepIter g t z₀ (k - 1)‖ ≤
      gradStepResidualFactor m M t k * ‖z₀ - zStar‖ := by
  cases k with
  | zero =>
    simp only [Nat.zero_sub, sub_self, norm_zero]
    exact mul_nonneg (gradStepResidualFactor_nonneg m M t 0) (norm_nonneg _)
  | succ k =>
    simpa only [Nat.add_sub_cancel] using
      norm_gradStepIter_succ_sub_le hm hM hf hsmooth hz ht z₀ k

/-- Global-minimizer version of `Optimization.norm_gradStepIter_sub_pred_le`, obtaining
`g zStar = 0` from `IsMinOn f univ zStar` via `HasLipschitzGrad.grad_eq_zero_of_isMin`. -/
theorem norm_gradStepIter_sub_pred_le_of_isMin {m M t : ℝ} {f : E → ℝ} {g : E → E} (hm : 0 < m)
    (hM : 0 < M) (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad M f g)
    {zStar : E} (hmin : IsMinOn f univ zStar) (ht : 0 ≤ t) (z₀ : E) (k : ℕ) :
    ‖gradStepIter g t z₀ k - gradStepIter g t z₀ (k - 1)‖ ≤
      gradStepResidualFactor m M t k * ‖z₀ - zStar‖ :=
  norm_gradStepIter_sub_pred_le hm hM hf hsmooth (hsmooth.grad_eq_zero_of_isMin hmin) ht z₀ k

end InnerProduct

end GradientIter

/-! ### Global optimality of `t⋆ = 2 / (m + M)` -/

section OptimalStepSize

/-- **Global lower bound on the contraction factor:** for `0 ≤ m`, `0 < M`, and every `t : ℝ`,
`(M - m) / (M + m) ≤ gradStepContraction m M t`. -/
theorem div_sub_add_le_gradStepContraction {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M) (t : ℝ) :
    (M - m) / (M + m) ≤ gradStepContraction m M t := by
  have hsum_pos : 0 < M + m := add_pos_of_pos_of_nonneg hM hm
  have h1 : 1 - t * m ≤ gradStepContraction m M t :=
    (le_abs_self _).trans (le_max_left _ _)
  have h2 : -(1 - t * M) ≤ gradStepContraction m M t :=
    (neg_le_abs _).trans (le_max_right _ _)
  have hcomb : M - m ≤ (M + m) * gradStepContraction m M t := by
    have hM1 : M * (1 - t * m) ≤ M * gradStepContraction m M t :=
      mul_le_mul_of_nonneg_left h1 hM.le
    have hm2 : m * (-(1 - t * M)) ≤ m * gradStepContraction m M t :=
      mul_le_mul_of_nonneg_left h2 hm
    linarith
  exact (div_le_iff₀ hsum_pos).2 (by simpa [mul_comm] using hcomb)

/-- Attainment of the optimal contraction factor at `t⋆ = 2 / (m + M)`: for `0 ≤ m ≤ M` and
`0 < M`, `gradStepContraction m M (2 / (m + M)) = (M - m) / (M + m)`. -/
theorem gradStepContraction_two_div_add {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M) (hmM : m ≤ M) :
    gradStepContraction m M (2 / (m + M)) = (M - m) / (M + m) := by
  have hsum_pos : 0 < m + M := add_pos_of_nonneg_of_pos hm hM
  rw [gradStepContraction_eq_one_sub_mul_of_le_two_div hm hmM (div_nonneg zero_le_two hsum_pos.le)
    le_rfl]
  have hne : m + M ≠ 0 := hsum_pos.ne'
  have hne' : M + m ≠ 0 := by linarith
  field_simp
  ring

/-- Closed-form evaluation of `Optimization.gradStepResidualFactor` at the optimal step size
`t⋆ = 2 / (m + M)`. -/
theorem gradStepResidualFactor_two_div_add {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M) (hmM : m ≤ M)
    (k : ℕ) :
    gradStepResidualFactor m M (2 / (m + M)) k =
      ((M - m) / (M + m)) ^ (k - 1) * (2 * M / (M + m)) := by
  have hsum_pos : 0 < M + m := add_pos_of_pos_of_nonneg hM hm
  have hne : M + m ≠ 0 := hsum_pos.ne'
  rw [gradStepResidualFactor_def, gradStepContraction_two_div_add hm hM hmM]
  congr 1
  field_simp
  ring

/-- **Global optimality of `t⋆ = 2 / (m + M)` for the residual factor:** for `0 ≤ m ≤ M`,
`0 < M`, every `t : ℝ`, and every `k : ℕ`,
`gradStepResidualFactor m M (2 / (m + M)) k ≤ gradStepResidualFactor m M t k`. -/
theorem gradStepResidualFactor_two_div_add_le {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M) (hmM : m ≤ M)
    (t : ℝ) (k : ℕ) :
    gradStepResidualFactor m M (2 / (m + M)) k ≤ gradStepResidualFactor m M t k := by
  have htau : gradStepContraction m M (2 / (m + M)) ≤ gradStepContraction m M t := by
    rw [gradStepContraction_two_div_add hm hM hmM]
    exact div_sub_add_le_gradStepContraction hm hM t
  have hnn : 0 ≤ gradStepContraction m M (2 / (m + M)) := gradStepContraction_nonneg _ _ _
  have hpow : gradStepContraction m M (2 / (m + M)) ^ (k - 1) ≤
      gradStepContraction m M t ^ (k - 1) := pow_le_pow_left₀ hnn htau _
  have hpow_nn : 0 ≤ gradStepContraction m M (2 / (m + M)) ^ (k - 1) := pow_nonneg hnn _
  have hadd : 1 + gradStepContraction m M (2 / (m + M)) ≤ 1 + gradStepContraction m M t := by
    linarith
  have hadd_nn : 0 ≤ 1 + gradStepContraction m M t := by
    linarith [gradStepContraction_nonneg m M t]
  rw [gradStepResidualFactor_def, gradStepResidualFactor_def]
  exact mul_le_mul hpow hadd (by positivity) (pow_nonneg (gradStepContraction_nonneg _ _ _) _)

/-- Optimal step-size comparison for the fixed-point residual envelope scaled by initial distance
`‖z₀ - zStar‖`. -/
theorem gradStepResidualFactor_two_div_add_mul_le {E : Type*} [SeminormedAddCommGroup E]
    {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M) (hmM : m ≤ M) (t : ℝ) (k : ℕ) (z₀ zStar : E) :
    gradStepResidualFactor m M (2 / (m + M)) k * ‖z₀ - zStar‖ ≤
      gradStepResidualFactor m M t k * ‖z₀ - zStar‖ :=
  mul_le_mul_of_nonneg_right (gradStepResidualFactor_two_div_add_le hm hM hmM t k) (norm_nonneg _)

section OptimalIter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Optimal fixed-point distance contraction at `t⋆ = 2 / (m + M)`:
`‖gradStepIter g (2 / (m + M)) z₀ k - zStar‖ ≤ ((M - m) / (M + m)) ^ k * ‖z₀ - zStar‖`. -/
theorem norm_gradStepIter_two_div_add_sub_fixed_le {m M : ℝ} {f : E → ℝ} {g : E → E}
    (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad M f g)
    {zStar : E} (hz : g zStar = 0) (z₀ : E) (k : ℕ) :
    ‖gradStepIter g (2 / (m + M)) z₀ k - zStar‖ ≤
      ((M - m) / (M + m)) ^ k * ‖z₀ - zStar‖ := by
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim (gradStepIter g (2 / (m + M)) z₀ k) zStar, Subsingleton.elim z₀ zStar]
    simp
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hmM : m ≤ M := hf.le_of_hasLipschitzGrad hsmooth
    have ht0 : 0 ≤ 2 / (m + M) := div_nonneg zero_le_two (add_pos hm hM).le
    have hbase := norm_gradStepIter_sub_fixed_le hm hM hf hsmooth hz ht0 z₀ k
    rwa [gradStepContraction_two_div_add hm.le hM hmM] at hbase

/-- Optimal finite-step consecutive residual bound at `t⋆ = 2 / (m + M)`:
`‖gradStepIter g (2 / (m + M)) z₀ k - gradStepIter g (2 / (m + M)) z₀ (k - 1)‖ ≤`
`((M - m) / (M + m)) ^ (k - 1) * (2 * M / (M + m)) * ‖z₀ - zStar‖`. -/
theorem norm_gradStepIter_two_div_add_sub_pred_le {m M : ℝ} {f : E → ℝ} {g : E → E}
    (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad M f g)
    {zStar : E} (hz : g zStar = 0) (z₀ : E) (k : ℕ) :
    ‖gradStepIter g (2 / (m + M)) z₀ k - gradStepIter g (2 / (m + M)) z₀ (k - 1)‖ ≤
      ((M - m) / (M + m)) ^ (k - 1) * (2 * M / (M + m)) * ‖z₀ - zStar‖ := by
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim (gradStepIter g (2 / (m + M)) z₀ k)
      (gradStepIter g (2 / (m + M)) z₀ (k - 1)), Subsingleton.elim z₀ zStar]
    simp
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hmM : m ≤ M := hf.le_of_hasLipschitzGrad hsmooth
    have ht0 : 0 ≤ 2 / (m + M) := div_nonneg zero_le_two (add_pos hm hM).le
    have hbase := norm_gradStepIter_sub_pred_le hm hM hf hsmooth hz ht0 z₀ k
    rwa [gradStepResidualFactor_two_div_add hm.le hM hmM k] at hbase

end OptimalIter

end OptimalStepSize

/-! ### Euclidean quadratic Hessian specialization -/

section EuclideanQuadratic

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma isSymmetric_toEuclideanLin_of_isSymm {P : Matrix d d ℝ} (hP : P.IsSymm) :
    P.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hP)

/-- Operator norm bound from the Rayleigh-quotient bound for a symmetric matrix: if `P.IsSymm`,
`0 ≤ M`, and `∀ v, |⟪v, P.toEuclideanLin v⟫_ℝ| ≤ M * ‖v‖ ^ 2`, then
`‖P.toEuclideanLin v‖ ≤ M * ‖v‖` for all `v : EuclideanSpace ℝ d`. -/
theorem norm_toEuclideanLin_le_of_isSymm {P : Matrix d d ℝ} (hP : P.IsSymm) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ v : EuclideanSpace ℝ d, |⟪v, P.toEuclideanLin v⟫_ℝ| ≤ M * ‖v‖ ^ 2)
    (v : EuclideanSpace ℝ d) :
    ‖P.toEuclideanLin v‖ ≤ M * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · by_cases hPv : P.toEuclideanLin v = 0
    · simp [hPv, mul_nonneg hM0 (norm_nonneg v)]
    · have hsymm : P.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_of_isSymm hP
      let u : EuclideanSpace ℝ d := ‖v‖ • P.toEuclideanLin v
      let w : EuclideanSpace ℝ d := ‖P.toEuclideanLin v‖ • v
      have hpol : 4 * ⟪u, P.toEuclideanLin w⟫_ℝ =
          ⟪u + w, P.toEuclideanLin (u + w)⟫_ℝ - ⟪u - w, P.toEuclideanLin (u - w)⟫_ℝ := by
        have hwu : ⟪w, P.toEuclideanLin u⟫_ℝ = ⟪u, P.toEuclideanLin w⟫_ℝ := by
          rw [real_inner_comm, hsymm u w]
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        rw [hwu]
        ring
      have huw : ⟪u, P.toEuclideanLin w⟫_ℝ = ‖v‖ * ‖P.toEuclideanLin v‖ ^ 3 := by
        simp only [u, w, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq]
        ring
      have hpar : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) :=
        parallelogram_law_with_norm ℝ u w
      have hu_norm : ‖u‖ ^ 2 = ‖v‖ ^ 2 * ‖P.toEuclideanLin v‖ ^ 2 := by
        simp [u, norm_smul, mul_pow]
      have hw_norm : ‖w‖ ^ 2 = ‖P.toEuclideanLin v‖ ^ 2 * ‖v‖ ^ 2 := by
        simp [w, norm_smul, mul_pow]
      have hplus := (le_abs_self _).trans (hM (u + w))
      have hminus := (neg_le_abs _).trans (hM (u - w))
      have hbound : 4 * (‖v‖ * ‖P.toEuclideanLin v‖ ^ 3) ≤
          4 * (M * ‖v‖ ^ 2 * ‖P.toEuclideanLin v‖ ^ 2) := by
        calc
          4 * (‖v‖ * ‖P.toEuclideanLin v‖ ^ 3)
              = ⟪u + w, P.toEuclideanLin (u + w)⟫_ℝ - ⟪u - w, P.toEuclideanLin (u - w)⟫_ℝ := by
                rw [← huw, hpol]
          _ ≤ M * ‖u + w‖ ^ 2 + M * ‖u - w‖ ^ 2 := add_le_add hplus hminus
          _ = M * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by ring
          _ = M * (2 * (‖u‖ ^ 2 + ‖w‖ ^ 2)) := by rw [hpar]
          _ = 4 * (M * ‖v‖ ^ 2 * ‖P.toEuclideanLin v‖ ^ 2) := by
              rw [hu_norm, hw_norm]
              ring
      have hpos : 0 < 4 * ‖v‖ * ‖P.toEuclideanLin v‖ ^ 2 := by
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
        have hPv_pos : 0 < ‖P.toEuclideanLin v‖ := norm_pos_iff.2 hPv
        positivity
      nlinarith

/-- Fréchet derivative of the Euclidean quadratic potential
`z ↦ (1 / 2) * ⟪z, P.toEuclideanLin z⟫_ℝ + ⟪q, z⟫_ℝ` for symmetric `P : Matrix d d ℝ`. -/
theorem hasFDerivAt_quadratic_toEuclideanLin {P : Matrix d d ℝ} (hP : P.IsSymm)
    (q x : EuclideanSpace ℝ d) :
    HasFDerivAt (fun z : EuclideanSpace ℝ d ↦ (1 / 2 : ℝ) * ⟪z, P.toEuclideanLin z⟫_ℝ + ⟪q, z⟫_ℝ)
      (innerSL ℝ (P.toEuclideanLin x + q)) x := by
  let PL : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d := P.toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ d ↦ ⟪z, PL z⟫_ℝ)
      ((fderivInnerCLM ℝ (x, PL x)).comp ((ContinuousLinearMap.id ℝ _).prod PL)) x :=
    (hasFDerivAt_id x).inner ℝ PL.hasFDerivAt
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ d ↦ (1 / 2 : ℝ) * ⟪z, P.toEuclideanLin z⟫_ℝ)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, PL x)).comp ((ContinuousLinearMap.id ℝ _).prod PL)))
      x :=
    h1.const_mul (1 / 2 : ℝ)
  have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ d ↦ ⟪q, z⟫_ℝ) (innerSL ℝ q) x := by
    have hfun : (fun z : EuclideanSpace ℝ d ↦ ⟪q, z⟫_ℝ) = ⇑(innerSL ℝ q) := rfl
    rw [hfun]
    exact (innerSL ℝ q).hasFDerivAt
  refine (h2.add h3).congr_fderiv ?_
  ext v
  have hsymm : ⟪x, P.toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin x, v⟫_ℝ :=
    (isSymmetric_toEuclideanLin_of_isSymm hP x v).symm
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, inner_add_left, smul_eq_mul, PL, LinearMap.coe_toContinuousLinearMap']
  rw [hsymm, real_inner_comm v (P.toEuclideanLin x)]
  ring

/-- Strong convexity of the Euclidean quadratic potential
`z ↦ (1 / 2) * ⟪z, P.toEuclideanLin z⟫_ℝ + ⟪q, z⟫_ℝ` when `P` is symmetric and satisfies
`∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ`. -/
theorem strongConvexOn_quadratic_toEuclideanLin {P : Matrix d d ℝ} (hP : P.IsSymm) {m : ℝ}
    (hm : ∀ v : EuclideanSpace ℝ d, m * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ)
    (q : EuclideanSpace ℝ d) :
    StrongConvexOn univ m
      (fun z : EuclideanSpace ℝ d ↦ (1 / 2 : ℝ) * ⟪z, P.toEuclideanLin z⟫_ℝ + ⟪q, z⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : ⟪x, P.toEuclideanLin y⟫_ℝ = ⟪y, P.toEuclideanLin x⟫_ℝ :=
    (isSymmetric_toEuclideanLin_of_isSymm hP x y).symm.trans (real_inner_comm _ _)
  have hquad : ⟪a • x + b • y, P.toEuclideanLin (a • x + b • y)⟫_ℝ =
      a * ⟪x, P.toEuclideanLin x⟫_ℝ + b * ⟪y, P.toEuclideanLin y⟫_ℝ -
        a * b * ⟪x - y, P.toEuclideanLin (x - y)⟫_ℝ := by
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [hsymm]
    ring
  have hlin : ⟪q, a • x + b • y⟫_ℝ = a * ⟪q, x⟫_ℝ + b * ⟪q, y⟫_ℝ := by
    simp [inner_add_right, inner_smul_right]
  have hlow := hm (x - y)
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  have hmul : a * b * (m * ‖x - y‖ ^ 2) ≤ a * b * ⟪x - y, P.toEuclideanLin (x - y)⟫_ℝ :=
    mul_le_mul_of_nonneg_left hlow hab_nn
  simp only [smul_eq_mul]
  rw [hquad, hlin]
  linarith

/-- Gradient Lipschitz smoothness (`HasLipschitzGrad M`) of the Euclidean quadratic potential
`z ↦ (1 / 2) * ⟪z, P.toEuclideanLin z⟫_ℝ + ⟪q, z⟫_ℝ` with gradient
`z ↦ P.toEuclideanLin z + q`. -/
theorem hasLipschitzGrad_quadratic_toEuclideanLin {P : Matrix d d ℝ} (hP : P.IsSymm) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ v : EuclideanSpace ℝ d, |⟪v, P.toEuclideanLin v⟫_ℝ| ≤ M * ‖v‖ ^ 2)
    (q : EuclideanSpace ℝ d) :
    HasLipschitzGrad M
      (fun z : EuclideanSpace ℝ d ↦ (1 / 2 : ℝ) * ⟪z, P.toEuclideanLin z⟫_ℝ + ⟪q, z⟫_ℝ)
      (fun z : EuclideanSpace ℝ d ↦ P.toEuclideanLin z + q) := by
  refine ⟨hM0, fun x ↦ hasFDerivAt_quadratic_toEuclideanLin hP q x, fun x y ↦ ?_⟩
  have hdiff : (P.toEuclideanLin x + q) - (P.toEuclideanLin y + q) = P.toEuclideanLin (x - y) := by
    rw [map_sub]
    abel
  rw [hdiff]
  exact norm_toEuclideanLin_le_of_isSymm hP hM0 hM (x - y)

private lemma abs_inner_le_of_bounds {P : Matrix d d ℝ} {m M : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ v : EuclideanSpace ℝ d, m * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ)
    (hM : ∀ v : EuclideanSpace ℝ d, ⟪v, P.toEuclideanLin v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (v : EuclideanSpace ℝ d) :
    |⟪v, P.toEuclideanLin v⟫_ℝ| ≤ M * ‖v‖ ^ 2 := by
  have hnn : 0 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ := (mul_nonneg hm0 (sq_nonneg _)).trans (hm v)
  rw [abs_of_nonneg hnn]
  exact hM v

/-- **Euclidean quadratic arbitrary-step contraction:** for symmetric `P : Matrix d d ℝ` with
`0 < m`, `0 < M`, and `∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ ≤ M * ‖v‖ ^ 2`, the gradient
step `z ↦ z - t • (P.toEuclideanLin z + q)` contracts by `gradStepContraction m M t` for every
`0 ≤ t`. -/
theorem norm_gradStep_sub_le_of_quadratic_toEuclideanLin {P : Matrix d d ℝ} (hP : P.IsSymm)
    {m M t : ℝ} (hm0 : 0 < m) (hM0 : 0 < M)
    (hm : ∀ v : EuclideanSpace ℝ d, m * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ)
    (hM : ∀ v : EuclideanSpace ℝ d, ⟪v, P.toEuclideanLin v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (ht : 0 ≤ t) (q x y : EuclideanSpace ℝ d) :
    ‖(x - t • (P.toEuclideanLin x + q)) - (y - t • (P.toEuclideanLin y + q))‖ ≤
      gradStepContraction m M t * ‖x - y‖ :=
  norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad hm0 hM0
    (strongConvexOn_quadratic_toEuclideanLin hP hm q)
    (hasLipschitzGrad_quadratic_toEuclideanLin hP hM0.le
      (abs_inner_le_of_bounds hm0.le hm hM) q)
    ht x y

/-- **Euclidean quadratic finite-step distance contraction:** at any stationary point `zStar` with
`P.toEuclideanLin zStar + q = 0`,
`‖gradStepIter (fun z ↦ P.toEuclideanLin z + q) t z₀ k - zStar‖ ≤`
`gradStepContraction m M t ^ k * ‖z₀ - zStar‖`. -/
theorem norm_gradStepIter_sub_fixed_le_of_quadratic_toEuclideanLin {P : Matrix d d ℝ}
    (hP : P.IsSymm) {m M t : ℝ} (hm0 : 0 < m) (hM0 : 0 < M)
    (hm : ∀ v : EuclideanSpace ℝ d, m * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ)
    (hM : ∀ v : EuclideanSpace ℝ d, ⟪v, P.toEuclideanLin v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    {q zStar : EuclideanSpace ℝ d} (hz : P.toEuclideanLin zStar + q = 0) (ht : 0 ≤ t)
    (z₀ : EuclideanSpace ℝ d) (k : ℕ) :
    ‖gradStepIter (fun z ↦ P.toEuclideanLin z + q) t z₀ k - zStar‖ ≤
      gradStepContraction m M t ^ k * ‖z₀ - zStar‖ :=
  norm_gradStepIter_sub_fixed_le hm0 hM0
    (strongConvexOn_quadratic_toEuclideanLin hP hm q)
    (hasLipschitzGrad_quadratic_toEuclideanLin hP hM0.le
      (abs_inner_le_of_bounds hm0.le hm hM) q)
    hz ht z₀ k

/-- **Euclidean quadratic finite-step residual bound:** for any `k : ℕ`, `0 ≤ t`, and stationary
point `zStar` with `P.toEuclideanLin zStar + q = 0`,
`‖gradStepIter (fun z ↦ P.toEuclideanLin z + q) t z₀ k -`
`gradStepIter (fun z ↦ P.toEuclideanLin z + q) t z₀ (k - 1)‖ ≤`
`gradStepResidualFactor m M t k * ‖z₀ - zStar‖`. -/
theorem norm_gradStepIter_sub_pred_le_of_quadratic_toEuclideanLin {P : Matrix d d ℝ}
    (hP : P.IsSymm) {m M t : ℝ} (hm0 : 0 < m) (hM0 : 0 < M)
    (hm : ∀ v : EuclideanSpace ℝ d, m * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ)
    (hM : ∀ v : EuclideanSpace ℝ d, ⟪v, P.toEuclideanLin v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    {q zStar : EuclideanSpace ℝ d} (hz : P.toEuclideanLin zStar + q = 0) (ht : 0 ≤ t)
    (z₀ : EuclideanSpace ℝ d) (k : ℕ) :
    ‖gradStepIter (fun z ↦ P.toEuclideanLin z + q) t z₀ k -
        gradStepIter (fun z ↦ P.toEuclideanLin z + q) t z₀ (k - 1)‖ ≤
      gradStepResidualFactor m M t k * ‖z₀ - zStar‖ :=
  norm_gradStepIter_sub_pred_le hm0 hM0
    (strongConvexOn_quadratic_toEuclideanLin hP hm q)
    (hasLipschitzGrad_quadratic_toEuclideanLin hP hM0.le
      (abs_inner_le_of_bounds hm0.le hm hM) q)
    hz ht z₀ k

/-- **Euclidean quadratic optimal-step residual bound:** at `t⋆ = 2 / (m + M)`,
`‖gradStepIter (fun z ↦ P.toEuclideanLin z + q) (2 / (m + M)) z₀ k -`
`gradStepIter (fun z ↦ P.toEuclideanLin z + q) (2 / (m + M)) z₀ (k - 1)‖ ≤`
`((M - m) / (M + m)) ^ (k - 1) * (2 * M / (M + m)) * ‖z₀ - zStar‖`. -/
theorem norm_gradStepIter_two_div_add_sub_pred_le_of_quadratic_toEuclideanLin {P : Matrix d d ℝ}
    (hP : P.IsSymm) {m M : ℝ} (hm0 : 0 < m) (hM0 : 0 < M)
    (hm : ∀ v : EuclideanSpace ℝ d, m * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ)
    (hM : ∀ v : EuclideanSpace ℝ d, ⟪v, P.toEuclideanLin v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    {q zStar : EuclideanSpace ℝ d} (hz : P.toEuclideanLin zStar + q = 0)
    (z₀ : EuclideanSpace ℝ d) (k : ℕ) :
    ‖gradStepIter (fun z ↦ P.toEuclideanLin z + q) (2 / (m + M)) z₀ k -
        gradStepIter (fun z ↦ P.toEuclideanLin z + q) (2 / (m + M)) z₀ (k - 1)‖ ≤
      ((M - m) / (M + m)) ^ (k - 1) * (2 * M / (M + m)) * ‖z₀ - zStar‖ :=
  norm_gradStepIter_two_div_add_sub_pred_le hm0 hM0
    (strongConvexOn_quadratic_toEuclideanLin hP hm q)
    (hasLipschitzGrad_quadratic_toEuclideanLin hP hM0.le
      (abs_inner_le_of_bounds hm0.le hm hM) q)
    hz z₀ k

end EuclideanQuadratic

/-! ### Tightness and divergence examples -/

section Examples

/-- Closed-form iterate formula for gradient descent on `f(x) = (1 / 2) * x ^ 2` (`g = id`) on
`ℝ`: `gradStepIter id t z₀ k = (1 - t) ^ k * z₀`. -/
theorem gradStepIter_half_sq_real_eq (t z₀ : ℝ) (k : ℕ) :
    gradStepIter (id : ℝ → ℝ) t z₀ k = (1 - t) ^ k * z₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gradStepIter_succ, ih, id_eq, smul_eq_mul, pow_succ']
    ring

/-- **Tightness and divergence example on `ℝ` (`f(x) = (1 / 2) * x ^ 2`, `m = M = 1`):**
starting from `z₀ = 1` around `zStar = 0`:
1. `f` is `1`-strongly convex and `1`-smooth with gradient `id` and `id 0 = 0`;
2. distance contraction is exact for all `t ≥ 0` and all `k : ℕ`;
3. at `t⋆ = 2 / (1 + 1) = 1`, `gradStepContraction 1 1 1 = 0` and the one-step residual achieves
   equality `1 = gradStepResidualFactor 1 1 1 1 * ‖1 - 0‖`;
4. for `t = 3 / 2 ∈ (0, 2)`, `gradStepContraction 1 1 (3 / 2) = 1 / 2 < 1` and the finite-step
   residual bound is attained with exact equality for every `k ≥ 1`;
5. for `t = 3 > 2`, `1 < gradStepContraction 1 1 3 = 2` and `‖gradStepIter id 3 1 k - 0‖ = 2 ^ k`
   diverges exponentially (`‖1 - 0‖ < ‖gradStepIter id 3 1 k - 0‖` for `1 ≤ k`). -/
theorem exists_real_half_sq_gradResidual_tightness :
    StrongConvexOn univ (1 : ℝ) (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) ∧
      HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) id ∧
      (id : ℝ → ℝ) 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ k : ℕ,
        ‖gradStepIter (id : ℝ → ℝ) t 1 k - 0‖ =
          gradStepContraction 1 1 t ^ k * ‖(1 : ℝ) - 0‖) ∧
      (gradStepContraction 1 1 (2 / (1 + 1)) = 0 ∧
        ‖gradStepIter (id : ℝ → ℝ) (2 / (1 + 1)) 1 1 -
            gradStepIter (id : ℝ → ℝ) (2 / (1 + 1)) 1 0‖ =
          gradStepResidualFactor 1 1 (2 / (1 + 1)) 1 * ‖(1 : ℝ) - 0‖) ∧
      (gradStepContraction 1 1 (3 / 2) = 1 / 2 ∧
        ∀ k : ℕ, ‖gradStepIter (id : ℝ → ℝ) (3 / 2) 1 (k + 1) -
            gradStepIter (id : ℝ → ℝ) (3 / 2) 1 k‖ =
          gradStepResidualFactor 1 1 (3 / 2) (k + 1) * ‖(1 : ℝ) - 0‖) ∧
      (1 < gradStepContraction 1 1 3 ∧
        ∀ k : ℕ, 1 ≤ k → ‖(1 : ℝ) - 0‖ < ‖gradStepIter (id : ℝ → ℝ) 3 1 k - 0‖) := by
  have heq : (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) = fun x : ℝ ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 := by
    ext x
    simp
  have heq' : (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) = fun x : ℝ ↦ ‖x‖ ^ 2 / 2 := by
    ext x
    simp [div_eq_inv_mul]
  refine ⟨heq ▸ strongConvexOn_half_mul_norm_sq 1,
    heq' ▸ (hasLipschitzGrad_half_norm_sq (E := ℝ)), rfl, ?_, ?_, ?_, ?_⟩
  · intro t _ k
    rw [gradStepIter_half_sq_real_eq, sub_zero, sub_zero, mul_one, norm_pow,
      gradStepContraction_def]
    simp
  · refine ⟨by norm_num [gradStepContraction_def], ?_⟩
    rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num]
    simp [gradStepContraction_def]
  · refine ⟨by norm_num [gradStepContraction_def], fun k ↦ ?_⟩
    rw [gradStepIter_half_sq_real_eq, gradStepIter_half_sq_real_eq,
      gradStepResidualFactor_succ, gradStepContraction_def]
    simp only [mul_one, sub_zero, norm_one, max_self, Real.norm_eq_abs]
    have hdiff : ((1 : ℝ) - 3 / 2) ^ (k + 1) - ((1 : ℝ) - 3 / 2) ^ k =
        (-(3 / 2 : ℝ)) * (-(1 / 2 : ℝ)) ^ k := by
      rw [pow_succ']
      ring
    rw [hdiff, abs_mul, abs_pow]
    norm_num
    ring
  · refine ⟨by norm_num [gradStepContraction_def], fun k hk ↦ ?_⟩
    rw [gradStepIter_half_sq_real_eq, sub_zero, sub_zero, mul_one, norm_one,
      Real.norm_eq_abs, abs_pow]
    have htwo : |(1 : ℝ) - 3| = 2 := by norm_num
    rw [htwo]
    have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk
    linarith

end Examples

end Optimization
