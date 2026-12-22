/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Adjacent-Categories Ordinal Logit Model and Paired-Comparison Estimation

This module develops the analytical, convex-optimization, and symmetry properties of the
one-parameter adjacent-categories (multinomial logistic) exponential family and ridge-regularized
paired-comparison estimation over `EuclideanSpace ℝ ι`:

1. **Adjacent-categories model (`PaperLib.ProbabilityTheory.adjacentCategoryProb`,
   `PaperLib.ProbabilityTheory.adjacentCategoryLogLik`,
   `PaperLib.ProbabilityTheory.adjacentCategoryMean`,
   `PaperLib.ProbabilityTheory.adjacentCategoryVar`)**: multinomial softmax probabilities
   $P_y(z) = e^{\alpha_y + \delta_y z} / \sum_{l \in s} e^{\alpha_l + \delta_l z}$, log-likelihood
   $\ell_y(z) = \alpha_y + \delta_y z - \log \sum_{l \in s} e^{\alpha_l + \delta_l z}$, linear
   adjacent log-odds, additive intercept shift invariance, and first/second derivatives
   $\dot\ell_y(z) = \delta_y - G(z)$, $\dot P_y(z) = P_y(z)(\delta_y - G(z))$, and
   $\dot G(z) = \mathrm{Var}[\delta_Y \mid z]$.
2. **Monotonicity, Lipschitz gradient, and convexity**: strict monotonicity of the expected score
   $G(z)$ and global strict convexity of $-\ell_y(z)$ whenever $\delta$ is non-constant on $s$,
   together with global convexity of $-\ell_y(z)$ via `Finset.convexOn_univ_logSumExp` and the
   global Lipschitz bound on $G$.
3. **Ridge-regularized paired-comparison optimization
   (`PaperLib.ProbabilityTheory.ridgePairedLoss`)**: global $\gamma$-strong convexity, exact
   Hilbert-space Fréchet gradient `PaperLib.ProbabilityTheory.ridgePairedLossGrad`, first-order
   stationarity characterization, and unique unconstrained global minimization on
   `EuclideanSpace ℝ ι` for $\gamma > 0$.
4. **Sharpness and ternary cases**: explicit ternary `(0, 1/2, 1)` variance positivity and strict
   monotonicity of $G$, together with constant-slope variance vanishing and $\gamma = 0$
   non-uniqueness counterexamples.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.adjacentCategoryProb`: multinomial adjacent-categories softmax
  probabilities.
- `PaperLib.ProbabilityTheory.adjacentCategoryLogLik`: adjacent-categories log-likelihood.
- `PaperLib.ProbabilityTheory.adjacentCategoryMean`: expected score under the adjacent-categories
  model.
- `PaperLib.ProbabilityTheory.adjacentCategoryVar`: score variance under the adjacent-categories
  model.
- `PaperLib.ProbabilityTheory.ridgePairedLoss`: ridge-penalized paired-comparison loss on
  `EuclideanSpace ℝ ι`.
- `PaperLib.ProbabilityTheory.ridgePairedLossGrad`: Euclidean Fréchet gradient of
  `ridgePairedLoss`.

## Main results

- `PaperLib.ProbabilityTheory.adjacentCategoryProb_add_const`,
  `PaperLib.ProbabilityTheory.adjacentCategoryProb_pos`,
  `PaperLib.ProbabilityTheory.sum_adjacentCategoryProb`,
  `PaperLib.ProbabilityTheory.adjacentCategoryLogLik_eq_log_adjacentCategoryProb`,
  `PaperLib.ProbabilityTheory.log_adjacentCategoryProb_div`: shift invariance, normalization, and
  linear log-odds identities.
- `PaperLib.ProbabilityTheory.hasDerivAt_logSumExp_affine`,
  `PaperLib.ProbabilityTheory.hasDerivAt_adjacentCategoryLogLik`,
  `PaperLib.ProbabilityTheory.hasDerivAt_adjacentCategoryProb`,
  `PaperLib.ProbabilityTheory.hasDerivAt_adjacentCategoryMean`,
  `PaperLib.ProbabilityTheory.adjacentCategoryVar_pos`,
  `PaperLib.ProbabilityTheory.strictMono_adjacentCategoryMean`,
  `PaperLib.ProbabilityTheory.abs_adjacentCategoryMean_sub_le`,
  `PaperLib.ProbabilityTheory.convexOn_univ_neg_adjacentCategoryLogLik`,
  `PaperLib.ProbabilityTheory.strictConvexOn_univ_neg_adjacentCategoryLogLik`: derivatives,
  variance positivity, strict monotonicity, Lipschitz modulus, and convexity.
- `PaperLib.ProbabilityTheory.convexOn_univ_sum_pairedLoss`,
  `PaperLib.ProbabilityTheory.strongConvexOn_univ_ridgePairedLoss`,
  `PaperLib.ProbabilityTheory.hasGradientAt_ridgePairedLoss`,
  `PaperLib.ProbabilityTheory.isMinOn_univ_ridgePairedLoss_iff`,
  `PaperLib.ProbabilityTheory.existsUnique_isMinOn_univ_ridgePairedLoss`: strong convexity,
  Fréchet gradient, stationarity, and unique global minimization for ridge-regularized paired
  comparison.
- `PaperLib.ProbabilityTheory.adjacentCategoryVar_ternary_pos`,
  `PaperLib.ProbabilityTheory.strictMono_adjacentCategoryMean_ternary`,
  `PaperLib.ProbabilityTheory.adjacentCategoryVar_const_eq_zero`,
  `PaperLib.ProbabilityTheory.not_strictMono_adjacentCategoryMean_const`,
  `PaperLib.ProbabilityTheory.not_existsUnique_isMinOn_ridgePairedLoss_zero`: ternary positivity
  and sharpness results.

## References

- L. A. Goodman, *Simple Models for the Analysis of Association in Cross-Classifications Having
  Ordered Categories*, Journal of the American Statistical Association 74(367), 537–552, 1979.
  DOI: 10.1080/01621459.1979.10481650.
- A. Agresti, *Categorical Data Analysis*, 2nd ed., John Wiley & Sons, 2002.
  DOI: 10.1002/0471249688.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  DOI: 10.1017/cbo9780511804441.
* Leszek Szczecinski, *Ranking by points and ordinal models*, arXiv:2608.23859 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Finset
open scoped BigOperators RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Adjacent-categories exponential family probabilities and log-likelihoods -/

section AdjacentCategories

variable {ι : Type*}

/-- Multinomial adjacent-categories probability
`exp (α y + δ y * z) / ∑ l ∈ s, exp (α l + δ l * z)` at linear predictor slope `δ` and
intercepts `α`. Evaluates to `0` on `s = ∅`. -/
noncomputable def adjacentCategoryProb (s : Finset ι) (α δ : ι → ℝ) (z : ℝ) (y : ι) : ℝ :=
  s.softmax (fun l ↦ α l + δ l * z) y

/-- Definitional expansion of `PaperLib.ProbabilityTheory.adjacentCategoryProb`. -/
theorem adjacentCategoryProb_def (s : Finset ι) (α δ : ι → ℝ) (z : ℝ) (y : ι) :
    adjacentCategoryProb s α δ z y = s.softmax (fun l ↦ α l + δ l * z) y := by
  rfl

/-- Adjacent-categories log-likelihood
`α y + δ y * z - s.logSumExp (fun l ↦ α l + δ l * z)`. -/
noncomputable def adjacentCategoryLogLik (s : Finset ι) (α δ : ι → ℝ) (y : ι) (z : ℝ) : ℝ :=
  α y + δ y * z - s.logSumExp (fun l ↦ α l + δ l * z)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.adjacentCategoryLogLik`. -/
theorem adjacentCategoryLogLik_def (s : Finset ι) (α δ : ι → ℝ) (y : ι) (z : ℝ) :
    adjacentCategoryLogLik s α δ y z =
      α y + δ y * z - s.logSumExp (fun l ↦ α l + δ l * z) := by
  rfl

/-- Expected score `∑ l ∈ s, δ l * adjacentCategoryProb s α δ z l` under the adjacent-categories
model. -/
noncomputable def adjacentCategoryMean (s : Finset ι) (α δ : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ l ∈ s, δ l * adjacentCategoryProb s α δ z l

/-- Definitional expansion of `PaperLib.ProbabilityTheory.adjacentCategoryMean`. -/
theorem adjacentCategoryMean_def (s : Finset ι) (α δ : ι → ℝ) (z : ℝ) :
    adjacentCategoryMean s α δ z = ∑ l ∈ s, δ l * adjacentCategoryProb s α δ z l := by
  rfl

/-- Score variance
`∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l - adjacentCategoryMean s α δ z) ^ 2`
under the adjacent-categories model. -/
noncomputable def adjacentCategoryVar (s : Finset ι) (α δ : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l - adjacentCategoryMean s α δ z) ^ 2

/-- Definitional expansion of `PaperLib.ProbabilityTheory.adjacentCategoryVar`. -/
theorem adjacentCategoryVar_def (s : Finset ι) (α δ : ι → ℝ) (z : ℝ) :
    adjacentCategoryVar s α δ z =
      ∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l - adjacentCategoryMean s α δ z) ^ 2 := by
  rfl

@[simp, grind =]
theorem adjacentCategoryProb_empty (α δ : ι → ℝ) (z : ℝ) (y : ι) :
    adjacentCategoryProb (∅ : Finset ι) α δ z y = 0 := by
  simp [adjacentCategoryProb_def]

@[simp]
theorem adjacentCategoryProb_add_const (s : Finset ι) (α δ : ι → ℝ) (c z : ℝ) :
    adjacentCategoryProb s (fun l ↦ α l + c) δ z = adjacentCategoryProb s α δ z := by
  ext y
  have hfun : (fun l ↦ α l + c + δ l * z) = fun l ↦ (α l + δ l * z) + c := by
    ext l
    ring
  simp [adjacentCategoryProb_def, hfun]

/-- Shifting all intercepts `α l` by a constant `c` preserves `adjacentCategoryLogLik` when `s`
is nonempty. -/
theorem adjacentCategoryLogLik_add_const {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ)
    (c : ℝ) (y : ι) (z : ℝ) :
    adjacentCategoryLogLik s (fun l ↦ α l + c) δ y z = adjacentCategoryLogLik s α δ y z := by
  have hfun : (fun l ↦ α l + c + δ l * z) = fun l ↦ (α l + δ l * z) + c := by
    ext l
    ring
  rw [adjacentCategoryLogLik_def, adjacentCategoryLogLik_def, hfun, s.logSumExp_add_const hs]
  ring

/-- Every adjacent-categories probability is nonnegative. -/
theorem adjacentCategoryProb_nonneg (s : Finset ι) (α δ : ι → ℝ) (z : ℝ) (y : ι) :
    0 ≤ adjacentCategoryProb s α δ z y :=
  s.softmax_nonneg _ y

/-- On a nonempty finite set `s`, every adjacent-categories probability is strictly positive. -/
theorem adjacentCategoryProb_pos {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ) (z : ℝ) (y : ι) :
    0 < adjacentCategoryProb s α δ z y :=
  s.softmax_pos hs _ y

/-- For every `y ∈ s`, `adjacentCategoryProb s α δ z y ≤ 1`. -/
theorem adjacentCategoryProb_le_one {s : Finset ι} (α δ : ι → ℝ) (z : ℝ) {y : ι} (hy : y ∈ s) :
    adjacentCategoryProb s α δ z y ≤ 1 :=
  s.softmax_le_one _ hy

/-- Adjacent-categories probabilities sum to `1` over any nonempty finite set `s`. -/
@[simp, grind =]
theorem sum_adjacentCategoryProb {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ) (z : ℝ) :
    ∑ y ∈ s, adjacentCategoryProb s α δ z y = 1 :=
  s.sum_softmax hs _

/-- On a nonempty finite set `s`, `adjacentCategoryLogLik` equals
`Real.log (adjacentCategoryProb s α δ z y)`. -/
theorem adjacentCategoryLogLik_eq_log_adjacentCategoryProb {s : Finset ι} (hs : s.Nonempty)
    (α δ : ι → ℝ) (y : ι) (z : ℝ) :
    adjacentCategoryLogLik s α δ y z = Real.log (adjacentCategoryProb s α δ z y) :=
  (s.log_softmax hs (fun l ↦ α l + δ l * z) y).symm

/-- Adjacent-categories probabilities satisfy `adjacentCategoryLogLik s α δ y z ≤ 0` when `y ∈ s`.
-/
theorem adjacentCategoryLogLik_nonpos {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ) {y : ι}
    (hy : y ∈ s) (z : ℝ) :
    adjacentCategoryLogLik s α δ y z ≤ 0 := by
  rw [adjacentCategoryLogLik_eq_log_adjacentCategoryProb hs]
  exact Real.log_nonpos (adjacentCategoryProb_nonneg s α δ z y)
    (adjacentCategoryProb_le_one α δ z hy)

/-- Adjacent-categories log-odds between outcomes `y₁, y₂` are affine in `z`:
`Real.log (P y₁ z / P y₂ z) = (α y₁ - α y₂) + (δ y₁ - δ y₂) * z`. -/
theorem log_adjacentCategoryProb_div {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ)
    (y₁ y₂ : ι) (z : ℝ) :
    Real.log (adjacentCategoryProb s α δ z y₁ / adjacentCategoryProb s α δ z y₂) =
      (α y₁ - α y₂) + (δ y₁ - δ y₂) * z := by
  have hp₁ : adjacentCategoryProb s α δ z y₁ ≠ 0 := (adjacentCategoryProb_pos hs α δ z y₁).ne'
  have hp₂ : adjacentCategoryProb s α δ z y₂ ≠ 0 := (adjacentCategoryProb_pos hs α δ z y₂).ne'
  rw [Real.log_div hp₁ hp₂, ← adjacentCategoryLogLik_eq_log_adjacentCategoryProb hs,
    ← adjacentCategoryLogLik_eq_log_adjacentCategoryProb hs,
    adjacentCategoryLogLik_def, adjacentCategoryLogLik_def]
  ring

/-- Shifting `α l` by `c` preserves `adjacentCategoryMean`. -/
theorem adjacentCategoryMean_add_const (s : Finset ι) (α δ : ι → ℝ) (c z : ℝ) :
    adjacentCategoryMean s (fun l ↦ α l + c) δ z = adjacentCategoryMean s α δ z := by
  simp [adjacentCategoryMean_def]

/-! ### Derivatives, strict monotonicity, Lipschitz bound, and convexity -/

private lemma hasDerivAt_sum_exp_affine (s : Finset ι) (α δ : ι → ℝ) (z : ℝ) :
    HasDerivAt (fun t ↦ ∑ l ∈ s, Real.exp (α l + δ l * t))
      (∑ l ∈ s, δ l * Real.exp (α l + δ l * z)) z := by
  have hterm (l : ι) :
      HasDerivAt (fun t ↦ Real.exp (α l + δ l * t)) (δ l * Real.exp (α l + δ l * z)) z := by
    have hlin : HasDerivAt (fun t ↦ α l + δ l * t) (δ l) z := by
      simpa using (hasDerivAt_id' z).const_mul (δ l) |>.const_add (α l)
    simpa only [mul_comm (Real.exp (α l + δ l * z)) (δ l)] using hlin.exp
  simpa using HasDerivAt.fun_sum (u := s) (fun l _ ↦ hterm l)

/-- Derivative of the affine log-sum-exp partition function:
`d/dz (s.logSumExp (fun l ↦ α l + δ l * z)) = adjacentCategoryMean s α δ z`. -/
theorem hasDerivAt_logSumExp_affine {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ) (z : ℝ) :
    HasDerivAt (fun t ↦ s.logSumExp (fun l ↦ α l + δ l * t))
      (adjacentCategoryMean s α δ z) z := by
  have hD_pos : 0 < ∑ l ∈ s, Real.exp (α l + δ l * z) := s.sum_exp_pos hs _
  have hlog := (hasDerivAt_sum_exp_affine s α δ z).log hD_pos.ne'
  have heq : (fun t ↦ s.logSumExp (fun l ↦ α l + δ l * t)) =
      fun t ↦ Real.log (∑ l ∈ s, Real.exp (α l + δ l * t)) :=
    funext fun t ↦ s.logSumExp_def _
  rw [heq]
  convert hlog using 1
  rw [adjacentCategoryMean_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [adjacentCategoryProb_def, Finset.softmax_apply, mul_div_assoc]

/-- Derivative of the adjacent-categories log-likelihood:
`d/dz (adjacentCategoryLogLik s α δ y z) = δ y - adjacentCategoryMean s α δ z`. -/
theorem hasDerivAt_adjacentCategoryLogLik {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ)
    (y : ι) (z : ℝ) :
    HasDerivAt (adjacentCategoryLogLik s α δ y) (δ y - adjacentCategoryMean s α δ z) z := by
  have hlin : HasDerivAt (fun t ↦ α y + δ y * t) (δ y) z := by
    simpa using (hasDerivAt_id' z).const_mul (δ y) |>.const_add (α y)
  have heq : adjacentCategoryLogLik s α δ y =
      fun t ↦ (α y + δ y * t) - s.logSumExp (fun l ↦ α l + δ l * t) :=
    funext (adjacentCategoryLogLik_def s α δ y)
  rw [heq]
  exact hlin.sub (hasDerivAt_logSumExp_affine hs α δ z)

/-- Derivative of the adjacent-categories probability:
`d/dz (adjacentCategoryProb s α δ z y) = P_y(z) * (δ y - adjacentCategoryMean s α δ z)`. -/
theorem hasDerivAt_adjacentCategoryProb {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ)
    (y : ι) (z : ℝ) :
    HasDerivAt (fun t ↦ adjacentCategoryProb s α δ t y)
      (adjacentCategoryProb s α δ z y * (δ y - adjacentCategoryMean s α δ z)) z := by
  have heq : (fun t ↦ adjacentCategoryProb s α δ t y) =
      fun t ↦ Real.exp (adjacentCategoryLogLik s α δ y t) := by
    ext t
    rw [adjacentCategoryLogLik_eq_log_adjacentCategoryProb hs,
      Real.exp_log (adjacentCategoryProb_pos hs α δ t y)]
  rw [heq]
  have hexp := (hasDerivAt_adjacentCategoryLogLik hs α δ y z).exp
  rw [adjacentCategoryLogLik_eq_log_adjacentCategoryProb hs,
    Real.exp_log (adjacentCategoryProb_pos hs α δ z y)] at hexp
  exact hexp

/-- Derivative of the expected score `adjacentCategoryMean`:
`d/dz (adjacentCategoryMean s α δ z) = adjacentCategoryVar s α δ z`. -/
theorem hasDerivAt_adjacentCategoryMean {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ)
    (z : ℝ) :
    HasDerivAt (adjacentCategoryMean s α δ) (adjacentCategoryVar s α δ z) z := by
  have heq : adjacentCategoryMean s α δ =
      fun t ↦ ∑ l ∈ s, δ l * adjacentCategoryProb s α δ t l :=
    funext (adjacentCategoryMean_def s α δ)
  rw [heq]
  have hsum := HasDerivAt.fun_sum (u := s) fun l _ ↦
    (hasDerivAt_adjacentCategoryProb hs α δ l z).const_mul (δ l)
  convert hsum using 1
  have hG : adjacentCategoryMean s α δ z = ∑ l ∈ s, δ l * adjacentCategoryProb s α δ z l := rfl
  have hP : ∑ l ∈ s, adjacentCategoryProb s α δ z l = 1 := sum_adjacentCategoryProb hs α δ z
  have hident :
      ∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l - adjacentCategoryMean s α δ z) ^ 2 =
        (∑ l ∈ s, δ l * (adjacentCategoryProb s α δ z l * (δ l - adjacentCategoryMean s α δ z))) -
          adjacentCategoryMean s α δ z *
            ∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l - adjacentCategoryMean s α δ z) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hmean0 :
      ∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l - adjacentCategoryMean s α δ z) = 0 := by
    have hsplit :
        ∀ l : ι, adjacentCategoryProb s α δ z l * (δ l - adjacentCategoryMean s α δ z) =
          δ l * adjacentCategoryProb s α δ z l -
            adjacentCategoryProb s α δ z l * adjacentCategoryMean s α δ z := fun l ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hP, one_mul, ← hG, sub_self]
  rw [adjacentCategoryVar_def, hident, hmean0, mul_zero, sub_zero]

/-- The score variance `adjacentCategoryVar s α δ z` is always nonnegative. -/
theorem adjacentCategoryVar_nonneg (s : Finset ι) (α δ : ι → ℝ) (z : ℝ) :
    0 ≤ adjacentCategoryVar s α δ z :=
  Finset.sum_nonneg fun l _ ↦
    mul_nonneg (adjacentCategoryProb_nonneg s α δ z l) (sq_nonneg _)

/-- Whenever `δ` takes two distinct values on `s`, the score variance `adjacentCategoryVar` is
strictly positive everywhere. -/
theorem adjacentCategoryVar_pos {s : Finset ι} (α : ι → ℝ) {δ : ι → ℝ} {y₁ y₂ : ι}
    (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) (hδ : δ y₁ ≠ δ y₂) (z : ℝ) :
    0 < adjacentCategoryVar s α δ z := by
  have hs : s.Nonempty := ⟨y₁, hy₁⟩
  have hne : y₁ ≠ y₂ := fun h ↦ hδ (congrArg δ h)
  have hp₁ : 0 < adjacentCategoryProb s α δ z y₁ := adjacentCategoryProb_pos hs α δ z y₁
  have hp₂ : 0 < adjacentCategoryProb s α δ z y₂ := adjacentCategoryProb_pos hs α δ z y₂
  have hterm₁ :
      adjacentCategoryProb s α δ z y₁ * (δ y₁ - adjacentCategoryMean s α δ z) ^ 2 +
          adjacentCategoryProb s α δ z y₂ * (δ y₂ - adjacentCategoryMean s α δ z) ^ 2 ≤
        adjacentCategoryVar s α δ z := by
    classical
    have hsub : ({y₁, y₂} : Finset ι) ⊆ s := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact hy₁
      · exact Finset.mem_singleton.mp hl' ▸ hy₂
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l ↦ adjacentCategoryProb s α δ z l * (δ l - adjacentCategoryMean s α δ z) ^ 2)
      hsub fun l _ _ ↦ mul_nonneg (adjacentCategoryProb_nonneg s α δ z l) (sq_nonneg _)
    rwa [Finset.sum_pair hne] at hle
  have hpos_pair :
      0 < adjacentCategoryProb s α δ z y₁ * (δ y₁ - adjacentCategoryMean s α δ z) ^ 2 +
          adjacentCategoryProb s α δ z y₂ * (δ y₂ - adjacentCategoryMean s α δ z) ^ 2 := by
    by_cases h1 : δ y₁ = adjacentCategoryMean s α δ z
    · have h2 : δ y₂ ≠ adjacentCategoryMean s α δ z := fun heq ↦ hδ (h1.trans heq.symm)
      have hsq2 : 0 < (δ y₂ - adjacentCategoryMean s α δ z) ^ 2 :=
        sq_pos_iff.mpr (sub_ne_zero.mpr h2)
      have hnn1 : 0 ≤ adjacentCategoryProb s α δ z y₁ * (δ y₁ - adjacentCategoryMean s α δ z) ^ 2 :=
        mul_nonneg hp₁.le (sq_nonneg _)
      linarith [mul_pos hp₂ hsq2]
    · have hsq1 : 0 < (δ y₁ - adjacentCategoryMean s α δ z) ^ 2 :=
        sq_pos_iff.mpr (sub_ne_zero.mpr h1)
      have hnn2 : 0 ≤ adjacentCategoryProb s α δ z y₂ * (δ y₂ - adjacentCategoryMean s α δ z) ^ 2 :=
        mul_nonneg hp₂.le (sq_nonneg _)
      linarith [mul_pos hp₁ hsq1]
  exact lt_of_lt_of_le hpos_pair hterm₁

/-- Whenever `δ` takes two distinct values on `s`, the expected score `adjacentCategoryMean s α δ`
is strictly increasing on `ℝ`. -/
theorem strictMono_adjacentCategoryMean {s : Finset ι} (α : ι → ℝ) {δ : ι → ℝ} {y₁ y₂ : ι}
    (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) (hδ : δ y₁ ≠ δ y₂) :
    StrictMono (adjacentCategoryMean s α δ) := by
  have hs : s.Nonempty := ⟨y₁, hy₁⟩
  refine strictMono_of_deriv_pos fun z ↦ ?_
  rw [(hasDerivAt_adjacentCategoryMean hs α δ z).deriv]
  exact adjacentCategoryVar_pos α hy₁ hy₂ hδ z

/-- Second-moment upper bound on the score variance:
`adjacentCategoryVar s α δ z ≤ ∑ l ∈ s, (δ l) ^ 2`. -/
theorem adjacentCategoryVar_le_sum_sq {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ) (z : ℝ) :
    adjacentCategoryVar s α δ z ≤ ∑ l ∈ s, (δ l) ^ 2 := by
  have hvar_expand :
      adjacentCategoryVar s α δ z =
        (∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l) ^ 2) -
          (adjacentCategoryMean s α δ z) ^ 2 := by
    have hP : ∑ l ∈ s, adjacentCategoryProb s α δ z l = 1 := sum_adjacentCategoryProb hs α δ z
    have hG : adjacentCategoryMean s α δ z = ∑ l ∈ s, δ l * adjacentCategoryProb s α δ z l := rfl
    calc
      adjacentCategoryVar s α δ z
        = ∑ l ∈ s, (adjacentCategoryProb s α δ z l * (δ l) ^ 2 -
            2 * adjacentCategoryMean s α δ z * (δ l * adjacentCategoryProb s α δ z l) +
            (adjacentCategoryMean s α δ z) ^ 2 * adjacentCategoryProb s α δ z l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
      _ = (∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l) ^ 2) -
            2 * adjacentCategoryMean s α δ z * (∑ l ∈ s, δ l * adjacentCategoryProb s α δ z l) +
            (adjacentCategoryMean s α δ z) ^ 2 * ∑ l ∈ s, adjacentCategoryProb s α δ z l := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l) ^ 2) -
            (adjacentCategoryMean s α δ z) ^ 2 := by
          rw [← hG, hP]
          ring
  rw [hvar_expand]
  have hle_sum :
      ∑ l ∈ s, adjacentCategoryProb s α δ z l * (δ l) ^ 2 ≤ ∑ l ∈ s, (δ l) ^ 2 := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (adjacentCategoryProb_le_one α δ z hl)
  linarith [sq_nonneg (adjacentCategoryMean s α δ z)]

/-- Global Lipschitz bound for the expected score `adjacentCategoryMean`:
`|G(z₁) - G(z₂)| ≤ (∑ l ∈ s, (δ l) ^ 2) * |z₁ - z₂|`. -/
theorem abs_adjacentCategoryMean_sub_le {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ)
    (z₁ z₂ : ℝ) :
    |adjacentCategoryMean s α δ z₁ - adjacentCategoryMean s α δ z₂| ≤
      (∑ l ∈ s, (δ l) ^ 2) * |z₁ - z₂| := by
  have hbound : ∀ t : ℝ, ‖deriv (adjacentCategoryMean s α δ) t‖ ≤ ∑ l ∈ s, (δ l) ^ 2 := fun t ↦ by
    rw [(hasDerivAt_adjacentCategoryMean hs α δ t).deriv, Real.norm_eq_abs,
      abs_of_nonneg (adjacentCategoryVar_nonneg s α δ t)]
    exact adjacentCategoryVar_le_sum_sq hs α δ t
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hasDerivAt_adjacentCategoryMean hs α δ t).differentiableAt)
      (fun t _ ↦ hbound t) convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)

/-- Global convexity of the negative adjacent-categories log-likelihood
`z ↦ -adjacentCategoryLogLik s α δ y z` on `ℝ`, obtained from `Finset.convexOn_univ_logSumExp`
along the affine map `z ↦ α + z • δ`. -/
theorem convexOn_univ_neg_adjacentCategoryLogLik {s : Finset ι} (hs : s.Nonempty) (α δ : ι → ℝ)
    (y : ι) :
    ConvexOn ℝ Set.univ (fun z ↦ -adjacentCategoryLogLik s α δ y z) := by
  have heq :
      (fun z ↦ -adjacentCategoryLogLik s α δ y z) =
        (fun z : ℝ ↦ -(α y + δ y * z)) +
          fun z : ℝ ↦ s.logSumExp (fun l ↦ α l + δ l * z) := by
    ext z
    simp only [Pi.add_apply, adjacentCategoryLogLik_def]
    ring
  rw [heq]
  have hlin : ConvexOn ℝ Set.univ (fun z : ℝ ↦ -(α y + δ y * z)) := by
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hcalc : -(α y + δ y * (a * u + b * v)) =
        a * -(α y + δ y * u) + b * -(α y + δ y * v) := by
      calc
        -(α y + δ y * (a * u + b * v)) = -((a + b) * α y + δ y * (a * u + b * v)) := by
          rw [hab, one_mul]
        _ = a * -(α y + δ y * u) + b * -(α y + δ y * v) := by ring
    exact hcalc.le
  have hlse : ConvexOn ℝ Set.univ (fun z : ℝ ↦ s.logSumExp (fun l ↦ α l + δ l * z)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have haff : (fun l ↦ α l + δ l * (a * u + b * v)) =
        a • (fun l ↦ α l + δ l * u) + b • (fun l ↦ α l + δ l * v) := by
      ext l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        α l + δ l * (a * u + b * v) = (a + b) * α l + δ l * (a * u + b * v) := by
          rw [hab, one_mul]
        _ = a * (α l + δ l * u) + b * (α l + δ l * v) := by ring
    change s.logSumExp (fun l ↦ α l + δ l * (a * u + b * v)) ≤
      a • s.logSumExp (fun l ↦ α l + δ l * u) + b • s.logSumExp (fun l ↦ α l + δ l * v)
    rw [haff]
    exact (s.convexOn_univ_logSumExp hs).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  exact hlin.add hlse

/-- Global strict convexity of `z ↦ -adjacentCategoryLogLik s α δ y z` on `ℝ` whenever `δ`
takes two distinct values on `s`. -/
theorem strictConvexOn_univ_neg_adjacentCategoryLogLik {s : Finset ι} (α : ι → ℝ) {δ : ι → ℝ}
    {y₁ y₂ : ι} (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) (hδ : δ y₁ ≠ δ y₂) (y : ι) :
    StrictConvexOn ℝ Set.univ (fun z ↦ -adjacentCategoryLogLik s α δ y z) := by
  have hs : s.Nonempty := ⟨y₁, hy₁⟩
  have hcont : Continuous (fun z ↦ -adjacentCategoryLogLik s α δ y z) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_adjacentCategoryLogLik hs α δ y z).neg.continuousAt
  refine strictConvexOn_univ_of_deriv2_pos hcont fun z ↦ ?_
  change 0 < deriv (deriv (fun t ↦ -adjacentCategoryLogLik s α δ y t)) z
  have hderiv1 : deriv (fun t ↦ -adjacentCategoryLogLik s α δ y t) =
      fun t ↦ -(δ y - adjacentCategoryMean s α δ t) :=
    funext fun t ↦ (hasDerivAt_adjacentCategoryLogLik hs α δ y t).neg.deriv
  have hderiv2 : HasDerivAt (deriv (fun t ↦ -adjacentCategoryLogLik s α δ y t))
      (adjacentCategoryVar s α δ z) z := by
    rw [hderiv1]
    have heq : (fun t ↦ -(δ y - adjacentCategoryMean s α δ t)) =
        fun t ↦ adjacentCategoryMean s α δ t - δ y := by
      ext t
      ring
    rw [heq]
    exact (hasDerivAt_adjacentCategoryMean hs α δ z).sub_const (δ y)
  rw [hderiv2.deriv]
  exact adjacentCategoryVar_pos α hy₁ hy₂ hδ z

end AdjacentCategories

/-! ### Ridge-regularized paired-comparison optimization on `EuclideanSpace ℝ ι` -/

section RidgePairedOptimization

variable {ι : Type*} [Fintype ι]

/-- Ridge-penalized paired-comparison objective
`∑ i, ∑ j, w i j * loss i j (θ i - θ j) + (γ / 2) * ‖θ‖ ^ 2` on `EuclideanSpace ℝ ι`. -/
noncomputable def ridgePairedLoss (w : ι → ι → ℝ) (loss : ι → ι → ℝ → ℝ) (γ : ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  (∑ i, ∑ j, w i j * loss i j (θ i - θ j)) + (γ / 2) * ‖θ‖ ^ 2

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ridgePairedLoss`. -/
theorem ridgePairedLoss_def (w : ι → ι → ℝ) (loss : ι → ι → ℝ → ℝ) (γ : ℝ)
    (θ : EuclideanSpace ℝ ι) :
    ridgePairedLoss w loss γ θ =
      (∑ i, ∑ j, w i j * loss i j (θ i - θ j)) + (γ / 2) * ‖θ‖ ^ 2 := by
  rfl

/-- Hilbert-space gradient vector of `ridgePairedLoss w loss γ` at `θ`, whose `k`-th coordinate is
`∑ j, (w k j * loss' k j (θ k - θ j) - w j k * loss' j k (θ j - θ k)) + γ * θ k`. -/
noncomputable def ridgePairedLossGrad (w : ι → ι → ℝ) (loss' : ι → ι → ℝ → ℝ) (γ : ℝ)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k ↦
    (∑ j, (w k j * loss' k j (θ k - θ j) - w j k * loss' j k (θ j - θ k))) + γ * θ k

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ridgePairedLossGrad`. -/
theorem ridgePairedLossGrad_def (w : ι → ι → ℝ) (loss' : ι → ι → ℝ → ℝ) (γ : ℝ)
    (θ : EuclideanSpace ℝ ι) :
    ridgePairedLossGrad w loss' γ θ =
      WithLp.toLp 2 fun k ↦
        (∑ j, (w k j * loss' k j (θ k - θ j) - w j k * loss' j k (θ j - θ k))) + γ * θ k := by
  rfl

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.ridgePairedLossGrad`. -/
@[simp, grind =]
theorem ridgePairedLossGrad_apply (w : ι → ι → ℝ) (loss' : ι → ι → ℝ → ℝ) (γ : ℝ)
    (θ : EuclideanSpace ℝ ι) (k : ι) :
    ridgePairedLossGrad w loss' γ θ k =
      (∑ j, (w k j * loss' k j (θ k - θ j) - w j k * loss' j k (θ j - θ k))) + γ * θ k := by
  rfl

private lemma continuous_sum_finset {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `ridgePairedLoss` when every pairwise loss `loss i j` is continuous. -/
@[fun_prop]
theorem continuous_ridgePairedLoss (w : ι → ι → ℝ) {loss : ι → ι → ℝ → ℝ}
    (hcont : ∀ i j, Continuous (loss i j)) (γ : ℝ) :
    Continuous (ridgePairedLoss w loss γ) := by
  have heq :
      ridgePairedLoss w loss γ =
        fun θ : EuclideanSpace ℝ ι ↦
          (∑ i, ∑ j, w i j * loss i j (θ i - θ j)) + (γ / 2) * ‖θ‖ ^ 2 :=
    funext (ridgePairedLoss_def w loss γ)
  rw [heq]
  have hsum : Continuous (fun θ : EuclideanSpace ℝ ι ↦ ∑ i, ∑ j, w i j * loss i j (θ i - θ j)) :=
    continuous_sum_finset Finset.univ _ fun i _ ↦
      continuous_sum_finset Finset.univ _ fun j _ ↦
        continuous_const.mul ((hcont i j).comp
          ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).sub
            (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j)))
  exact hsum.add (continuous_const.mul (continuous_norm.pow 2))

/-- Global convexity of the unregularized paired-comparison loss when weights are nonnegative
and each pairwise loss `loss i j` is convex on `ℝ`. -/
theorem convexOn_univ_sum_pairedLoss {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {loss : ι → ι → ℝ → ℝ} (hconv : ∀ i j, ConvexOn ℝ Set.univ (loss i j)) :
    ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ ι ↦ ∑ i, ∑ j, w i j * loss i j (θ i - θ j)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiff :
      (a • u + b • v) i - (a • u + b • v) j = a * (u i - u j) + b * (v i - v j) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdiff]
  have hcv := (hconv i j).2 (Set.mem_univ (u i - u j)) (Set.mem_univ (v i - v j)) ha hb hab
  simp only [smul_eq_mul] at hcv
  calc
    w i j * loss i j (a * (u i - u j) + b * (v i - v j))
      ≤ w i j * (a * loss i j (u i - u j) + b * loss i j (v i - v j)) :=
        mul_le_mul_of_nonneg_left hcv (hw i j)
    _ = a * (w i j * loss i j (u i - u j)) + b * (w i j * loss i j (v i - v j)) := by ring

/-- Global `γ`-strong convexity of `ridgePairedLoss` on `EuclideanSpace ℝ ι` whenever weights are
nonnegative and pairwise losses are convex. -/
theorem strongConvexOn_univ_ridgePairedLoss {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {loss : ι → ι → ℝ → ℝ} (hconv : ∀ i j, ConvexOn ℝ Set.univ (loss i j)) (γ : ℝ) :
    StrongConvexOn Set.univ γ (ridgePairedLoss w loss γ) := by
  rw [strongConvexOn_iff_convex]
  simpa only [ridgePairedLoss_def, add_sub_cancel_right] using convexOn_univ_sum_pairedLoss hw hconv

private lemma hasGradientAt_coord_diff [DecidableEq ι] (i j : ι) (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun v : EuclideanSpace ℝ ι ↦ v i - v j)
      (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i - EuclideanSpace.proj j
  have hL : HasFDerivAt L L θ := L.hasFDerivAt
  refine hL.congr_fderiv ?_
  ext v
  simp only [L, sub_apply, InnerProductSpace.toDual_apply_apply,
    inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

private lemma hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' θ : E}
    (hf : HasGradientAt f f' θ) (hg : HasGradientAt g g' θ) :
    HasGradientAt (fun v ↦ f v + g v) (f' + g') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  rw [map_add]
  exact hf.add hg

private lemma hasGradientAt_const_mul_fun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f' θ : E} (c : ℝ)
    (hf : HasGradientAt f f' θ) :
    HasGradientAt (fun v ↦ c * f v) (c • f') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  rw [map_smul]
  exact hf.const_smul c

private lemma hasGradientAt_sum_finset {α E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset α) (f : α → E → ℝ) (f' : α → E)
    (θ : E) (hf : ∀ a ∈ s, HasGradientAt (f a) (f' a) θ) :
    HasGradientAt (fun v ↦ ∑ a ∈ s, f a v) (∑ a ∈ s, f' a) θ := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [Finset.sum_empty, map_zero] using hasFDerivAt_const (0 : ℝ) θ
  | insert a t ha ih =>
    have ha' : HasGradientAt (f a) (f' a) θ := hf a (Finset.mem_insert_self a t)
    have ht' := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa only [Finset.sum_insert ha] using hasGradientAt_add_fun ha' ht'

omit [Fintype ι] in
private lemma ofLp_sum_apply {α : Type*} (s : Finset α) (f : α → EuclideanSpace ℝ ι) (k : ι) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma ridgePairedLossGrad_eq_sum_single [DecidableEq ι] (w : ι → ι → ℝ)
    (loss' : ι → ι → ℝ → ℝ) (γ : ℝ) (θ : EuclideanSpace ℝ ι) :
    ((∑ i, ∑ j, (w i j * loss' i j (θ i - θ j)) •
          (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))) + γ • θ) =
      ridgePairedLossGrad w loss' γ θ := by
  ext k
  rw [ridgePairedLossGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  rw [ofLp_sum_apply]
  have hinner :
      ∑ i : ι, (∑ j : ι, (w i j * loss' i j (θ i - θ j)) •
          (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))) k =
        ∑ i : ι, ∑ j : ι, w i j * loss' i j (θ i - θ j) *
          ((if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofLp_sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, smul_eq_mul]
  rw [hinner]
  have h1 :
      ∑ i, ∑ j, w i j * loss' i j (θ i - θ j) *
          ((if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0)) =
        (∑ i, ∑ j, (if i = k then w i j * loss' i j (θ i - θ j) else 0)) -
          ∑ i, ∑ j, (if j = k then w i j * loss' i j (θ i - θ j) else 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki, Ne.symm hki]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
  have hsum_ite (f : ι → ι → ℝ) :
      (∑ x : ι, ∑ y : ι, if x = k then f x y else 0) = ∑ y : ι, f k y := by
    rw [Finset.sum_comm]
    simp
  rw [h1, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ if j = k then w i j * loss' i j (θ i - θ j) else 0),
    hsum_ite (fun i j ↦ w i j * loss' i j (θ i - θ j)),
    hsum_ite (fun j i ↦ w i j * loss' i j (θ i - θ j)), Finset.sum_sub_distrib]

/-- Explicit Hilbert-space gradient of `ridgePairedLoss` at `θ`:
`HasGradientAt (ridgePairedLoss w loss γ) (ridgePairedLossGrad w loss' γ θ) θ`. -/
theorem hasGradientAt_ridgePairedLoss (w : ι → ι → ℝ) {loss : ι → ι → ℝ → ℝ}
    {loss' : ι → ι → ℝ → ℝ} (hderiv : ∀ i j z, HasDerivAt (loss i j) (loss' i j z) z)
    (γ : ℝ) (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (ridgePairedLoss w loss γ) (ridgePairedLossGrad w loss' γ θ) θ := by
  classical
  rw [← ridgePairedLossGrad_eq_sum_single w loss' γ θ]
  have hsum :
      HasGradientAt (fun v : EuclideanSpace ℝ ι ↦ ∑ i, ∑ j, w i j * loss i j (v i - v j))
        (∑ i, ∑ j, (w i j * loss' i j (θ i - θ j)) •
          (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))) θ := by
    refine hasGradientAt_sum_finset Finset.univ _ _ θ fun i _ ↦
      hasGradientAt_sum_finset Finset.univ _ _ θ fun j _ ↦ ?_
    have hcomp := (hderiv i j (θ i - θ j)).comp_hasGradientAt
      (g := fun v : EuclideanSpace ℝ ι ↦ v i - v j) (hasGradientAt_coord_diff i j θ)
    simpa only [Function.comp_def, smul_smul] using hasGradientAt_const_mul_fun (w i j) hcomp
  have hnorm : HasGradientAt (fun v : EuclideanSpace ℝ ι ↦ (γ / 2) * ‖v‖ ^ 2) (γ • θ) θ := by
    have h0 := hasGradientAt_const_mul_fun (γ / 2)
      (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ ι) θ)
    have hfun : (fun v : EuclideanSpace ℝ ι ↦ (γ / 2) * ‖v - 0‖ ^ 2) =
        fun v : EuclideanSpace ℝ ι ↦ (γ / 2) * ‖v‖ ^ 2 := by
      ext v
      simp
    have hvec : (γ / 2) • (2 : ℝ) • (θ - (0 : EuclideanSpace ℝ ι)) = γ • θ := by
      rw [sub_zero, smul_smul]
      congr 1
      ring
    rwa [hfun, hvec] at h0
  have heq :
      ridgePairedLoss w loss γ =
        fun v ↦ (∑ i, ∑ j, w i j * loss i j (v i - v j)) + (γ / 2) * ‖v‖ ^ 2 :=
    funext (ridgePairedLoss_def w loss γ)
  rw [heq]
  exact hasGradientAt_add_fun hsum hnorm

/-- First-order stationarity characterization for `ridgePairedLoss` when `0 ≤ γ`:
`θ` is a global minimizer on `EuclideanSpace ℝ ι` if and only if every coordinate gradient vanishes.
-/
theorem isMinOn_univ_ridgePairedLoss_iff {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {loss loss' : ι → ι → ℝ → ℝ} (hconv : ∀ i j, ConvexOn ℝ Set.univ (loss i j))
    (hderiv : ∀ i j z, HasDerivAt (loss i j) (loss' i j z) z) {γ : ℝ} (hγ : 0 ≤ γ)
    (θ : EuclideanSpace ℝ ι) :
    IsMinOn (ridgePairedLoss w loss γ) Set.univ θ ↔
      ∀ k, (∑ j, (w k j * loss' k j (θ k - θ j) - w j k * loss' j k (θ j - θ k))) + γ * θ k =
        0 := by
  have hcvx : ConvexOn ℝ Set.univ (ridgePairedLoss w loss γ) :=
    strongConvexOn_zero.mp ((strongConvexOn_univ_ridgePairedLoss hw hconv γ).mono hγ)
  rw [GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn
      (g := ridgePairedLossGrad w loss' γ) hcvx (Set.mem_univ θ)
      (hasGradientAt_ridgePairedLoss w hderiv γ θ),
    GameTheory.isVariationalInequalitySol_iff]
  change (θ ∈ Set.univ ∧ ∀ z ∈ Set.univ, 0 ≤ inner ℝ (ridgePairedLossGrad w loss' γ θ) (z - θ)) ↔
    ∀ k, (∑ j, (w k j * loss' k j (θ k - θ j) - w j k * loss' j k (θ j - θ k))) + γ * θ k = 0
  have hgrad_zero :
      ridgePairedLossGrad w loss' γ θ = 0 ↔
        ∀ k, (∑ j, (w k j * loss' k j (θ k - θ j) - w j k * loss' j k (θ j - θ k))) + γ * θ k =
          0 := by
    rw [PiLp.ext_iff]
    refine forall_congr' fun k ↦ ?_
    rw [PiLp.zero_apply, ridgePairedLossGrad_apply]
  rw [← hgrad_zero]
  constructor
  · rintro ⟨_, hvi⟩
    have hsub : (θ - ridgePairedLossGrad w loss' γ θ) - θ = -ridgePairedLossGrad w loss' γ θ := by
      abel
    have hneg :
        0 ≤ inner ℝ (ridgePairedLossGrad w loss' γ θ) (-(ridgePairedLossGrad w loss' γ θ)) :=
      by simpa only [hsub] using hvi (θ - ridgePairedLossGrad w loss' γ θ) (Set.mem_univ _)
    rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hneg
    have hnorm0 : ‖ridgePairedLossGrad w loss' γ θ‖ ^ 2 = 0 := le_antisymm hneg (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  · intro hg
    refine ⟨Set.mem_univ θ, fun z _ ↦ ?_⟩
    rw [hg, inner_zero_left]

/-- Unique unconstrained global minimizer of `ridgePairedLoss w loss γ` on `EuclideanSpace ℝ ι`
when `0 < γ`, weights are nonnegative, and each `loss i j` is convex with globally Lipschitz
derivative `loss' i j`. -/
theorem existsUnique_isMinOn_univ_ridgePairedLoss {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {loss loss' : ι → ι → ℝ → ℝ} (hconv : ∀ i j, ConvexOn ℝ Set.univ (loss i j))
    (hderiv : ∀ i j z, HasDerivAt (loss i j) (loss' i j z) z)
    {M_lip : ℝ} (hM : 0 ≤ M_lip)
    (hlip : ∀ i j z₁ z₂, |loss' i j z₁ - loss' i j z₂| ≤ M_lip * |z₁ - z₂|)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃! θStar : EuclideanSpace ℝ ι, IsMinOn (ridgePairedLoss w loss γ) Set.univ θStar := by
  classical
  let L_grad : ℝ := (4 * M_lip * ∑ i, ∑ j, w i j) + |γ|
  have hgrad_lip : ∀ θ₁ ∈ (Set.univ : Set (EuclideanSpace ℝ ι)),
      ∀ θ₂ ∈ (Set.univ : Set (EuclideanSpace ℝ ι)),
        ‖ridgePairedLossGrad w loss' γ θ₁ - ridgePairedLossGrad w loss' γ θ₂‖ ≤
          L_grad * ‖θ₁ - θ₂‖ := by
    intro θ₁ _ θ₂ _
    have hsplit :
        ridgePairedLossGrad w loss' γ θ₁ - ridgePairedLossGrad w loss' γ θ₂ =
          (∑ i, ∑ j, (w i j * (loss' i j (θ₁ i - θ₁ j) - loss' i j (θ₂ i - θ₂ j))) •
            (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))) +
          γ • (θ₁ - θ₂) := by
      rw [← ridgePairedLossGrad_eq_sum_single w loss' γ θ₁,
        ← ridgePairedLossGrad_eq_sum_single w loss' γ θ₂]
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, smul_sub]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul]
      congr 1
      ring
    have he_norm (i j : ι) :
        ‖(EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) :
            EuclideanSpace ℝ ι)‖ ≤ 2 := by
      have hsing (m : ι) : ‖(EuclideanSpace.single m (1 : ℝ) : EuclideanSpace ℝ ι)‖ = 1 := by
        simpa only [Real.norm_eq_abs, abs_one] using
          (PiLp.norm_single (p := 2) (fun _ : ι ↦ ℝ) m (1 : ℝ))
      calc
        ‖(EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) :
            EuclideanSpace ℝ ι)‖
          ≤ ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι)‖ +
              ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ ι)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [hsing i, hsing j]
        _ = 2 := by norm_num
    have hcoord_diff (i j : ι) : |(θ₁ i - θ₁ j) - (θ₂ i - θ₂ j)| ≤ 2 * ‖θ₁ - θ₂‖ := by
      have hi : |θ₁ i - θ₂ i| ≤ ‖θ₁ - θ₂‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ₁ - θ₂) i
      have hj : |θ₁ j - θ₂ j| ≤ ‖θ₁ - θ₂‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ₁ - θ₂) j
      calc
        |(θ₁ i - θ₁ j) - (θ₂ i - θ₂ j)| = |(θ₁ i - θ₂ i) - (θ₁ j - θ₂ j)| := by ring_nf
        _ ≤ |θ₁ i - θ₂ i| + |θ₁ j - θ₂ j| := abs_sub _ _
        _ ≤ ‖θ₁ - θ₂‖ + ‖θ₁ - θ₂‖ := add_le_add hi hj
        _ = 2 * ‖θ₁ - θ₂‖ := by ring
    have hsum_norm :
        ‖∑ i, ∑ j, (w i j * (loss' i j (θ₁ i - θ₁ j) - loss' i j (θ₂ i - θ₂ j))) •
            (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))‖ ≤
          (4 * M_lip * ∑ i, ∑ j, w i j) * ‖θ₁ - θ₂‖ := by
      calc
        ‖∑ i, ∑ j, (w i j * (loss' i j (θ₁ i - θ₁ j) - loss' i j (θ₂ i - θ₂ j))) •
            (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))‖
          ≤ ∑ i, ∑ j, ‖(w i j * (loss' i j (θ₁ i - θ₁ j) - loss' i j (θ₂ i - θ₂ j))) •
              (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ i, ∑ j, 4 * M_lip * w i j * ‖θ₁ - θ₂‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i j)]
            have h1 := mul_le_mul_of_nonneg_left (hlip i j (θ₁ i - θ₁ j) (θ₂ i - θ₂ j)) (hw i j)
            have h2 := mul_le_mul_of_nonneg_left (hcoord_diff i j) (mul_nonneg (hw i j) hM)
            have hprod :
                w i j * |loss' i j (θ₁ i - θ₁ j) - loss' i j (θ₂ i - θ₂ j)| *
                    ‖(EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) :
                        EuclideanSpace ℝ ι)‖ ≤
                  (w i j * (M_lip * (2 * ‖θ₁ - θ₂‖))) * 2 :=
              mul_le_mul (h1.trans (by linarith)) (he_norm i j) (norm_nonneg _)
                (mul_nonneg (hw i j) (by positivity))
            linarith
        _ = (4 * M_lip * ∑ i, ∑ j, w i j) * ‖θ₁ - θ₂‖ := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsplit]
    calc
      ‖_ + γ • (θ₁ - θ₂)‖
        ≤ ‖_‖ + ‖γ • (θ₁ - θ₂)‖ := norm_add_le _ _
      _ ≤ (4 * M_lip * ∑ i, ∑ j, w i j) * ‖θ₁ - θ₂‖ + |γ| * ‖θ₁ - θ₂‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add_left hsum_norm _
      _ = L_grad * ‖θ₁ - θ₂‖ := by simp only [L_grad]; ring
  obtain ⟨θStar, ⟨_, hmin⟩, huniq⟩ :=
    GameTheory.existsUnique_isMinOn_of_complete_strongConvexOn
      (K := (Set.univ : Set (EuclideanSpace ℝ ι))) Set.univ_nonempty isComplete_univ hγ
      (strongConvexOn_univ_ridgePairedLoss hw hconv γ)
      (fun θ _ ↦ hasGradientAt_ridgePairedLoss w hderiv γ θ)
      hgrad_lip
  exact ⟨θStar, hmin, fun θ hθ ↦ huniq θ ⟨Set.mem_univ θ, hθ⟩⟩

end RidgePairedOptimization

/-! ### Nontrivial witnesses and sharpness counterexamples -/

section Witnesses

/-- Positive variance witness for the ternary constant-sum slope vector `(0, 1/2, 1)`. -/
theorem adjacentCategoryVar_ternary_pos (α : Fin 3 → ℝ) (z : ℝ) :
    0 < adjacentCategoryVar Finset.univ α ![0, (1 / 2 : ℝ), 1] z :=
  adjacentCategoryVar_pos α (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ (2 : Fin 3))
    (by norm_num) z

/-- Strict monotonicity witness for the expected score `adjacentCategoryMean` on ternary
outcomes with slopes `(0, 1/2, 1)`. -/
theorem strictMono_adjacentCategoryMean_ternary (α : Fin 3 → ℝ) :
    StrictMono (adjacentCategoryMean Finset.univ α ![0, (1 / 2 : ℝ), 1]) :=
  strictMono_adjacentCategoryMean α (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ (2 : Fin 3))
    (by norm_num)

/-- Negative sharpness witness: when slopes `δ` are constant, `adjacentCategoryVar` vanishes
identically. -/
theorem adjacentCategoryVar_const_eq_zero {ι : Type*} (s : Finset ι) (α : ι → ℝ) (c z : ℝ) :
    adjacentCategoryVar s α (fun _ ↦ c) z = 0 := by
  by_cases hs : s.Nonempty
  · have hmean : adjacentCategoryMean s α (fun _ ↦ c) z = c := by
      rw [adjacentCategoryMean_def, ← Finset.mul_sum, sum_adjacentCategoryProb hs, mul_one]
    simp [adjacentCategoryVar_def, hmean]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [adjacentCategoryVar_def]

/-- Negative sharpness witness: when slopes `δ` are constant on `Fin 3`, `adjacentCategoryMean`
is constant and hence not strictly monotone. -/
theorem not_strictMono_adjacentCategoryMean_const (α : Fin 3 → ℝ) (c : ℝ) :
    ¬ StrictMono (adjacentCategoryMean Finset.univ α (fun _ ↦ c)) := by
  intro hsm
  have hlt := hsm (by norm_num : (0 : ℝ) < 1)
  have h0 : adjacentCategoryMean Finset.univ α (fun _ ↦ c) 0 = c := by
    rw [adjacentCategoryMean_def, ← Finset.mul_sum,
      sum_adjacentCategoryProb (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty),
      mul_one]
  have h1 : adjacentCategoryMean Finset.univ α (fun _ ↦ c) 1 = c := by
    rw [adjacentCategoryMean_def, ← Finset.mul_sum,
      sum_adjacentCategoryProb (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty),
      mul_one]
  linarith

/-- Sharpness of `0 < γ` in `existsUnique_isMinOn_univ_ridgePairedLoss`: at `γ = 0`, even with
strictly positive pairwise weights and strictly convex pairwise losses, adding a constant vector
`(1, 1)` preserves `θ i - θ j` and thus breaks uniqueness of global minimizers on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_existsUnique_isMinOn_ridgePairedLoss_zero :
    ¬ ∃! θStar : EuclideanSpace ℝ (Fin 2),
      IsMinOn (ridgePairedLoss (fun _ _ ↦ (1 : ℝ))
        (fun _ _ z ↦ -adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 0 z)
        0) Set.univ θStar := by
  rintro ⟨θStar, hmin, huniq⟩
  let θShift : EuclideanSpace ℝ (Fin 2) := θStar + WithLp.toLp 2 ![1, (1 : ℝ)]
  have hsame : ∀ θ : EuclideanSpace ℝ (Fin 2),
      ridgePairedLoss (fun _ _ ↦ (1 : ℝ))
        (fun _ _ z ↦ -adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 0 z)
        0 (θ + WithLp.toLp 2 ![1, (1 : ℝ)]) =
      ridgePairedLoss (fun _ _ ↦ (1 : ℝ))
        (fun _ _ z ↦ -adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 0 z)
        0 θ := fun θ ↦ by
    simp only [ridgePairedLoss_def, zero_div, zero_mul, add_zero, one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiff :
        (θ + WithLp.toLp 2 ![1, (1 : ℝ)]) i - (θ + WithLp.toLp 2 ![1, (1 : ℝ)]) j =
          θ i - θ j := by
      fin_cases i <;> fin_cases j <;> simp
    rw [hdiff]
  have hmin_shift :
      IsMinOn (ridgePairedLoss (fun _ _ ↦ (1 : ℝ))
        (fun _ _ z ↦ -adjacentCategoryLogLik Finset.univ (fun _ ↦ (0 : ℝ)) ![0, (1 : ℝ)] 0 z)
        0) Set.univ θShift := by
    intro v hv
    change _ ≤ _
    rw [hsame θStar]
    exact hmin hv
  have heq := huniq θShift hmin_shift
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp [θShift] at h0

end Witnesses

end PaperLib.ProbabilityTheory
