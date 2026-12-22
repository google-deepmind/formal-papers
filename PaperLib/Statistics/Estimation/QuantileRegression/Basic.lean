/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Quantile Regression, Check Loss, and Linear Programming Reformulation

This module develops the deterministic algebraic, convex-analytic, and linear-programming theory of
quantile regression in `PaperLib.Statistics`:

1. **Koenker's Check (Pinball) Loss** (`PaperLib.Statistics.checkLoss`): piecewise sign evaluation,
   positive--negative part decomposition $p \max(u, 0) + (1 - p) \max(-u, 0)$, nonnegativity and
   characterization of $p \in [0, 1]$, strict interior vanishing and positivity for $p \in (0, 1)$,
   positive homogeneity, subadditivity, convexity on $\mathbb{R}$, continuity, reflection symmetry
   $f_{1 - p}(-u) = f_p(u)$, median specialization $f_{1/2}(u) = |u| / 2$, and sharp Lipschitz
   continuity $|f_p(u) - f_p(v)| \le \max(p, 1 - p)|u - v| \le |u - v|$ on $[0, 1]$.
2. **Basis Linear Predictors and Empirical Quantile Loss**
   (`PaperLib.Statistics.basisLinearComb`, `PaperLib.Statistics.basisLinearCombLM`,
   `PaperLib.Statistics.empiricalQuantileLoss`): finite basis expansions on arbitrary covariate
   domains, parameter linearity, objective convexity and continuity, observation-perturbation
   stability, exact interpolation vanishing for $p \in (0, 1)$, and sample-span subspace
   monotonicity of infima.
3. **Koenker--Bassett Linear Programming Reformulation**
   (`PaperLib.Statistics.IsQuantileLPFeasible`, `PaperLib.Statistics.quantileLPObj`,
   `PaperLib.Statistics.quantilePosSlack`, `PaperLib.Statistics.quantileNegSlack`): polyhedral
   convexity of the LP feasible set, linearity and nonnegativity of the LP objective, canonical
   slack feasibility and complementarity, the exact slack-excess identity
   $L_p(u^+, u^-) - J_p(\beta) = \sum_k \min(u^+_k, u^-_k)$, equivalence of global minimizers,
   and equality of infima.
4. **Finite-Sample Benchmarks**: three-point unique median ($\beta = 1$) versus lower-quartile
   ($\beta = 0$) minimizers on `![0, 1, 3]`, four-point interval plateau $[0, 1]$ of global
   lower-quartile minimizers on `![0, 1, 2, 5]`, and two-parameter outlier-robust affine median
   regression on `t = ![-1, 0, 1]`, `x = ![-1, 10, 1]` with strict subspace infimum improvement.

## Main declarations

* `PaperLib.Statistics.checkLoss`, `PaperLib.Statistics.checkLoss_eq_pos_neg_part`,
  `PaperLib.Statistics.checkLoss_nonneg`, `PaperLib.Statistics.forall_checkLoss_nonneg_iff`,
  `PaperLib.Statistics.checkLoss_eq_zero_iff`, `PaperLib.Statistics.checkLoss_pos_iff`,
  `PaperLib.Statistics.checkLoss_mul_of_nonneg`, `PaperLib.Statistics.checkLoss_add_le`,
  `PaperLib.Statistics.abs_checkLoss_sub_checkLoss_le_max`,
  `PaperLib.Statistics.abs_checkLoss_sub_checkLoss_le`,
  `PaperLib.Statistics.lipschitzWith_checkLoss`, `PaperLib.Statistics.continuous_checkLoss`,
  `PaperLib.Statistics.convexOn_checkLoss`, `PaperLib.Statistics.checkLoss_one_sub_neg`,
  `PaperLib.Statistics.checkLoss_one_half`.
* `PaperLib.Statistics.basisLinearComb`, `PaperLib.Statistics.basisLinearCombLM`,
  `PaperLib.Statistics.empiricalQuantileLoss`, `PaperLib.Statistics.empiricalQuantileLoss_nonneg`,
  `PaperLib.Statistics.bddBelow_range_empiricalQuantileLoss`,
  `PaperLib.Statistics.convexOn_empiricalQuantileLoss`,
  `PaperLib.Statistics.continuous_empiricalQuantileLoss`,
  `PaperLib.Statistics.abs_empiricalQuantileLoss_sub_le`,
  `PaperLib.Statistics.empiricalQuantileLoss_eq_zero_iff`,
  `PaperLib.Statistics.exists_empiricalQuantileLoss_eq_of_span`,
  `PaperLib.Statistics.sInf_range_empiricalQuantileLoss_le_of_span`.
* `PaperLib.Statistics.IsQuantileLPFeasible`, `PaperLib.Statistics.quantileLPObj`,
  `PaperLib.Statistics.quantileLPObjLM`, `PaperLib.Statistics.convex_setOf_isQuantileLPFeasible`,
  `PaperLib.Statistics.quantilePosSlack`, `PaperLib.Statistics.quantileNegSlack`,
  `PaperLib.Statistics.isQuantileLPFeasible_quantileSlack`,
  `PaperLib.Statistics.quantileLPObj_quantileSlack_eq`,
  `PaperLib.Statistics.quantileLPObj_sub_empiricalQuantileLoss`,
  `PaperLib.Statistics.empiricalQuantileLoss_le_quantileLPObj`,
  `PaperLib.Statistics.quantileLPObj_eq_empiricalQuantileLoss_iff`,
  `PaperLib.Statistics.isMinOn_quantileLPObj_and_feasible_iff`,
  `PaperLib.Statistics.isMinOn_quantileLPObj_quantileSlack_iff`,
  `PaperLib.Statistics.isLeast_quantileLPObj_iff`,
  `PaperLib.Statistics.sInf_image_quantileLPObj_feasible_eq`.
* `PaperLib.Statistics.empiricalQuantileLoss_fin3_median_unique_min`,
  `PaperLib.Statistics.empiricalQuantileLoss_fin3_quartile_unique_min`,
  `PaperLib.Statistics.isMinOn_empiricalQuantileLoss_fin4_quartile_iff`,
  `PaperLib.Statistics.empiricalQuantileLoss_fin3_affine_outlier_unique_min`,
  `PaperLib.Statistics.sInf_empiricalQuantileLoss_fin3_affine_lt_const`.

## References

* R. Koenker and G. Bassett, *Regression Quantiles*, Econometrica, 1978,
  `doi:10.2307/1913643`.
* R. Koenker, *Quantile Regression*, Cambridge University Press, 2005,
  `doi:10.1017/cbo9780511754098`.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
* Arash Khojaste, Geoffrey Pritchard, Golbon Zakeri, *Quantile Fourier regressions for decision
  making under uncertainty*, arXiv:2409.10455 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Statistics

/-! ### Koenker's Check Loss -/

section CheckLoss

/-- Koenker's check (pinball) loss $f_p(u) = \max(p u, (p - 1) u)$ for weight level
$p \in \mathbb{R}$ and scalar residual $u \in \mathbb{R}$. -/
@[expose] def checkLoss (p u : ℝ) : ℝ := max (p * u) ((p - 1) * u)

lemma checkLoss_def (p u : ℝ) : checkLoss p u = max (p * u) ((p - 1) * u) := rfl

/-- Check loss vanishes at zero residual for every parameter $p \in \mathbb{R}$. -/
@[simp, grind =] theorem checkLoss_zero (p : ℝ) : checkLoss p 0 = 0 := by simp [checkLoss_def]

/-- At the lower boundary $p = 0$, check loss equals the negative part $\max(-u, 0)$. -/
@[simp, grind =] theorem checkLoss_zero_left (u : ℝ) : checkLoss 0 u = max (-u) 0 := by
  rw [checkLoss_def, zero_mul, zero_sub, neg_one_mul, max_comm]

/-- At the upper boundary $p = 1$, check loss equals the positive part $\max(u, 0)$. -/
@[simp, grind =] theorem checkLoss_one_left (u : ℝ) : checkLoss 1 u = max u 0 := by
  rw [checkLoss_def, one_mul, sub_self, zero_mul]

/-- The positive-residual branch $p u$ lower-bounds `checkLoss p u`. -/
theorem mul_le_checkLoss (p u : ℝ) : p * u ≤ checkLoss p u := le_max_left _ _

/-- The negative-residual branch $(p - 1) u$ lower-bounds `checkLoss p u`. -/
theorem sub_one_mul_le_checkLoss (p u : ℝ) : (p - 1) * u ≤ checkLoss p u := le_max_right _ _

/-- Upper-bound characterization of `checkLoss p u` by its two linear branches. -/
theorem checkLoss_le_iff {p u c : ℝ} : checkLoss p u ≤ c ↔ p * u ≤ c ∧ (p - 1) * u ≤ c :=
  max_le_iff

/-- On nonnegative residuals $u \ge 0$, `checkLoss p u = p * u`. -/
theorem checkLoss_of_nonneg {p u : ℝ} (hu : 0 ≤ u) : checkLoss p u = p * u :=
  max_eq_left (by linarith)

/-- On nonpositive residuals $u \le 0$, `checkLoss p u = (p - 1) * u`. -/
theorem checkLoss_of_nonpos {p u : ℝ} (hu : u ≤ 0) : checkLoss p u = (p - 1) * u :=
  max_eq_right (by linarith)

/-- Positive--negative part decomposition $f_p(u) = p \max(u, 0) + (1 - p) \max(-u, 0)$ for all
$p, u \in \mathbb{R}$. -/
theorem checkLoss_eq_pos_neg_part (p u : ℝ) :
    checkLoss p u = p * max u 0 + (1 - p) * max (-u) 0 := by
  rcases le_total 0 u with hu | hu
  · rw [checkLoss_of_nonneg hu, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]; ring
  · rw [checkLoss_of_nonpos hu, max_eq_right hu, max_eq_left (neg_nonneg.mpr hu)]; ring

/-- For quantile levels $p \in [0, 1]$, `checkLoss p u` is nonnegative everywhere. -/
theorem checkLoss_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (u : ℝ) : 0 ≤ checkLoss p u := by
  rw [checkLoss_eq_pos_neg_part]
  have hp₀ : 0 ≤ p := hp.1
  have hp₁ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  positivity

/-- Global nonnegativity of `checkLoss p` characterizes $p \in [0, 1]$. -/
theorem forall_checkLoss_nonneg_iff {p : ℝ} :
    (∀ u : ℝ, 0 ≤ checkLoss p u) ↔ p ∈ Set.Icc 0 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun hp u ↦ checkLoss_nonneg hp u⟩
  · have h1 := h 1
    rw [checkLoss_of_nonneg zero_le_one, mul_one] at h1
    exact h1
  · have hm1 := h (-1)
    rw [checkLoss_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at hm1
    linarith

/-- For interior quantile levels $p \in (0, 1)$, `checkLoss p u = 0` iff $u = 0$. -/
theorem checkLoss_eq_zero_iff {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {u : ℝ} :
    checkLoss p u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun hu ↦ by rw [hu, checkLoss_zero]⟩
  rcases le_total 0 u with hu | hu
  · rw [checkLoss_of_nonneg hu] at h
    exact (mul_eq_zero.mp h).resolve_left hp.1.ne'
  · rw [checkLoss_of_nonpos hu] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hp.2.ne)

/-- For interior quantile levels $p \in (0, 1)$, `checkLoss p u > 0` iff $u \ne 0$. -/
theorem checkLoss_pos_iff {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {u : ℝ} :
    0 < checkLoss p u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, checkLoss_eq_zero_iff hp]
  exact ⟨fun h ↦ h.2, fun hu ↦ ⟨checkLoss_nonneg ⟨hp.1.le, hp.2.le⟩ u, hu⟩⟩

/-- Positive homogeneity: $f_p(c u) = c f_p(u)$ for $c \ge 0$. -/
theorem checkLoss_mul_of_nonneg {p c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    checkLoss p (c * u) = c * checkLoss p u := by
  rw [checkLoss_def, checkLoss_def]
  have h1 : p * (c * u) = c * (p * u) := by ring
  have h2 : (p - 1) * (c * u) = c * ((p - 1) * u) := by ring
  rw [h1, h2, ← mul_max_of_nonneg _ _ hc]

/-- Subadditivity: $f_p(u + v) \le f_p(u) + f_p(v)$ for all $p, u, v \in \mathbb{R}$. -/
theorem checkLoss_add_le (p u v : ℝ) :
    checkLoss p (u + v) ≤ checkLoss p u + checkLoss p v := by
  rw [checkLoss_le_iff]
  exact ⟨(mul_add p u v).trans_le (add_le_add (mul_le_checkLoss p u) (mul_le_checkLoss p v)),
    (mul_add (p - 1) u v).trans_le
      (add_le_add (sub_one_mul_le_checkLoss p u) (sub_one_mul_le_checkLoss p v))⟩

/-- Convexity of `checkLoss p` on $\mathbb{R}$ for every $p \in \mathbb{R}$. -/
theorem convexOn_checkLoss (p : ℝ) : ConvexOn ℝ Set.univ (checkLoss p) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  calc
    checkLoss p (a • u + b • v)
      ≤ checkLoss p (a * u) + checkLoss p (b * v) := checkLoss_add_le p (a * u) (b * v)
    _ = a • checkLoss p u + b • checkLoss p v := by
      rw [checkLoss_mul_of_nonneg ha u, checkLoss_mul_of_nonneg hb v]; rfl

/-- Joint continuity of $(p, u) \mapsto f_p(u)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_uncurry_checkLoss : Continuous (fun q : ℝ × ℝ ↦ checkLoss q.1 q.2) :=
  (continuous_fst.mul continuous_snd).max
    ((continuous_fst.sub continuous_const).mul continuous_snd)

/-- Continuity of $u \mapsto f_p(u)$ on $\mathbb{R}$ for every $p \in \mathbb{R}$. -/
theorem continuous_checkLoss (p : ℝ) : Continuous (checkLoss p) :=
  (continuous_const.mul continuous_id).max
    ((continuous_const.sub continuous_const).mul continuous_id)

private lemma checkLoss_le_max_mul_abs {p : ℝ} (hp : p ∈ Set.Icc 0 1) (w : ℝ) :
    checkLoss p w ≤ max p (1 - p) * |w| := by
  rw [checkLoss_le_iff]
  have hp₀ : 0 ≤ p := hp.1
  have hp₁ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (le_abs_self w) hp₀).trans
      (mul_le_mul_of_nonneg_right (le_max_left p (1 - p)) (abs_nonneg w))
  · calc
      (p - 1) * w = (1 - p) * (-w) := by ring
      _ ≤ (1 - p) * |w| := mul_le_mul_of_nonneg_left (neg_le_abs w) hp₁
      _ ≤ max p (1 - p) * |w| :=
        mul_le_mul_of_nonneg_right (le_max_right p (1 - p)) (abs_nonneg w)

/-- Sharp $\max(p, 1 - p)$-Lipschitz estimate for `checkLoss p` when $p \in [0, 1]$. -/
theorem abs_checkLoss_sub_checkLoss_le_max {p : ℝ} (hp : p ∈ Set.Icc 0 1) (u v : ℝ) :
    |checkLoss p u - checkLoss p v| ≤ max p (1 - p) * |u - v| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hsub : checkLoss p u ≤ checkLoss p (u - v) + checkLoss p v := by
      simpa only [sub_add_cancel] using checkLoss_add_le p (u - v) v
    linarith [checkLoss_le_max_mul_abs hp (u - v)]
  · have hsub : checkLoss p v ≤ checkLoss p (v - u) + checkLoss p u := by
      simpa only [sub_add_cancel] using checkLoss_add_le p (v - u) u
    have hbound := checkLoss_le_max_mul_abs hp (v - u)
    rw [abs_sub_comm] at hbound
    linarith

/-- Unit Lipschitz bound $|f_p(u) - f_p(v)| \le |u - v|$ for $p \in [0, 1]$. -/
theorem abs_checkLoss_sub_checkLoss_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (u v : ℝ) :
    |checkLoss p u - checkLoss p v| ≤ |u - v| := by
  have hmax : max p (1 - p) ≤ 1 := max_le hp.2 (by linarith [hp.1])
  exact (abs_checkLoss_sub_checkLoss_le_max hp u v).trans
    ((mul_le_mul_of_nonneg_right hmax (abs_nonneg (u - v))).trans_eq (one_mul _))

/-- For $p \in [0, 1]$, `checkLoss p` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_checkLoss {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    LipschitzWith 1 (checkLoss p) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_checkLoss_sub_checkLoss_le hp u v

/-- Reflection symmetry $f_{1 - p}(-u) = f_p(u)$ across quantile level $1 / 2$ and residual sign. -/
theorem checkLoss_one_sub_neg (p u : ℝ) : checkLoss (1 - p) (-u) = checkLoss p u := by
  rw [checkLoss_def, checkLoss_def]
  have h1 : (1 - p) * (-u) = (p - 1) * u := by ring
  have h2 : (1 - p - 1) * (-u) = p * u := by ring
  rw [h1, h2, max_comm]

/-- Median specialization: at $p = 1 / 2$, check loss equals $|u| / 2$. -/
theorem checkLoss_one_half (u : ℝ) : checkLoss (1 / 2) u = |u| / 2 := by
  rcases le_total 0 u with hu | hu
  · rw [checkLoss_of_nonneg hu, abs_of_nonneg hu]; ring
  · rw [checkLoss_of_nonpos hu, abs_of_nonpos hu]; ring

end CheckLoss

/-! ### Finite Basis Linear Combinations -/

section BasisLinearComb

variable {ι α : Type*} [Fintype ι]

/-- Finite linear combination $\hat{q}_{b,\beta}(a) = \sum_{j \in \iota} \beta_j b_j(a)$ of basis
functions $b : \iota \to \alpha \to \mathbb{R}$ weighted by $\beta : \iota \to \mathbb{R}$. -/
@[expose] def basisLinearComb (b : ι → α → ℝ) (β : ι → ℝ) (a : α) : ℝ := ∑ j : ι, β j * b j a

lemma basisLinearComb_def (b : ι → α → ℝ) (β : ι → ℝ) (a : α) :
    basisLinearComb b β a = ∑ j : ι, β j * b j a := rfl

/-- Zero parameter vector produces the identically zero predictor. -/
@[simp, grind =] theorem basisLinearComb_zero (b : ι → α → ℝ) (a : α) :
    basisLinearComb b 0 a = 0 := by simp [basisLinearComb_def]

/-- Additivity of `basisLinearComb` in the parameter vector $\beta$. -/
theorem basisLinearComb_add (b : ι → α → ℝ) (β₁ β₂ : ι → ℝ) (a : α) :
    basisLinearComb b (β₁ + β₂) a = basisLinearComb b β₁ a + basisLinearComb b β₂ a := by
  simp only [basisLinearComb_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Negation equivariance of `basisLinearComb` in the parameter vector $\beta$. -/
theorem basisLinearComb_neg (b : ι → α → ℝ) (β : ι → ℝ) (a : α) :
    basisLinearComb b (-β) a = -basisLinearComb b β a := by
  simp only [basisLinearComb_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Subtraction preservation of `basisLinearComb` in the parameter vector $\beta$. -/
theorem basisLinearComb_sub (b : ι → α → ℝ) (β₁ β₂ : ι → ℝ) (a : α) :
    basisLinearComb b (β₁ - β₂) a = basisLinearComb b β₁ a - basisLinearComb b β₂ a := by
  simp only [basisLinearComb_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar-multiplication homogeneity of `basisLinearComb` in the parameter vector $\beta$. -/
theorem basisLinearComb_smul (b : ι → α → ℝ) (c : ℝ) (β : ι → ℝ) (a : α) :
    basisLinearComb b (c • β) a = c * basisLinearComb b β a := by
  simp only [basisLinearComb_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- `basisLinearComb b` bundled as an $\mathbb{R}$-linear map
$(\iota \to \mathbb{R}) \toₗ[\mathbb{R}] (\alpha \to \mathbb{R})$. -/
@[expose] def basisLinearCombLM (b : ι → α → ℝ) : (ι → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun := basisLinearComb b
  map_add' β₁ β₂ := funext (basisLinearComb_add b β₁ β₂)
  map_smul' c β := funext (basisLinearComb_smul b c β)

lemma basisLinearCombLM_def (b : ι → α → ℝ) (β : ι → ℝ) :
    basisLinearCombLM b β = basisLinearComb b β := rfl

@[simp, grind =] lemma basisLinearCombLM_apply (b : ι → α → ℝ) (β : ι → ℝ) (a : α) :
    basisLinearCombLM b β a = basisLinearComb b β a := rfl

private lemma continuous_sum {X γ : Type*} [TopologicalSpace X] (s : Finset γ) {f : γ → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise evaluation $\beta \mapsto \hat{q}_{b,\beta}(a)$ is continuous in product topology. -/
theorem continuous_basisLinearComb (b : ι → α → ℝ) (a : α) :
    Continuous (fun β : ι → ℝ ↦ basisLinearComb b β a) :=
  continuous_sum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const

end BasisLinearComb

/-! ### Empirical Quantile Regression Objective and Subspace Monotonicity -/

section EmpiricalQuantileLoss

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

/-- Empirical quantile loss
$J_p(b, t, x; \beta) = \sum_{k \in \kappa} f_p(x_k - \hat{q}_{b,\beta}(t_k))$ over finite basis
index set $\iota$ and finite sample index set $\kappa$. -/
@[expose]
def empiricalQuantileLoss (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) : ℝ :=
  ∑ k : κ, checkLoss p (x k - basisLinearComb b β (t k))

/-- Definitional unfolding of `empiricalQuantileLoss`. -/
lemma empiricalQuantileLoss_def (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) :
    empiricalQuantileLoss p b t x β = ∑ k : κ, checkLoss p (x k - basisLinearComb b β (t k)) :=
  rfl

/-- For $p \in [0, 1]$, `empiricalQuantileLoss p b t x β` is nonnegative for every $\beta$. -/
theorem empiricalQuantileLoss_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : ι → α → ℝ) (t : κ → α)
    (x : κ → ℝ) (β : ι → ℝ) :
    0 ≤ empiricalQuantileLoss p b t x β :=
  Finset.sum_nonneg fun k _ ↦ checkLoss_nonneg hp (x k - basisLinearComb b β (t k))

/-- For $p \in [0, 1]$, the range of `empiricalQuantileLoss p b t x` is bounded below. -/
theorem bddBelow_range_empiricalQuantileLoss {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : ι → α → ℝ)
    (t : κ → α) (x : κ → ℝ) :
    BddBelow (Set.range (empiricalQuantileLoss p b t x)) :=
  ⟨0, by rintro _ ⟨β, rfl⟩; exact empiricalQuantileLoss_nonneg hp b t x β⟩

/-- The range of `empiricalQuantileLoss p b t x` is always nonempty (inhabited at $\beta = 0$). -/
theorem range_empiricalQuantileLoss_nonempty (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) :
    (Set.range (empiricalQuantileLoss p b t x)).Nonempty :=
  ⟨empiricalQuantileLoss p b t x 0, 0, rfl⟩

/-- For $p \in [0, 1]$, the optimal empirical quantile value $\inf_\beta J_p(\beta) \ge 0$. -/
theorem sInf_range_empiricalQuantileLoss_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : ι → α → ℝ)
    (t : κ → α) (x : κ → ℝ) :
    0 ≤ sInf (Set.range (empiricalQuantileLoss p b t x)) :=
  le_csInf (range_empiricalQuantileLoss_nonempty p b t x) fun _ ⟨β, hβ⟩ ↦
    hβ ▸ empiricalQuantileLoss_nonneg hp b t x β

/-- For $p \in [0, 1]$ and any parameter $\beta$, the infimum of `empiricalQuantileLoss` is at most
`empiricalQuantileLoss p b t x β`. -/
theorem sInf_range_empiricalQuantileLoss_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : ι → α → ℝ)
    (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) :
    sInf (Set.range (empiricalQuantileLoss p b t x)) ≤ empiricalQuantileLoss p b t x β :=
  csInf_le (bddBelow_range_empiricalQuantileLoss hp b t x) ⟨β, rfl⟩

/-- Convexity of `empiricalQuantileLoss p b t x` on $\iota \to \mathbb{R}$ for every $p$. -/
theorem convexOn_empiricalQuantileLoss (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) :
    ConvexOn ℝ Set.univ (empiricalQuantileLoss p b t x) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  simp only [empiricalQuantileLoss_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have haff : x k - basisLinearComb b (a₁ • β₁ + a₂ • β₂) (t k) =
      a₁ • (x k - basisLinearComb b β₁ (t k)) + a₂ • (x k - basisLinearComb b β₂ (t k)) := by
    rw [basisLinearComb_add, basisLinearComb_smul, basisLinearComb_smul]
    simp only [smul_eq_mul]
    linear_combination -x k * hab
  rw [haff]
  exact (convexOn_checkLoss p).2 trivial trivial ha₁ ha₂ hab

/-- Continuity of `empiricalQuantileLoss p b t x` on $\iota \to \mathbb{R}$. -/
theorem continuous_empiricalQuantileLoss (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) :
    Continuous (empiricalQuantileLoss p b t x) :=
  continuous_sum Finset.univ fun k _ ↦
    (continuous_checkLoss p).comp (continuous_const.sub (continuous_basisLinearComb b (t k)))

/-- Observation-perturbation Lipschitz stability $|J_p(x; \beta) - J_p(y; \beta)| \le
\sum_k |x_k - y_k|$ for $p \in [0, 1]$. -/
theorem abs_empiricalQuantileLoss_sub_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : ι → α → ℝ)
    (t : κ → α) (x y : κ → ℝ) (β : ι → ℝ) :
    |empiricalQuantileLoss p b t x β - empiricalQuantileLoss p b t y β| ≤ ∑ k : κ, |x k - y k| := by
  rw [empiricalQuantileLoss_def, empiricalQuantileLoss_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (abs_checkLoss_sub_checkLoss_le hp _ _).trans_eq ?_
  congr 1; ring

/-- For interior levels $p \in (0, 1)$, the empirical quantile loss vanishes if and only if the
fitted predictor interpolates every sample target $x_k$. -/
theorem empiricalQuantileLoss_eq_zero_iff {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {b : ι → α → ℝ}
    {t : κ → α} {x : κ → ℝ} {β : ι → ℝ} :
    empiricalQuantileLoss p b t x β = 0 ↔ ∀ k : κ, basisLinearComb b β (t k) = x k := by
  rw [empiricalQuantileLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    checkLoss_nonneg ⟨hp.1.le, hp.2.le⟩ (x k - basisLinearComb b β (t k))]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · linarith [(checkLoss_eq_zero_iff hp).mp (h k (Finset.mem_univ k))]
  · rw [checkLoss_eq_zero_iff hp]; linarith [h k]

end EmpiricalQuantileLoss

section SubspaceMonotonicity

variable {ι₁ ι₂ κ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]

/-- If every basis function of $b_1$ lies in the linear span of $b_2$ on the sample covariates
$(t_k)_{k \in \kappa}$, then every parameter vector $\beta_1 : \iota_1 \to \mathbb{R}$ admits a
parameter vector $\beta_2 : \iota_2 \to \mathbb{R}$ matching its predictions on all sample points
and achieving the exact same empirical quantile loss. -/
theorem exists_empiricalQuantileLoss_eq_of_span (p : ℝ) {b₁ : ι₁ → α → ℝ} {b₂ : ι₂ → α → ℝ}
    {t : κ → α} (x : κ → ℝ)
    (hspan : ∀ j₁ : ι₁, ∃ c : ι₂ → ℝ, ∀ k : κ, b₁ j₁ (t k) = ∑ j₂ : ι₂, c j₂ * b₂ j₂ (t k))
    (β₁ : ι₁ → ℝ) :
    ∃ β₂ : ι₂ → ℝ,
      (∀ k : κ, basisLinearComb b₂ β₂ (t k) = basisLinearComb b₁ β₁ (t k)) ∧
        empiricalQuantileLoss p b₂ t x β₂ = empiricalQuantileLoss p b₁ t x β₁ := by
  choose c hc using hspan
  have hpred : ∀ k : κ,
      basisLinearComb b₂ (fun j₂ ↦ ∑ j₁ : ι₁, β₁ j₁ * c j₁ j₂) (t k) =
        basisLinearComb b₁ β₁ (t k) := fun k ↦ by
    simp only [basisLinearComb_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [hc j₁ k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun j₂ ↦ ∑ j₁ : ι₁, β₁ j₁ * c j₁ j₂, hpred, ?_⟩
  simp only [empiricalQuantileLoss_def, hpred]

/-- Subspace monotonicity of empirical quantile regression: when $p \in [0, 1]$ and every basis
function in $b_1$ is a sample-point linear combination of $b_2$, the infimum empirical quantile loss
over $b_2$ is at most that over $b_1$. -/
theorem sInf_range_empiricalQuantileLoss_le_of_span {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {b₁ : ι₁ → α → ℝ} {b₂ : ι₂ → α → ℝ} {t : κ → α} (x : κ → ℝ)
    (hspan : ∀ j₁ : ι₁, ∃ c : ι₂ → ℝ, ∀ k : κ, b₁ j₁ (t k) = ∑ j₂ : ι₂, c j₂ * b₂ j₂ (t k)) :
    sInf (Set.range (empiricalQuantileLoss p b₂ t x)) ≤
      sInf (Set.range (empiricalQuantileLoss p b₁ t x)) := by
  refine le_csInf (range_empiricalQuantileLoss_nonempty p b₁ t x) ?_
  rintro _ ⟨β₁, rfl⟩
  obtain ⟨β₂, -, hloss⟩ := exists_empiricalQuantileLoss_eq_of_span p x hspan β₁
  exact hloss ▸ sInf_range_empiricalQuantileLoss_le hp b₂ t x β₂

end SubspaceMonotonicity

/-! ### Koenker--Bassett Linear Programming Reformulation -/

section LPFeasibility

variable {ι κ α : Type*} [Fintype ι]

/-- Feasibility predicate for the Koenker--Bassett linear program: nonnegative slack vectors
$u^+, u^- : \kappa \to \mathbb{R}$ splitting each residual as
$x_k - \hat{q}_{b,\beta}(t_k) = u^+_k - u^-_k$. -/
@[expose] def IsQuantileLPFeasible (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ)
    (uPos uNeg : κ → ℝ) : Prop :=
  (∀ k, 0 ≤ uPos k) ∧ (∀ k, 0 ≤ uNeg k) ∧
    ∀ k, x k - basisLinearComb b β (t k) = uPos k - uNeg k

lemma isQuantileLPFeasible_def (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ)
    (uPos uNeg : κ → ℝ) :
    IsQuantileLPFeasible b t x β uPos uNeg =
      ((∀ k, 0 ≤ uPos k) ∧ (∀ k, 0 ≤ uNeg k) ∧
        ∀ k, x k - basisLinearComb b β (t k) = uPos k - uNeg k) := rfl

@[grind =] theorem isQuantileLPFeasible_iff {b : ι → α → ℝ} {t : κ → α} {x : κ → ℝ}
    {β : ι → ℝ} {uPos uNeg : κ → ℝ} :
    IsQuantileLPFeasible b t x β uPos uNeg ↔
      (∀ k, 0 ≤ uPos k) ∧ (∀ k, 0 ≤ uNeg k) ∧
        ∀ k, x k - basisLinearComb b β (t k) = uPos k - uNeg k := Iff.rfl

/-- Convexity of the Koenker--Bassett LP feasible polyhedron in
$(\iota \to \mathbb{R}) \times (\kappa \to \mathbb{R}) \times (\kappa \to \mathbb{R})$. -/
theorem convex_setOf_isQuantileLPFeasible (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) :
    Convex ℝ {q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2} := by
  rintro ⟨β₁, uP₁, uN₁⟩ ⟨huP₁, huN₁, hres₁⟩ ⟨β₂, uP₂, uN₂⟩ ⟨huP₂, huN₂, hres₂⟩ a₁ a₂ ha₁ ha₂ hab
  dsimp only at huP₁ huN₁ hres₁ huP₂ huN₂ hres₂
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha₁ (huP₁ k)) (mul_nonneg ha₂ (huP₂ k)),
    fun k ↦ add_nonneg (mul_nonneg ha₁ (huN₁ k)) (mul_nonneg ha₂ (huN₂ k)), fun k ↦ ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [basisLinearComb_add, basisLinearComb_smul, basisLinearComb_smul]
  linear_combination -x k * hab + a₁ * hres₁ k + a₂ * hres₂ k

/-- Canonical positive slack $u^+_k(\beta) = \max(x_k - \hat{q}_{b,\beta}(t_k), 0)$. -/
@[expose] def quantilePosSlack (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) (k : κ) : ℝ :=
  max (x k - basisLinearComb b β (t k)) 0

lemma quantilePosSlack_def (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) (k : κ) :
    quantilePosSlack b t x β k = max (x k - basisLinearComb b β (t k)) 0 := rfl

/-- Canonical negative slack $u^-_k(\beta) = \max(-(x_k - \hat{q}_{b,\beta}(t_k)), 0)$. -/
@[expose] def quantileNegSlack (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) (k : κ) : ℝ :=
  max (-(x k - basisLinearComb b β (t k))) 0

lemma quantileNegSlack_def (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) (k : κ) :
    quantileNegSlack b t x β k = max (-(x k - basisLinearComb b β (t k))) 0 := rfl

/-- Nonnegativity of the canonical positive slack `quantilePosSlack`. -/
theorem quantilePosSlack_nonneg (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) (k : κ) :
    0 ≤ quantilePosSlack b t x β k := le_max_right _ _

/-- Nonnegativity of the canonical negative slack `quantileNegSlack`. -/
theorem quantileNegSlack_nonneg (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) (k : κ) :
    0 ≤ quantileNegSlack b t x β k := le_max_right _ _

/-- Residual decomposition $u^+_k(\beta) - u^-_k(\beta) = x_k - \hat{q}_{b,\beta}(t_k)$ for
canonical slacks. -/
theorem quantilePosSlack_sub_quantileNegSlack (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ)
    (β : ι → ℝ) (k : κ) :
    quantilePosSlack b t x β k - quantileNegSlack b t x β k = x k - basisLinearComb b β (t k) := by
  rw [quantilePosSlack_def, quantileNegSlack_def]
  rcases le_total 0 (x k - basisLinearComb b β (t k)) with hr | hr
  · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), sub_zero]
  · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_sub, neg_neg]

/-- Complementarity product $u^+_k(\beta) u^-_k(\beta) = 0$ of the canonical slacks. -/
theorem quantilePosSlack_mul_quantileNegSlack (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ)
    (β : ι → ℝ) (k : κ) :
    quantilePosSlack b t x β k * quantileNegSlack b t x β k = 0 := by
  rw [quantilePosSlack_def, quantileNegSlack_def]
  rcases le_total 0 (x k - basisLinearComb b β (t k)) with hr | hr
  · rw [max_eq_right (neg_nonpos.mpr hr), mul_zero]
  · rw [max_eq_right hr, zero_mul]

/-- Pointwise minimum complementarity $\min(u^+_k(\beta), u^-_k(\beta)) = 0$ of canonical slacks. -/
theorem min_quantilePosSlack_quantileNegSlack (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ)
    (β : ι → ℝ) (k : κ) :
    min (quantilePosSlack b t x β k) (quantileNegSlack b t x β k) = 0 := by
  rw [quantilePosSlack_def, quantileNegSlack_def]
  rcases le_total 0 (x k - basisLinearComb b β (t k)) with hr | hr
  · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), min_eq_right hr]
  · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), min_eq_left (neg_nonneg.mpr hr)]

/-- Every parameter vector $\beta$ is LP-feasible when paired with its canonical slacks. -/
theorem isQuantileLPFeasible_quantileSlack (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (β : ι → ℝ) :
    IsQuantileLPFeasible b t x β (quantilePosSlack b t x β) (quantileNegSlack b t x β) :=
  ⟨quantilePosSlack_nonneg b t x β, quantileNegSlack_nonneg b t x β, fun k ↦
    (quantilePosSlack_sub_quantileNegSlack b t x β k).symm⟩

/-- The LP feasible set is always nonempty (inhabited by $\beta = 0$ with canonical slacks). -/
theorem setOf_isQuantileLPFeasible_nonempty (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) :
    {q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2}.Nonempty :=
  ⟨(0, quantilePosSlack b t x 0, quantileNegSlack b t x 0),
    isQuantileLPFeasible_quantileSlack b t x 0⟩

end LPFeasibility

section LPObjective

variable {κ : Type*} [Fintype κ]

/-- Koenker--Bassett linear programming objective
$L_p(u^+, u^-) = \sum_{k \in \kappa} (p u^+_k + (1 - p) u^-_k)$. -/
@[expose] def quantileLPObj (p : ℝ) (uPos uNeg : κ → ℝ) : ℝ :=
  ∑ k : κ, (p * uPos k + (1 - p) * uNeg k)

lemma quantileLPObj_def (p : ℝ) (uPos uNeg : κ → ℝ) :
    quantileLPObj p uPos uNeg = ∑ k : κ, (p * uPos k + (1 - p) * uNeg k) := rfl

/-- Zero slack vectors yield zero LP objective. -/
@[simp, grind =] theorem quantileLPObj_zero (p : ℝ) :
    quantileLPObj p (0 : κ → ℝ) (0 : κ → ℝ) = 0 := by simp [quantileLPObj_def]

/-- Additivity of `quantileLPObj` on slack pairs $(u^+, u^-)$. -/
theorem quantileLPObj_add (p : ℝ) (uPos₁ uPos₂ uNeg₁ uNeg₂ : κ → ℝ) :
    quantileLPObj p (uPos₁ + uPos₂) (uNeg₁ + uNeg₂) =
      quantileLPObj p uPos₁ uNeg₁ + quantileLPObj p uPos₂ uNeg₂ := by
  simp only [quantileLPObj_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `quantileLPObj` on slack pairs $(u^+, u^-)$. -/
theorem quantileLPObj_smul (p c : ℝ) (uPos uNeg : κ → ℝ) :
    quantileLPObj p (c • uPos) (c • uNeg) = c * quantileLPObj p uPos uNeg := by
  simp only [quantileLPObj_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `quantileLPObj p` bundled as an $\mathbb{R}$-linear functional on
$(\kappa \to \mathbb{R}) \times (\kappa \to \mathbb{R})$. -/
@[expose] def quantileLPObjLM (p : ℝ) : ((κ → ℝ) × (κ → ℝ)) →ₗ[ℝ] ℝ where
  toFun q := quantileLPObj p q.1 q.2
  map_add' q₁ q₂ := quantileLPObj_add p q₁.1 q₂.1 q₁.2 q₂.2
  map_smul' c q := quantileLPObj_smul p c q.1 q.2

lemma quantileLPObjLM_def (p : ℝ) (q : (κ → ℝ) × (κ → ℝ)) :
    quantileLPObjLM p q = quantileLPObj p q.1 q.2 := rfl

@[simp, grind =] lemma quantileLPObjLM_apply (p : ℝ) (uPos uNeg : κ → ℝ) :
    quantileLPObjLM p (uPos, uNeg) = quantileLPObj p uPos uNeg := rfl

/-- Continuity of $(u^+, u^-) \mapsto L_p(u^+, u^-)$ in the product topology. -/
theorem continuous_quantileLPObj (p : ℝ) :
    Continuous (fun q : (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.1 q.2) :=
  continuous_sum Finset.univ fun k _ ↦
    (continuous_const.mul ((continuous_apply k).comp continuous_fst)).add
      (continuous_const.mul ((continuous_apply k).comp continuous_snd))

/-- Nonnegativity of `quantileLPObj p uPos uNeg` for $p \in [0, 1]$ and nonnegative slacks. -/
theorem quantileLPObj_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) {uPos uNeg : κ → ℝ}
    (hPos : ∀ k, 0 ≤ uPos k) (hNeg : ∀ k, 0 ≤ uNeg k) :
    0 ≤ quantileLPObj p uPos uNeg := by
  rw [quantileLPObj_def]
  have hp₀ : 0 ≤ p := hp.1
  have hp₁ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hkP := hPos k
  have hkN := hNeg k
  positivity

end LPObjective

section LPEquivalence

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

/-- Nonnegativity of `quantileLPObj` at every LP-feasible triple when $p \in [0, 1]$. -/
theorem quantileLPObj_nonneg_of_isQuantileLPFeasible {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {b : ι → α → ℝ} {t : κ → α} {x : κ → ℝ} {β : ι → ℝ} {uPos uNeg : κ → ℝ}
    (hfeas : IsQuantileLPFeasible b t x β uPos uNeg) :
    0 ≤ quantileLPObj p uPos uNeg :=
  quantileLPObj_nonneg hp hfeas.1 hfeas.2.1

/-- Evaluated on the canonical slacks $(u^+(\beta), u^-(\beta))$, `quantileLPObj` equals
`empiricalQuantileLoss p b t x β`. -/
theorem quantileLPObj_quantileSlack_eq (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ)
    (β : ι → ℝ) :
    quantileLPObj p (quantilePosSlack b t x β) (quantileNegSlack b t x β) =
      empiricalQuantileLoss p b t x β := by
  simp only [quantileLPObj_def, empiricalQuantileLoss_def, quantilePosSlack_def,
    quantileNegSlack_def]
  exact Finset.sum_congr rfl fun _ _ ↦ (checkLoss_eq_pos_neg_part p _).symm

private lemma lp_term_sub_checkLoss (p a b' : ℝ) :
    (p * a + (1 - p) * b') - checkLoss p (a - b') = min a b' := by
  rcases le_total b' a with hab | hab
  · rw [checkLoss_of_nonneg (sub_nonneg.mpr hab), min_eq_right hab]; ring
  · rw [checkLoss_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]; ring

/-- Exact slack-excess identity: whenever $x_k - \hat{q}_{b,\beta}(t_k) = u^+_k - u^-_k$ for all
$k$, $L_p(u^+, u^-) - J_p(\beta) = \sum_{k \in \kappa} \min(u^+_k, u^-_k)$. -/
theorem quantileLPObj_sub_empiricalQuantileLoss (p : ℝ) {b : ι → α → ℝ} {t : κ → α} {x : κ → ℝ}
    {β : ι → ℝ} {uPos uNeg : κ → ℝ}
    (hres : ∀ k, x k - basisLinearComb b β (t k) = uPos k - uNeg k) :
    quantileLPObj p uPos uNeg - empiricalQuantileLoss p b t x β =
      ∑ k : κ, min (uPos k) (uNeg k) := by
  rw [quantileLPObj_def, empiricalQuantileLoss_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hres k]
  exact lp_term_sub_checkLoss p (uPos k) (uNeg k)

/-- For every LP-feasible triple $(\beta, u^+, u^-)$, the empirical quantile loss is bounded above
by the linear LP objective: $J_p(\beta) \le L_p(u^+, u^-)$. -/
theorem empiricalQuantileLoss_le_quantileLPObj (p : ℝ) {b : ι → α → ℝ} {t : κ → α} {x : κ → ℝ}
    {β : ι → ℝ} {uPos uNeg : κ → ℝ} (hfeas : IsQuantileLPFeasible b t x β uPos uNeg) :
    empiricalQuantileLoss p b t x β ≤ quantileLPObj p uPos uNeg := by
  have hdiff := quantileLPObj_sub_empiricalQuantileLoss p hfeas.2.2
  have hmin : 0 ≤ ∑ k : κ, min (uPos k) (uNeg k) :=
    Finset.sum_nonneg fun k _ ↦ le_min (hfeas.1 k) (hfeas.2.1 k)
  linarith

/-- For an LP-feasible triple $(\beta, u^+, u^-)$, $L_p(u^+, u^-) = J_p(\beta)$ holds if and only if
$(u^+, u^-)$ equals the canonical slack pair $(u^+(\beta), u^-(\beta))$. -/
theorem quantileLPObj_eq_empiricalQuantileLoss_iff (p : ℝ) {b : ι → α → ℝ} {t : κ → α}
    {x : κ → ℝ} {β : ι → ℝ} {uPos uNeg : κ → ℝ} (hfeas : IsQuantileLPFeasible b t x β uPos uNeg) :
    quantileLPObj p uPos uNeg = empiricalQuantileLoss p b t x β ↔
      uPos = quantilePosSlack b t x β ∧ uNeg = quantileNegSlack b t x β := by
  refine ⟨fun heq ↦ ?_, fun ⟨hP, hN⟩ ↦ by rw [hP, hN, quantileLPObj_quantileSlack_eq]⟩
  have hdiff := quantileLPObj_sub_empiricalQuantileLoss p hfeas.2.2
  rw [heq, sub_self, eq_comm] at hdiff
  have hzero : ∀ k : κ, min (uPos k) (uNeg k) = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ le_min (hfeas.1 i) (hfeas.2.1 i)).mp hdiff k
      (Finset.mem_univ k)
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · rw [quantilePosSlack_def, hfeas.2.2 k]
    rcases min_choice (uPos k) (uNeg k) with hmin | hmin
    · have hp0 : uPos k = 0 := hmin.symm.trans (hzero k)
      rw [hp0, zero_sub, max_eq_right (neg_nonpos.mpr (hfeas.2.1 k))]
    · have hn0 : uNeg k = 0 := hmin.symm.trans (hzero k)
      rw [hn0, sub_zero, max_eq_left (hfeas.1 k)]
  · rw [quantileNegSlack_def, hfeas.2.2 k]
    rcases min_choice (uPos k) (uNeg k) with hmin | hmin
    · have hp0 : uPos k = 0 := hmin.symm.trans (hzero k)
      rw [hp0, zero_sub, neg_neg, max_eq_left (hfeas.2.1 k)]
    · have hn0 : uNeg k = 0 := hmin.symm.trans (hzero k)
      rw [hn0, sub_zero, max_eq_right (neg_nonpos.mpr (hfeas.1 k))]

/-- Koenker--Bassett global minimizer characterization: a triple $(\beta, u^+, u^-)$ is LP-feasible
and globally minimizes `quantileLPObj` over the LP feasible set if and only if $\beta$ globally
minimizes `empiricalQuantileLoss p b t x` on $\iota \to \mathbb{R}$ and $(u^+, u^-)$ equals the
canonical slack pair $(u^+(\beta), u^-(\beta))$. -/
theorem isMinOn_quantileLPObj_and_feasible_iff (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ)
    (β : ι → ℝ) (uPos uNeg : κ → ℝ) :
    (IsQuantileLPFeasible b t x β uPos uNeg ∧
      IsMinOn (fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2)
        {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2} (β, uPos, uNeg)) ↔
      IsMinOn (empiricalQuantileLoss p b t x) Set.univ β ∧
        uPos = quantilePosSlack b t x β ∧ uNeg = quantileNegSlack b t x β := by
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ?_, fun ⟨hmin, hP, hN⟩ ↦ ?_⟩
  · have hcand : (β, quantilePosSlack b t x β, quantileNegSlack b t x β) ∈
        {q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2} :=
      isQuantileLPFeasible_quantileSlack b t x β
    have hle_self : quantileLPObj p uPos uNeg ≤ empiricalQuantileLoss p b t x β := by
      have hcmp : quantileLPObj p uPos uNeg ≤
          quantileLPObj p (quantilePosSlack b t x β) (quantileNegSlack b t x β) := hmin hcand
      rwa [quantileLPObj_quantileSlack_eq] at hcmp
    have heq_self : quantileLPObj p uPos uNeg = empiricalQuantileLoss p b t x β :=
      le_antisymm hle_self (empiricalQuantileLoss_le_quantileLPObj p hfeas)
    obtain ⟨hP, hN⟩ := (quantileLPObj_eq_empiricalQuantileLoss_iff p hfeas).mp heq_self
    refine ⟨fun β' _ ↦ ?_, hP, hN⟩
    have hcand' : (β', quantilePosSlack b t x β', quantileNegSlack b t x β') ∈
        {q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2} :=
      isQuantileLPFeasible_quantileSlack b t x β'
    have hcmp' : quantileLPObj p uPos uNeg ≤
        quantileLPObj p (quantilePosSlack b t x β') (quantileNegSlack b t x β') := hmin hcand'
    rwa [heq_self, quantileLPObj_quantileSlack_eq] at hcmp'
  · subst hP; subst hN
    refine ⟨isQuantileLPFeasible_quantileSlack b t x β, ?_⟩
    rintro ⟨β', uPos', uNeg'⟩ hfeas'
    calc
      quantileLPObj p (quantilePosSlack b t x β) (quantileNegSlack b t x β)
        = empiricalQuantileLoss p b t x β := quantileLPObj_quantileSlack_eq p b t x β
      _ ≤ empiricalQuantileLoss p b t x β' := @hmin β' trivial
      _ ≤ quantileLPObj p uPos' uNeg' := empiricalQuantileLoss_le_quantileLPObj p hfeas'

/-- Canonical-slack global minimizer equivalence between the Koenker--Bassett linear program and
unconstrained `empiricalQuantileLoss`. -/
theorem isMinOn_quantileLPObj_quantileSlack_iff (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ)
    (β : ι → ℝ) :
    IsMinOn (fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2)
      {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2}
      (β, quantilePosSlack b t x β, quantileNegSlack b t x β) ↔
      IsMinOn (empiricalQuantileLoss p b t x) Set.univ β := by
  have h := isMinOn_quantileLPObj_and_feasible_iff p b t x β
    (quantilePosSlack b t x β) (quantileNegSlack b t x β)
  exact ⟨fun hm ↦ (h.mp ⟨isQuantileLPFeasible_quantileSlack b t x β, hm⟩).1,
    fun hm ↦ (h.mpr ⟨hm, rfl, rfl⟩).2⟩

/-- Equivalence of attained minimum values (`IsLeast`) between the Koenker--Bassett LP and
unconstrained `empiricalQuantileLoss`. -/
theorem isLeast_quantileLPObj_iff (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) (v : ℝ) :
    IsLeast ((fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2) ''
      {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2}) v ↔
      IsLeast (Set.range (empiricalQuantileLoss p b t x)) v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨β, uPos, uNeg⟩, hfeas, rfl⟩, hlb⟩
    have hmin : IsMinOn (fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2)
        {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2} (β, uPos, uNeg) :=
      fun q hq ↦ hlb ⟨q, hq, rfl⟩
    obtain ⟨hβ, hP, hN⟩ := (isMinOn_quantileLPObj_and_feasible_iff p b t x β uPos uNeg).mp
      ⟨hfeas, hmin⟩
    subst hP; subst hN
    dsimp only
    rw [quantileLPObj_quantileSlack_eq]
    exact ⟨⟨β, rfl⟩, by rintro _ ⟨β', rfl⟩; exact @hβ β' trivial⟩
  · rintro ⟨⟨β, rfl⟩, hlb⟩
    refine ⟨⟨(β, quantilePosSlack b t x β, quantileNegSlack b t x β),
      isQuantileLPFeasible_quantileSlack b t x β, quantileLPObj_quantileSlack_eq p b t x β⟩, ?_⟩
    rintro _ ⟨⟨β', uPos', uNeg'⟩, hfeas', rfl⟩
    exact (hlb ⟨β', rfl⟩).trans (empiricalQuantileLoss_le_quantileLPObj p hfeas')

/-- For $p \in [0, 1]$, the image of `quantileLPObj` over the LP feasible set is bounded below. -/
theorem bddBelow_image_quantileLPObj_feasible {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : ι → α → ℝ)
    (t : κ → α) (x : κ → ℝ) :
    BddBelow ((fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2) ''
      {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2}) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact quantileLPObj_nonneg_of_isQuantileLPFeasible hp hq⟩

/-- The image of `quantileLPObj` over the LP feasible set is nonempty. -/
theorem image_quantileLPObj_feasible_nonempty (p : ℝ) (b : ι → α → ℝ) (t : κ → α) (x : κ → ℝ) :
    ((fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2) ''
      {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2}).Nonempty :=
  (setOf_isQuantileLPFeasible_nonempty b t x).image _

/-- Equality of infima: for $p \in [0, 1]$, the infimum of the Koenker--Bassett linear program over
its feasible polyhedron equals the unconstrained infimum of `empiricalQuantileLoss`. -/
theorem sInf_image_quantileLPObj_feasible_eq {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : ι → α → ℝ)
    (t : κ → α) (x : κ → ℝ) :
    sInf ((fun q : (ι → ℝ) × (κ → ℝ) × (κ → ℝ) ↦ quantileLPObj p q.2.1 q.2.2) ''
      {q | IsQuantileLPFeasible b t x q.1 q.2.1 q.2.2}) =
      sInf (Set.range (empiricalQuantileLoss p b t x)) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (range_empiricalQuantileLoss_nonempty p b t x) ?_
    rintro _ ⟨β, rfl⟩
    rw [← quantileLPObj_quantileSlack_eq p b t x β]
    exact csInf_le (bddBelow_image_quantileLPObj_feasible hp b t x)
      ⟨(β, quantilePosSlack b t x β, quantileNegSlack b t x β),
        isQuantileLPFeasible_quantileSlack b t x β, rfl⟩
  · refine le_csInf (image_quantileLPObj_feasible_nonempty p b t x) ?_
    rintro _ ⟨⟨β, uPos, uNeg⟩, hfeas, rfl⟩
    exact (sInf_range_empiricalQuantileLoss_le hp b t x β).trans
      (empiricalQuantileLoss_le_quantileLPObj p hfeas)

end LPEquivalence

/-! ### Finite-Sample Quantile and Outlier-Robust Regression Benchmarks -/

section Benchmarks

private lemma basisLinearComb_unit_const {α : Type*} (β : Unit → ℝ) (a : α) :
    basisLinearComb (fun _ : Unit ↦ fun _ : α ↦ (1 : ℝ)) β a = β () := by
  simp [basisLinearComb_def]

/-- On the three-point sample `![0, 1, 3]`, median ($p = 1 / 2$) constant-intercept regression
attains minimum value $3 / 2$ uniquely at $\beta = \mathrm{const}\ 1$. -/
theorem empiricalQuantileLoss_fin3_median_unique_min (β : Unit → ℝ) :
    (3 : ℝ) / 2 ≤
      empiricalQuantileLoss (1 / 2) (fun _ : Unit ↦ fun _ : Unit ↦ 1) (fun _ : Fin 3 ↦ ())
        ![0, 1, 3] β ∧
      (empiricalQuantileLoss (1 / 2) (fun _ : Unit ↦ fun _ : Unit ↦ 1) (fun _ : Fin 3 ↦ ())
        ![0, 1, 3] β = 3 / 2 ↔ β = fun _ ↦ 1) := by
  have heval : empiricalQuantileLoss (1 / 2) (fun _ : Unit ↦ fun _ : Unit ↦ 1)
      (fun _ : Fin 3 ↦ ()) ![0, 1, 3] β = (|0 - β ()| + |1 - β ()| + |3 - β ()|) / 2 := by
    rw [empiricalQuantileLoss_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      basisLinearComb_unit_const, checkLoss_one_half]
    ring
  rw [heval]
  have h0 : β () ≤ |0 - β ()| := by simpa only [zero_sub, neg_neg] using neg_le_abs (0 - β ())
  have h1 : 0 ≤ |1 - β ()| := abs_nonneg (1 - β ())
  have h3 : 3 - β () ≤ |3 - β ()| := le_abs_self (3 - β ())
  refine ⟨by linarith, ⟨fun heq ↦ funext fun u ↦ ?_, fun hβ ↦ by rw [hβ]; norm_num⟩⟩
  cases u
  have habs1 : |1 - β ()| = 0 := by linarith
  linarith [abs_eq_zero.mp habs1]

/-- LP counterpart on `![0, 1, 3]` at $p = 1 / 2$: the unique global LP minimizer has intercept $1$,
positive slacks `![0, 0, 2]`, and negative slacks `![1, 0, 0]`. -/
theorem isMinOn_quantileLPObj_fin3_median_iff (β : Unit → ℝ) (uPos uNeg : Fin 3 → ℝ) :
    (IsQuantileLPFeasible (fun _ : Unit ↦ fun _ : Unit ↦ 1) (fun _ : Fin 3 ↦ ()) ![0, 1, 3] β
        uPos uNeg ∧
      IsMinOn (fun q : (Unit → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ quantileLPObj (1 / 2) q.2.1 q.2.2)
        {q | IsQuantileLPFeasible (fun _ : Unit ↦ fun _ : Unit ↦ 1) (fun _ : Fin 3 ↦ ())
          ![0, 1, 3] q.1 q.2.1 q.2.2} (β, uPos, uNeg)) ↔
      β = (fun _ ↦ 1) ∧ uPos = ![0, 0, 2] ∧ uNeg = ![1, 0, 0] := by
  let b₀ : Unit → Unit → ℝ := fun _ _ ↦ 1
  let t₃ : Fin 3 → Unit := fun _ ↦ ()
  rw [isMinOn_quantileLPObj_and_feasible_iff]
  have hone : empiricalQuantileLoss (1 / 2) b₀ t₃ ![0, 1, 3] (fun _ ↦ 1) = 3 / 2 :=
    (empiricalQuantileLoss_fin3_median_unique_min (fun _ ↦ 1)).2.mpr rfl
  have hslackP : quantilePosSlack b₀ t₃ ![0, 1, 3] (fun _ ↦ 1) = ![0, 0, 2] := by
    ext k; fin_cases k <;> simp only [b₀, quantilePosSlack_def, basisLinearComb_unit_const,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> norm_num
  have hslackN : quantileNegSlack b₀ t₃ ![0, 1, 3] (fun _ ↦ 1) = ![1, 0, 0] := by
    ext k; fin_cases k <;> simp only [b₀, quantileNegSlack_def, basisLinearComb_unit_const,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> norm_num
  refine ⟨fun ⟨hmin, hP, hN⟩ ↦ ?_, fun ⟨hβ, hP, hN⟩ ↦ ?_⟩
  · have hcmp : empiricalQuantileLoss (1 / 2) b₀ t₃ ![0, 1, 3] β ≤
        empiricalQuantileLoss (1 / 2) b₀ t₃ ![0, 1, 3] (fun _ ↦ 1) := @hmin (fun _ ↦ 1) trivial
    rw [hone] at hcmp
    have hβ : β = fun _ ↦ 1 := (empiricalQuantileLoss_fin3_median_unique_min β).2.mp
      (le_antisymm hcmp (empiricalQuantileLoss_fin3_median_unique_min β).1)
    subst hβ; exact ⟨rfl, hP.trans hslackP, hN.trans hslackN⟩
  · subst hβ
    refine ⟨fun β' _ ↦ ?_, hP.trans hslackP.symm, hN.trans hslackN.symm⟩
    rw [hone]; exact (empiricalQuantileLoss_fin3_median_unique_min β').1

/-- On the three-point sample `![0, 1, 3]`, lower-quartile ($p = 1 / 4$) constant-intercept
regression shifts its unique global minimizer from $1$ to $0$, attaining minimum value $1$. -/
theorem empiricalQuantileLoss_fin3_quartile_unique_min (β : Unit → ℝ) :
    (1 : ℝ) ≤
      empiricalQuantileLoss (1 / 4) (fun _ : Unit ↦ fun _ : Unit ↦ 1) (fun _ : Fin 3 ↦ ())
        ![0, 1, 3] β ∧
      (empiricalQuantileLoss (1 / 4) (fun _ : Unit ↦ fun _ : Unit ↦ 1) (fun _ : Fin 3 ↦ ())
        ![0, 1, 3] β = 1 ↔ β = fun _ ↦ 0) := by
  have heval : empiricalQuantileLoss (1 / 4) (fun _ : Unit ↦ fun _ : Unit ↦ 1)
      (fun _ : Fin 3 ↦ ()) ![0, 1, 3] β =
      checkLoss (1 / 4) (0 - β ()) + checkLoss (1 / 4) (1 - β ()) +
        checkLoss (1 / 4) (3 - β ()) := by
    rw [empiricalQuantileLoss_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      basisLinearComb_unit_const]
  rw [heval]
  have h0P := mul_le_checkLoss (1 / 4) (0 - β ())
  have h0N := sub_one_mul_le_checkLoss (1 / 4) (0 - β ())
  have h1P := mul_le_checkLoss (1 / 4) (1 - β ())
  have h3P := mul_le_checkLoss (1 / 4) (3 - β ())
  refine ⟨?_, ⟨fun heq ↦ funext fun u ↦ ?_, fun hβ ↦ ?_⟩⟩
  · linarith
  · cases u; linarith
  · rw [hβ, checkLoss_of_nonneg (by norm_num : (0 : ℝ) ≤ 0 - 0),
      checkLoss_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0),
      checkLoss_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 - 0)]; norm_num

/-- LP counterpart on `![0, 1, 3]` at $p = 1 / 4$: the unique global LP minimizer has intercept $0$,
positive slacks `![0, 1, 3]`, and negative slacks `![0, 0, 0]`. -/
theorem isMinOn_quantileLPObj_fin3_quartile_iff (β : Unit → ℝ) (uPos uNeg : Fin 3 → ℝ) :
    (IsQuantileLPFeasible (fun _ : Unit ↦ fun _ : Unit ↦ 1) (fun _ : Fin 3 ↦ ()) ![0, 1, 3] β
        uPos uNeg ∧
      IsMinOn (fun q : (Unit → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ quantileLPObj (1 / 4) q.2.1 q.2.2)
        {q | IsQuantileLPFeasible (fun _ : Unit ↦ fun _ : Unit ↦ 1) (fun _ : Fin 3 ↦ ())
          ![0, 1, 3] q.1 q.2.1 q.2.2} (β, uPos, uNeg)) ↔
      β = (fun _ ↦ 0) ∧ uPos = ![0, 1, 3] ∧ uNeg = ![0, 0, 0] := by
  let b₀ : Unit → Unit → ℝ := fun _ _ ↦ 1
  let t₃ : Fin 3 → Unit := fun _ ↦ ()
  rw [isMinOn_quantileLPObj_and_feasible_iff]
  have hzero : empiricalQuantileLoss (1 / 4) b₀ t₃ ![0, 1, 3] (fun _ ↦ 0) = 1 :=
    (empiricalQuantileLoss_fin3_quartile_unique_min (fun _ ↦ 0)).2.mpr rfl
  have hslackP : quantilePosSlack b₀ t₃ ![0, 1, 3] (fun _ ↦ 0) = ![0, 1, 3] := by
    ext k; fin_cases k <;> simp only [b₀, quantilePosSlack_def, basisLinearComb_unit_const,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> norm_num
  have hslackN : quantileNegSlack b₀ t₃ ![0, 1, 3] (fun _ ↦ 0) = ![0, 0, 0] := by
    ext k; fin_cases k <;> simp only [b₀, quantileNegSlack_def, basisLinearComb_unit_const,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> norm_num
  refine ⟨fun ⟨hmin, hP, hN⟩ ↦ ?_, fun ⟨hβ, hP, hN⟩ ↦ ?_⟩
  · have hcmp : empiricalQuantileLoss (1 / 4) b₀ t₃ ![0, 1, 3] β ≤
        empiricalQuantileLoss (1 / 4) b₀ t₃ ![0, 1, 3] (fun _ ↦ 0) := @hmin (fun _ ↦ 0) trivial
    rw [hzero] at hcmp
    have hβ : β = fun _ ↦ 0 := (empiricalQuantileLoss_fin3_quartile_unique_min β).2.mp
      (le_antisymm hcmp (empiricalQuantileLoss_fin3_quartile_unique_min β).1)
    subst hβ; exact ⟨rfl, hP.trans hslackP, hN.trans hslackN⟩
  · subst hβ
    refine ⟨fun β' _ ↦ ?_, hP.trans hslackP.symm, hN.trans hslackN.symm⟩
    rw [hzero]; exact (empiricalQuantileLoss_fin3_quartile_unique_min β').1

/-- On the four-point sample `![0, 1, 2, 5]` at $p = 1 / 4$, the global minimizers of
`empiricalQuantileLoss` form the non-singleton closed interval $\beta() \in [0, 1]$ (with optimal
objective value $2$). -/
theorem isMinOn_empiricalQuantileLoss_fin4_quartile_iff (β : Unit → ℝ) :
    IsMinOn (empiricalQuantileLoss (1 / 4) (fun _ : Unit ↦ fun _ : Unit ↦ 1)
      (fun _ : Fin 4 ↦ ()) ![0, 1, 2, 5]) Set.univ β ↔ β () ∈ Set.Icc (0 : ℝ) 1 := by
  let b₀ : Unit → Unit → ℝ := fun _ _ ↦ 1
  let t₄ : Fin 4 → Unit := fun _ ↦ ()
  have heval : ∀ γ : Unit → ℝ, empiricalQuantileLoss (1 / 4) b₀ t₄ ![0, 1, 2, 5] γ =
      checkLoss (1 / 4) (0 - γ ()) + checkLoss (1 / 4) (1 - γ ()) +
        checkLoss (1 / 4) (2 - γ ()) + checkLoss (1 / 4) (5 - γ ()) := fun γ ↦ by
    rw [empiricalQuantileLoss_def, Fin.sum_univ_four]
    simp only [b₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      basisLinearComb_unit_const]
  have hlb : ∀ γ : Unit → ℝ, 2 ≤ empiricalQuantileLoss (1 / 4) b₀ t₄ ![0, 1, 2, 5] γ := fun γ ↦ by
    rw [heval γ]
    linarith [sub_one_mul_le_checkLoss (1 / 4) (0 - γ ()),
      mul_le_checkLoss (1 / 4) (1 - γ ()), mul_le_checkLoss (1 / 4) (2 - γ ()),
      mul_le_checkLoss (1 / 4) (5 - γ ())]
  have hat_Icc : ∀ γ : Unit → ℝ, γ () ∈ Set.Icc (0 : ℝ) 1 →
      empiricalQuantileLoss (1 / 4) b₀ t₄ ![0, 1, 2, 5] γ = 2 := fun γ ⟨h0, h1⟩ ↦ by
    rw [heval γ, checkLoss_of_nonpos (by linarith : 0 - γ () ≤ 0),
      checkLoss_of_nonneg (by linarith : 0 ≤ 1 - γ ()),
      checkLoss_of_nonneg (by linarith : 0 ≤ 2 - γ ()),
      checkLoss_of_nonneg (by linarith : 0 ≤ 5 - γ ())]; ring
  refine ⟨fun hmin ↦ ?_, fun hIcc γ _ ↦ by rw [hat_Icc β hIcc]; exact hlb γ⟩
  have hcmp : empiricalQuantileLoss (1 / 4) b₀ t₄ ![0, 1, 2, 5] β ≤
      empiricalQuantileLoss (1 / 4) b₀ t₄ ![0, 1, 2, 5] (fun _ ↦ 0) := @hmin (fun _ ↦ 0) trivial
  rw [hat_Icc (fun _ ↦ 0) ⟨le_rfl, zero_le_one⟩] at hcmp
  have heq2 : empiricalQuantileLoss (1 / 4) b₀ t₄ ![0, 1, 2, 5] β = 2 := le_antisymm hcmp (hlb β)
  rw [heval β] at heq2
  refine ⟨?_, ?_⟩
  · by_contra hlt0; push Not at hlt0
    rw [checkLoss_of_nonneg (by linarith : 0 ≤ 0 - β ())] at heq2
    linarith [mul_le_checkLoss (1 / 4) (1 - β ()), mul_le_checkLoss (1 / 4) (2 - β ()),
      mul_le_checkLoss (1 / 4) (5 - β ())]
  · by_contra hgt1; push Not at hgt1
    rw [checkLoss_of_nonpos (by linarith : 1 - β () ≤ 0)] at heq2
    linarith [sub_one_mul_le_checkLoss (1 / 4) (0 - β ()), mul_le_checkLoss (1 / 4) (2 - β ()),
      mul_le_checkLoss (1 / 4) (5 - β ())]

/-- Two-parameter outlier-robust affine median regression ($p = 1 / 2$) on covariates
`t = ![-1, 0, 1]` and corrupted responses `x = ![-1, 10, 1]`: the affine basis
$b_0(a) = 1, b_1(a) = a$ uniquely recovers the uncorrupted line $\beta = ![0, 1]$ with minimum
objective value $5$. -/
theorem empiricalQuantileLoss_fin3_affine_outlier_unique_min (β : Fin 2 → ℝ) :
    (5 : ℝ) ≤ empiricalQuantileLoss (1 / 2) (![fun _ : ℝ ↦ 1, fun a : ℝ ↦ a])
        ![-1, 0, 1] ![-1, 10, 1] β ∧
      (empiricalQuantileLoss (1 / 2) (![fun _ : ℝ ↦ 1, fun a : ℝ ↦ a])
          ![-1, 0, 1] ![-1, 10, 1] β = 5 ↔ β = ![0, 1]) := by
  have heval : empiricalQuantileLoss (1 / 2) (![fun _ : ℝ ↦ 1, fun a : ℝ ↦ a])
      ![-1, 0, 1] ![-1, 10, 1] β =
      (|-1 - (β 0 - β 1)| + |10 - β 0| + |1 - (β 0 + β 1)|) / 2 := by
    rw [empiricalQuantileLoss_def, Fin.sum_univ_three]
    simp only [basisLinearComb_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, checkLoss_one_half]
    ring_nf
  rw [heval]
  set r₀ : ℝ := -1 - (β 0 - β 1)
  set r₁ : ℝ := 10 - β 0
  set r₂ : ℝ := 1 - (β 0 + β 1)
  have hr₀ : -r₀ ≤ |r₀| := neg_le_abs r₀
  have hr₁ : r₁ ≤ |r₁| := le_abs_self r₁
  have hr₂ : -r₂ ≤ |r₂| := neg_le_abs r₂
  have hn₀ : 0 ≤ |r₀| := abs_nonneg r₀
  have hn₂ : 0 ≤ |r₂| := abs_nonneg r₂
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hβ ↦ ?_⟩⟩
  · have hz₀ : |r₀| = 0 := by linarith
    have hz₂ : |r₂| = 0 := by linarith
    have eq₀ : r₀ = 0 := abs_eq_zero.mp hz₀
    have eq₂ : r₂ = 0 := abs_eq_zero.mp hz₂
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linarith [show -1 - (β 0 - β 1) = 0 from eq₀, show 1 - (β 0 + β 1) = 0 from eq₂]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [show -1 - (β 0 - β 1) = 0 from eq₀, show 1 - (β 0 + β 1) = 0 from eq₂]
  · simp only [r₀, r₁, r₂, hβ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Strict subspace monotonicity witness: on `t = ![-1, 0, 1]` and `x = ![-1, 10, 1]` at
$p = 1 / 2$, enlarging the constant basis to the two-parameter affine basis strictly lowers the
infimum empirical quantile loss from $11 / 2$ to $5$. -/
theorem sInf_empiricalQuantileLoss_fin3_affine_lt_const :
    sInf (Set.range (empiricalQuantileLoss (1 / 2) (![fun _ : ℝ ↦ 1, fun a : ℝ ↦ a])
        ![-1, 0, 1] ![-1, 10, 1])) = 5 ∧
      sInf (Set.range (empiricalQuantileLoss (1 / 2) (fun _ : Unit ↦ fun _ : ℝ ↦ (1 : ℝ))
        ![-1, 0, 1] ![-1, 10, 1])) = 11 / 2 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · have h5 := (empiricalQuantileLoss_fin3_affine_outlier_unique_min ![0, 1]).2.mpr rfl
    exact h5 ▸ sInf_range_empiricalQuantileLoss_le hp _ _ _ ![0, 1]
  · refine le_csInf (range_empiricalQuantileLoss_nonempty _ _ _ _) ?_
    rintro _ ⟨β, rfl⟩
    exact (empiricalQuantileLoss_fin3_affine_outlier_unique_min β).1
  · have h11 : empiricalQuantileLoss (1 / 2) (fun _ : Unit ↦ fun _ : ℝ ↦ (1 : ℝ))
        ![-1, 0, 1] ![-1, 10, 1] (fun _ ↦ 1) = 11 / 2 := by
      rw [empiricalQuantileLoss_def, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        basisLinearComb_unit_const, checkLoss_one_half]
      norm_num
    exact h11 ▸ sInf_range_empiricalQuantileLoss_le hp _ _ _ (fun _ ↦ 1)
  · refine le_csInf (range_empiricalQuantileLoss_nonempty _ _ _ _) ?_
    rintro _ ⟨γ, rfl⟩
    rw [empiricalQuantileLoss_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      basisLinearComb_unit_const, checkLoss_one_half]
    have h0 : 1 + γ () ≤ |-1 - γ ()| := by linarith [neg_le_abs (-1 - γ ())]
    have h1 : 10 - γ () ≤ |10 - γ ()| := le_abs_self (10 - γ ())
    have h2 : 0 ≤ |1 - γ ()| := abs_nonneg (1 - γ ())
    linarith

end Benchmarks

end PaperLib.Statistics
