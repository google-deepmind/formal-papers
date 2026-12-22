/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Average-Smooth Finite-Sum Objectives and Epoch-Wise SPIDER
Weighted and uniform mean-squared (average) smoothness of finite-sum objectives
`F(x) = n⁻¹ ∑ i : Fin n, f i x` on a real Hilbert space `H`, together with the epoch-wise
constant-stepsize mini-batch SPIDER algorithm (Fang, Li, Lin, and Zhang, NeurIPS 2018), its exact
oracle query-list locality, and its `O(n + √n · L̂ Δ / ε²)` component-gradient oracle complexity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Average smoothness**: `Optimization.IsWeightedAverageSmooth`,
  `Optimization.IsUniformAverageSmooth`, `Optimization.isUniformAverageSmooth_iff_weighted`,
  `Optimization.isWeightedAverageSmooth_of_componentwise`,
  `Optimization.sqrt_weighted_sq_le_of_le`, `Optimization.sqrt_weighted_sq_le_of_nonneg_le`,
  `Optimization.isWeightedAverageSmooth_of_hasLipschitzGrad`,
  `Optimization.isUniformAverageSmooth_of_hasLipschitzGrad`,
  `Optimization.IsUniformAverageSmooth.hasLipschitzGrad_finiteSumObj`.
- **SPIDER algorithm, query-list locality, and measures**: `Optimization.spiderGradUpdate`,
  `Optimization.spiderInner`, `Optimization.spiderEpoch`, `Optimization.spiderState`,
  `Optimization.spiderIterate`, `Optimization.spiderOutput`, `Optimization.spiderOracleCalls`,
  `Optimization.spiderInnerQueries`, `Optimization.spiderEpochQueries`,
  `Optimization.spiderQueries`, `Optimization.spiderQueries_length`,
  `Optimization.spiderState_congr_of_queries`, `Optimization.spiderIterate_congr_of_queries`,
  `Optimization.spiderQueries_congr_of_queries`, `Optimization.spiderOutput_congr_of_queries`,
  `Optimization.spiderMeasure`, `Optimization.spiderOutputMeasure`.
- **Variance recursion, descent, complexity, and witnesses**:
  `Optimization.spiderGradUpdate_avg_norm_sub_sq_le`, `Optimization.spiderInner_avg_var_le`,
  `Optimization.spiderEpoch_avg_descent_le`, `Optimization.spider_sum_expected_grad_sq_le`,
  `Optimization.spider_expected_grad_sq_le`, `Optimization.spider_expected_grad_sq_le_sub_sInf`,
  `Optimization.spider_exists_iterate_grad_sq_le`,
  `Optimization.spider_exists_iterate_grad_norm_le`, `Optimization.spiderBatchSize`,
  `Optimization.spiderStepSize`, `Optimization.spiderEpochs`, `Optimization.spiderOracleCalls_le`,
  `Optimization.spider_expected_grad_sq_le_eps_sq`, `Optimization.spider_complexity`,
  `Optimization.spider_complexity_of_bddBelow`,
  `Optimization.exists_uniformAverageSmooth_strictly_better`,
  `Optimization.exists_nontrivial_spider_witness`,
  `Optimization.not_isWeightedAverageSmooth_of_neg_weight`,
  `Optimization.not_isWeightedAverageSmooth_of_small_const`.
## References
* Daniil Medyakov, Gleb Molodtsov, Savelii Chezhegov, Alexey Rebrikov, Aleksandr
  Beznosikov, *Variance Reduction Methods Do Not Need to Compute Full Gradients: Improved
  Efficiency through Shuffling*, arXiv:2502.14648 (2025) (CC BY 4.0). -/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Optimization

/-! ### Section 1: Weighted and uniform average smoothness -/

section AverageSmoothness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weighted mean-squared (average) smoothness of `(f i, g i)` with probability weights `w` and
constant `Lhat ≥ 0`. -/
def IsWeightedAverageSmooth {n : ℕ} (w : Fin n → ℝ) (Lhat : ℝ)
    (f : Fin n → H → ℝ) (g : Fin n → H → H) : Prop :=
  0 ≤ Lhat ∧ (∀ i : Fin n, 0 ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧
    (∀ i : Fin n, ∀ x : H, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
    (∀ x y : H, ∑ i : Fin n, w i * ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2)

/-- Defining formula for `Optimization.IsWeightedAverageSmooth`. -/
theorem isWeightedAverageSmooth_def {n : ℕ} (w : Fin n → ℝ) (Lhat : ℝ)
    (f : Fin n → H → ℝ) (g : Fin n → H → H) :
    IsWeightedAverageSmooth w Lhat f g =
      (0 ≤ Lhat ∧ (∀ i : Fin n, 0 ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧
        (∀ i : Fin n, ∀ x : H, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
        (∀ x y : H, ∑ i : Fin n, w i * ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2)) := by rfl

/-- Uniform mean-squared (average) smoothness of `(f i, g i)` with constant `Lhat ≥ 0`. -/
def IsUniformAverageSmooth {n : ℕ} (Lhat : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H) : Prop :=
  0 ≤ Lhat ∧ (∀ i : Fin n, ∀ x : H, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
    (∀ x y : H, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2)

/-- Defining formula for `Optimization.IsUniformAverageSmooth`. -/
theorem isUniformAverageSmooth_def {n : ℕ} (Lhat : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H) :
    IsUniformAverageSmooth Lhat f g =
      (0 ≤ Lhat ∧ (∀ i : Fin n, ∀ x : H, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
        (∀ x y : H, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2)) := by
  rfl

section SmoothnessAPI

variable {n : ℕ} {w : Fin n → ℝ} {Lhat Lhat' : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}

/-- Characterization of `Optimization.IsWeightedAverageSmooth`. -/
@[simp, grind =] theorem isWeightedAverageSmooth_iff :
    IsWeightedAverageSmooth w Lhat f g ↔
      0 ≤ Lhat ∧ (∀ i : Fin n, 0 ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧
        (∀ i : Fin n, ∀ x : H, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
        (∀ x y : H, ∑ i : Fin n, w i * ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2) := Iff.rfl

/-- Nonnegativity of the weighted average smoothness constant. -/
theorem IsWeightedAverageSmooth.nonneg (h : IsWeightedAverageSmooth w Lhat f g) : 0 ≤ Lhat := h.1

/-- Nonnegativity of each weight in `IsWeightedAverageSmooth`. -/
theorem IsWeightedAverageSmooth.weight_nonneg (h : IsWeightedAverageSmooth w Lhat f g)
    (i : Fin n) : 0 ≤ w i := h.2.1 i

/-- Unit sum of weights in `IsWeightedAverageSmooth`. -/
theorem IsWeightedAverageSmooth.sum_weights (h : IsWeightedAverageSmooth w Lhat f g) :
    ∑ i : Fin n, w i = 1 := h.2.2.1

/-- Fréchet differentiability of each component in `IsWeightedAverageSmooth`. -/
theorem IsWeightedAverageSmooth.hasFDerivAt (h : IsWeightedAverageSmooth w Lhat f g)
    (i : Fin n) (x : H) : HasFDerivAt (f i) (innerSL ℝ (g i x)) x := h.2.2.2.1 i x

/-- Weighted mean-squared Lipschitz gradient inequality. -/
theorem IsWeightedAverageSmooth.sum_norm_sq_le (h : IsWeightedAverageSmooth w Lhat f g)
    (x y : H) : ∑ i : Fin n, w i * ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2 := h.2.2.2.2 x y

/-- Monotonicity of `IsWeightedAverageSmooth` in the smoothness constant. -/
theorem IsWeightedAverageSmooth.mono (h : IsWeightedAverageSmooth w Lhat f g)
    (hL : Lhat ≤ Lhat') : IsWeightedAverageSmooth w Lhat' f g :=
  ⟨h.nonneg.trans hL, h.weight_nonneg, h.sum_weights, h.hasFDerivAt, fun x y ↦
    (h.sum_norm_sq_le x y).trans (mul_le_mul_of_nonneg_right (by nlinarith [h.nonneg])
      (sq_nonneg _))⟩

/-- Characterization of `Optimization.IsUniformAverageSmooth`. -/
@[simp, grind =] theorem isUniformAverageSmooth_iff :
    IsUniformAverageSmooth Lhat f g ↔
      0 ≤ Lhat ∧ (∀ i : Fin n, ∀ x : H, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
        (∀ x y : H, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2) :=
  Iff.rfl

/-- Nonnegativity of the uniform average smoothness constant. -/
theorem IsUniformAverageSmooth.nonneg (h : IsUniformAverageSmooth Lhat f g) : 0 ≤ Lhat := h.1

/-- Fréchet differentiability of each component in `IsUniformAverageSmooth`. -/
theorem IsUniformAverageSmooth.hasFDerivAt (h : IsUniformAverageSmooth Lhat f g)
    (i : Fin n) (x : H) : HasFDerivAt (f i) (innerSL ℝ (g i x)) x := h.2.1 i x

/-- Uniform mean-squared Lipschitz gradient inequality. -/
theorem IsUniformAverageSmooth.avg_norm_sq_le (h : IsUniformAverageSmooth Lhat f g) (x y : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2 := h.2.2 x y

/-- Monotonicity of `IsUniformAverageSmooth` in the smoothness constant. -/
theorem IsUniformAverageSmooth.mono (h : IsUniformAverageSmooth Lhat f g) (hL : Lhat ≤ Lhat') :
    IsUniformAverageSmooth Lhat' f g :=
  ⟨h.nonneg.trans hL, h.hasFDerivAt, fun x y ↦
    (h.avg_norm_sq_le x y).trans (mul_le_mul_of_nonneg_right (by nlinarith [h.nonneg])
      (sq_nonneg _))⟩

/-- For `0 < n`, uniform average smoothness matches weighted average smoothness (`w i = n⁻¹`). -/
theorem isUniformAverageSmooth_iff_weighted (hn : 0 < n) :
    IsUniformAverageSmooth Lhat f g ↔
      IsWeightedAverageSmooth (fun _ : Fin n ↦ (n : ℝ)⁻¹) Lhat f g := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  exact ⟨fun h ↦ ⟨h.nonneg, fun _ ↦ inv_nonneg.2 hn_pos.le, by simp [hn_pos.ne'], h.hasFDerivAt,
    fun x y ↦ by rw [← Finset.mul_sum]; exact h.avg_norm_sq_le x y⟩,
    fun h ↦ ⟨h.nonneg, h.hasFDerivAt,
    fun x y ↦ by rw [Finset.mul_sum]; exact h.sum_norm_sq_le x y⟩⟩

/-- Componentwise smoothness `(L i)` implies weighted average smoothness with effective constant
`√(∑ i, w i * (L i) ^ 2)`. -/
theorem isWeightedAverageSmooth_of_componentwise {L : Fin n → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    IsWeightedAverageSmooth w (Real.sqrt (∑ i, w i * (L i) ^ 2)) f g := by
  have hsum_nn : 0 ≤ ∑ i : Fin n, w i * (L i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _)
  refine ⟨Real.sqrt_nonneg _, hw_nn, hw_sum, fun i x ↦ (hsmooth i).hasFDerivAt x, fun x y ↦ ?_⟩
  rw [Real.sq_sqrt hsum_nn, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlip := (hsmooth i).lipschitz x y
  have hsq : ‖g i x - g i y‖ ^ 2 ≤ (L i) ^ 2 * ‖x - y‖ ^ 2 := by
    have : (L i * ‖x - y‖) ^ 2 = (L i) ^ 2 * ‖x - y‖ ^ 2 := mul_pow _ _ 2
    nlinarith [norm_nonneg (g i x - g i y), (hsmooth i).nonneg, norm_nonneg (x - y)]
  exact (mul_le_mul_of_nonneg_left hsq (hw_nn i)).trans_eq (by ring)

/-- Weighted root-mean-square bound: `|L i| ≤ Lmax` implies `√(∑ i, w i * (L i) ^ 2) ≤ Lmax`. -/
theorem sqrt_weighted_sq_le_of_le {L : Fin n → ℝ} {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hL : ∀ i, |L i| ≤ Lmax) :
    Real.sqrt (∑ i, w i * (L i) ^ 2) ≤ Lmax := by
  rw [Real.sqrt_le_iff]
  refine ⟨hLmax, ?_⟩
  calc ∑ i : Fin n, w i * (L i) ^ 2 ≤ ∑ i : Fin n, w i * Lmax ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by rw [← sq_abs (L i)]; nlinarith [hL i, abs_nonneg (L i)]) (hw_nn i)
    _ = (∑ i : Fin n, w i) * Lmax ^ 2 := by rw [← Finset.sum_mul]
    _ = Lmax ^ 2 := by rw [hw_sum, one_mul]

/-- Nonnegative-constant variant of `sqrt_weighted_sq_le_of_le`. -/
theorem sqrt_weighted_sq_le_of_nonneg_le {L : Fin n → ℝ} {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hL_nn : ∀ i, 0 ≤ L i)
    (hL : ∀ i, L i ≤ Lmax) : Real.sqrt (∑ i, w i * (L i) ^ 2) ≤ Lmax :=
  sqrt_weighted_sq_le_of_le hLmax hw_nn hw_sum fun i ↦ by rw [abs_of_nonneg (hL_nn i)]; exact hL i

/-- Uniform componentwise `L`-smoothness implies weighted `L`-average smoothness. -/
theorem isWeightedAverageSmooth_of_hasLipschitzGrad {L : ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)) :
    IsWeightedAverageSmooth w L f g := by
  have hn : 0 < n := by by_contra h; have := Nat.eq_zero_of_not_pos h; subst this; simp at hw_sum
  have hL_nn : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  exact (isWeightedAverageSmooth_of_componentwise hw_nn hw_sum hsmooth).mono
    (sqrt_weighted_sq_le_of_nonneg_le hL_nn hw_nn hw_sum (fun _ ↦ hL_nn) (fun _ ↦ le_rfl))

/-- Uniform componentwise `L`-smoothness implies uniform `L`-average smoothness when `0 < n`. -/
theorem isUniformAverageSmooth_of_hasLipschitzGrad (hn : 0 < n) {L : ℝ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)) : IsUniformAverageSmooth L f g := by
  rw [isUniformAverageSmooth_iff_weighted hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  exact isWeightedAverageSmooth_of_hasLipschitzGrad (fun _ ↦ inv_nonneg.2 hn_pos.le)
    (by simp [hn_pos.ne']) hsmooth

/-- Uniform `Lhat`-average smoothness implies `Lhat`-smoothness of `TauCeti.finiteSumObj f`. -/
theorem IsUniformAverageSmooth.hasLipschitzGrad_finiteSumObj (hn : 0 < n)
    (h : IsUniformAverageSmooth Lhat f g) :
    TauCeti.HasLipschitzGrad Lhat (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨h.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h.hasFDerivAt i x
    refine ((hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [TauCeti.finiteSumObj_def])
    ext v; simp [TauCeti.finiteSumGrad_def]
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ ‖g i x - g i y‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hnorm : ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y‖ ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ := by
      rw [TauCeti.finiteSumGrad_def, TauCeti.finiteSumGrad_def, ← smul_sub,
        ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
    have hsq : ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y‖ ^ 2 ≤
        (Lhat * ‖x - y‖) ^ 2 := by
      calc ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y‖ ^ 2
            ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖) ^ 2 := by
              nlinarith [norm_nonneg (TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y)]
        _ = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, ‖g i x - g i y‖) ^ 2 := mul_pow _ _ 2
        _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 := by field_simp [hn_pos.ne']
        _ ≤ Lhat ^ 2 * ‖x - y‖ ^ 2 := h.avg_norm_sq_le x y
        _ = (Lhat * ‖x - y‖) ^ 2 := (mul_pow _ _ 2).symm
    nlinarith [norm_nonneg (TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y),
      mul_nonneg h.nonneg (norm_nonneg (x - y))]

end SmoothnessAPI
end AverageSmoothness

/-! ### Section 2: Epoch-wise mini-batch SPIDER algorithm and query-list locality -/

section SpiderDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {n b q S : ℕ}

/-- Single SPIDER mini-batch recursive gradient estimator update from `(xPrev, vPrev)` to `x`. -/
def spiderGradUpdate {n b : ℕ} (g : Fin n → H → H) (x xPrev vPrev : H) (B : Fin b → Fin n) : H :=
  vPrev + (b : ℝ)⁻¹ • ∑ r : Fin b, (g (B r) x - g (B r) xPrev)

/-- Defining formula for `Optimization.spiderGradUpdate`. -/
theorem spiderGradUpdate_def (g : Fin n → H → H) (x xPrev vPrev : H) (B : Fin b → Fin n) :
    spiderGradUpdate g x xPrev vPrev B =
      vPrev + (b : ℝ)⁻¹ • ∑ r : Fin b, (g (B r) x - g (B r) xPrev) := by rfl

/-- Inner loop of an epoch of constant-stepsize mini-batch SPIDER starting at `xStart`. -/
def spiderInner {n b q : ℕ} (g : Fin n → H → H) (η : ℝ) (σ : Fin q → Fin b → Fin n)
    (xStart : H) : ℕ → H × H
  | 0 => (xStart, TauCeti.finiteSumGrad g xStart)
  | k + 1 =>
    let prev := spiderInner g η σ xStart k
    let xNext := prev.1 - η • prev.2
    if hk : k < q then (xNext, spiderGradUpdate g xNext prev.1 prev.2 (σ ⟨k, hk⟩))
    else (xNext, prev.2)

/-- Step-`0` characterization of `Optimization.spiderInner`. -/
@[simp, grind =] theorem spiderInner_zero (g : Fin n → H → H) (η : ℝ) (σ : Fin q → Fin b → Fin n)
    (xStart : H) : spiderInner g η σ xStart 0 = (xStart, TauCeti.finiteSumGrad g xStart) := by rfl

/-- Successor formula for `Optimization.spiderInner` inside the epoch (`k < q`). -/
@[simp, grind =] theorem spiderInner_succ_of_lt (g : Fin n → H → H) (η : ℝ)
    (σ : Fin q → Fin b → Fin n) (xStart : H) {k : ℕ} (hk : k < q) :
    spiderInner g η σ xStart (k + 1) =
      let prev := spiderInner g η σ xStart k
      let xNext := prev.1 - η • prev.2
      (xNext, spiderGradUpdate g xNext prev.1 prev.2 (σ ⟨k, hk⟩)) := by simp [spiderInner, hk]

/-- Iterate coordinate recurrence `(spiderInner ... (k + 1)).1 = x_k - η • v_k`. -/
@[simp, grind =] theorem spiderInner_succ_fst (g : Fin n → H → H) (η : ℝ)
    (σ : Fin q → Fin b → Fin n) (xStart : H) (k : ℕ) :
    (spiderInner g η σ xStart (k + 1)).1 =
      (spiderInner g η σ xStart k).1 - η • (spiderInner g η σ xStart k).2 := by
  dsimp only [spiderInner]; split_ifs <;> rfl

/-- One full epoch of mini-batch SPIDER of length `q` starting from `xStart`. -/
def spiderEpoch {n b q : ℕ} (g : Fin n → H → H) (η : ℝ) (xStart : H)
    (σ : Fin q → Fin b → Fin n) : H :=
  match q with
  | 0 => xStart
  | m + 1 => let last := spiderInner g η σ xStart m; last.1 - η • last.2

/-- Defining formula for `Optimization.spiderEpoch`. -/
theorem spiderEpoch_def (g : Fin n → H → H) (η : ℝ) (xStart : H) (σ : Fin q → Fin b → Fin n) :
    spiderEpoch g η xStart σ = (spiderInner g η σ xStart q).1 := by
  cases q with | zero => rfl | succ m => simp [spiderEpoch]

/-- Epoch-`0` identity for `Optimization.spiderEpoch`. -/
@[simp, grind =] theorem spiderEpoch_zero (g : Fin n → H → H) (η : ℝ) (xStart : H)
    (σ : Fin 0 → Fin b → Fin n) : spiderEpoch g η xStart σ = xStart := by rfl

/-- Outer state of epoch-wise SPIDER after `S` epochs along `ω`. -/
def spiderState {n b q : ℕ} (g : Fin n → H → H) (η : ℝ) (xInit : H) :
    (S : ℕ) → (Fin S → Fin q → Fin b → Fin n) → H
  | 0, _ => xInit
  | S + 1, ω =>
    spiderEpoch g η (spiderState g η xInit S (fun s ↦ ω s.castSucc)) (ω (Fin.last S))

/-- Initial state identity for `Optimization.spiderState`. -/
@[simp, grind =] theorem spiderState_zero (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (ω : Fin 0 → Fin q → Fin b → Fin n) : spiderState g η xInit 0 ω = xInit := by rfl

/-- One-epoch transition identity for `Optimization.spiderState`. -/
@[simp, grind =] theorem spiderState_succ (g : Fin n → H → H) (η : ℝ) (xInit : H) (S : ℕ)
    (ω : Fin (S + 1) → Fin q → Fin b → Fin n) :
    spiderState g η xInit (S + 1) ω =
      spiderEpoch g η (spiderState g η xInit S (fun s ↦ ω s.castSucc)) (ω (Fin.last S)) := by rfl

/-- The `k`-th inner iterate visited during epoch `s` of an `S`-epoch SPIDER run. -/
def spiderIterate {n b q S : ℕ} (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (ω : Fin S → Fin q → Fin b → Fin n) (s : Fin S) (k : Fin q) : H :=
  (spiderInner g η (ω s)
    (spiderState g η xInit s (fun j ↦ ω (Fin.castLT j (lt_trans j.isLt s.isLt)))) k).1

/-- Defining formula for `Optimization.spiderIterate`. -/
theorem spiderIterate_def (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (ω : Fin S → Fin q → Fin b → Fin n) (s : Fin S) (k : Fin q) :
    spiderIterate g η xInit ω s k =
      (spiderInner g η (ω s)
        (spiderState g η xInit s (fun j ↦ ω (Fin.castLT j (lt_trans j.isLt s.isLt)))) k).1 := by rfl

/-- Prefix invariance of `Optimization.spiderIterate` at `s.castSucc`. -/
@[simp, grind =] theorem spiderIterate_castSucc (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (ω : Fin (S + 1) → Fin q → Fin b → Fin n) (s : Fin S) (k : Fin q) :
    spiderIterate g η xInit ω s.castSucc k =
      spiderIterate g η xInit (fun j ↦ ω j.castSucc) s k := by rfl

/-- Last-epoch formula for `Optimization.spiderIterate`. -/
@[simp, grind =] theorem spiderIterate_last (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (ω : Fin (S + 1) → Fin q → Fin b → Fin n) (k : Fin q) :
    spiderIterate g η xInit ω (Fin.last S) k =
      (spiderInner g η (ω (Fin.last S))
        (spiderState g η xInit S (fun j ↦ ω j.castSucc)) k).1 := by rfl

/-- Randomized output iterate of `S`-epoch SPIDER indexed by `((s, k), ω)`. -/
def spiderOutput {n b q S : ℕ} (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (p : (Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) : H :=
  spiderIterate g η xInit p.2 p.1.1 p.1.2

/-- Defining formula for `Optimization.spiderOutput`. -/
theorem spiderOutput_def (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (p : (Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) :
    spiderOutput g η xInit p = spiderIterate g η xInit p.2 p.1.1 p.1.2 := by rfl

/-- Application formula for `Optimization.spiderOutput`. -/
@[simp, grind =] theorem spiderOutput_apply (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (s : Fin S) (k : Fin q) (ω : Fin S → Fin q → Fin b → Fin n) :
    spiderOutput g η xInit ((s, k), ω) = spiderIterate g η xInit ω s k := by rfl

/-- Exact number of component-gradient oracle evaluations made by `S` epochs of SPIDER. -/
def spiderOracleCalls (n b q S : ℕ) : ℕ := S * (n + 2 * b * (q - 1))

/-- Defining formula for `Optimization.spiderOracleCalls`. -/
theorem spiderOracleCalls_def (n b q S : ℕ) :
    spiderOracleCalls n b q S = S * (n + 2 * b * (q - 1)) := by rfl

/-- Explicit list of `(i, x)` oracle queries made during inner steps `0, …, k` of an epoch. -/
def spiderInnerQueries {n b q : ℕ} (g : Fin n → H → H) (η : ℝ)
    (σ : Fin q → Fin b → Fin n) (xStart : H) : ℕ → List (Fin n × H)
  | 0 => List.ofFn fun i : Fin n ↦ (i, xStart)
  | k + 1 =>
    let prev := spiderInner g η σ xStart k
    let xNext := prev.1 - η • prev.2
    if hk : k < q then
      spiderInnerQueries g η σ xStart k ++
        List.ofFn (fun r : Fin b ↦ (σ ⟨k, hk⟩ r, xNext)) ++
        List.ofFn (fun r : Fin b ↦ (σ ⟨k, hk⟩ r, prev.1))
    else spiderInnerQueries g η σ xStart k

/-- Step-`0` query list of `Optimization.spiderInnerQueries`. -/
@[simp, grind =] theorem spiderInnerQueries_zero (g : Fin n → H → H) (η : ℝ)
    (σ : Fin q → Fin b → Fin n) (xStart : H) :
    spiderInnerQueries g η σ xStart 0 = List.ofFn fun i : Fin n ↦ (i, xStart) := by rfl

/-- Successor formula for `Optimization.spiderInnerQueries` when `k < q`. -/
@[simp, grind =] theorem spiderInnerQueries_succ_of_lt (g : Fin n → H → H) (η : ℝ)
    (σ : Fin q → Fin b → Fin n) (xStart : H) {k : ℕ} (hk : k < q) :
    spiderInnerQueries g η σ xStart (k + 1) =
      let prev := spiderInner g η σ xStart k
      let xNext := prev.1 - η • prev.2
      spiderInnerQueries g η σ xStart k ++
        List.ofFn (fun r : Fin b ↦ (σ ⟨k, hk⟩ r, xNext)) ++
        List.ofFn (fun r : Fin b ↦ (σ ⟨k, hk⟩ r, prev.1)) := by simp [spiderInnerQueries, hk]

/-- Length of `spiderInnerQueries` at step `k ≤ q`. -/
theorem spiderInnerQueries_length (g : Fin n → H → H) (η : ℝ) (σ : Fin q → Fin b → Fin n)
    (xStart : H) {k : ℕ} (hk : k ≤ q) :
    (spiderInnerQueries g η σ xStart k).length = n + 2 * b * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < q := Nat.lt_of_succ_le hk
    rw [spiderInnerQueries_succ_of_lt g η σ xStart hlt]
    simp only [List.length_append, List.length_ofFn, ih hlt.le]; ring

/-- Explicit list of `(i, x)` oracle queries performed in one SPIDER epoch of length `q`. -/
def spiderEpochQueries {n b q : ℕ} (g : Fin n → H → H) (η : ℝ) (xStart : H)
    (σ : Fin q → Fin b → Fin n) : List (Fin n × H) :=
  spiderInnerQueries g η σ xStart (q - 1)

/-- Defining formula for `Optimization.spiderEpochQueries`. -/
theorem spiderEpochQueries_def (g : Fin n → H → H) (η : ℝ) (xStart : H)
    (σ : Fin q → Fin b → Fin n) :
    spiderEpochQueries g η xStart σ = spiderInnerQueries g η σ xStart (q - 1) := by rfl

/-- Exact length of `spiderEpochQueries`. -/
@[simp, grind =] theorem spiderEpochQueries_length (g : Fin n → H → H) (η : ℝ) (xStart : H)
    (σ : Fin q → Fin b → Fin n) :
    (spiderEpochQueries g η xStart σ).length = n + 2 * b * (q - 1) :=
  spiderInnerQueries_length g η σ xStart (Nat.sub_le q 1)

/-- Explicit list of all `(i, x)` component-gradient oracle queries in an `S`-epoch run. -/
def spiderQueries {n b q : ℕ} (g : Fin n → H → H) (η : ℝ) (xInit : H) :
    (S : ℕ) → (Fin S → Fin q → Fin b → Fin n) → List (Fin n × H)
  | 0, _ => []
  | S + 1, ω =>
    let ωPrev : Fin S → Fin q → Fin b → Fin n := fun s ↦ ω s.castSucc
    spiderQueries g η xInit S ωPrev ++
      spiderEpochQueries g η (spiderState g η xInit S ωPrev) (ω (Fin.last S))

/-- Empty query list at `S = 0`. -/
@[simp, grind =] theorem spiderQueries_zero (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (ω : Fin 0 → Fin q → Fin b → Fin n) : spiderQueries g η xInit 0 ω = [] := by rfl

/-- One-epoch query-list concatenation identity. -/
@[simp, grind =] theorem spiderQueries_succ (g : Fin n → H → H) (η : ℝ) (xInit : H) (S : ℕ)
    (ω : Fin (S + 1) → Fin q → Fin b → Fin n) :
    spiderQueries g η xInit (S + 1) ω =
      spiderQueries g η xInit S (fun s ↦ ω s.castSucc) ++
        spiderEpochQueries g η (spiderState g η xInit S (fun s ↦ ω s.castSucc))
          (ω (Fin.last S)) := by rfl

/-- Exact oracle-call count: `(spiderQueries ...).length = spiderOracleCalls n b q S`. -/
@[simp, grind =] theorem spiderQueries_length (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (S : ℕ) (ω : Fin S → Fin q → Fin b → Fin n) :
    (spiderQueries g η xInit S ω).length = spiderOracleCalls n b q S := by
  induction S with
  | zero => simp [spiderOracleCalls_def]
  | succ S ih =>
    rw [spiderQueries_succ, List.length_append, ih, spiderEpochQueries_length,
      spiderOracleCalls_def, spiderOracleCalls_def]; ring

private lemma spiderInnerQueries_mono (g : Fin n → H → H) (η : ℝ) (σ : Fin q → Fin b → Fin n)
    (xStart : H) {j k : ℕ} (hjk : j ≤ k) :
    ∀ p ∈ spiderInnerQueries g η σ xStart j, p ∈ spiderInnerQueries g η σ xStart k := by
  induction hjk with
  | refl => exact fun _ hp ↦ hp
  | @step m _ ih =>
    intro p hp; have hm := ih p hp
    dsimp only [spiderInnerQueries]; split_ifs
    · exact List.mem_append_left _ (List.mem_append_left _ hm)
    · exact hm

private lemma spiderInner_and_queries_congr {g₁ g₂ : Fin n → H → H} (η : ℝ)
    (σ : Fin q → Fin b → Fin n) (xStart : H) {k : ℕ} (hk : k ≤ q)
    (h : ∀ p ∈ spiderInnerQueries g₁ η σ xStart k, g₁ p.1 p.2 = g₂ p.1 p.2) :
    spiderInner g₁ η σ xStart k = spiderInner g₂ η σ xStart k ∧
      spiderInnerQueries g₁ η σ xStart k = spiderInnerQueries g₂ η σ xStart k := by
  induction k with
  | zero =>
    refine ⟨?_, rfl⟩
    simp only [spiderInner_zero, Prod.mk.injEq, true_and, TauCeti.finiteSumGrad_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ h (i, xStart) (by simp)
  | succ k ih =>
    have hlt : k < q := Nat.lt_of_succ_le hk
    obtain ⟨hstate, hqeq⟩ := ih hlt.le fun p hp ↦ by
      refine h p ?_
      rw [spiderInnerQueries_succ_of_lt _ _ _ _ hlt]
      exact List.mem_append_left _ (List.mem_append_left _ hp)
    rw [spiderInner_succ_of_lt _ _ _ _ hlt, spiderInner_succ_of_lt _ _ _ _ hlt,
      spiderInnerQueries_succ_of_lt _ _ _ _ hlt, spiderInnerQueries_succ_of_lt _ _ _ _ hlt]
    refine ⟨?_, by rw [hstate, hqeq]⟩
    dsimp only; rw [hstate]; congr 1; simp only [spiderGradUpdate_def]; congr 2
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : g₁ (σ ⟨k, hlt⟩ r) ((spiderInner g₁ η σ xStart k).1 -
        η • (spiderInner g₁ η σ xStart k).2) =
      g₂ (σ ⟨k, hlt⟩ r) ((spiderInner g₁ η σ xStart k).1 -
        η • (spiderInner g₁ η σ xStart k).2) := by
      refine h (σ ⟨k, hlt⟩ r, _) ?_
      rw [spiderInnerQueries_succ_of_lt _ _ _ _ hlt]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨r, rfl⟩))
    have h2 : g₁ (σ ⟨k, hlt⟩ r) (spiderInner g₁ η σ xStart k).1 =
        g₂ (σ ⟨k, hlt⟩ r) (spiderInner g₁ η σ xStart k).1 := by
      refine h (σ ⟨k, hlt⟩ r, _) ?_
      rw [spiderInnerQueries_succ_of_lt _ _ _ _ hlt]
      exact List.mem_append_right _ (List.mem_ofFn.2 ⟨r, rfl⟩)
    rw [← hstate, h1, h2]

/-- Query-list locality for `spiderInner`. -/
theorem spiderInner_congr_of_queries {g₁ g₂ : Fin n → H → H} (η : ℝ) (σ : Fin q → Fin b → Fin n)
    (xStart : H) {k : ℕ} (hk : k ≤ q)
    (h : ∀ p ∈ spiderInnerQueries g₁ η σ xStart k, g₁ p.1 p.2 = g₂ p.1 p.2) :
    spiderInner g₁ η σ xStart k = spiderInner g₂ η σ xStart k :=
  (spiderInner_and_queries_congr η σ xStart hk h).1

/-- Query-list locality for `spiderEpoch`. -/
theorem spiderEpoch_congr_of_queries {g₁ g₂ : Fin n → H → H} (η : ℝ) (xStart : H)
    (σ : Fin q → Fin b → Fin n)
    (h : ∀ p ∈ spiderEpochQueries g₁ η xStart σ, g₁ p.1 p.2 = g₂ p.1 p.2) :
    spiderEpoch g₁ η xStart σ = spiderEpoch g₂ η xStart σ := by
  cases q with
  | zero => rfl
  | succ m =>
    dsimp only [spiderEpoch]
    rw [spiderInner_congr_of_queries η σ xStart (Nat.le_succ m) h]

private lemma spiderState_and_queries_congr {g₁ g₂ : Fin n → H → H} (η : ℝ) (xInit : H)
    (S : ℕ) (ω : Fin S → Fin q → Fin b → Fin n)
    (h : ∀ p ∈ spiderQueries g₁ η xInit S ω, g₁ p.1 p.2 = g₂ p.1 p.2) :
    spiderState g₁ η xInit S ω = spiderState g₂ η xInit S ω ∧
      spiderQueries g₁ η xInit S ω = spiderQueries g₂ η xInit S ω := by
  induction S with
  | zero => exact ⟨rfl, rfl⟩
  | succ S ih =>
    let ωPrev : Fin S → Fin q → Fin b → Fin n := fun s ↦ ω s.castSucc
    obtain ⟨hS, hQ⟩ := ih ωPrev fun p hp ↦
      h p (by rw [spiderQueries_succ]; exact List.mem_append_left _ hp)
    have hepoch : ∀ p ∈ spiderEpochQueries g₁ η (spiderState g₁ η xInit S ωPrev) (ω (Fin.last S)),
        g₁ p.1 p.2 = g₂ p.1 p.2 := fun p hp ↦
      h p (by rw [spiderQueries_succ]; exact List.mem_append_right _ hp)
    refine ⟨by rw [spiderState_succ, spiderState_succ, ← hS]; exact
        spiderEpoch_congr_of_queries η _ _ hepoch, ?_⟩
    rw [spiderQueries_succ, spiderQueries_succ, hQ, ← hS]
    congr 1
    exact (spiderInner_and_queries_congr η (ω (Fin.last S)) (spiderState g₁ η xInit S ωPrev)
      (Nat.sub_le q 1) hepoch).2

/-- Query-list locality for `spiderState`: agreeing on `spiderQueries g₁ η xInit S ω` forces
SPIDER to reach the identical state. -/
theorem spiderState_congr_of_queries {g₁ g₂ : Fin n → H → H} (η : ℝ) (xInit : H) (S : ℕ)
    (ω : Fin S → Fin q → Fin b → Fin n)
    (h : ∀ p ∈ spiderQueries g₁ η xInit S ω, g₁ p.1 p.2 = g₂ p.1 p.2) :
    spiderState g₁ η xInit S ω = spiderState g₂ η xInit S ω :=
  (spiderState_and_queries_congr η xInit S ω h).1

/-- Query-list locality for `spiderQueries`. -/
theorem spiderQueries_congr_of_queries {g₁ g₂ : Fin n → H → H} (η : ℝ) (xInit : H) (S : ℕ)
    (ω : Fin S → Fin q → Fin b → Fin n)
    (h : ∀ p ∈ spiderQueries g₁ η xInit S ω, g₁ p.1 p.2 = g₂ p.1 p.2) :
    spiderQueries g₁ η xInit S ω = spiderQueries g₂ η xInit S ω :=
  (spiderState_and_queries_congr η xInit S ω h).2

/-- Query-list locality for every inner iterate `spiderIterate`. -/
theorem spiderIterate_congr_of_queries {g₁ g₂ : Fin n → H → H} (η : ℝ) (xInit : H)
    (ω : Fin S → Fin q → Fin b → Fin n)
    (h : ∀ p ∈ spiderQueries g₁ η xInit S ω, g₁ p.1 p.2 = g₂ p.1 p.2) (s : Fin S) (k : Fin q) :
    spiderIterate g₁ η xInit ω s k = spiderIterate g₂ η xInit ω s k := by
  induction S with
  | zero => exact Fin.elim0 s
  | succ S ih =>
    let ωPrev : Fin S → Fin q → Fin b → Fin n := fun j ↦ ω j.castSucc
    have hprev : ∀ p ∈ spiderQueries g₁ η xInit S ωPrev, g₁ p.1 p.2 = g₂ p.1 p.2 := fun p hp ↦
      h p (by rw [spiderQueries_succ]; exact List.mem_append_left _ hp)
    refine Fin.lastCases ?_ ?_ s
    · rw [spiderIterate_last, spiderIterate_last,
        ← spiderState_congr_of_queries η xInit S ωPrev hprev]
      refine congrArg Prod.fst <| spiderInner_congr_of_queries η (ω (Fin.last S))
        (spiderState g₁ η xInit S ωPrev) k.isLt.le fun p hp ↦ ?_
      refine h p ?_
      rw [spiderQueries_succ]
      exact List.mem_append_right _
        (spiderInnerQueries_mono g₁ η _ _ (Nat.le_sub_one_of_lt k.isLt) p hp)
    · intro s'
      rw [spiderIterate_castSucc, spiderIterate_castSucc]
      exact ih ωPrev hprev s'

/-- Query-list locality for `spiderOutput`. -/
theorem spiderOutput_congr_of_queries {g₁ g₂ : Fin n → H → H} (η : ℝ) (xInit : H)
    (p : (Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n))
    (h : ∀ qPair ∈ spiderQueries g₁ η xInit S p.2, g₁ qPair.1 qPair.2 = g₂ qPair.1 qPair.2) :
    spiderOutput g₁ η xInit p = spiderOutput g₂ η xInit p :=
  spiderIterate_congr_of_queries η xInit p.2 h p.1.1 p.1.2

end SpiderDefs

/-! ### Section 3: Uniform probability measures on SPIDER trajectories -/

section SpiderMeasures

private lemma uniformCount_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    (((Fintype.card α : ℝ≥0∞))⁻¹ • (Measure.count : Measure α)) {a} =
      ((Fintype.card α : ℝ≥0∞))⁻¹ := by
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

private lemma isProbabilityMeasure_uniformCount {α : Type*} [Fintype α] [MeasurableSpace α]
    (hpos : 0 < Fintype.card α) :
    IsProbabilityMeasure (((Fintype.card α : ℝ≥0∞))⁻¹ • (Measure.count : Measure α)) := by
  refine ⟨?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)

private lemma integral_uniformCount_eq_avg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (φ : α → ℝ) :
    ∫ a, φ a ∂(((Fintype.card α : ℝ≥0∞))⁻¹ • (Measure.count : Measure α)) =
      ((Fintype.card α : ℝ))⁻¹ * ∑ a : α, φ a := by
  rw [integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Uniform product measure on the finite SPIDER mini-batch tape space. -/
def spiderMeasure (S q b n : ℕ) : Measure (Fin S → Fin q → Fin b → Fin n) :=
  ((Fintype.card (Fin S → Fin q → Fin b → Fin n) : ℝ≥0∞))⁻¹ • Measure.count

/-- Defining formula for `Optimization.spiderMeasure`. -/
theorem spiderMeasure_def (S q b n : ℕ) :
    spiderMeasure S q b n =
      ((Fintype.card (Fin S → Fin q → Fin b → Fin n) : ℝ≥0∞))⁻¹ • Measure.count := by rfl

/-- Point-mass weight of `spiderMeasure S q b n`. -/
@[simp, grind =] theorem spiderMeasure_singleton (S q b n : ℕ)
    (ω : Fin S → Fin q → Fin b → Fin n) :
    spiderMeasure S q b n {ω} = ((Fintype.card (Fin S → Fin q → Fin b → Fin n) : ℝ≥0∞))⁻¹ :=
  uniformCount_singleton ω

/-- Whenever `0 < n`, `spiderMeasure S q b n` is a probability measure. -/
theorem isProbabilityMeasure_spiderMeasure (S q b : ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (spiderMeasure S q b n) :=
  isProbabilityMeasure_uniformCount
    (by simp only [Fintype.card_fun, Fintype.card_fin]; positivity)

/-- Bochner integral against `spiderMeasure S q b n` equals the uniform finite average. -/
theorem integral_spiderMeasure_eq_avg (S q b n : ℕ) (φ : (Fin S → Fin q → Fin b → Fin n) → ℝ) :
    ∫ ω, φ ω ∂spiderMeasure S q b n =
      ((Fintype.card (Fin S → Fin q → Fin b → Fin n) : ℝ))⁻¹ *
        ∑ ω : Fin S → Fin q → Fin b → Fin n, φ ω :=
  integral_uniformCount_eq_avg φ

/-- Uniform product measure on `(Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)`. -/
def spiderOutputMeasure (S q b n : ℕ) :
    Measure ((Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) :=
  ((Fintype.card ((Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) : ℝ≥0∞))⁻¹ • Measure.count

/-- Defining formula for `Optimization.spiderOutputMeasure`. -/
theorem spiderOutputMeasure_def (S q b n : ℕ) :
    spiderOutputMeasure S q b n =
      ((Fintype.card ((Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) : ℝ≥0∞))⁻¹ •
        Measure.count := by rfl

/-- Point-mass weight of `spiderOutputMeasure S q b n`. -/
@[simp, grind =] theorem spiderOutputMeasure_singleton (S q b n : ℕ)
    (p : (Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) :
    spiderOutputMeasure S q b n {p} =
      ((Fintype.card ((Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) : ℝ≥0∞))⁻¹ :=
  uniformCount_singleton p

/-- Whenever `0 < S`, `0 < q`, and `0 < n`, `spiderOutputMeasure` is a probability measure. -/
theorem isProbabilityMeasure_spiderOutputMeasure {S q : ℕ} (hS : 0 < S) (hq : 0 < q) (b : ℕ)
    {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (spiderOutputMeasure S q b n) :=
  isProbabilityMeasure_uniformCount
    (by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; positivity)

/-- Bochner integral against `spiderOutputMeasure S q b n` equals the uniform finite average. -/
theorem integral_spiderOutputMeasure_eq_avg (S q b n : ℕ)
    (φ : ((Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) → ℝ) :
    ∫ p, φ p ∂spiderOutputMeasure S q b n =
      ((Fintype.card ((Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) : ℝ))⁻¹ *
        ∑ p : (Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n), φ p :=
  integral_uniformCount_eq_avg φ

/-- Fubini factorization of `spiderOutputMeasure` via `spiderMeasure`. -/
theorem integral_spiderOutputMeasure_eq_double_avg (S q b n : ℕ)
    (φ : ((Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) → ℝ) :
    ∫ p, φ p ∂spiderOutputMeasure S q b n =
      ((S * q : ℕ) : ℝ)⁻¹ *
        ∑ s : Fin S, ∑ k : Fin q, ∫ ω, φ ((s, k), ω) ∂spiderMeasure S q b n := by
  rw [integral_spiderOutputMeasure_eq_avg]
  simp only [integral_spiderMeasure_eq_avg, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    mul_inv, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun ω _ ↦ by ring

end SpiderMeasures

/-! ### Section 4: Variance recursion, epoch descent, and complexity analysis -/

section SpiderAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def splitLastEquiv {α : Type*} (S : ℕ) : (Fin (S + 1) → α) ≃ (Fin S → α) × α where
  toFun ω := (fun s ↦ ω s.castSucc, ω (Fin.last S))
  invFun p := Fin.snoc p.1 p.2
  left_inv ω := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv p := by ext s <;> simp

private def finAvg {α : Type*} [Fintype α] (φ : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a : α, φ a

private lemma finAvg_const {α : Type*} [Fintype α] (hc : 0 < Fintype.card α) (c : ℝ) :
    finAvg (fun _ : α ↦ c) = c := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 hc
  simp [finAvg, hpos.ne']

private lemma finAvg_add {α : Type*} [Fintype α] (φ ψ : α → ℝ) :
    finAvg (fun a ↦ φ a + ψ a) = finAvg φ + finAvg ψ := by
  simp only [finAvg, Finset.sum_add_distrib, mul_add]

private lemma finAvg_sub {α : Type*} [Fintype α] (φ ψ : α → ℝ) :
    finAvg (fun a ↦ φ a - ψ a) = finAvg φ - finAvg ψ := by
  simp only [finAvg, Finset.sum_sub_distrib, mul_sub]

private lemma finAvg_mul_left {α : Type*} [Fintype α] (c : ℝ) (φ : α → ℝ) :
    finAvg (fun a ↦ c * φ a) = c * finAvg φ := by
  simp only [finAvg, ← Finset.mul_sum]; ring

private lemma finAvg_mono {α : Type*} [Fintype α] {φ ψ : α → ℝ} (h : ∀ a, φ a ≤ ψ a) :
    finAvg φ ≤ finAvg ψ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h a) (inv_nonneg.2 (Nat.cast_nonneg _))

private lemma finAvg_split {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (φ : α → ℝ) :
    finAvg φ = finAvg fun b ↦ finAvg fun c ↦ φ (e.symm (b, c)) := by
  have hc : (Fintype.card α : ℝ) = (Fintype.card β : ℝ) * (Fintype.card γ : ℝ) := by
    have h := Fintype.card_congr e; rw [Fintype.card_prod] at h; exact_mod_cast h
  simp only [finAvg]
  rw [← Fintype.sum_equiv e.symm (fun p ↦ φ (e.symm p)) φ (fun _ ↦ rfl),
    Fintype.sum_prod_type, hc, mul_inv, mul_assoc, Finset.mul_sum]

private lemma spiderInner_congr_lt {n b q : ℕ} (g : Fin n → H → H) (η : ℝ) (xStart : H)
    {σ₁ σ₂ : Fin q → Fin b → Fin n} {k : ℕ} (hσ : ∀ j : Fin q, j.val < k → σ₁ j = σ₂ j) :
    spiderInner g η σ₁ xStart k = spiderInner g η σ₂ xStart k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun j hj ↦ hσ j (Nat.lt_succ_of_lt hj)
    dsimp only [spiderInner]; split_ifs with hk
    · rw [hprev, hσ ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · rw [hprev]

private lemma sum_pi_single_coord {b n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : Fin b) (ψ : Fin n → E) :
    ∑ B : Fin b → Fin n, ψ (B r) =
      (Fintype.card ({j : Fin b // j ≠ r} → Fin n) : ℝ) • ∑ i : Fin n, ψ i := by
  have heq := Fintype.sum_equiv (Equiv.piSplitAt r (fun _ : Fin b ↦ Fin n))
    (fun B ↦ ψ (B r)) (fun p ↦ ψ p.1) (fun _ ↦ rfl)
  rw [heq, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]

private lemma sum_pi_cross_inner_eq_zero {b n : ℕ} {r s : Fin b} (hne : r ≠ s)
    {ξ : Fin n → H} (hmean : ∑ i : Fin n, ξ i = 0) :
    ∑ B : Fin b → Fin n, ⟪ξ (B r), ξ (B s)⟫ = 0 := by
  let s' : {j : Fin b // j ≠ r} := ⟨s, hne.symm⟩
  have heq := Fintype.sum_equiv (Equiv.piSplitAt r (fun _ : Fin b ↦ Fin n))
    (fun B ↦ ⟪ξ (B r), ξ (B s)⟫) (fun p ↦ ⟪ξ p.1, ξ (p.2 s')⟫) (fun _ ↦ rfl)
  rw [heq, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun rest _ ↦ ?_
  dsimp only; rw [← sum_inner, hmean, inner_zero_left]

/-- One-step mini-batch variance bound for `spiderGradUpdate` under uniform average smoothness. -/
theorem spiderGradUpdate_avg_norm_sub_sq_le {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {Lhat : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : IsUniformAverageSmooth Lhat f g) (x xPrev vPrev : H) :
    ((Fintype.card (Fin b → Fin n) : ℝ))⁻¹ *
      ∑ B : Fin b → Fin n,
        ‖spiderGradUpdate g x xPrev vPrev B - TauCeti.finiteSumGrad g x‖ ^ 2 ≤
      ‖vPrev - TauCeti.finiteSumGrad g xPrev‖ ^ 2 + (Lhat ^ 2 / (b : ℝ)) * ‖x - xPrev‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hc_pos : (0 : ℝ) < Fintype.card (Fin b → Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_fin]; positivity
  let d : Fin n → H := fun i ↦ g i x - g i xPrev
  let dBar : H := TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g xPrev
  let ξ : Fin n → H := fun i ↦ d i - dBar
  let Δ : (Fin b → Fin n) → H := fun B ↦ (b : ℝ)⁻¹ • ∑ r : Fin b, ξ (B r)
  let ePrev : H := vPrev - TauCeti.finiteSumGrad g xPrev
  have hsum_d : ∑ i : Fin n, d i = (n : ℝ) • dBar := by
    have hd : dBar = (n : ℝ)⁻¹ • ∑ i : Fin n, d i := by
      simp [dBar, d, TauCeti.finiteSumGrad_def, smul_sub, Finset.sum_sub_distrib]
    rw [hd, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hmean_ξ : ∑ i : Fin n, ξ i = 0 := by
    simp only [ξ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, hsum_d, sub_self]
  have hdecomp : ∀ B : Fin b → Fin n,
      spiderGradUpdate g x xPrev vPrev B - TauCeti.finiteSumGrad g x = ePrev + Δ B := fun B ↦ by
    have hconst : (b : ℝ)⁻¹ • ∑ _r : Fin b, dBar = dBar := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
    simp only [spiderGradUpdate_def, ePrev, Δ, ξ, d, Finset.sum_sub_distrib, smul_sub]
    rw [hconst]; dsimp only [dBar]; abel
  have hsum_Δ : ∑ B : Fin b → Fin n, Δ B = 0 := by
    simp only [Δ, ← Finset.smul_sum]; rw [Finset.sum_comm]
    have h0 : ∑ r : Fin b, ∑ B : Fin b → Fin n, ξ (B r) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [sum_pi_single_coord r ξ, hmean_ξ, smul_zero]
    rw [h0, smul_zero]
  have horth : ∑ B : Fin b → Fin n, ‖ePrev + Δ B‖ ^ 2 =
      (Fintype.card (Fin b → Fin n) : ℝ) * ‖ePrev‖ ^ 2 + ∑ B : Fin b → Fin n, ‖Δ B‖ ^ 2 := by
    have hcross : ∑ B : Fin b → Fin n, ⟪ePrev, Δ B⟫ = 0 := by
      rw [← inner_sum, hsum_Δ, inner_zero_right]
    calc ∑ B, ‖ePrev + Δ B‖ ^ 2 = ∑ B, (‖ePrev‖ ^ 2 + 2 * ⟪ePrev, Δ B⟫ + ‖Δ B‖ ^ 2) :=
          Finset.sum_congr rfl fun B _ ↦ norm_add_sq_real ePrev (Δ B)
      _ = (∑ _B : Fin b → Fin n, ‖ePrev‖ ^ 2) + 2 * (∑ B, ⟪ePrev, Δ B⟫) + ∑ B, ‖Δ B‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (Fintype.card (Fin b → Fin n) : ℝ) * ‖ePrev‖ ^ 2 + ∑ B, ‖Δ B‖ ^ 2 := by
          rw [hcross, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvar_Δ : ((Fintype.card (Fin b → Fin n) : ℝ))⁻¹ * ∑ B : Fin b → Fin n, ‖Δ B‖ ^ 2 =
      (b : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ξ i‖ ^ 2) := by
    have hnorm_Δ : ∀ B, ‖Δ B‖ ^ 2 = ((b : ℝ)⁻¹) ^ 2 * ∑ r, ∑ s, ⟪ξ (B r), ξ (B s)⟫ := fun B ↦ by
      rw [show Δ B = (b : ℝ)⁻¹ • ∑ r : Fin b, ξ (B r) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hb_pos.le), mul_pow, ← real_inner_self_eq_norm_sq,
        sum_inner]
      exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ inner_sum _ _ _)
    have hsum_norm : ∑ B : Fin b → Fin n, ‖Δ B‖ ^ 2 =
        ((b : ℝ)⁻¹) ^ 2 * ∑ r : Fin b, ∑ B : Fin b → Fin n, ‖ξ (B r)‖ ^ 2 := by
      simp_rw [hnorm_Δ]; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_eq_single r]
      · exact Finset.sum_congr rfl fun B _ ↦ real_inner_self_eq_norm_sq (ξ (B r))
      · exact fun s _ hsr ↦ sum_pi_cross_inner_eq_zero hsr.symm hmean_ξ
      · exact fun hr ↦ absurd (Finset.mem_univ r) hr
    have hdiag : ∀ r : Fin b,
        ((Fintype.card (Fin b → Fin n) : ℝ))⁻¹ * ∑ B : Fin b → Fin n, ‖ξ (B r)‖ ^ 2 =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ξ i‖ ^ 2 := fun r ↦ by
      have hc : (Fintype.card (Fin b → Fin n) : ℝ) =
          (n : ℝ) * (Fintype.card ({j : Fin b // j ≠ r} → Fin n) : ℝ) := by
        have h := Fintype.card_congr (Equiv.piSplitAt r (fun _ : Fin b ↦ Fin n))
        rw [Fintype.card_prod, Fintype.card_fin] at h; exact_mod_cast h
      have hr_pos : (0 : ℝ) < Fintype.card ({j : Fin b // j ≠ r} → Fin n) := by
        simp only [Fintype.card_fun, Fintype.card_fin]; positivity
      rw [sum_pi_single_coord r (fun i ↦ ‖ξ i‖ ^ 2), smul_eq_mul, hc]
      field_simp [hn_pos.ne', hr_pos.ne']
    rw [hsum_norm, ← mul_assoc, mul_comm ((Fintype.card (Fin b → Fin n) : ℝ))⁻¹, mul_assoc,
      Finset.mul_sum]
    simp_rw [hdiag]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hb_pos.ne']
  have hξ_le : ∑ i : Fin n, ‖ξ i‖ ^ 2 ≤ ∑ i : Fin n, ‖d i‖ ^ 2 := by
    have hexp : ∑ i, ‖ξ i‖ ^ 2 = (∑ i, ‖d i‖ ^ 2) - (n : ℝ) * ‖dBar‖ ^ 2 := by
      calc ∑ i, ‖ξ i‖ ^ 2 = ∑ i, (‖d i‖ ^ 2 - 2 * ⟪d i, dBar⟫ + ‖dBar‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real (d i) dBar
        _ = (∑ i, ‖d i‖ ^ 2) - 2 * ⟪∑ i, d i, dBar⟫ + (n : ℝ) * ‖dBar‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (∑ i, ‖d i‖ ^ 2) - (n : ℝ) * ‖dBar‖ ^ 2 := by
            rw [hsum_d, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    nlinarith [mul_nonneg hn_pos.le (sq_nonneg ‖dBar‖)]
  have havg_ξ : (n : ℝ)⁻¹ * ∑ i, ‖ξ i‖ ^ 2 ≤ Lhat ^ 2 * ‖x - xPrev‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hξ_le (inv_nonneg.2 hn_pos.le)).trans
      (hsmooth.avg_norm_sq_le x xPrev)
  simp_rw [hdecomp]
  rw [horth, mul_add, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, hvar_Δ]
  have hfinal := (mul_le_mul_of_nonneg_left havg_ξ (inv_nonneg.2 hb_pos.le)).trans_eq (by ring :
    (b : ℝ)⁻¹ * (Lhat ^ 2 * ‖x - xPrev‖ ^ 2) = (Lhat ^ 2 / (b : ℝ)) * ‖x - xPrev‖ ^ 2)
  linarith

/-- Telescoping variance bound across inner steps `0, …, k` (`k ≤ q`) of a SPIDER epoch. -/
theorem spiderInner_avg_var_le {n b q : ℕ} (hn : 0 < n) (hb : 0 < b)
    {Lhat : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : IsUniformAverageSmooth Lhat f g) (η : ℝ) (xStart : H) {k : ℕ} (hk : k ≤ q) :
    ((Fintype.card (Fin q → Fin b → Fin n) : ℝ))⁻¹ *
      ∑ σ : Fin q → Fin b → Fin n,
        ‖(spiderInner g η σ xStart k).2 -
          TauCeti.finiteSumGrad g (spiderInner g η σ xStart k).1‖ ^ 2 ≤
      (Lhat ^ 2 * η ^ 2 / (b : ℝ)) *
        ∑ j ∈ Finset.range k,
          ((Fintype.card (Fin q → Fin b → Fin n) : ℝ))⁻¹ *
            ∑ σ : Fin q → Fin b → Fin n, ‖(spiderInner g η σ xStart j).2‖ ^ 2 := by
  change finAvg (fun σ : Fin q → Fin b → Fin n ↦ ‖(spiderInner g η σ xStart k).2 -
      TauCeti.finiteSumGrad g (spiderInner g η σ xStart k).1‖ ^ 2) ≤
    (Lhat ^ 2 * η ^ 2 / (b : ℝ)) *
      ∑ j ∈ Finset.range k, finAvg fun σ : Fin q → Fin b → Fin n ↦
        ‖(spiderInner g η σ xStart j).2‖ ^ 2
  induction k with
  | zero => simp [finAvg]
  | succ k ih =>
    have hlt : k < q := Nat.lt_of_succ_le hk
    let idx : Fin q := ⟨k, hlt⟩
    let e := (Equiv.piSplitAt idx (fun _ : Fin q ↦ Fin b → Fin n)).trans (Equiv.prodComm _ _)
    have hcb : 0 < Fintype.card (Fin b → Fin n) := by
      simp only [Fintype.card_fun, Fintype.card_fin]; positivity
    let B₀ : Fin b → Fin n := fun _ ↦ ⟨0, hn⟩
    have hindep : ∀ (rest : {j : Fin q // j ≠ idx} → Fin b → Fin n) (B : Fin b → Fin n),
        spiderInner g η (e.symm (rest, B)) xStart k =
          spiderInner g η (e.symm (rest, B₀)) xStart k := fun rest B ↦
      spiderInner_congr_lt g η xStart fun j hj ↦ by
        have hne : j ≠ idx := fun h ↦ by subst h; exact Nat.lt_irrefl k hj
        simp [e, Equiv.piSplitAt_symm_apply, hne]
    have hstep_rest : ∀ rest : {j : Fin q // j ≠ idx} → Fin b → Fin n,
        finAvg (fun B : Fin b → Fin n ↦
            ‖(spiderInner g η (e.symm (rest, B)) xStart (k + 1)).2 -
              TauCeti.finiteSumGrad g
                (spiderInner g η (e.symm (rest, B)) xStart (k + 1)).1‖ ^ 2) ≤
          ‖(spiderInner g η (e.symm (rest, B₀)) xStart k).2 -
            TauCeti.finiteSumGrad g (spiderInner g η (e.symm (rest, B₀)) xStart k).1‖ ^ 2 +
          (Lhat ^ 2 * η ^ 2 / (b : ℝ)) *
            ‖(spiderInner g η (e.symm (rest, B₀)) xStart k).2‖ ^ 2 := fun rest ↦ by
      let prev := spiderInner g η (e.symm (rest, B₀)) xStart k
      have hterm : ∀ B : Fin b → Fin n,
          ‖(spiderInner g η (e.symm (rest, B)) xStart (k + 1)).2 -
            TauCeti.finiteSumGrad g (spiderInner g η (e.symm (rest, B)) xStart (k + 1)).1‖ ^ 2 =
            ‖spiderGradUpdate g (prev.1 - η • prev.2) prev.1 prev.2 B -
              TauCeti.finiteSumGrad g (prev.1 - η • prev.2)‖ ^ 2 := fun B ↦ by
        rw [spiderInner_succ_of_lt g η _ xStart hlt]; dsimp only
        rw [hindep rest B, show e.symm (rest, B) idx = B by simp [e]]
      simp_rw [finAvg, hterm]
      have hbd := spiderGradUpdate_avg_norm_sub_sq_le hn hb hsmooth
        (prev.1 - η • prev.2) prev.1 prev.2
      rw [show (prev.1 - η • prev.2) - prev.1 = -(η • prev.2) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hbd
      exact hbd.trans_eq (by ring)
    have havg_indep : ∀ (ψ : H × H → ℝ),
        finAvg (fun rest : {j : Fin q // j ≠ idx} → Fin b → Fin n ↦
            ψ (spiderInner g η (e.symm (rest, B₀)) xStart k)) =
          finAvg fun σ : Fin q → Fin b → Fin n ↦ ψ (spiderInner g η σ xStart k) := fun ψ ↦ by
      rw [finAvg_split e (fun σ ↦ ψ (spiderInner g η σ xStart k))]
      congr 1; ext rest; simp_rw [hindep rest]; exact (finAvg_const hcb _).symm
    have hstep :
        finAvg (fun σ : Fin q → Fin b → Fin n ↦ ‖(spiderInner g η σ xStart (k + 1)).2 -
            TauCeti.finiteSumGrad g (spiderInner g η σ xStart (k + 1)).1‖ ^ 2) ≤
          finAvg (fun σ : Fin q → Fin b → Fin n ↦ ‖(spiderInner g η σ xStart k).2 -
            TauCeti.finiteSumGrad g (spiderInner g η σ xStart k).1‖ ^ 2) +
          (Lhat ^ 2 * η ^ 2 / (b : ℝ)) *
            finAvg fun σ : Fin q → Fin b → Fin n ↦ ‖(spiderInner g η σ xStart k).2‖ ^ 2 := by
      rw [finAvg_split e]
      refine (finAvg_mono hstep_rest).trans_eq ?_
      rw [finAvg_add, finAvg_mul_left,
        havg_indep (fun p ↦ ‖p.2 - TauCeti.finiteSumGrad g p.1‖ ^ 2),
        havg_indep (fun p ↦ ‖p.2‖ ^ 2)]
    rw [Finset.sum_range_succ, mul_add]
    linarith [ih hlt.le]

private lemma descent_step_of_hasLipschitzGrad {L : ℝ} {F : H → ℝ} {G : H → H}
    (hL : TauCeti.HasLipschitzGrad L F G) (η : ℝ) (x v : H) :
    F (x - η • v) ≤
      F x - (η / 2) * ‖G x‖ ^ 2 - (η / 2) * (1 - L * η) * ‖v‖ ^ 2 +
        (η / 2) * ‖v - G x‖ ^ 2 := by
  have h1 := hL.apply_le_add_inner_add_div_norm_sq x (x - η • v)
  rw [show (x - η • v) - x = -(η • v) by abel, inner_neg_right, real_inner_smul_right,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
  have hpol : ‖v - G x‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪G x, v⟫ + ‖G x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hid : -(η * ⟪G x, v⟫) + L / 2 * (η ^ 2 * ‖v‖ ^ 2) =
      -(η / 2) * ‖G x‖ ^ 2 - (η / 2) * (1 - L * η) * ‖v‖ ^ 2 + (η / 2) * ‖v - G x‖ ^ 2 := by
    rw [hpol]; ring
  linarith

/-- One-epoch expected descent inequality for mini-batch SPIDER under uniform average smoothness
and `Lhat * η + Lhat ^ 2 * η ^ 2 * q / b ≤ 1`. -/
theorem spiderEpoch_avg_descent_le {n b q : ℕ} (hn : 0 < n) (hb : 0 < b)
    {Lhat η : ℝ} (hη : 0 ≤ η)
    (hstep : Lhat * η + Lhat ^ 2 * η ^ 2 * (q : ℝ) / (b : ℝ) ≤ 1)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : IsUniformAverageSmooth Lhat f g) (xStart : H) :
    ((Fintype.card (Fin q → Fin b → Fin n) : ℝ))⁻¹ *
      ∑ σ : Fin q → Fin b → Fin n, TauCeti.finiteSumObj f (spiderEpoch g η xStart σ) +
      (η / 2) * ∑ k : Fin q, ((Fintype.card (Fin q → Fin b → Fin n) : ℝ))⁻¹ *
        ∑ σ : Fin q → Fin b → Fin n,
          ‖TauCeti.finiteSumGrad g (spiderInner g η σ xStart k).1‖ ^ 2 ≤
      TauCeti.finiteSumObj f xStart := by
  have hF := hsmooth.hasLipschitzGrad_finiteSumObj hn
  have hcq : 0 < Fintype.card (Fin q → Fin b → Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_fin]; positivity
  let avgF : ℕ → ℝ := fun k ↦ finAvg fun σ : Fin q → Fin b → Fin n ↦
    TauCeti.finiteSumObj f (spiderInner g η σ xStart k).1
  let avgG : ℕ → ℝ := fun k ↦ finAvg fun σ : Fin q → Fin b → Fin n ↦
    ‖TauCeti.finiteSumGrad g (spiderInner g η σ xStart k).1‖ ^ 2
  let avgV : ℕ → ℝ := fun k ↦ finAvg fun σ : Fin q → Fin b → Fin n ↦
    ‖(spiderInner g η σ xStart k).2‖ ^ 2
  let avgE : ℕ → ℝ := fun k ↦ finAvg fun σ : Fin q → Fin b → Fin n ↦
    ‖(spiderInner g η σ xStart k).2 - TauCeti.finiteSumGrad g (spiderInner g η σ xStart k).1‖ ^ 2
  have hstep_k : ∀ k ∈ Finset.range q,
      avgF (k + 1) - avgF k ≤
        -(η / 2) * avgG k - (η / 2) * (1 - Lhat * η) * avgV k + (η / 2) * avgE k := fun k _ ↦ by
    have hpt : ∀ σ : Fin q → Fin b → Fin n,
        TauCeti.finiteSumObj f (spiderInner g η σ xStart (k + 1)).1 -
          TauCeti.finiteSumObj f (spiderInner g η σ xStart k).1 ≤
          -(η / 2) * ‖TauCeti.finiteSumGrad g (spiderInner g η σ xStart k).1‖ ^ 2 -
          (η / 2) * (1 - Lhat * η) * ‖(spiderInner g η σ xStart k).2‖ ^ 2 +
          (η / 2) * ‖(spiderInner g η σ xStart k).2 -
            TauCeti.finiteSumGrad g (spiderInner g η σ xStart k).1‖ ^ 2 := fun σ ↦ by
      have hd := descent_step_of_hasLipschitzGrad hF η (spiderInner g η σ xStart k).1
        (spiderInner g η σ xStart k).2
      rw [← spiderInner_succ_fst] at hd; linarith
    have hmono := finAvg_mono hpt
    simp only [finAvg_sub, finAvg_add, finAvg_mul_left] at hmono
    exact hmono
  have hsum_step := Finset.sum_le_sum hstep_k
  rw [Finset.sum_range_sub avgF q] at hsum_step
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
  have hV_nn : ∀ j, 0 ≤ avgV j := fun j ↦
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_E : ∑ k ∈ Finset.range q, avgE k ≤
      (Lhat ^ 2 * η ^ 2 * (q : ℝ) / (b : ℝ)) * ∑ j ∈ Finset.range q, avgV j := by
    calc ∑ k ∈ Finset.range q, avgE k
          ≤ ∑ k ∈ Finset.range q, (Lhat ^ 2 * η ^ 2 / (b : ℝ)) * ∑ j ∈ Finset.range k, avgV j :=
            Finset.sum_le_sum fun k hk ↦
              spiderInner_avg_var_le hn hb hsmooth η xStart (Finset.mem_range.1 hk).le
      _ = (Lhat ^ 2 * η ^ 2 / (b : ℝ)) * ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range k, avgV j := by
            rw [← Finset.mul_sum]
      _ ≤ (Lhat ^ 2 * η ^ 2 / (b : ℝ)) * ((q : ℝ) * ∑ j ∈ Finset.range q, avgV j) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range k, avgV j
                  ≤ ∑ _k ∈ Finset.range q, ∑ j ∈ Finset.range q, avgV j :=
                    Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.range_mono (Finset.mem_range.1 hk).le) (fun j _ _ ↦ hV_nn j)
              _ = (q : ℝ) * ∑ j ∈ Finset.range q, avgV j := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (Lhat ^ 2 * η ^ 2 * (q : ℝ) / (b : ℝ)) * ∑ j ∈ Finset.range q, avgV j := by ring
  have hdrop : 0 ≤ (η / 2) * (1 - Lhat * η - Lhat ^ 2 * η ^ 2 * (q : ℝ) / (b : ℝ)) *
      ∑ k ∈ Finset.range q, avgV k :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Finset.sum_nonneg fun k _ ↦ hV_nn k)
  have havgF0 : avgF 0 = TauCeti.finiteSumObj f xStart := by
    simpa only [avgF, spiderInner_zero] using finAvg_const hcq (TauCeti.finiteSumObj f xStart)
  have havgFq : avgF q = finAvg fun σ : Fin q → Fin b → Fin n ↦
      TauCeti.finiteSumObj f (spiderEpoch g η xStart σ) := by
    simp only [avgF, spiderEpoch_def]
  have hE_sc := mul_le_mul_of_nonneg_left hsum_E (by linarith : 0 ≤ η / 2)
  rw [havgF0, havgFq, ← Fin.sum_univ_eq_sum_range avgG q] at hsum_step
  change finAvg (fun σ : Fin q → Fin b → Fin n ↦
      TauCeti.finiteSumObj f (spiderEpoch g η xStart σ)) +
    (η / 2) * ∑ k : Fin q, avgG k ≤ TauCeti.finiteSumObj f xStart
  linarith

/-- Multi-epoch telescoping descent inequality for `S` epochs of mini-batch SPIDER. -/
theorem spider_sum_expected_grad_sq_le {n b q S : ℕ} (hn : 0 < n) (hb : 0 < b)
    {Lhat η : ℝ} (hη : 0 ≤ η)
    (hstep : Lhat * η + Lhat ^ 2 * η ^ 2 * (q : ℝ) / (b : ℝ) ≤ 1)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : IsUniformAverageSmooth Lhat f g) (xInit : H) :
    (∫ ω, TauCeti.finiteSumObj f (spiderState g η xInit S ω) ∂spiderMeasure S q b n) +
      (η / 2) * ∑ s : Fin S, ∑ k : Fin q,
        ∫ ω, ‖TauCeti.finiteSumGrad g (spiderIterate g η xInit ω s k)‖ ^ 2
          ∂spiderMeasure S q b n ≤
      TauCeti.finiteSumObj f xInit := by
  induction S with
  | zero =>
    have : IsProbabilityMeasure (spiderMeasure 0 q b n) :=
      isProbabilityMeasure_spiderMeasure 0 q b hn
    simp
  | succ S ih =>
    have hcq : 0 < Fintype.card (Fin q → Fin b → Fin n) := by
      simp only [Fintype.card_fun, Fintype.card_fin]; positivity
    let e := splitLastEquiv (α := Fin q → Fin b → Fin n) S
    have hint : ∀ (m : ℕ) (φ : (Fin m → Fin q → Fin b → Fin n) → ℝ),
        ∫ ω, φ ω ∂spiderMeasure m q b n = finAvg φ := fun m φ ↦
      integral_spiderMeasure_eq_avg m q b n φ
    have hst : ∀ (ωPrev : Fin S → Fin q → Fin b → Fin n) (σ : Fin q → Fin b → Fin n),
        spiderState g η xInit (S + 1) (e.symm (ωPrev, σ)) =
          spiderEpoch g η (spiderState g η xInit S ωPrev) σ := fun ωPrev σ ↦ by
      rw [spiderState_succ]
      have h1 : (fun j : Fin S ↦ e.symm (ωPrev, σ) j.castSucc) = ωPrev := by
        ext j; simp [e, splitLastEquiv]
      rw [h1, show e.symm (ωPrev, σ) (Fin.last S) = σ by simp [e, splitLastEquiv]]
    have hit : ∀ (ωPrev : Fin S → Fin q → Fin b → Fin n) (k : Fin q) (σ : Fin q → Fin b → Fin n),
        spiderIterate g η xInit (e.symm (ωPrev, σ)) (Fin.last S) k =
          (spiderInner g η σ (spiderState g η xInit S ωPrev) k).1 := fun ωPrev k σ ↦ by
      rw [spiderIterate_last]
      have h1 : (fun j : Fin S ↦ e.symm (ωPrev, σ) j.castSucc) = ωPrev := by
        ext j; simp [e, splitLastEquiv]
      rw [h1, show e.symm (ωPrev, σ) (Fin.last S) = σ by simp [e, splitLastEquiv]]
    have hprev_int : ∀ (s : Fin S) (k : Fin q),
        ∫ ω, ‖TauCeti.finiteSumGrad g (spiderIterate g η xInit ω s.castSucc k)‖ ^ 2
            ∂spiderMeasure (S + 1) q b n =
          ∫ ωPrev, ‖TauCeti.finiteSumGrad g (spiderIterate g η xInit ωPrev s k)‖ ^ 2
            ∂spiderMeasure S q b n := fun s k ↦ by
      rw [hint, hint, finAvg_split e]
      congr 1; ext ωPrev
      have heq : ∀ σ, spiderIterate g η xInit (e.symm (ωPrev, σ)) s.castSucc k =
          spiderIterate g η xInit ωPrev s k := fun σ ↦ by
        rw [spiderIterate_castSucc]; congr 1; ext j; simp [e, splitLastEquiv]
      simp_rw [heq]; exact finAvg_const hcq _
    have hlast :
        (∫ ω, TauCeti.finiteSumObj f (spiderState g η xInit (S + 1) ω)
            ∂spiderMeasure (S + 1) q b n) +
          (η / 2) * ∑ k : Fin q,
            ∫ ω, ‖TauCeti.finiteSumGrad g (spiderIterate g η xInit ω (Fin.last S) k)‖ ^ 2
              ∂spiderMeasure (S + 1) q b n ≤
          ∫ ωPrev, TauCeti.finiteSumObj f (spiderState g η xInit S ωPrev)
            ∂spiderMeasure S q b n := by
      rw [hint, hint]
      simp_rw [hint, finAvg_split e, hst, hit]
      have hcomm : ∑ k : Fin q, finAvg (fun ωPrev : Fin S → Fin q → Fin b → Fin n ↦
            finAvg fun σ : Fin q → Fin b → Fin n ↦
              ‖TauCeti.finiteSumGrad g
                (spiderInner g η σ (spiderState g η xInit S ωPrev) k).1‖ ^ 2)
          = finAvg fun ωPrev : Fin S → Fin q → Fin b → Fin n ↦
              ∑ k : Fin q, finAvg fun σ : Fin q → Fin b → Fin n ↦
                ‖TauCeti.finiteSumGrad g (spiderInner g η σ
                  (spiderState g η xInit S ωPrev) k).1‖ ^ 2 := by
        simp only [finAvg, ← Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hcomm, ← finAvg_mul_left, ← finAvg_add]
      exact finAvg_mono fun ωPrev ↦
        spiderEpoch_avg_descent_le hn hb hη hstep hsmooth (spiderState g η xInit S ωPrev)
    rw [Fin.sum_univ_castSucc, mul_add]; simp_rw [hprev_int]; linarith

/-- Expected squared gradient norm bound relative to any global lower bound `fMin`. -/
theorem spider_expected_grad_sq_le {n b q S : ℕ} (hn : 0 < n) (hb : 0 < b) (hq : 0 < q)
    (hS : 0 < S) {Lhat η fMin : ℝ} (hη : 0 < η)
    (hstep : Lhat * η + Lhat ^ 2 * η ^ 2 * (q : ℝ) / (b : ℝ) ≤ 1)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (hsmooth : IsUniformAverageSmooth Lhat f g)
    (hf_lb : ∀ x : H, fMin ≤ TauCeti.finiteSumObj f x) (xInit : H) :
    ∫ p, ‖TauCeti.finiteSumGrad g (spiderOutput g η xInit p)‖ ^ 2
        ∂spiderOutputMeasure S q b n ≤
      2 * (TauCeti.finiteSumObj f xInit - fMin) / (η * (S : ℝ) * (q : ℝ)) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hsum := spider_sum_expected_grad_sq_le (S := S) hn hb hη.le hstep hsmooth xInit
  have hcS : 0 < Fintype.card (Fin S → Fin q → Fin b → Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_fin]; positivity
  have hlb_int : fMin ≤
      ∫ ω, TauCeti.finiteSumObj f (spiderState g η xInit S ω) ∂spiderMeasure S q b n := by
    rw [integral_spiderMeasure_eq_avg]
    calc fMin = finAvg (fun _ : Fin S → Fin q → Fin b → Fin n ↦ fMin) := (finAvg_const hcS _).symm
      _ ≤ finAvg (fun ω ↦ TauCeti.finiteSumObj f (spiderState g η xInit S ω)) :=
            finAvg_mono fun ω ↦ hf_lb _
  rw [integral_spiderOutputMeasure_eq_double_avg]
  simp only [spiderOutput_apply, Nat.cast_mul]
  rw [le_div_iff₀ (by positivity : 0 < η * (S : ℝ) * (q : ℝ))]
  have hEq : ((S : ℝ) * (q : ℝ))⁻¹ * (∑ s : Fin S, ∑ k : Fin q,
      ∫ ω, ‖TauCeti.finiteSumGrad g (spiderIterate g η xInit ω s k)‖ ^ 2
        ∂spiderMeasure S q b n) * (η * (S : ℝ) * (q : ℝ)) =
      2 * ((η / 2) * ∑ s : Fin S, ∑ k : Fin q,
        ∫ ω, ‖TauCeti.finiteSumGrad g (spiderIterate g η xInit ω s k)‖ ^ 2
          ∂spiderMeasure S q b n) := by field_simp [hS_pos.ne', hq_pos.ne']
  rw [hEq]; linarith

/-- Expected squared gradient norm bound relative to
`sInf (Set.range (TauCeti.finiteSumObj f))`. -/
theorem spider_expected_grad_sq_le_sub_sInf {n b q S : ℕ} (hn : 0 < n) (hb : 0 < b) (hq : 0 < q)
    (hS : 0 < S) {Lhat η : ℝ} (hη : 0 < η)
    (hstep : Lhat * η + Lhat ^ 2 * η ^ 2 * (q : ℝ) / (b : ℝ) ≤ 1)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (hsmooth : IsUniformAverageSmooth Lhat f g)
    (hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f))) (xInit : H) :
    ∫ p, ‖TauCeti.finiteSumGrad g (spiderOutput g η xInit p)‖ ^ 2
        ∂spiderOutputMeasure S q b n ≤
      2 * (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) /
        (η * (S : ℝ) * (q : ℝ)) :=
  spider_expected_grad_sq_le hn hb hq hS hη hstep hsmooth (fun x ↦ csInf_le hbdd ⟨x, rfl⟩) xInit

/-- Existence of a trajectory and iterate attaining squared gradient norm `≤ B`. -/
theorem spider_exists_iterate_grad_sq_le {n b q S : ℕ} (hn : 0 < n) (hq : 0 < q) (hS : 0 < S)
    {g : Fin n → H → H} {η B : ℝ} {xInit : H}
    (havg : ∫ p, ‖TauCeti.finiteSumGrad g (spiderOutput g η xInit p)‖ ^ 2
      ∂spiderOutputMeasure S q b n ≤ B) :
    ∃ (ω : Fin S → Fin q → Fin b → Fin n) (s : Fin S) (k : Fin q),
      ‖TauCeti.finiteSumGrad g (spiderIterate g η xInit ω s k)‖ ^ 2 ≤ B := by
  rw [integral_spiderOutputMeasure_eq_avg] at havg
  have hc_pos : (0 : ℝ) <
      Fintype.card ((Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; positivity
  have hne : (Finset.univ :
      Finset ((Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n))).Nonempty :=
    ⟨((⟨0, hS⟩, ⟨0, hq⟩), fun _ _ _ ↦ ⟨0, hn⟩), Finset.mem_univ _⟩
  by_contra hno; push Not at hno
  have hstrict : ∑ _p : (Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n), B <
      ∑ p : (Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n),
        ‖TauCeti.finiteSumGrad g (spiderOutput g η xInit p)‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne fun ⟨⟨s, k⟩, ω⟩ _ ↦ hno ω s k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hstrict
  have hlt := mul_lt_mul_of_pos_left hstrict (inv_pos.2 hc_pos)
  rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hlt
  linarith

/-- Existence of a trajectory and iterate attaining gradient norm `≤ ε` (`0 ≤ ε`). -/
theorem spider_exists_iterate_grad_norm_le {n b q S : ℕ} (hn : 0 < n) (hq : 0 < q) (hS : 0 < S)
    {g : Fin n → H → H} {η ε : ℝ} (hε : 0 ≤ ε) {xInit : H}
    (havg : ∫ p, ‖TauCeti.finiteSumGrad g (spiderOutput g η xInit p)‖ ^ 2
      ∂spiderOutputMeasure S q b n ≤ ε ^ 2) :
    ∃ (ω : Fin S → Fin q → Fin b → Fin n) (s : Fin S) (k : Fin q),
      ‖TauCeti.finiteSumGrad g (spiderIterate g η xInit ω s k)‖ ≤ ε := by
  obtain ⟨ω, s, k, hsq⟩ := spider_exists_iterate_grad_sq_le hn hq hS havg
  have hnn := norm_nonneg (TauCeti.finiteSumGrad g (spiderIterate g η xInit ω s k))
  exact ⟨ω, s, k, by nlinarith⟩

/-! #### Canonical SPIDER parameter schedule and `O(n + √n · L̂ Δ / ε²)` complexity -/

/-- Canonical SPIDER mini-batch size and epoch length `⌈√n⌉`. -/
def spiderBatchSize (n : ℕ) : ℕ := Nat.ceil (Real.sqrt (n : ℝ))

/-- Defining formula for `Optimization.spiderBatchSize`. -/
theorem spiderBatchSize_def (n : ℕ) : spiderBatchSize n = Nat.ceil (Real.sqrt (n : ℝ)) := by rfl

/-- Positivity of `spiderBatchSize n` for `0 < n`. -/
theorem spiderBatchSize_pos {n : ℕ} (hn : 0 < n) : 0 < spiderBatchSize n := by
  rw [spiderBatchSize_def, Nat.ceil_pos]; exact Real.sqrt_pos.2 (Nat.cast_pos.2 hn)

/-- Lower bound `√n ≤ spiderBatchSize n`. -/
theorem sqrt_le_spiderBatchSize (n : ℕ) : Real.sqrt (n : ℝ) ≤ (spiderBatchSize n : ℝ) :=
  Nat.le_ceil _

/-- Upper bound `spiderBatchSize n ≤ 2 * √n` for every `0 < n`. -/
theorem spiderBatchSize_le_two_mul_sqrt {n : ℕ} (hn : 0 < n) :
    (spiderBatchSize n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  rw [spiderBatchSize_def]
  linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))]

/-- Canonical constant SPIDER stepsize `(2 * Lhat)⁻¹`. -/
def spiderStepSize (Lhat : ℝ) : ℝ := (2 * Lhat)⁻¹

/-- Defining formula for `Optimization.spiderStepSize`. -/
theorem spiderStepSize_def (Lhat : ℝ) : spiderStepSize Lhat = (2 * Lhat)⁻¹ := by rfl

/-- Positivity of `spiderStepSize Lhat` for `0 < Lhat`. -/
theorem spiderStepSize_pos {Lhat : ℝ} (hL : 0 < Lhat) : 0 < spiderStepSize Lhat := by
  rw [spiderStepSize_def]; positivity

/-- Step-size stability for `b = q` (`0 < q`) and `η = spiderStepSize Lhat` (`0 < Lhat`). -/
theorem spiderStepSize_stability {q : ℕ} (hq : 0 < q) {Lhat : ℝ} (hL : 0 < Lhat) :
    Lhat * spiderStepSize Lhat + Lhat ^ 2 * spiderStepSize Lhat ^ 2 * (q : ℝ) / (q : ℝ) ≤ 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.2 hq).ne'
  rw [spiderStepSize_def]
  have hval : Lhat * (2 * Lhat)⁻¹ + Lhat ^ 2 * (2 * Lhat)⁻¹ ^ 2 * (q : ℝ) / (q : ℝ) = 3 / 4 := by
    field_simp [hL.ne', hq_ne]; ring
  linarith

/-- Canonical SPIDER epoch count `max 1 ⌈4 * Lhat * Δ / (⌈√n⌉ * ε²)⌉`. -/
def spiderEpochs (n : ℕ) (Lhat Δ ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (4 * Lhat * Δ / ((spiderBatchSize n : ℝ) * ε ^ 2)))

/-- Defining formula for `Optimization.spiderEpochs`. -/
theorem spiderEpochs_def (n : ℕ) (Lhat Δ ε : ℝ) :
    spiderEpochs n Lhat Δ ε =
      max 1 (Nat.ceil (4 * Lhat * Δ / ((spiderBatchSize n : ℝ) * ε ^ 2))) := by rfl

/-- Positivity of `spiderEpochs`. -/
theorem spiderEpochs_pos (n : ℕ) (Lhat Δ ε : ℝ) : 0 < spiderEpochs n Lhat Δ ε := by
  rw [spiderEpochs_def]; omega

/-- Lower bound `4 * Lhat * Δ / (spiderBatchSize n * ε ^ 2) ≤ spiderEpochs n Lhat Δ ε`. -/
theorem ratio_le_spiderEpochs (n : ℕ) (Lhat Δ ε : ℝ) :
    4 * Lhat * Δ / ((spiderBatchSize n : ℝ) * ε ^ 2) ≤ (spiderEpochs n Lhat Δ ε : ℝ) := by
  rw [spiderEpochs_def]
  have hle : Nat.ceil (4 * Lhat * Δ / ((spiderBatchSize n : ℝ) * ε ^ 2)) ≤
      max 1 (Nat.ceil (4 * Lhat * Δ / ((spiderBatchSize n : ℝ) * ε ^ 2))) := le_max_right 1 _
  exact (Nat.le_ceil _).trans (by exact_mod_cast hle)

/-- Upper bound `spiderEpochs n Lhat Δ ε ≤ 4 * Lhat * Δ / (spiderBatchSize n * ε ^ 2) + 1`. -/
theorem spiderEpochs_le {n : ℕ} (hn : 0 < n) {Lhat Δ ε : ℝ} (hL : 0 ≤ Lhat) (hΔ : 0 ≤ Δ)
    (hε : 0 < ε) :
    (spiderEpochs n Lhat Δ ε : ℝ) ≤ 4 * Lhat * Δ / ((spiderBatchSize n : ℝ) * ε ^ 2) + 1 := by
  have hq_pos : (0 : ℝ) < spiderBatchSize n := Nat.cast_pos.2 (spiderBatchSize_pos hn)
  have hrat_nn : 0 ≤ 4 * Lhat * Δ / ((spiderBatchSize n : ℝ) * ε ^ 2) := by positivity
  rw [spiderEpochs_def]
  rcases le_total (Nat.ceil (4 * Lhat * Δ / ((spiderBatchSize n : ℝ) * ε ^ 2))) 1 with h | h
  · rw [max_eq_left h]; norm_num; exact hrat_nn
  · rw [max_eq_right h]; exact (Nat.ceil_lt_add_one hrat_nn).le

/-- Explicit `9 * n + 20 * √n * L̂ * Δ / ε²` upper bound on the exact SPIDER oracle call count. -/
theorem spiderOracleCalls_le {n : ℕ} (hn : 0 < n) {Lhat Δ ε : ℝ} (hL : 0 ≤ Lhat)
    (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    (spiderOracleCalls n (spiderBatchSize n) (spiderBatchSize n)
      (spiderEpochs n Lhat Δ ε) : ℝ) ≤
      9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * Lhat * Δ / ε ^ 2 := by
  set q := spiderBatchSize n; set S := spiderEpochs n Lhat Δ ε
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 (spiderBatchSize_pos hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsqrt_le := sqrt_le_spiderBatchSize n
  have hq_le := spiderBatchSize_le_two_mul_sqrt hn
  have hS_le := spiderEpochs_le hn hL hΔ hε
  have hcalls_real : (spiderOracleCalls n q q S : ℝ) ≤
      (S : ℝ) * ((n : ℝ) + 2 * (q : ℝ) ^ 2) := by
    have hnat : spiderOracleCalls n q q S ≤ S * (n + 2 * q * q) := by
      rw [spiderOracleCalls_def]
      exact Nat.mul_le_mul_left S (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le q 1)) n)
    exact (by exact_mod_cast hnat : (spiderOracleCalls n q q S : ℝ) ≤
      (S * (n + 2 * q * q) : ℕ)).trans_eq (by push_cast; ring)
  have hdiv_le : (n : ℝ) / (q : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hsqrt_pos hsqrt_le).trans_eq
      (by rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)])
  have hq_sq_le : (q : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
    have h2 : (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    nlinarith
  have hprod_le : (4 * Lhat * Δ / ε ^ 2) * ((n : ℝ) / (q : ℝ) + 2 * (q : ℝ)) ≤
      20 * Real.sqrt (n : ℝ) * Lhat * Δ / ε ^ 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) / (q : ℝ) + 2 * (q : ℝ) ≤
      5 * Real.sqrt (n : ℝ)) (by positivity : 0 ≤ 4 * Lhat * Δ / ε ^ 2)).trans_eq (by ring)
  calc (spiderOracleCalls n q q S : ℝ) ≤ (S : ℝ) * ((n : ℝ) + 2 * (q : ℝ) ^ 2) := hcalls_real
    _ ≤ (4 * Lhat * Δ / ((q : ℝ) * ε ^ 2) + 1) * ((n : ℝ) + 2 * (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hS_le (by positivity)
    _ = (4 * Lhat * Δ / ε ^ 2) * ((n : ℝ) / (q : ℝ) + 2 * (q : ℝ)) +
          ((n : ℝ) + 2 * (q : ℝ) ^ 2) := by field_simp [hq_pos.ne', hε.ne']
    _ ≤ 9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * Lhat * Δ / ε ^ 2 := by linarith

/-- Accuracy guarantee of canonical epoch-wise SPIDER: `𝔼[‖∇F(x_out)‖²] ≤ ε²`. -/
theorem spider_expected_grad_sq_le_eps_sq {n : ℕ} (hn : 0 < n) {Lhat Δ ε fMin : ℝ}
    (hL : 0 < Lhat) (hε : 0 < ε) {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : IsUniformAverageSmooth Lhat f g)
    (hf_lb : ∀ x : H, fMin ≤ TauCeti.finiteSumObj f x) (xInit : H)
    (hgap : TauCeti.finiteSumObj f xInit - fMin ≤ Δ) :
    ∫ p, ‖TauCeti.finiteSumGrad g (spiderOutput g (spiderStepSize Lhat) xInit p)‖ ^ 2
        ∂spiderOutputMeasure (spiderEpochs n Lhat Δ ε)
          (spiderBatchSize n) (spiderBatchSize n) n ≤ ε ^ 2 := by
  set q := spiderBatchSize n; set S := spiderEpochs n Lhat Δ ε; set η := spiderStepSize Lhat
  have hq := spiderBatchSize_pos hn; have hS := spiderEpochs_pos n Lhat Δ ε
  have hη := spiderStepSize_pos hL
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq; have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hbound := spider_expected_grad_sq_le hn hq hq hS hη
    (spiderStepSize_stability hq hL) hsmooth hf_lb xInit
  have hmul : 4 * Lhat * Δ ≤ (S : ℝ) * (q : ℝ) * ε ^ 2 := by
    have h1 := (div_le_iff₀ (by positivity : 0 < (q : ℝ) * ε ^ 2)).1
      (ratio_le_spiderEpochs n Lhat Δ ε)
    linarith
  refine hbound.trans ?_
  rw [div_le_iff₀ (by positivity : 0 < η * (S : ℝ) * (q : ℝ))]
  have hη_eq : ε ^ 2 * (η * (S : ℝ) * (q : ℝ)) = ((S : ℝ) * (q : ℝ) * ε ^ 2) / (2 * Lhat) := by
    rw [show η = (2 * Lhat)⁻¹ from rfl]; field_simp [hL.ne']
  rw [hη_eq, le_div_iff₀ (by positivity : 0 < 2 * Lhat)]; nlinarith

/-- **SPIDER oracle complexity theorem (Fang–Li–Lin–Zhang 2018)**: under uniform `Lhat`-average
smoothness and `F(xInit) - fMin ≤ Δ`, canonical epoch-wise SPIDER achieves `𝔼[‖∇F(x_out)‖²] ≤ ε²`
using at most `9 * n + 20 * √n * Lhat * Δ / ε²` component-gradient evaluations. -/
theorem spider_complexity {n : ℕ} (hn : 0 < n) {Lhat Δ ε fMin : ℝ}
    (hL : 0 < Lhat) (hΔ : 0 ≤ Δ) (hε : 0 < ε) {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : IsUniformAverageSmooth Lhat f g)
    (hf_lb : ∀ x : H, fMin ≤ TauCeti.finiteSumObj f x) (xInit : H)
    (hgap : TauCeti.finiteSumObj f xInit - fMin ≤ Δ) :
    ∫ p, ‖TauCeti.finiteSumGrad g (spiderOutput g (spiderStepSize Lhat) xInit p)‖ ^ 2
        ∂spiderOutputMeasure (spiderEpochs n Lhat Δ ε)
          (spiderBatchSize n) (spiderBatchSize n) n ≤ ε ^ 2 ∧
      (spiderOracleCalls n (spiderBatchSize n) (spiderBatchSize n)
        (spiderEpochs n Lhat Δ ε) : ℝ) ≤
        9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * Lhat * Δ / ε ^ 2 :=
  ⟨spider_expected_grad_sq_le_eps_sq hn hL hε hsmooth hf_lb xInit hgap,
    spiderOracleCalls_le hn hL.le hΔ hε⟩

/-- `BddBelow`-based formulation of `spider_complexity` with `Δ = F(xInit) - sInf (range F)`. -/
theorem spider_complexity_of_bddBelow {n : ℕ} (hn : 0 < n) {Lhat ε : ℝ}
    (hL : 0 < Lhat) (hε : 0 < ε) {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : IsUniformAverageSmooth Lhat f g)
    (hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f))) (xInit : H) :
    let Δ := TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))
    ∫ p, ‖TauCeti.finiteSumGrad g (spiderOutput g (spiderStepSize Lhat) xInit p)‖ ^ 2
        ∂spiderOutputMeasure (spiderEpochs n Lhat Δ ε)
          (spiderBatchSize n) (spiderBatchSize n) n ≤ ε ^ 2 ∧
      (spiderOracleCalls n (spiderBatchSize n) (spiderBatchSize n)
        (spiderEpochs n Lhat Δ ε) : ℝ) ≤
        9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * Lhat * Δ / ε ^ 2 :=
  spider_complexity hn hL (sub_nonneg.2 (csInf_le hbdd ⟨xInit, rfl⟩)) hε hsmooth
    (fun x ↦ csInf_le hbdd ⟨x, rfl⟩) xInit le_rfl

end SpiderAnalysis

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma hasFDerivAt_half_mul_sq_real (L x : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ L / 2 * t ^ 2) (innerSL ℝ (L * x)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ L / 2 * t ^ 2) (L * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (L / 2) using 1; ring
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext; simp [mul_comm]

private lemma hasLipschitzGrad_half_mul_sq_real {L : ℝ} (hL : 0 ≤ L) :
    TauCeti.HasLipschitzGrad L (fun t : ℝ ↦ L / 2 * t ^ 2) (fun t : ℝ ↦ L * t) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL, hasFDerivAt_half_mul_sq_real L, fun x y ↦ ?_⟩
  rw [show L * x - L * y = L * (x - y) by ring, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL,
    Real.norm_eq_abs]

private lemma hasLipschitzGrad_zero_real {L : ℝ} (hL : 0 ≤ L) :
    TauCeti.HasLipschitzGrad L (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL, fun x ↦ by simpa using hasFDerivAt_const (0 : ℝ) x, fun _ _ ↦ ?_⟩
  simp only [sub_self, norm_zero]
  exact mul_nonneg hL (norm_nonneg _)

private def spikeObj (n : ℕ) (L : ℝ) (i : Fin n) : ℝ → ℝ :=
  if i.val = 0 then fun x ↦ L / 2 * x ^ 2 else fun _ ↦ 0

private def spikeGrad (n : ℕ) (L : ℝ) (i : Fin n) : ℝ → ℝ :=
  if i.val = 0 then fun x ↦ L * x else fun _ ↦ 0

private lemma spike_hasLipschitzGrad {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (i : Fin n) :
    TauCeti.HasLipschitzGrad L (spikeObj n L i) (spikeGrad n L i) := by
  by_cases hi : i.val = 0
  · simp only [spikeObj, spikeGrad, hi, ↓reduceIte]; exact hasLipschitzGrad_half_mul_sq_real hL
  · simp only [spikeObj, spikeGrad, hi, ↓reduceIte]; exact hasLipschitzGrad_zero_real hL

private lemma spike_tight {n : ℕ} (hn : 0 < n) {L L' : ℝ} (hL : 0 < L) (hL' : L' < L) :
    ¬ ∀ i : Fin n, TauCeti.HasLipschitzGrad L' (spikeObj n L i) (spikeGrad n L i) := by
  intro hall
  have h0 := (hall ⟨0, hn⟩).lipschitz 1 0
  simp only [spikeGrad, ↓reduceIte, mul_one, mul_zero, sub_zero, Real.norm_eq_abs,
    abs_of_pos hL, abs_one] at h0
  linarith

private lemma spike_uniformAverageSmooth {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) :
    IsUniformAverageSmooth (L / Real.sqrt (n : ℝ)) (spikeObj n L) (spikeGrad n L) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [isUniformAverageSmooth_iff]
  refine ⟨div_nonneg hL.le hsqrt_pos.le, fun i x ↦ (spike_hasLipschitzGrad hL.le i).hasFDerivAt x,
    fun x y ↦ ?_⟩
  have hsum : ∑ i : Fin n, ‖spikeGrad n L i x - spikeGrad n L i y‖ ^ 2 = L ^ 2 * ‖x - y‖ ^ 2 := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp only [spikeGrad, ↓reduceIte, show L * x - L * y = L * (x - y) by ring,
        Real.norm_eq_abs, abs_mul, abs_of_pos hL, mul_pow]
    · intro i _ hi; simp [spikeGrad, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hsum, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; exact le_of_eq (by ring)

/-- Sharpness of uniform average smoothness vs worst-case component smoothness: for `2 ≤ n` and
`0 < L`, an `n`-component finite sum on `ℝ` has tight componentwise smoothness `L`, yet
`IsUniformAverageSmooth (L / √n)` holds with `L / √n < L`. -/
theorem exists_uniformAverageSmooth_strictly_better {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 0 < L) :
    ∃ (f : Fin n → ℝ → ℝ) (g : Fin n → ℝ → ℝ),
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      (∀ L' : ℝ, L' < L → ¬ ∀ i : Fin n, TauCeti.HasLipschitzGrad L' (f i) (g i)) ∧
      IsUniformAverageSmooth (L / Real.sqrt (n : ℝ)) f g ∧ L / Real.sqrt (n : ℝ) < L := by
  have hn_pos : 0 < n := by omega
  have hsqrt_gt : (1 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hn)
  exact ⟨spikeObj n L, spikeGrad n L, spike_hasLipschitzGrad hL.le,
    fun _ hL' ↦ spike_tight hn_pos hL hL', spike_uniformAverageSmooth hn_pos hL,
    div_lt_self hL hsqrt_gt⟩

/-- End-to-end non-vacuity witness on `ℝ` (`n = 2`): componentwise smoothness `L = 2` is tight,
uniform average smoothness holds with strictly smaller constant `√2 < 2`, and SPIDER achieves
expected squared gradient `≤ ε²` under a genuine probability measure. -/
theorem exists_nontrivial_spider_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ),
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (f i) (g i)) ∧
      (∀ L' : ℝ, L' < 2 → ¬ ∀ i : Fin 2, TauCeti.HasLipschitzGrad L' (f i) (g i)) ∧
      IsUniformAverageSmooth (Real.sqrt 2) f g ∧ Real.sqrt 2 < 2 ∧
      IsProbabilityMeasure
        (spiderOutputMeasure (spiderEpochs 2 (Real.sqrt 2) (1 / 2) ε)
          (spiderBatchSize 2) (spiderBatchSize 2) 2) ∧
      (∫ p, ‖TauCeti.finiteSumGrad g
          (spiderOutput g (spiderStepSize (Real.sqrt 2)) 1 p)‖ ^ 2
          ∂spiderOutputMeasure (spiderEpochs 2 (Real.sqrt 2) (1 / 2) ε)
            (spiderBatchSize 2) (spiderBatchSize 2) 2 ≤ ε ^ 2) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 h2
  have hsqrt_eq : (2 : ℝ) / Real.sqrt (2 : ℕ) = Real.sqrt 2 := by
    rw [Nat.cast_ofNat, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt h2.le]
  have havg : IsUniformAverageSmooth (Real.sqrt 2) (spikeObj 2 2) (spikeGrad 2 2) := by
    rw [← hsqrt_eq]; exact spike_uniformAverageSmooth (by omega : 0 < 2) h2
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq h2.le]
    linarith [Real.sqrt_lt_sqrt h2.le (by norm_num : (2 : ℝ) < 4)]
  have hlb : ∀ x : ℝ, (0 : ℝ) ≤ TauCeti.finiteSumObj (spikeObj 2 2) x := fun x ↦ by
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, spikeObj, Fin.val_zero, ↓reduceIte,
      Fin.val_one, one_ne_zero, add_zero, Nat.cast_ofNat]; positivity
  have hgap : TauCeti.finiteSumObj (spikeObj 2 2) 1 - 0 ≤ 1 / 2 := by
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, spikeObj, Fin.val_zero, ↓reduceIte,
      Fin.val_one, one_ne_zero, add_zero, Nat.cast_ofNat]; norm_num
  exact ⟨spikeObj 2 2, spikeGrad 2 2, spike_hasLipschitzGrad h2.le,
    fun _ hL' ↦ spike_tight (by omega : 0 < 2) h2 hL', havg, hsqrt_lt,
    isProbabilityMeasure_spiderOutputMeasure (spiderEpochs_pos 2 (Real.sqrt 2) (1 / 2) ε)
      (spiderBatchSize_pos (by omega : 0 < 2)) (spiderBatchSize 2) (by omega : 0 < 2),
    spider_expected_grad_sq_le_eps_sq (by omega : 0 < 2) hsqrt_pos hε havg hlb 1 hgap⟩

/-- `IsWeightedAverageSmooth` fails whenever any weight is negative. -/
theorem not_isWeightedAverageSmooth_of_neg_weight :
    ¬ IsWeightedAverageSmooth (![(-1 : ℝ), 2]) 0 (fun _ : Fin 2 ↦ fun _ : ℝ ↦ (0 : ℝ))
        (fun _ : Fin 2 ↦ fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦ by
  have h0 := h.weight_nonneg 0; norm_num at h0

/-- `IsWeightedAverageSmooth` fails when `Lhat` lies strictly below the weighted RMS constant. -/
theorem not_isWeightedAverageSmooth_of_small_const {Lhat : ℝ} (hL : Lhat < Real.sqrt 2) :
    ¬ IsWeightedAverageSmooth (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) Lhat
        (fun i : Fin 2 ↦ if i.val = 0 then fun x : ℝ ↦ x ^ 2 else fun _ : ℝ ↦ 0)
        (fun i : Fin 2 ↦ if i.val = 0 then fun x : ℝ ↦ 2 * x else fun _ : ℝ ↦ 0) := by
  intro h
  have hineq := h.sum_norm_sq_le 1 0
  simp only [Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, mul_one,
    mul_zero, sub_zero, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_zero,
    abs_one, one_pow, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hineq
  have hsq : Lhat ^ 2 < 2 := by
    have h1 : Lhat ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith [h.nonneg, Real.sqrt_nonneg 2]
    rwa [Real.sq_sqrt (by norm_num)] at h1
  norm_num at hineq; linarith

end Witnesses

end Optimization
