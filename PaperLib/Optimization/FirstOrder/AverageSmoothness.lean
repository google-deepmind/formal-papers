/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Average Smoothness, Inexact Descent, Multi-Agent Consensus, and Nonconvex Benchmark Losses

Reusable Hilbert-space theory for $L$-smoothness (`Optimization.IsLipschitzGrad`), $L$-average
smoothness of finite-sum objectives (`Optimization.IsAvgSmooth`), inexact gradient descent
(`Li et al. 2021, Lemma 2`), multi-agent `PiLp 2` consensus geometry (`Ye et al. 2020, Lemma 3`),
and smooth nonconvex benchmark losses on any real Hilbert space `E` (with zero `[FiniteDimensional]`
restriction on the general Hilbert theory):

1. **Lipschitz gradient smoothness (`Optimization.IsLipschitzGrad`)**: predicate over `gradient f`
   and `Differentiable ℝ f`, bridged bi-directionally to `TauCeti.HasLipschitzGrad` via
   `Optimization.isLipschitzGrad_iff_hasLipschitzGrad`, with `LipschitzWith`, gradient continuity,
   constant monotonicity, and closure under constants, addition, scalar multiplication, finite sums,
   and finite averages.
2. **Quadratic upper bound & PAGE inexact gradient descent**:
   `Optimization.IsLipschitzGrad.apply_le_quadratic_upper`, self-bounding gradient inequality
   `Optimization.IsLipschitzGrad.norm_gradient_sq_le_sub_sInf`, infimum stationarity
   `Optimization.gradient_eq_zero_of_eq_sInf`, inner-product polarization identity
   `Optimization.inner_gradient_sub_eq`, and the PAGE Lemma 2 inexact gradient descent step
   `Optimization.IsLipschitzGrad.inexact_descent_step` and
   `Optimization.IsLipschitzGrad.apply_sub_smul_le`.
3. **Average smoothness (`Optimization.finAvg`, `Optimization.IsAvgSmooth`)**: vector-space finite
   average `Optimization.finAvg`, Hilbert-space Jensen inequality `Optimization.norm_finAvg_sq_le`,
   gradient linearity `Optimization.gradient_finAvg`, componentwise implication
   `Optimization.IsLipschitzGrad.isAvgSmooth`, and the average-smoothness-to-Lipschitz-average
   theorem `Optimization.IsAvgSmooth.isLipschitzGrad_avg`.
4. **Aggregate multi-agent Hilbert space (`PiLp 2 (fun _ : α ↦ E)`)**: consensus embedding
   `Optimization.consensusVec`, empirical agent mean `Optimization.meanVec`, orthogonal consensus
   decomposition and contraction (`Optimization.inner_sub_consensusVec_meanVec`,
   `Optimization.norm_sub_consensusVec_meanVec_sq`,
   `Optimization.norm_sub_consensusVec_meanVec_le`, `Optimization.norm_meanVec_sq_le`),
   aggregate gradient `Optimization.aggGrad` and its Lipschitz bound
   `Optimization.norm_aggGrad_sub_le`, and the three-term Young and consensus triangle inequalities
   (`Optimization.norm_add_three_sq_le`, `Optimization.norm_sub_sq_le_three_consensus`).
5. **Nonconvex benchmark losses & sharpness witnesses**: strict separation between `IsAvgSmooth`
   and uniform componentwise `IsLipschitzGrad` at `L = 1 / √2` on `Fin 2 → ℝ → ℝ`, the
   `2`-smooth nonconvex Geman–McClure penalty `Optimization.gemanMcClure1D`, the
   `(b * ‖a‖) ^ 2 / 4`-smooth logistic loss `Optimization.logisticLoss` on any real Hilbert space,
   and the `((b * ‖a‖) ^ 2 / 4 + 2 * lam)`-smooth nonconvex regularized logistic loss
   `Optimization.regLogisticLoss` on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- **Lipschitz gradient smoothness**: `Optimization.IsLipschitzGrad`,
  `Optimization.isLipschitzGrad_def`, `Optimization.isLipschitzGrad_iff`,
  `Optimization.isLipschitzGrad_iff_hasLipschitzGrad`,
  `Optimization.IsLipschitzGrad.hasLipschitzGrad`,
  `Optimization.IsLipschitzGrad.of_hasLipschitzGrad`, `Optimization.IsLipschitzGrad.nonneg`,
  `Optimization.IsLipschitzGrad.differentiable`,
  `Optimization.IsLipschitzGrad.norm_gradient_sub_le`,
  `Optimization.IsLipschitzGrad.lipschitzWith`,
  `Optimization.IsLipschitzGrad.continuous_gradient`, `Optimization.IsLipschitzGrad.mono`,
  `Optimization.IsLipschitzGrad.const`, `Optimization.IsLipschitzGrad.add`,
  `Optimization.IsLipschitzGrad.smul`, `Optimization.IsLipschitzGrad.finset_sum`,
  `Optimization.IsLipschitzGrad.finset_avg`.
- **Quadratic upper bound & PAGE inexact descent**:
  `Optimization.IsLipschitzGrad.apply_le_quadratic_upper`,
  `Optimization.IsLipschitzGrad.norm_gradient_sq_le_sub_sInf`,
  `Optimization.gradient_eq_zero_of_eq_sInf`, `Optimization.inner_gradient_sub_eq`,
  `Optimization.IsLipschitzGrad.inexact_descent_step`,
  `Optimization.IsLipschitzGrad.apply_sub_smul_le`.
- **Finite averages & average smoothness**: `Optimization.finAvg`, `Optimization.finAvg_def`,
  `Optimization.finAvg_const`, `Optimization.finAvg_add`, `Optimization.finAvg_sub`,
  `Optimization.finAvg_smul`, `Optimization.norm_finAvg_sq_le`, `Optimization.gradient_finAvg`,
  `Optimization.IsAvgSmooth`, `Optimization.isAvgSmooth_def`, `Optimization.isAvgSmooth_iff`,
  `Optimization.IsAvgSmooth.nonneg`, `Optimization.IsAvgSmooth.differentiable`,
  `Optimization.IsAvgSmooth.avg_norm_gradient_sub_sq_le`, `Optimization.IsAvgSmooth.mono`,
  `Optimization.IsLipschitzGrad.isAvgSmooth`, `Optimization.IsAvgSmooth.isLipschitzGrad_avg`.
- **Aggregate consensus geometry**: `Optimization.consensusVec`, `Optimization.consensusVec_def`,
  `Optimization.consensusVec_apply`, `Optimization.consensusVec_add`,
  `Optimization.consensusVec_sub`, `Optimization.consensusVec_smul`,
  `Optimization.norm_consensusVec_sq`, `Optimization.meanVec`, `Optimization.meanVec_def`,
  `Optimization.meanVec_add`, `Optimization.meanVec_sub`, `Optimization.meanVec_smul`,
  `Optimization.meanVec_consensusVec`, `Optimization.inner_sub_consensusVec_meanVec`,
  `Optimization.norm_sub_consensusVec_meanVec_sq`,
  `Optimization.norm_sub_consensusVec_meanVec_le`, `Optimization.norm_meanVec_sq_le`,
  `Optimization.aggGrad`, `Optimization.aggGrad_def`, `Optimization.aggGrad_apply`,
  `Optimization.norm_aggGrad_sub_le`, `Optimization.norm_add_three_sq_le`,
  `Optimization.norm_sub_sq_le_three_consensus`.
- **Benchmark losses & sharpness witnesses**: `Optimization.exists_isAvgSmooth_not_isLipschitzGrad`,
  `Optimization.gemanMcClure1D`, `Optimization.gemanMcClure1D_def`,
  `Optimization.gemanMcClure1D_nonneg`, `Optimization.isLipschitzGrad_gemanMcClure1D`,
  `Optimization.not_convexOn_gemanMcClure1D`, `Optimization.logisticLoss`,
  `Optimization.logisticLoss_def`, `Optimization.logisticLoss_nonneg`,
  `Optimization.isLipschitzGrad_logisticLoss`, `Optimization.regLogisticLoss`,
  `Optimization.regLogisticLoss_def`, `Optimization.regLogisticLoss_nonneg`,
  `Optimization.isLipschitzGrad_regLogisticLoss`.

## References

* Luo Luo, Yunyan Bai, Lesi Chen, Yuxing Liu, Haishan Ye, *On the Complexity of Decentralized
  Smooth Nonconvex Finite-Sum Optimization*, arXiv:2210.13931 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open BigOperators Finset Set
open scoped Gradient RealInnerProductSpace

namespace Optimization

/-! ### 1. Coordinate-free $L$-smoothness on real Hilbert spaces -/

section LipschitzGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coordinate-free global $L$-smoothness on a real Hilbert space: `0 ≤ L`, `f` is everywhere
Fréchet differentiable, and `gradient f` is globally `L`-Lipschitz. -/
def IsLipschitzGrad (L : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `Optimization.IsLipschitzGrad`. -/
theorem isLipschitzGrad_def (L : ℝ) (f : E → ℝ) :
    IsLipschitzGrad L f =
      (0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Characterization of `Optimization.IsLipschitzGrad`. -/
@[simp, grind =]
theorem isLipschitzGrad_iff {L : ℝ} {f : E → ℝ} :
    IsLipschitzGrad L f ↔
      0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Equivalence bridge between `Optimization.IsLipschitzGrad` and
`TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem isLipschitzGrad_iff_hasLipschitzGrad {L : ℝ} {f : E → ℝ} :
    IsLipschitzGrad L f ↔ TauCeti.HasLipschitzGrad L f (gradient f) :=
  PaperLib.Optimization.hasLipschitzGrad_gradient_iff.symm

namespace IsLipschitzGrad

variable {L L' c : ℝ} {f f₁ f₂ : E → ℝ}

/-- Conversion from `Optimization.IsLipschitzGrad` to `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad (h : IsLipschitzGrad L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  isLipschitzGrad_iff_hasLipschitzGrad.1 h

/-- Conversion from `TauCeti.HasLipschitzGrad L f g` (for any gradient field `g`) to
`Optimization.IsLipschitzGrad L f`. -/
theorem of_hasLipschitzGrad {g : E → E} (h : TauCeti.HasLipschitzGrad L f g) :
    IsLipschitzGrad L f := by
  refine ⟨h.nonneg, PaperLib.Optimization.HasLipschitzGrad.differentiable h, fun x y ↦ ?_⟩
  rw [PaperLib.Optimization.HasLipschitzGrad.gradient_eq h x,
    PaperLib.Optimization.HasLipschitzGrad.gradient_eq h y]
  exact h.lipschitz x y

/-- The smoothness constant `L` is nonnegative. -/
theorem nonneg (h : IsLipschitzGrad L f) : 0 ≤ L := h.1

/-- An `L`-smooth function is everywhere Fréchet differentiable. -/
theorem differentiable (h : IsLipschitzGrad L f) : Differentiable ℝ f := h.2.1

/-- Global `L`-Lipschitz bound on `gradient f`. -/
theorem norm_gradient_sub_le (h : IsLipschitzGrad L f) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := h.2.2 x y

/-- Bundled `LipschitzWith L.toNNReal (gradient f)` witness. -/
theorem lipschitzWith (h : IsLipschitzGrad L f) : LipschitzWith L.toNNReal (gradient f) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal L h.nonneg] using h.norm_gradient_sub_le x y

/-- The gradient of an `L`-smooth function is globally continuous. -/
theorem continuous_gradient (h : IsLipschitzGrad L f) : Continuous (gradient f) :=
  h.lipschitzWith.continuous

/-- Monotonicity of `IsLipschitzGrad` in the smoothness constant `L ≤ L'`. -/
theorem mono (h : IsLipschitzGrad L f) (hLL' : L ≤ L') : IsLipschitzGrad L' f :=
  ⟨h.nonneg.trans hLL', h.differentiable, fun x y ↦
    (h.norm_gradient_sub_le x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Every constant function is `0`-smooth. -/
theorem const (a : ℝ) : IsLipschitzGrad 0 (fun _ : E ↦ a) :=
  ⟨le_rfl, differentiable_const a, fun x y ↦ by simp [gradient_fun_const]⟩

/-- Addition of an `L₁`-smooth function and an `L₂`-smooth function is `(L₁ + L₂)`-smooth. -/
theorem add {L₁ L₂ : ℝ} (h₁ : IsLipschitzGrad L₁ f₁) (h₂ : IsLipschitzGrad L₂ f₂) :
    IsLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x + f₂ x) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, h₁.differentiable.add h₂.differentiable, fun x y ↦ ?_⟩
  have hx : gradient (fun z ↦ f₁ z + f₂ z) x = gradient f₁ x + gradient f₂ x :=
    TauCeti.gradient_add (h₁.differentiable x) (h₂.differentiable x)
  have hy : gradient (fun z ↦ f₁ z + f₂ z) y = gradient f₁ y + gradient f₂ y :=
    TauCeti.gradient_add (h₁.differentiable y) (h₂.differentiable y)
  rw [hx, hy, add_sub_add_comm]
  calc ‖(gradient f₁ x - gradient f₁ y) + (gradient f₂ x - gradient f₂ y)‖
      ≤ ‖gradient f₁ x - gradient f₁ y‖ + ‖gradient f₂ x - gradient f₂ y‖ := norm_add_le _ _
    _ ≤ L₁ * ‖x - y‖ + L₂ * ‖x - y‖ :=
        add_le_add (h₁.norm_gradient_sub_le x y) (h₂.norm_gradient_sub_le x y)
    _ = (L₁ + L₂) * ‖x - y‖ := by ring

/-- Scalar multiplication by `c : ℝ` scales the smoothness constant by `|c|`. -/
theorem smul (h : IsLipschitzGrad L f) (c : ℝ) :
    IsLipschitzGrad (|c| * L) (fun x ↦ c * f x) := by
  refine ⟨mul_nonneg (abs_nonneg c) h.nonneg, h.differentiable.const_mul c, fun x y ↦ ?_⟩
  have hgrad : ∀ z : E, gradient (fun w ↦ c * f w) z = c • gradient f z := fun z ↦ by
    change gradient (c • f) z = c • gradient f z
    simpa using TauCeti.gradient_const_smul (f := f) (x := z) c
  rw [hgrad x, hgrad y, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |c| * ‖gradient f x - gradient f y‖
      ≤ |c| * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (h.norm_gradient_sub_le x y) (abs_nonneg c)
    _ = (|c| * L) * ‖x - y‖ := by ring

/-- Finite-set sum of `L`-smooth functions is `(#s * L)`-smooth. -/
theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ j ∈ s, IsLipschitzGrad L (f j)) :
    IsLipschitzGrad ((s.card : ℝ) * L) (fun x ↦ ∑ j ∈ s, f j x) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hL,
    Differentiable.fun_sum fun j hj ↦ (hf j hj).differentiable, fun x y ↦ ?_⟩
  have hgrad : ∀ z : E, gradient (fun w ↦ ∑ j ∈ s, f j w) z = ∑ j ∈ s, gradient (f j) z :=
    fun z ↦ PaperLib.Optimization.gradient_sum s f fun j hj ↦ (hf j hj).differentiable z
  rw [hgrad x, hgrad y, ← Finset.sum_sub_distrib]
  calc ‖∑ j ∈ s, (gradient (f j) x - gradient (f j) y)‖
      ≤ ∑ j ∈ s, ‖gradient (f j) x - gradient (f j) y‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ s, L * ‖x - y‖ :=
        Finset.sum_le_sum fun j hj ↦ (hf j hj).norm_gradient_sub_le x y
    _ = ((s.card : ℝ) * L) * ‖x - y‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Uniform average of `L`-smooth functions over a finite nonempty index type is `L`-smooth. -/
theorem finset_avg {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → E → ℝ} {L : ℝ}
    (hf : ∀ j : ι, IsLipschitzGrad L (f j)) :
    IsLipschitzGrad L (fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, f j x) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hL : 0 ≤ L := (hf j₀).nonneg
  have hsum := finset_sum (Finset.univ : Finset ι) hL fun j _ ↦ hf j
  have hscaled := hsum.smul (Fintype.card ι : ℝ)⁻¹
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hconst : |(Fintype.card ι : ℝ)⁻¹| * ((Finset.univ : Finset ι).card * L) = L := by
    rw [abs_of_nonneg (inv_nonneg.2 hcard_pos.le), Finset.card_univ, ← mul_assoc,
      inv_mul_cancel₀ hcard_pos.ne', one_mul]
  rwa [hconst] at hscaled

end IsLipschitzGrad

end LipschitzGrad

/-! ### 2. Quadratic upper bound, infimum self-bounding, and PAGE Lemma 2 -/

section DescentAndPAGE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace IsLipschitzGrad

/-- **Fundamental descent lemma**: if `IsLipschitzGrad L f`, then for all `x y : E`,
`f y ≤ f x + inner ℝ (gradient f x) (y - x) + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem apply_le_quadratic_upper {L : ℝ} {f : E → ℝ} (hf : IsLipschitzGrad L f) (x y : E) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 :=
  hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- **Self-bounding gradient inequality relative to `sInf (Set.range f)`**: if
`IsLipschitzGrad L f`, `BddBelow (Set.range f)`, and `0 < L`, then
`‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - sInf (Set.range f))`. -/
theorem norm_gradient_sq_le_sub_sInf {L : ℝ} {f : E → ℝ} (hf : IsLipschitzGrad L f)
    (hbdd : BddBelow (Set.range f)) (hL : 0 < L) (x : E) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - sInf (Set.range f)) := by
  have hlow : sInf (Set.range f) ≤ f (x - L⁻¹ • gradient f x) :=
    csInf_le hbdd (Set.mem_range_self (x - L⁻¹ • gradient f x))
  have hquad := hf.apply_le_quadratic_upper x (x - L⁻¹ • gradient f x)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), mul_pow] at hquad
  have hmul : 2 * L * sInf (Set.range f) ≤
      2 * L * (f x + -(L⁻¹ * ‖gradient f x‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖gradient f x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hlow.trans hquad) (by positivity)
  have hident : 2 * L * (f x + -(L⁻¹ * ‖gradient f x‖ ^ 2) +
      L / 2 * ((L⁻¹) ^ 2 * ‖gradient f x‖ ^ 2)) =
      2 * L * f x - ‖gradient f x‖ ^ 2 := by
    field_simp [hL.ne']
    ring
  linarith

end IsLipschitzGrad

/-- **Fermat stationarity at an attained infimum**: if `BddBelow (Set.range f)`,
`Differentiable ℝ f`, and `f x = sInf (Set.range f)`, then `gradient f x = 0`. -/
theorem gradient_eq_zero_of_eq_sInf {f : E → ℝ} (hbdd : BddBelow (Set.range f))
    (hdiff : Differentiable ℝ f) {x : E} (hx : f x = sInf (Set.range f)) :
    gradient f x = 0 := by
  have hmin : IsMinOn f univ x := fun y _ ↦ hx ▸ csInf_le hbdd (Set.mem_range_self y)
  have hloc : IsLocalMin f x := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have hfd : fderiv ℝ f x = 0 := hloc.hasFDerivAt_eq_zero (hdiff x).hasFDerivAt ▸
    (hdiff x).hasFDerivAt.fderiv
  rw [gradient, hfd, map_zero]

/-- **Inner-product polarization identity for an inexact gradient step**: if `0 < η` and
`xNext = x - η • g`, then
`⟪gradient f x, xNext - x⟫ = -(η / 2) * ‖gradient f x‖ ^ 2 - (1 / (2 * η)) * ‖xNext - x‖ ^ 2 +
(η / 2) * ‖g - gradient f x‖ ^ 2`. -/
theorem inner_gradient_sub_eq {f : E → ℝ} {x xNext g : E} {η : ℝ} (hη : 0 < η)
    (hxNext : xNext = x - η • g) :
    inner ℝ (gradient f x) (xNext - x) =
      -(η / 2) * ‖gradient f x‖ ^ 2 - (1 / (2 * η)) * ‖xNext - x‖ ^ 2 +
        (η / 2) * ‖g - gradient f x‖ ^ 2 := by
  have hsub : xNext - x = -(η • g) := by rw [hxNext]; abel
  rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hη.le, mul_pow]
  have hpol : ‖g - gradient f x‖ ^ 2 =
      ‖g‖ ^ 2 - 2 * inner ℝ (gradient f x) g + ‖gradient f x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [hpol]
  field_simp [hη.ne']
  ring

namespace IsLipschitzGrad

/-- **PAGE Lemma 2 inexact gradient descent step**: for `hf : IsLipschitzGrad L f`, `0 < η`, and
`xNext = x - η • g`, `f xNext ≤ f x - (η / 2) * ‖gradient f x‖ ^ 2 -
(1 / (2 * η) - L / 2) * ‖xNext - x‖ ^ 2 + (η / 2) * ‖g - gradient f x‖ ^ 2`. -/
theorem inexact_descent_step {L : ℝ} {f : E → ℝ} (hf : IsLipschitzGrad L f)
    {x xNext g : E} {η : ℝ} (hη : 0 < η) (hxNext : xNext = x - η • g) :
    f xNext ≤ f x - (η / 2) * ‖gradient f x‖ ^ 2 - (1 / (2 * η) - L / 2) * ‖xNext - x‖ ^ 2 +
      (η / 2) * ‖g - gradient f x‖ ^ 2 := by
  have hquad := hf.apply_le_quadratic_upper x xNext
  rw [inner_gradient_sub_eq hη hxNext] at hquad
  linarith

/-- Direct step-evaluation corollary of `IsLipschitzGrad.inexact_descent_step` for `x - η • g`. -/
theorem apply_sub_smul_le {L : ℝ} {f : E → ℝ} (hf : IsLipschitzGrad L f)
    (x g : E) {η : ℝ} (hη : 0 < η) :
    f (x - η • g) ≤ f x - (η / 2) * ‖gradient f x‖ ^ 2 -
      (1 / (2 * η) - L / 2) * ‖(x - η • g) - x‖ ^ 2 + (η / 2) * ‖g - gradient f x‖ ^ 2 :=
  hf.inexact_descent_step hη rfl

end IsLipschitzGrad

end DescentAndPAGE

/-! ### 3. Finite averages and average smoothness `IsAvgSmooth` -/

section FinAvgAlgebra

/-- Uniform finite average `(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i` over a finite index type. -/
def finAvg {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] (v : ι → V) : V :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i

/-- Definitional formula for `Optimization.finAvg`. -/
theorem finAvg_def {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (v : ι → V) : finAvg v = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i := rfl

/-- The uniform finite average of a constant family over a nonempty finite index type equals the
constant. -/
@[simp]
theorem finAvg_const {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    [Nonempty ι] (c : V) : finAvg (fun _ : ι ↦ c) = c := by
  rw [finAvg_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hne, one_smul]

/-- Finite average commutes with pointwise addition. -/
theorem finAvg_add {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (u v : ι → V) : finAvg (fun i ↦ u i + v i) = finAvg u + finAvg v := by
  simp [finAvg_def, Finset.sum_add_distrib, smul_add]

/-- Finite average commutes with pointwise subtraction. -/
theorem finAvg_sub {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (u v : ι → V) : finAvg (fun i ↦ u i - v i) = finAvg u - finAvg v := by
  simp [finAvg_def, Finset.sum_sub_distrib, smul_sub]

/-- Finite average commutes with scalar multiplication. -/
theorem finAvg_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (c : ℝ) (v : ι → V) : finAvg (fun i ↦ c • v i) = c • finAvg v := by
  rw [finAvg_def, finAvg_def, ← Finset.smul_sum, smul_comm]

end FinAvgAlgebra

section FinAvgNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hilbert-space finite-average Jensen inequality**: for any nonempty finite index type `ι` and
`v : ι → E`, `‖finAvg v‖ ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2`. -/
theorem norm_finAvg_sq_le {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → E) :
    ‖finAvg v‖ ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hnorm : ‖finAvg v‖ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ := by
    rw [finAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
  have hsq : ‖finAvg v‖ ^ 2 ≤ ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ ‖v i‖)
  rw [Finset.card_univ] at hcs
  calc ‖finAvg v‖ ^ 2
      ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 * (∑ i : ι, ‖v i‖) ^ 2 := by simpa [mul_pow] using hsq
    _ ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2 := by
        field_simp [hn_pos.ne']

end FinAvgNorm

section AvgSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient of the uniform finite-sum average equals the finite average of component gradients. -/
theorem gradient_finAvg {ι : Type*} [Fintype ι] (f : ι → E → ℝ)
    (hf : ∀ j : ι, Differentiable ℝ (f j)) (x : E) :
    gradient (fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, f j y) x =
      (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, gradient (f j) x := by
  have heq : (fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, f j y) =
      (Fintype.card ι : ℝ)⁻¹ • fun y ↦ ∑ j : ι, f j y := by
    ext y; simp [smul_eq_mul]
  rw [heq, TauCeti.gradient_const_smul]
  simp only [starRingEnd_apply, star_trivial]
  rw [PaperLib.Optimization.gradient_sum Finset.univ f fun j _ ↦ hf j x]

/-- **$L$-average smoothness of a finite family**: `0 ≤ L`, each `f j` is differentiable, and the
uniform average of squared gradient Lipschitz differences satisfies
`(Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖gradient (f j) x - gradient (f j) y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2`.
-/
def IsAvgSmooth {ι : Type*} [Fintype ι] (L : ℝ) (f : ι → E → ℝ) : Prop :=
  0 ≤ L ∧ (∀ j : ι, Differentiable ℝ (f j)) ∧
    ∀ x y : E,
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖gradient (f j) x - gradient (f j) y‖ ^ 2 ≤
        L ^ 2 * ‖x - y‖ ^ 2

/-- Definitional unfolding of `Optimization.IsAvgSmooth`. -/
theorem isAvgSmooth_def {ι : Type*} [Fintype ι] (L : ℝ) (f : ι → E → ℝ) :
    IsAvgSmooth L f =
      (0 ≤ L ∧ (∀ j : ι, Differentiable ℝ (f j)) ∧
        ∀ x y : E,
          (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖gradient (f j) x - gradient (f j) y‖ ^ 2 ≤
            L ^ 2 * ‖x - y‖ ^ 2) := rfl

/-- Characterization of `Optimization.IsAvgSmooth`. -/
@[simp, grind =]
theorem isAvgSmooth_iff {ι : Type*} [Fintype ι] {L : ℝ} {f : ι → E → ℝ} :
    IsAvgSmooth L f ↔
      0 ≤ L ∧ (∀ j : ι, Differentiable ℝ (f j)) ∧
        ∀ x y : E,
          (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖gradient (f j) x - gradient (f j) y‖ ^ 2 ≤
            L ^ 2 * ‖x - y‖ ^ 2 := Iff.rfl

namespace IsAvgSmooth

variable {ι : Type*} [Fintype ι] {L L' : ℝ} {f : ι → E → ℝ}

/-- The average-smoothness constant `L` is nonnegative. -/
theorem nonneg (h : IsAvgSmooth L f) : 0 ≤ L := h.1

/-- Every component objective in an `IsAvgSmooth` family is everywhere differentiable. -/
theorem differentiable (h : IsAvgSmooth L f) (j : ι) : Differentiable ℝ (f j) := h.2.1 j

/-- Average squared gradient-difference bound. -/
theorem avg_norm_gradient_sub_sq_le (h : IsAvgSmooth L f) (x y : E) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖gradient (f j) x - gradient (f j) y‖ ^ 2 ≤
      L ^ 2 * ‖x - y‖ ^ 2 := h.2.2 x y

/-- Monotonicity of `IsAvgSmooth` in the constant `L ≤ L'`. -/
theorem mono (h : IsAvgSmooth L f) (hLL' : L ≤ L') : IsAvgSmooth L' f := by
  refine ⟨h.nonneg.trans hLL', h.differentiable, fun x y ↦ ?_⟩
  have hsq : L ^ 2 ≤ L' ^ 2 := pow_le_pow_left₀ h.nonneg hLL' 2
  exact (h.avg_norm_gradient_sub_sq_le x y).trans
    (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))

end IsAvgSmooth

/-- Uniform componentwise `IsLipschitzGrad L` implies `IsAvgSmooth L` for a nonempty finite
family. -/
theorem IsLipschitzGrad.isAvgSmooth {ι : Type*} [Fintype ι] [Nonempty ι] {L : ℝ}
    {f : ι → E → ℝ} (hf : ∀ j : ι, IsLipschitzGrad L (f j)) : IsAvgSmooth L f := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hL : 0 ≤ L := (hf j₀).nonneg
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨hL, fun j ↦ (hf j).differentiable, fun x y ↦ ?_⟩
  have hsum : ∑ j : ι, ‖gradient (f j) x - gradient (f j) y‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * (L ^ 2 * ‖x - y‖ ^ 2) := by
    calc ∑ j : ι, ‖gradient (f j) x - gradient (f j) y‖ ^ 2
        ≤ ∑ _j : ι, (L * ‖x - y‖) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((hf j).norm_gradient_sub_le x y) 2
      _ = (Fintype.card ι : ℝ) * (L ^ 2 * ‖x - y‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard_pos.le)).trans_eq
    (by field_simp [hcard_pos.ne'])

/-- **$L$-average smoothness implies $L$-smoothness of the finite average**: if `IsAvgSmooth L f`
over a nonempty finite type `ι`, then the uniform average objective satisfies `IsLipschitzGrad L`.
-/
theorem IsAvgSmooth.isLipschitzGrad_avg {ι : Type*} [Fintype ι] [Nonempty ι] {L : ℝ}
    {f : ι → E → ℝ} (hf : IsAvgSmooth L f) :
    IsLipschitzGrad L (fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, f j x) := by
  refine ⟨hf.nonneg,
    (Differentiable.fun_sum fun j _ ↦ hf.differentiable j).const_mul (Fintype.card ι : ℝ)⁻¹,
    fun x y ↦ ?_⟩
  rw [gradient_finAvg f hf.differentiable x, gradient_finAvg f hf.differentiable y,
    ← smul_sub, ← Finset.sum_sub_distrib]
  have hjen := norm_finAvg_sq_le (fun j : ι ↦ gradient (f j) x - gradient (f j) y)
  rw [finAvg_def] at hjen
  have hsq : ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, (gradient (f j) x - gradient (f j) y)‖ ^ 2 ≤
      (L * ‖x - y‖) ^ 2 := by
    calc ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, (gradient (f j) x - gradient (f j) y)‖ ^ 2
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖gradient (f j) x - gradient (f j) y‖ ^ 2 := hjen
      _ ≤ L ^ 2 * ‖x - y‖ ^ 2 := hf.avg_norm_gradient_sub_sq_le x y
      _ = (L * ‖x - y‖) ^ 2 := (mul_pow L ‖x - y‖ 2).symm
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hf.nonneg (norm_nonneg _)) two_ne_zero).1 hsq

end AvgSmooth

/-! ### 4. Aggregate multi-agent Hilbert space (`PiLp 2 (fun _ : α ↦ E)`) -/

section ConsensusGeometry

/-- Embedding a single vector `bar : E` diagonally across all agents `α` in `PiLp 2`. -/
def consensusVec {E : Type*} (α : Type*) (bar : E) : PiLp 2 (fun _ : α ↦ E) :=
  WithLp.toLp 2 (fun _ : α ↦ bar)

/-- Definitional unfolding of `Optimization.consensusVec`. -/
theorem consensusVec_def {E : Type*} (α : Type*) (bar : E) :
    consensusVec α bar = WithLp.toLp 2 (fun _ : α ↦ bar) := rfl

/-- Coordinate evaluation of `Optimization.consensusVec`. -/
@[simp, grind =]
theorem consensusVec_apply {E : Type*} (α : Type*) (bar : E) (i : α) :
    consensusVec α bar i = bar := rfl

/-- `consensusVec α` preserves addition. -/
theorem consensusVec_add {E : Type*} [AddCommGroup E] (α : Type*) (u v : E) :
    consensusVec α (u + v) = consensusVec α u + consensusVec α v := rfl

/-- `consensusVec α` preserves subtraction. -/
theorem consensusVec_sub {E : Type*} [AddCommGroup E] (α : Type*) (u v : E) :
    consensusVec α (u - v) = consensusVec α u - consensusVec α v := rfl

/-- `consensusVec α` preserves scalar multiplication. -/
theorem consensusVec_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (α : Type*) (c : ℝ) (u : E) :
    consensusVec α (c • u) = c • consensusVec α u := rfl

/-- Squared `PiLp 2` norm of a consensus vector is `Fintype.card α * ‖bar‖ ^ 2`. -/
theorem norm_consensusVec_sq {E : Type*} [SeminormedAddCommGroup E] (α : Type*) [Fintype α]
    (bar : E) : ‖consensusVec α bar‖ ^ 2 = (Fintype.card α : ℝ) * ‖bar‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [consensusVec_apply]

/-- Empirical mean `(Fintype.card α : ℝ)⁻¹ • ∑ i : α, z i` of an aggregate vector
`z : PiLp 2 (fun _ : α ↦ E)`. -/
def meanVec {E : Type*} [AddCommGroup E] [Module ℝ E] {α : Type*} [Fintype α]
    (z : PiLp 2 (fun _ : α ↦ E)) : E :=
  (Fintype.card α : ℝ)⁻¹ • ∑ i : α, z i

/-- Definitional formula for `Optimization.meanVec`. -/
theorem meanVec_def {E : Type*} [AddCommGroup E] [Module ℝ E] {α : Type*} [Fintype α]
    (z : PiLp 2 (fun _ : α ↦ E)) :
    meanVec z = (Fintype.card α : ℝ)⁻¹ • ∑ i : α, z i := rfl

/-- `meanVec` preserves addition. -/
theorem meanVec_add {E : Type*} [AddCommGroup E] [Module ℝ E] {α : Type*} [Fintype α]
    (x y : PiLp 2 (fun _ : α ↦ E)) : meanVec (x + y) = meanVec x + meanVec y := by
  rw [meanVec_def, meanVec_def, meanVec_def]
  have hsum : ∑ i : α, (x + y) i = ∑ i : α, x i + ∑ i : α, y i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, smul_add]

/-- `meanVec` preserves subtraction. -/
theorem meanVec_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {α : Type*} [Fintype α]
    (x y : PiLp 2 (fun _ : α ↦ E)) : meanVec (x - y) = meanVec x - meanVec y := by
  rw [meanVec_def, meanVec_def, meanVec_def]
  have hsum : ∑ i : α, (x - y) i = ∑ i : α, x i - ∑ i : α, y i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, smul_sub]

/-- `meanVec` preserves scalar multiplication. -/
theorem meanVec_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {α : Type*} [Fintype α]
    (c : ℝ) (z : PiLp 2 (fun _ : α ↦ E)) : meanVec (c • z) = c • meanVec z := by
  rw [meanVec_def, meanVec_def]
  have hsum : ∑ i : α, (c • z) i = c • ∑ i : α, z i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, smul_comm]

/-- Mean of a consensus vector recovers the underlying vector when `α` is nonempty. -/
@[simp]
theorem meanVec_consensusVec {E : Type*} [AddCommGroup E] [Module ℝ E] (α : Type*) [Fintype α]
    [Nonempty α] (bar : E) : meanVec (consensusVec α bar) = bar := by
  rw [meanVec_def]
  simp only [consensusVec_apply, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hne, one_smul]

section InnerProductConsensus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : Type*} [Fintype α]

/-- **Orthogonality of consensus error and constant vectors**: for nonempty `α`,
`z - consensusVec α (meanVec z)` is orthogonal to `consensusVec α w` for every `w : E`. -/
theorem inner_sub_consensusVec_meanVec [Nonempty α] (z : PiLp 2 (fun _ : α ↦ E)) (w : E) :
    inner ℝ (z - consensusVec α (meanVec z)) (consensusVec α w) = 0 := by
  rw [PiLp.inner_apply]
  simp only [PiLp.sub_apply, consensusVec_apply, inner_sub_left, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← sum_inner]
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : ∑ i : α, z i = (Fintype.card α : ℝ) • meanVec z := by
    rw [meanVec_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [hsum, real_inner_smul_left, smul_eq_mul, sub_self]

/-- **Pythagorean consensus decomposition** (`Ye et al. 2020, Lemma 3`):
`‖z - consensusVec α (meanVec z)‖ ^ 2 = ‖z‖ ^ 2 - (Fintype.card α : ℝ) * ‖meanVec z‖ ^ 2`. -/
theorem norm_sub_consensusVec_meanVec_sq [Nonempty α] (z : PiLp 2 (fun _ : α ↦ E)) :
    ‖z - consensusVec α (meanVec z)‖ ^ 2 =
      ‖z‖ ^ 2 - (Fintype.card α : ℝ) * ‖meanVec z‖ ^ 2 := by
  have hz : z = (z - consensusVec α (meanVec z)) + consensusVec α (meanVec z) := by abel
  have hpyth := norm_add_sq_real (z - consensusVec α (meanVec z)) (consensusVec α (meanVec z))
  rw [← hz, inner_sub_consensusVec_meanVec z (meanVec z), mul_zero, add_zero,
    norm_consensusVec_sq] at hpyth
  linarith

/-- **Consensus contraction inequality**: `‖z - consensusVec α (meanVec z)‖ ≤ ‖z‖`. -/
theorem norm_sub_consensusVec_meanVec_le [Nonempty α] (z : PiLp 2 (fun _ : α ↦ E)) :
    ‖z - consensusVec α (meanVec z)‖ ≤ ‖z‖ := by
  have hsq : ‖z - consensusVec α (meanVec z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sub_consensusVec_meanVec_sq]
    have hnn : 0 ≤ (Fintype.card α : ℝ) * ‖meanVec z‖ ^ 2 := by positivity
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- **Empirical mean squared-norm bound**:
`‖meanVec z‖ ^ 2 ≤ (Fintype.card α : ℝ)⁻¹ * ∑ i : α, ‖z i‖ ^ 2`. -/
theorem norm_meanVec_sq_le [Nonempty α] (z : PiLp 2 (fun _ : α ↦ E)) :
    ‖meanVec z‖ ^ 2 ≤ (Fintype.card α : ℝ)⁻¹ * ∑ i : α, ‖z i‖ ^ 2 := by
  simpa only [meanVec_def, finAvg_def] using norm_finAvg_sq_le (fun i : α ↦ z i)

end InnerProductConsensus

section ThreeTermInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Three-term Young inequality** in any real inner product space:
`‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2)`. -/
theorem norm_add_three_sq_le (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖b - c‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖c - a‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h1 h2 h3
  have hexp : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * inner ℝ a b + 2 * inner ℝ b c + 2 * inner ℝ c a := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_comm a c]
    ring
  linarith

/-- **Three-term consensus triangle inequality**: for finite `α` and
`x, y : PiLp 2 (fun _ : α ↦ E)`, `‖x - y‖ ^ 2 ≤ 3 * (‖x - consensusVec α (meanVec x)‖ ^ 2 +
(Fintype.card α : ℝ) * ‖meanVec x - meanVec y‖ ^ 2 + ‖y - consensusVec α (meanVec y)‖ ^ 2)`. -/
theorem norm_sub_sq_le_three_consensus {α : Type*} [Fintype α]
    (x y : PiLp 2 (fun _ : α ↦ E)) :
    ‖x - y‖ ^ 2 ≤
      3 * (‖x - consensusVec α (meanVec x)‖ ^ 2 +
        (Fintype.card α : ℝ) * ‖meanVec x - meanVec y‖ ^ 2 +
        ‖y - consensusVec α (meanVec y)‖ ^ 2) := by
  have hsplit : x - y =
      (x - consensusVec α (meanVec x)) + (consensusVec α (meanVec x - meanVec y)) +
        (consensusVec α (meanVec y) - y) := by
    rw [consensusVec_sub]
    abel
  have htri := norm_add_three_sq_le (x - consensusVec α (meanVec x))
    (consensusVec α (meanVec x - meanVec y)) (consensusVec α (meanVec y) - y)
  rw [← hsplit, norm_consensusVec_sq, norm_sub_rev (consensusVec α (meanVec y)) y] at htri
  exact htri

end ThreeTermInequalities

section AggregateGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Aggregate gradient operator on `PiLp 2 (fun _ : α ↦ E)`: applies `gradient (f i)` to each
agent's local variable `x i`. -/
def aggGrad {α : Type*} (f : α → E → ℝ) (x : PiLp 2 (fun _ : α ↦ E)) :
    PiLp 2 (fun _ : α ↦ E) :=
  WithLp.toLp 2 (fun i ↦ gradient (f i) (x i))

/-- Definitional formula for `Optimization.aggGrad`. -/
theorem aggGrad_def {α : Type*} (f : α → E → ℝ) (x : PiLp 2 (fun _ : α ↦ E)) :
    aggGrad f x = WithLp.toLp 2 (fun i ↦ gradient (f i) (x i)) := rfl

/-- Coordinate evaluation of `Optimization.aggGrad`. -/
@[simp, grind =]
theorem aggGrad_apply {α : Type*} (f : α → E → ℝ) (x : PiLp 2 (fun _ : α ↦ E)) (i : α) :
    aggGrad f x i = gradient (f i) (x i) := rfl

/-- **Lipschitz continuity of the aggregate gradient**: if `0 ≤ L` and each `f i` satisfies
`IsLipschitzGrad L (f i)`, then `‖aggGrad f x - aggGrad f y‖ ≤ L * ‖x - y‖`. -/
theorem norm_aggGrad_sub_le {α : Type*} [Fintype α] {L : ℝ} {f : α → E → ℝ} (hL : 0 ≤ L)
    (hf : ∀ i : α, IsLipschitzGrad L (f i)) (x y : PiLp 2 (fun _ : α ↦ E)) :
    ‖aggGrad f x - aggGrad f y‖ ≤ L * ‖x - y‖ := by
  have hsq : ‖aggGrad f x - aggGrad f y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    have hnorm1 : ‖aggGrad f x - aggGrad f y‖ ^ 2 = ∑ i : α, ‖(aggGrad f x - aggGrad f y) i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : α ↦ E) (aggGrad f x - aggGrad f y)
    have hnorm2 : ‖x - y‖ ^ 2 = ∑ i : α, ‖(x - y) i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : α ↦ E) (x - y)
    rw [hnorm1, mul_pow, hnorm2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, aggGrad_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((hf i).norm_gradient_sub_le (x i) (y i)) 2).trans_eq
      (mul_pow L ‖x i - y i‖ 2)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)) two_ne_zero).1 hsq

end AggregateGradient

end ConsensusGeometry

/-! ### 5. Smooth nonconvex benchmark losses and sharpness witnesses -/

section BenchmarkLosses

/-- **Separation between average smoothness and componentwise smoothness**: on `ℝ` with `Fin 2`,
the pair `(x ↦ x ^ 2 / 2, x ↦ 0)` is `(1 / √2)`-average-smooth while its first component is not
`(1 / √2)`-smooth. -/
theorem exists_isAvgSmooth_not_isLipschitzGrad :
    ∃ (f : Fin 2 → ℝ → ℝ),
      IsAvgSmooth (1 / Real.sqrt 2) f ∧ ¬ IsLipschitzGrad (1 / Real.sqrt 2) (f 0) := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x ^ 2 / 2 else 0
  have hf0 : ∀ x : ℝ, gradient (f 0) x = x := fun x ↦ by
    have h1 : HasDerivAt (f 0) x x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hpow' : HasDerivAt (f 0) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x := by
        simpa [f] using hpow
      exact hpow'.congr_deriv (by norm_num)
    rw [gradient_eq_deriv', h1.deriv]
  have hf1 : ∀ x : ℝ, gradient (f 1) x = 0 := fun x ↦ by
    have heq : f 1 = fun _ : ℝ ↦ (0 : ℝ) := by ext y; simp [f]
    rw [heq, gradient_fun_const]
  have hdiff : ∀ j : Fin 2, Differentiable ℝ (f j) := fun j ↦ by
    fin_cases j
    · intro x
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hpow' : HasDerivAt (f 0) x x := by
        simpa [f] using hpow.congr_deriv (by norm_num)
      exact hpow'.differentiableAt
    · intro x
      have heq : f (1 : Fin 2) = fun _ : ℝ ↦ (0 : ℝ) := by ext y; simp [f]
      change DifferentiableAt ℝ (f (1 : Fin 2)) x
      rw [heq]; exact differentiableAt_const 0
  refine ⟨f, ⟨by positivity, hdiff, fun x y ↦ ?_⟩, ?_⟩
  · rw [Fintype.card_fin, Fin.sum_univ_two, hf0 x, hf0 y, hf1 x, hf1 y, sub_zero, norm_zero,
      zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  · intro h0
    have hlip := h0.norm_gradient_sub_le 1 0
    rw [hf0 1, hf0 0, sub_zero, norm_one] at hlip
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hinv : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).2 hsqrt_gt
    linarith

/-- Nonconvex Geman–McClure scalar penalty `t ↦ t ^ 2 / (1 + t ^ 2)`. -/
def gemanMcClure1D (t : ℝ) : ℝ := t ^ 2 / (1 + t ^ 2)

/-- Definitional formula for `Optimization.gemanMcClure1D`. -/
theorem gemanMcClure1D_def (t : ℝ) : gemanMcClure1D t = t ^ 2 / (1 + t ^ 2) := rfl

/-- `gemanMcClure1D t` is nonnegative for all `t : ℝ`. -/
theorem gemanMcClure1D_nonneg (t : ℝ) : 0 ≤ gemanMcClure1D t := by
  rw [gemanMcClure1D_def]; positivity

private lemma hasDerivAt_gemanMcClure1D (t : ℝ) :
    HasDerivAt gemanMcClure1D (2 * t / (1 + t ^ 2) ^ 2) t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hden_d : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using hnum.const_add 1
  have hdiv := hnum.div hden_d hden
  refine hdiv.congr_deriv ?_
  field_simp [hden]
  ring

private lemma hasDerivAt_gemanMcClure1D_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * s / (1 + s ^ 2) ^ 2)
      ((2 - 6 * t ^ 2) / (1 + t ^ 2) ^ 3) t := by
  have hden1 : 1 + t ^ 2 ≠ 0 := by positivity
  have hden3 : (1 + t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hden_d : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t := by
    have hp := hbase.fun_pow 2
    refine hp.congr_deriv ?_
    ring
  have hdiv := hnum.div hden_d hden3
  refine hdiv.congr_deriv ?_
  field_simp [hden1]
  ring

/-- The Geman–McClure penalty `gemanMcClure1D` has `2`-Lipschitz derivative on `ℝ`. -/
theorem isLipschitzGrad_gemanMcClure1D : IsLipschitzGrad 2 gemanMcClure1D := by
  refine ⟨by norm_num, fun t ↦ (hasDerivAt_gemanMcClure1D t).differentiableAt, fun x y ↦ ?_⟩
  rw [gradient_eq_deriv', gradient_eq_deriv']
  have hderiv : ∀ t : ℝ, deriv gemanMcClure1D t = 2 * t / (1 + t ^ 2) ^ 2 :=
    fun t ↦ (hasDerivAt_gemanMcClure1D t).deriv
  simp_rw [hderiv]
  have hbound : ∀ t : ℝ, ‖(2 - 6 * t ^ 2) / (1 + t ^ 2) ^ 3‖ ≤ 2 := fun t ↦ by
    have hden_pos : 0 < (1 + t ^ 2) ^ 3 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hnum_abs : |2 - 6 * t ^ 2| ≤ 2 * (1 + t ^ 2) ^ 3 := by
      rw [abs_le]
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      constructor <;> nlinarith [sq_nonneg (t ^ 2)]
    exact (div_le_iff₀ hden_pos).2 hnum_abs
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hasDerivAt_gemanMcClure1D_deriv t).differentiableAt)
      (fun t _ ↦ by rw [(hasDerivAt_gemanMcClure1D_deriv t).deriv]; exact hbound t)
      convex_univ (mem_univ y) (mem_univ x)

/-- The Geman–McClure penalty `gemanMcClure1D` is nonconvex on `ℝ`. -/
theorem not_convexOn_gemanMcClure1D : ¬ ConvexOn ℝ Set.univ gemanMcClure1D := by
  intro hconv
  have h := hconv.2 (mem_univ (1 : ℝ)) (mem_univ (3 : ℝ))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, gemanMcClure1D_def] at h
  norm_num at h

/-- Smooth logistic loss `x ↦ Real.log (1 + Real.exp (-b * inner ℝ a x))` on any real Hilbert
space `E`. -/
def logisticLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b : ℝ) (x : E) : ℝ :=
  Real.log (1 + Real.exp (-b * inner ℝ a x))

/-- Definitional formula for `Optimization.logisticLoss`. -/
theorem logisticLoss_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b : ℝ) (x : E) :
    logisticLoss a b x = Real.log (1 + Real.exp (-b * inner ℝ a x)) := rfl

/-- `logisticLoss a b x` is nonnegative everywhere. -/
theorem logisticLoss_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b : ℝ) (x : E) : 0 ≤ logisticLoss a b x := by
  rw [logisticLoss_def]
  exact Real.log_nonneg (by linarith [Real.exp_pos (-b * inner ℝ a x)])

private lemma abs_sigmoid_deriv_le_quarter (t : ℝ) :
    |Real.sigmoid t * (1 - Real.sigmoid t)| ≤ 1 / 4 := by
  have hs0 : 0 ≤ Real.sigmoid t := Real.sigmoid_nonneg t
  have hs1 : Real.sigmoid t ≤ 1 := Real.sigmoid_le_one t
  rw [abs_of_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1))]
  nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]

/-- **Smoothness of logistic loss**: on any real Hilbert space `E`, `logisticLoss a b` is
`((b * ‖a‖) ^ 2 / 4)`-smooth. -/
theorem isLipschitzGrad_logisticLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : E) (b : ℝ) :
    IsLipschitzGrad ((b * ‖a‖) ^ 2 / 4) (logisticLoss a b) := by
  have hinner : ∀ x : E, HasGradientAt (fun y : E ↦ -b * inner ℝ a y) ((-b) • a) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt (fun y : E ↦ inner ℝ a y) (innerSL ℝ a) x := (innerSL ℝ a).hasFDerivAt
    refine (hfd.const_mul (-b)).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hgrad_at : ∀ x : E,
      HasGradientAt (logisticLoss a b)
        ((Real.sigmoid (-b * inner ℝ a x) * (-b)) • a) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := (Real.hasDerivAt_log_one_add_exp (-b * inner ℝ a x)).comp_hasFDerivAt x
      (hasGradientAt_iff_hasFDerivAt.1 (hinner x))
    refine (hfd.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ rfl)
    ext v
    simp [InnerProductSpace.toDual_apply_apply]; ring
  refine ⟨by positivity, fun x ↦ (hgrad_at x).differentiableAt, fun x y ↦ ?_⟩
  rw [(hgrad_at x).gradient, (hgrad_at y).gradient, ← sub_smul, norm_smul, Real.norm_eq_abs,
    ← sub_mul, abs_mul, abs_neg]
  have hsig_lip :
      |Real.sigmoid (-b * inner ℝ a x) - Real.sigmoid (-b * inner ℝ a y)| ≤
        (1 / 4 : ℝ) * |-b * inner ℝ a x - -b * inner ℝ a y| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (Real.hasDerivAt_sigmoid t).differentiableAt)
        (fun t _ ↦ by
          rw [(Real.hasDerivAt_sigmoid t).deriv]
          simpa only [Real.norm_eq_abs] using abs_sigmoid_deriv_le_quarter t)
        convex_univ (mem_univ (-b * inner ℝ a y)) (mem_univ (-b * inner ℝ a x))
  have harg : |-b * inner ℝ a x - -b * inner ℝ a y| ≤ |b| * ‖a‖ * ‖x - y‖ := by
    rw [show -b * inner ℝ a x - -b * inner ℝ a y = (-b) * inner ℝ a (x - y) by
        rw [inner_sub_right]; ring,
      abs_mul, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a (x - y)) (abs_nonneg b)
  calc |Real.sigmoid (-b * inner ℝ a x) - Real.sigmoid (-b * inner ℝ a y)| * |b| * ‖a‖
      ≤ ((1 / 4 : ℝ) * (|b| * ‖a‖ * ‖x - y‖)) * |b| * ‖a‖ := by
        gcongr
        exact hsig_lip.trans (mul_le_mul_of_nonneg_left harg (by positivity))
    _ = ((b * ‖a‖) ^ 2 / 4) * ‖x - y‖ := by
        have hsqb : |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
        calc ((1 / 4 : ℝ) * (|b| * ‖a‖ * ‖x - y‖)) * |b| * ‖a‖
            = (|b| * |b| * ‖a‖ ^ 2 / 4) * ‖x - y‖ := by ring
          _ = ((b * ‖a‖) ^ 2 / 4) * ‖x - y‖ := by rw [hsqb, mul_pow]

/-- Nonconvex Geman–McClure regularized logistic loss on `EuclideanSpace ℝ (Fin d)`:
`logisticLoss a b x + lam * ∑ k : Fin d, gemanMcClure1D (x k)`. -/
def regLogisticLoss {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (1 + Real.exp (-b * inner ℝ a x)) + lam * ∑ k : Fin d, (x k) ^ 2 / (1 + (x k) ^ 2)

/-- Definitional formula for `Optimization.regLogisticLoss`. -/
theorem regLogisticLoss_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regLogisticLoss a b lam x =
      Real.log (1 + Real.exp (-b * inner ℝ a x)) +
        lam * ∑ k : Fin d, (x k) ^ 2 / (1 + (x k) ^ 2) := rfl

/-- `regLogisticLoss a b lam x` is nonnegative whenever `0 ≤ lam`. -/
theorem regLogisticLoss_nonneg {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ regLogisticLoss a b lam x := by
  rw [regLogisticLoss_def]
  exact add_nonneg (logisticLoss_nonneg a b x)
    (mul_nonneg hlam (Finset.sum_nonneg fun k _ ↦ gemanMcClure1D_nonneg (x k)))

private theorem isLipschitzGrad_sum_gemanMcClure {d : ℕ} :
    IsLipschitzGrad 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin d, gemanMcClure1D (x k)) := by
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k |>.comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hproj : ∀ k (x : EuclideanSpace ℝ (Fin d)), proj k x = x k := fun _ _ ↦ rfl
  have hcomp_grad : ∀ k (x : EuclideanSpace ℝ (Fin d)),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ gemanMcClure1D (y k))
        ((deriv gemanMcClure1D (x k)) • EuclideanSpace.single k (1 : ℝ)) x := fun k x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasDerivAt gemanMcClure1D (deriv gemanMcClure1D (x k)) (x k) := by
      rw [(hasDerivAt_gemanMcClure1D (x k)).deriv]
      exact hasDerivAt_gemanMcClure1D (x k)
    have hfd := hd.comp_hasFDerivAt x (proj k).hasFDerivAt
    refine hfd.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, hproj]
  have hsum_grad : ∀ x : EuclideanSpace ℝ (Fin d),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin d, gemanMcClure1D (y k))
        (WithLp.toLp 2 (fun k ↦ deriv gemanMcClure1D (x k))) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hasGradientAt_iff_hasFDerivAt.1 (hcomp_grad k x))
    refine hsum.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [mul_comm]
  refine ⟨by norm_num, fun x ↦ (hsum_grad x).differentiableAt, fun x y ↦ ?_⟩
  rw [(hsum_grad x).gradient, (hsum_grad y).gradient]
  have hsq :
      ‖WithLp.toLp 2 (fun k ↦ deriv gemanMcClure1D (x k)) -
          WithLp.toLp 2 (fun k ↦ deriv gemanMcClure1D (y k))‖ ^ 2 ≤
        (2 * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [PiLp.sub_apply]
    have h1d := isLipschitzGrad_gemanMcClure1D.norm_gradient_sub_le (x k) (y k)
    rw [gradient_eq_deriv', gradient_eq_deriv', Real.norm_eq_abs, Real.norm_eq_abs] at h1d
    have hsqk : |deriv gemanMcClure1D (x k) - deriv gemanMcClure1D (y k)| ^ 2 ≤
        (2 * |x k - y k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1d 2
    rw [sq_abs, mul_pow, sq_abs] at hsqk
    simpa only [Real.norm_eq_abs, sq_abs] using hsqk
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **Smoothness of the regularized nonconvex logistic loss**: for `0 ≤ lam`,
`regLogisticLoss a b lam` is `((b * ‖a‖) ^ 2 / 4 + 2 * lam)`-smooth on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isLipschitzGrad_regLogisticLoss {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IsLipschitzGrad ((b * ‖a‖) ^ 2 / 4 + 2 * lam) (regLogisticLoss a b lam) := by
  have h1 := isLipschitzGrad_logisticLoss a b
  have h2 := (isLipschitzGrad_sum_gemanMcClure (d := d)).smul lam
  rw [abs_of_nonneg hlam, mul_comm lam 2] at h2
  have hadd := h1.add h2
  have heq : regLogisticLoss a b lam = fun x ↦ logisticLoss a b x +
      lam * ∑ k : Fin d, gemanMcClure1D (x k) := by
    ext x; rfl
  rwa [heq]

end BenchmarkLosses

end Optimization

end
