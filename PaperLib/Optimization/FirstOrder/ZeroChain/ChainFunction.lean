/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ZeroChain
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Coordinate Progress and the Deterministic Zero-Chain Hard Instance

Extends the canonical coordinate progress functional (`Optimization.progressIndex`), scalar link
functions (`Optimization.arjevaniPsi`, `Optimization.arjevaniPhi`), and deterministic nonconvex
chain objective (`Optimization.arjevaniHardChain`, `Optimization.arjevaniHardChainGrad`) from
`PaperLib.Optimization.FirstOrder.ZeroChain` with deterministic (`IsFirstOrderZeroChain`) and
probabilistic (`IsFirstOrderProbZeroChain`) zero-chain predicates, explicit Hessian rows
`zeroChainHessRow`, global $\ell_1$ smoothness, local gradient and Hessian bounds, strict
large-gradient guarantees prior to chain completion, and boundary sharpness witnesses.

## Main declarations

* `Optimization.zeroChainProg`, `Optimization.zeroChainProg_eq_progressIndex`,
  `Optimization.IsFirstOrderZeroChain`, `Optimization.IsFirstOrderProbZeroChain`:
  $\alpha$-threshold coordinate progress (factored onto `Optimization.progressIndex`) and
  deterministic / probability-$p$ zero-chains.
* `Optimization.zeroChainPsi`, `Optimization.zeroChainPhi`, `Optimization.zeroChainPsiDeriv`,
  `Optimization.zeroChainPsiDeriv2`, `Optimization.zeroChainPhiDeriv`,
  `Optimization.zeroChainPhiDeriv2`: scalar link functions $\Psi, \Phi$ (factored onto
  `Optimization.arjevaniPsi` and `Optimization.arjevaniPhi`) and derivative bounds.
* `Optimization.zeroChainFn`, `Optimization.zeroChainGrad`, `Optimization.zeroChainHessRow`,
  `Optimization.zeroChainDelta0`, `Optimization.zeroChainEll1`, `Optimization.zeroChainGammaInf`:
  deterministic chain instance $F_T$ and gradient $\nabla F_T$ (factored onto
  `Optimization.arjevaniHardChain` and `Optimization.arjevaniHardChainGrad`), Hessian rows,
  $\ell_1$ smoothness, and strict pre-completion gradient lower bounds.

## References

* Zhirayr Tovmasyan, Artavazd Maranjyan, Peter Richtárik, *Rennala MVR: Improved Time Complexity
  for Parallel Stochastic Optimization via Momentum-Based Variance Reduction*, arXiv:2605.08871
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Optimization

/-! ### Coordinate progress and zero-chain predicates -/

section Progress

/-- The `α`-threshold coordinate progress `prog_α(x) ∈ {0, ..., T}` of
`x : EuclideanSpace ℝ (Fin T)`, factored onto `Optimization.progressIndex`. -/
@[expose] def zeroChainProg {T : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin T)) : ℕ :=
  progressIndex α x

/-- Definitional identification `zeroChainProg α x = progressIndex α x`. -/
theorem zeroChainProg_eq_progressIndex {T : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainProg α x = progressIndex α x := rfl

theorem zeroChainProg_def {T : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainProg α x =
      (insert 0 ((Finset.univ.filter fun i : Fin T ↦ α < |x i|).image fun i ↦ i.val + 1)).max'
        (Finset.insert_nonempty _ _) := by
  refine le_antisymm ?_ ?_
  · rw [zeroChainProg, progressIndex_def]
    refine Finset.sup_le fun i hi ↦ Finset.le_max' _ _ ?_
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
  · refine Finset.max'_le _ _ _ fun k hk ↦ ?_
    rcases Finset.mem_insert.1 hk with rfl | hk'
    · exact Nat.zero_le _
    · rcases Finset.mem_image.1 hk' with ⟨i, hi, rfl⟩
      exact le_progressIndex_of_abs_lt (Finset.mem_filter.1 hi).2

@[simp, grind =] theorem zeroChainProg_fin_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    zeroChainProg α x = 0 := progressIndex_zero_dim α x

/-- If every coordinate satisfies `|x i| ≤ α`, then `zeroChainProg α x = 0`. -/
theorem zeroChainProg_eq_zero_of_forall_abs_le {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (h : ∀ i : Fin T, |x i| ≤ α) : zeroChainProg α x = 0 :=
  progressIndex_eq_zero_iff.2 h

/-- For `0 ≤ α`, the zero vector has coordinate progress `0`. -/
@[simp] theorem zeroChainProg_zero_right {T : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    zeroChainProg α (0 : EuclideanSpace ℝ (Fin T)) = 0 :=
  progressIndex_zero_vec hα

/-- Coordinate progress never exceeds the ambient dimension `T`. -/
theorem zeroChainProg_le {T : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin T)) : zeroChainProg α x ≤ T :=
  progressIndex_le_dim α x

/-- If `α < |x i|`, then `i.val < zeroChainProg α x`. -/
theorem lt_zeroChainProg_of_lt_abs {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (h : α < |x i|) : i.val < zeroChainProg α x :=
  le_progressIndex_of_abs_lt h

/-- Every coordinate with `zeroChainProg α x ≤ i.val` satisfies `|x i| ≤ α`. -/
theorem abs_le_of_zeroChainProg_le {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (h : zeroChainProg α x ≤ i.val) : |x i| ≤ α :=
  abs_le_of_progressIndex_le i h

/-- When `0 < zeroChainProg α x`, the attaining `1`-indexed coordinate satisfies `α < |x i|`. -/
theorem exists_abs_gt_of_zeroChainProg_pos {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (h : 0 < zeroChainProg α x) : ∃ i : Fin T, i.val + 1 = zeroChainProg α x ∧ α < |x i| :=
  exists_abs_gt_of_pos_progressIndex h

/-- Explicit evaluation at the predecessor index `zeroChainProg α x - 1` when
`0 < zeroChainProg α x`. -/
theorem lt_abs_zeroChainProg_sub_one {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (h : 0 < zeroChainProg α x) :
    α < |x ⟨zeroChainProg α x - 1, by have := zeroChainProg_le α x; omega⟩| := by
  obtain ⟨i, hi, hlt⟩ := exists_abs_gt_of_zeroChainProg_pos h
  have hfin : i = ⟨zeroChainProg α x - 1, by have := zeroChainProg_le α x; omega⟩ :=
    Fin.ext (by dsimp; omega)
  exact hfin ▸ hlt

/-- Threshold coordinate progress `α ↦ zeroChainProg α x` is antitone. -/
theorem zeroChainProg_antitone {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) :
    Antitone fun α : ℝ ↦ zeroChainProg α x :=
  fun _ _ hα ↦ progressIndex_antitone x hα

/-- Support inclusion implies `zeroChainProg 0 x ≤ zeroChainProg 0 y`. -/
theorem zeroChainProg_zero_le_of_support_subset {T : ℕ} {x y : EuclideanSpace ℝ (Fin T)}
    (h : Function.support (x : Fin T → ℝ) ⊆ Function.support (y : Fin T → ℝ)) :
    zeroChainProg 0 x ≤ zeroChainProg 0 y :=
  progressIndex_le_of_support_subset le_rfl h

/-- Nonzero scalar multiplication preserves `zeroChainProg 0`. -/
theorem zeroChainProg_zero_smul_eq {T : ℕ} {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainProg 0 (c • x) = zeroChainProg 0 x := by
  refine le_antisymm (progressIndex_le_of_abs_lt_imp fun i hi ↦ ?_)
    (progressIndex_le_of_abs_lt_imp fun i hi ↦ ?_)
  · simpa [PiLp.smul_apply, abs_mul, abs_pos.2 hc] using hi
  · simpa [PiLp.smul_apply, abs_mul] using mul_pos (abs_pos.2 hc) hi

/-- Rescaling by `lam⁻¹` (`0 < lam`) shifts the progress threshold from `α` to `α * lam`. -/
theorem zeroChainProg_inv_smul_eq {T : ℕ} (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin T)) : zeroChainProg α (lam⁻¹ • x) = zeroChainProg (α * lam) x := by
  simpa [zeroChainProg, div_inv_eq_mul] using progressIndex_smul (inv_pos.2 hlam) x

/-- Deterministic first-order zero-chain predicate
`∀ x, zeroChainProg 0 (G x) ≤ zeroChainProg 0 x + 1`. -/
@[expose] def IsFirstOrderZeroChain {T : ℕ}
    (G : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin T), zeroChainProg 0 (G x) ≤ zeroChainProg 0 x + 1

theorem isFirstOrderZeroChain_def {T : ℕ}
    (G : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)) :
    IsFirstOrderZeroChain G =
      ∀ x : EuclideanSpace ℝ (Fin T), zeroChainProg 0 (G x) ≤ zeroChainProg 0 x + 1 := rfl

theorem isFirstOrderZeroChain_iff {T : ℕ}
    {G : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)} :
    IsFirstOrderZeroChain G ↔
      ∀ x : EuclideanSpace ℝ (Fin T), zeroChainProg 0 (G x) ≤ zeroChainProg 0 x + 1 := Iff.rfl

/-- Probability-`p` zero-chain predicate (at coordinate-progress threshold `1 / 4`) under
`μ : Measure Ξ`. -/
@[expose] def IsFirstOrderProbZeroChain {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (p : ℝ)
    (μ : Measure Ξ) (g : EuclideanSpace ℝ (Fin T) → Ξ → EuclideanSpace ℝ (Fin T)) : Prop :=
  0 ≤ p ∧ ∀ x : EuclideanSpace ℝ (Fin T),
    μ {ξ | zeroChainProg 0 (g x ξ) = zeroChainProg (1 / 4) x + 1} ≤ ENNReal.ofReal p ∧
      μ {ξ | zeroChainProg (1 / 4) x + 1 < zeroChainProg 0 (g x ξ)} = 0

theorem isFirstOrderProbZeroChain_def {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (p : ℝ)
    (μ : Measure Ξ) (g : EuclideanSpace ℝ (Fin T) → Ξ → EuclideanSpace ℝ (Fin T)) :
    IsFirstOrderProbZeroChain p μ g = (0 ≤ p ∧ ∀ x : EuclideanSpace ℝ (Fin T),
      μ {ξ | zeroChainProg 0 (g x ξ) = zeroChainProg (1 / 4) x + 1} ≤ ENNReal.ofReal p ∧
        μ {ξ | zeroChainProg (1 / 4) x + 1 < zeroChainProg 0 (g x ξ)} = 0) := rfl

theorem isFirstOrderProbZeroChain_iff {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {p : ℝ} {μ : Measure Ξ} {g : EuclideanSpace ℝ (Fin T) → Ξ → EuclideanSpace ℝ (Fin T)} :
    IsFirstOrderProbZeroChain p μ g ↔ 0 ≤ p ∧ ∀ x : EuclideanSpace ℝ (Fin T),
      μ {ξ | zeroChainProg 0 (g x ξ) = zeroChainProg (1 / 4) x + 1} ≤ ENNReal.ofReal p ∧
        μ {ξ | zeroChainProg (1 / 4) x + 1 < zeroChainProg 0 (g x ξ)} = 0 := Iff.rfl

/-- Real-valued probability characterization of `IsFirstOrderProbZeroChain` for finite measures. -/
theorem isFirstOrderProbZeroChain_iff_real {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {p : ℝ}
    {μ : Measure Ξ} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin T) → Ξ → EuclideanSpace ℝ (Fin T)} :
    IsFirstOrderProbZeroChain p μ g ↔ ∀ x : EuclideanSpace ℝ (Fin T),
      μ.real {ξ | zeroChainProg 0 (g x ξ) = zeroChainProg (1 / 4) x + 1} ≤ p ∧
        μ {ξ | zeroChainProg (1 / 4) x + 1 < zeroChainProg 0 (g x ξ)} = 0 := by
  rw [isFirstOrderProbZeroChain_iff]; refine ⟨fun ⟨hp, h⟩ x ↦ ⟨?_, (h x).2⟩, fun h ↦ ?_⟩
  · rw [Measure.real, ← ENNReal.toReal_ofReal hp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x).1
  · refine ⟨measureReal_nonneg.trans (h 0).1, fun x ↦ ⟨?_, (h x).2⟩⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal (h x).1

end Progress

/-! ### Scalar link functions `Ψ` and `Φ` and uniform derivative bounds -/

section LinkFunctions

/-- One-sided $C^2$ link function `Ψ`, factored onto `Optimization.arjevaniPsi`. -/
@[expose] def zeroChainPsi (t : ℝ) : ℝ := arjevaniPsi t

/-- First derivative of `Optimization.zeroChainPsi`, factored onto
`Optimization.arjevaniPsiDeriv`. -/
@[expose] def zeroChainPsiDeriv (t : ℝ) : ℝ := arjevaniPsiDeriv t

/-- Second derivative of `Optimization.zeroChainPsi`, factored onto
`Optimization.arjevaniPsiDeriv2`. -/
@[expose] def zeroChainPsiDeriv2 (t : ℝ) : ℝ := arjevaniPsiDeriv2 t

/-- Definitional identification `zeroChainPsi t = arjevaniPsi t`. -/
theorem zeroChainPsi_eq_arjevaniPsi (t : ℝ) : zeroChainPsi t = arjevaniPsi t := rfl

/-- Definitional identification `zeroChainPsiDeriv t = arjevaniPsiDeriv t`. -/
theorem zeroChainPsiDeriv_eq_arjevaniPsiDeriv (t : ℝ) :
    zeroChainPsiDeriv t = arjevaniPsiDeriv t := rfl

/-- Definitional identification `zeroChainPsiDeriv2 t = arjevaniPsiDeriv2 t`. -/
theorem zeroChainPsiDeriv2_eq_arjevaniPsiDeriv2 (t : ℝ) :
    zeroChainPsiDeriv2 t = arjevaniPsiDeriv2 t := rfl

theorem zeroChainPsi_def (t : ℝ) :
    zeroChainPsi t = if t ≤ 1 / 2 then 0 else Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := by
  rw [zeroChainPsi, arjevaniPsi_def]; split_ifs <;> simp [one_div, inv_pow]

theorem zeroChainPsiDeriv_def (t : ℝ) : zeroChainPsiDeriv t =
    if t ≤ 1 / 2 then 0 else 4 / (2 * t - 1) ^ 3 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := by
  rw [zeroChainPsiDeriv, arjevaniPsiDeriv_def]; split_ifs <;> simp [one_div, inv_pow]

theorem zeroChainPsiDeriv2_def (t : ℝ) : zeroChainPsiDeriv2 t = if t ≤ 1 / 2 then 0
    else (16 - 24 * (2 * t - 1) ^ 2) / (2 * t - 1) ^ 6 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := by
  rw [zeroChainPsiDeriv2, arjevaniPsiDeriv2_def]; split_ifs with ht
  · rfl
  · have hs : 2 * t - 1 ≠ 0 := by linarith
    rw [one_div, inv_pow]; congr 1; field_simp [hs]; ring

theorem zeroChainPsi_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : zeroChainPsi t = 0 :=
  arjevaniPsi_of_le_half ht

theorem zeroChainPsi_of_half_lt {t : ℝ} (ht : 1 / 2 < t) :
    zeroChainPsi t = Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := by
  rw [zeroChainPsi_def, ite_eq_right (not_le.2 ht)]

theorem zeroChainPsiDeriv_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : zeroChainPsiDeriv t = 0 :=
  arjevaniPsiDeriv_of_le_half ht

theorem zeroChainPsiDeriv_of_half_lt {t : ℝ} (ht : 1 / 2 < t) :
    zeroChainPsiDeriv t = 4 / (2 * t - 1) ^ 3 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := by
  rw [zeroChainPsiDeriv_def, ite_eq_right (not_le.2 ht)]

theorem zeroChainPsiDeriv2_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : zeroChainPsiDeriv2 t = 0 :=
  arjevaniPsiDeriv2_of_le_half ht

theorem zeroChainPsiDeriv2_of_half_lt {t : ℝ} (ht : 1 / 2 < t) : zeroChainPsiDeriv2 t =
    (16 - 24 * (2 * t - 1) ^ 2) / (2 * t - 1) ^ 6 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := by
  rw [zeroChainPsiDeriv2_def, ite_eq_right (not_le.2 ht)]

@[simp, grind =] theorem zeroChainPsi_zero : zeroChainPsi 0 = 0 := arjevaniPsi_zero

@[simp, grind =] theorem zeroChainPsi_one : zeroChainPsi 1 = 1 := arjevaniPsi_one

@[simp, grind =] theorem zeroChainPsi_neg_one : zeroChainPsi (-1) = 0 :=
  arjevaniPsi_of_le_half (by norm_num)

/-- Nonnegativity of `zeroChainPsi`. -/
theorem zeroChainPsi_nonneg (t : ℝ) : 0 ≤ zeroChainPsi t := arjevaniPsi_nonneg t

/-- Strict upper bound `zeroChainPsi t < exp 1`. -/
theorem zeroChainPsi_lt_exp_one (t : ℝ) : zeroChainPsi t < Real.exp 1 := arjevaniPsi_lt_exp_one t

/-- For `1 < t`, `1 < zeroChainPsi t`. -/
theorem one_lt_zeroChainPsi_of_one_lt {t : ℝ} (ht : 1 < t) : 1 < zeroChainPsi t :=
  one_lt_arjevaniPsi_of_one_lt ht

/-- At least one of `zeroChainPsi (-s)` and `zeroChainPsi s` vanishes, so their sum is `< exp 1`. -/
theorem zeroChainPsi_neg_add_lt_exp_one (s : ℝ) :
    zeroChainPsi (-s) + zeroChainPsi s < Real.exp 1 := by
  by_cases hs : s ≤ 1 / 2
  · rw [zeroChainPsi_of_le_half hs, add_zero]; exact zeroChainPsi_lt_exp_one (-s)
  · rw [zeroChainPsi_of_le_half (by linarith), zero_add]; exact zeroChainPsi_lt_exp_one s

/-- Nonnegativity of `zeroChainPsiDeriv`. -/
theorem zeroChainPsiDeriv_nonneg (t : ℝ) : 0 ≤ zeroChainPsiDeriv t := arjevaniPsiDeriv_nonneg t

/-- Sharp uniform upper bound `zeroChainPsiDeriv t ≤ √(54 / exp 1)`. -/
theorem zeroChainPsiDeriv_le (t : ℝ) : zeroChainPsiDeriv t ≤ Real.sqrt (54 / Real.exp 1) := by
  simpa [zeroChainPsiDeriv, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 54)] using arjevaniPsiDeriv_le t

/-- Pointwise first derivative of `Optimization.zeroChainPsi`. -/
theorem hasDerivAt_zeroChainPsi (t : ℝ) : HasDerivAt zeroChainPsi (zeroChainPsiDeriv t) t :=
  hasDerivAt_arjevaniPsi t

/-- Pointwise second derivative of `Optimization.zeroChainPsi`. -/
theorem hasDerivAt_zeroChainPsiDeriv (t : ℝ) :
    HasDerivAt zeroChainPsiDeriv (zeroChainPsiDeriv2 t) t :=
  hasDerivAt_arjevaniPsiDeriv t

/-- Uniform second-derivative bound `|zeroChainPsiDeriv2 t| ≤ 65 / 2`. -/
theorem abs_zeroChainPsiDeriv2_le (t : ℝ) : |zeroChainPsiDeriv2 t| ≤ 65 / 2 := by
  have h1 := abs_arjevaniPsiDeriv2_le t
  have he := Real.exp_one_lt_d9
  exact h1.trans (by linarith)

/-- Scaled cumulative Gaussian link `Φ`, factored onto `Optimization.arjevaniPhi`. -/
@[expose] def zeroChainPhi (t : ℝ) : ℝ := arjevaniPhi t

/-- First derivative `Φ'` of `Optimization.zeroChainPhi`, factored onto
`Optimization.arjevaniPhiDeriv`. -/
@[expose] def zeroChainPhiDeriv (t : ℝ) : ℝ := arjevaniPhiDeriv t

/-- Second derivative `Φ''` of `Optimization.zeroChainPhi`, factored onto
`Optimization.arjevaniPhiDeriv2`. -/
@[expose] def zeroChainPhiDeriv2 (t : ℝ) : ℝ := arjevaniPhiDeriv2 t

/-- Definitional identification `zeroChainPhi t = arjevaniPhi t`. -/
theorem zeroChainPhi_eq_arjevaniPhi (t : ℝ) : zeroChainPhi t = arjevaniPhi t := rfl

/-- Definitional identification `zeroChainPhiDeriv t = arjevaniPhiDeriv t`. -/
theorem zeroChainPhiDeriv_eq_arjevaniPhiDeriv (t : ℝ) :
    zeroChainPhiDeriv t = arjevaniPhiDeriv t := rfl

/-- Definitional identification `zeroChainPhiDeriv2 t = arjevaniPhiDeriv2 t`. -/
theorem zeroChainPhiDeriv2_eq_arjevaniPhiDeriv2 (t : ℝ) :
    zeroChainPhiDeriv2 t = arjevaniPhiDeriv2 t := rfl

private lemma sqrt_exp_one_eq : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
  rw [show Real.exp 1 = Real.exp (1 / 2) ^ 2 by rw [← Real.exp_natCast_mul]; norm_num,
    Real.sqrt_sq (Real.exp_pos _).le]

private lemma two_mul_sqrt_pi_div_two : 2 * Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) := by
  have hsq : (2 * Real.sqrt (Real.pi / 2)) ^ 2 = 2 * Real.pi := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

theorem zeroChainPhi_def (t : ℝ) : zeroChainPhi t = Real.sqrt (Real.exp 1) *
    (Real.sqrt (Real.pi / 2) + ∫ τ in (0 : ℝ)..t, Real.exp (-(τ ^ 2 / 2))) := by
  rw [zeroChainPhi, arjevaniPhi_def]; simp only [neg_div]

theorem zeroChainPhiDeriv_def (t : ℝ) : zeroChainPhiDeriv t = Real.exp ((1 - t ^ 2) / 2) := by
  rw [zeroChainPhiDeriv, arjevaniPhiDeriv_def, sqrt_exp_one_eq, ← Real.exp_add]; congr 1; ring

theorem zeroChainPhiDeriv2_def (t : ℝ) :
    zeroChainPhiDeriv2 t = -t * Real.exp ((1 - t ^ 2) / 2) := by
  rw [zeroChainPhiDeriv2, arjevaniPhiDeriv2_def, sqrt_exp_one_eq]
  rw [show -Real.exp (1 / 2) * t * Real.exp (-t ^ 2 / 2) =
    -t * (Real.exp (1 / 2) * Real.exp (-t ^ 2 / 2)) by ring, ← Real.exp_add]
  congr 2; ring

@[simp, grind =] theorem zeroChainPhi_zero :
    zeroChainPhi 0 = Real.sqrt (Real.exp 1) * Real.sqrt (Real.pi / 2) := arjevaniPhi_zero

@[simp, grind =] theorem zeroChainPhiDeriv_neg (t : ℝ) :
    zeroChainPhiDeriv (-t) = zeroChainPhiDeriv t := arjevaniPhiDeriv_neg t

@[simp, grind =] theorem zeroChainPhiDeriv_one : zeroChainPhiDeriv 1 = 1 := by
  simp [zeroChainPhiDeriv_def]

@[grind =] theorem zeroChainPhiDeriv_neg_one : zeroChainPhiDeriv (-1) = 1 := by
  simp [zeroChainPhiDeriv_def]

/-- Improper Gaussian integral representation `Φ(t) = √e * ∫ τ in Iic t, exp (-(τ ^ 2 / 2))`. -/
theorem zeroChainPhi_eq_mul_integral_Iic (t : ℝ) :
    zeroChainPhi t = Real.sqrt (Real.exp 1) * ∫ τ in Iic t, Real.exp (-(τ ^ 2 / 2)) := by
  simpa only [zeroChainPhi, neg_div] using arjevaniPhi_eq_sqrt_exp_mul_integral_Iic t

/-- Pointwise first derivative of `Optimization.zeroChainPhi`. -/
theorem hasDerivAt_zeroChainPhi (t : ℝ) : HasDerivAt zeroChainPhi (zeroChainPhiDeriv t) t :=
  hasDerivAt_arjevaniPhi t

/-- Pointwise second derivative of `Optimization.zeroChainPhi`. -/
theorem hasDerivAt_zeroChainPhiDeriv (t : ℝ) :
    HasDerivAt zeroChainPhiDeriv (zeroChainPhiDeriv2 t) t :=
  hasDerivAt_arjevaniPhiDeriv t

/-- Reflection identity `Φ(t) + Φ(-t) = √(2 * π * exp 1)`. -/
theorem zeroChainPhi_add_neg (t : ℝ) :
    zeroChainPhi t + zeroChainPhi (-t) = Real.sqrt (2 * Real.pi * Real.exp 1) := by
  rw [zeroChainPhi_def, zeroChainPhi_def]
  have hneg : ∫ τ in (0 : ℝ)..(-t), Real.exp (-(τ ^ 2 / 2)) =
      -∫ τ in (0 : ℝ)..t, Real.exp (-(τ ^ 2 / 2)) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -t)
      (fun τ : ℝ ↦ Real.exp (-(τ ^ 2 / 2)))
    simp only [neg_neg, neg_zero] at h
    have hcongr : (∫ τ in (0 : ℝ)..(-t), Real.exp (-((-τ) ^ 2 / 2))) =
        ∫ τ in (0 : ℝ)..(-t), Real.exp (-(τ ^ 2 / 2)) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
    rw [← hcongr, h, intervalIntegral.integral_symm]
  rw [hneg]
  calc Real.sqrt (Real.exp 1) *
        (Real.sqrt (Real.pi / 2) + ∫ τ in (0 : ℝ)..t, Real.exp (-(τ ^ 2 / 2))) +
      Real.sqrt (Real.exp 1) *
        (Real.sqrt (Real.pi / 2) + -∫ τ in (0 : ℝ)..t, Real.exp (-(τ ^ 2 / 2)))
    _ = Real.sqrt (Real.exp 1) * (2 * Real.sqrt (Real.pi / 2)) := by ring
    _ = Real.sqrt (2 * Real.pi * Real.exp 1) := by
        rw [two_mul_sqrt_pi_div_two, ← Real.sqrt_mul (Real.exp_pos 1).le, mul_comm]

/-- Strict positivity `0 < Φ(t)`. -/
theorem zeroChainPhi_pos (t : ℝ) : 0 < zeroChainPhi t := arjevaniPhi_pos t

/-- Strict upper bound `Φ(t) < √(2 * π * exp 1)`. -/
theorem zeroChainPhi_lt (t : ℝ) : zeroChainPhi t < Real.sqrt (2 * Real.pi * Real.exp 1) :=
  arjevaniPhi_lt t

/-- Strict positivity `0 < Φ'(t)`. -/
theorem zeroChainPhiDeriv_pos (t : ℝ) : 0 < zeroChainPhiDeriv t := arjevaniPhiDeriv_pos t

/-- Uniform upper bound `Φ'(t) ≤ √(exp 1)`. -/
theorem zeroChainPhiDeriv_le (t : ℝ) : zeroChainPhiDeriv t ≤ Real.sqrt (Real.exp 1) :=
  arjevaniPhiDeriv_le t

/-- On `[-1, 1]`, `1 ≤ Φ'(t)`. -/
theorem one_le_zeroChainPhiDeriv_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : 1 ≤ zeroChainPhiDeriv t :=
  one_le_arjevaniPhiDeriv_of_abs_le_one ht

/-- On `(-1, 1)`, `1 < Φ'(t)` strictly. -/
theorem one_lt_zeroChainPhiDeriv_of_abs_lt {t : ℝ} (ht : |t| < 1) : 1 < zeroChainPhiDeriv t := by
  rw [zeroChainPhiDeriv_def]; have hsq : t ^ 2 < 1 := by nlinarith [abs_lt.1 ht]
  exact Real.one_lt_exp_iff.2 (by linarith)

/-- Sharp uniform second-derivative bound `|Φ''(t)| ≤ 1`. -/
theorem abs_zeroChainPhiDeriv2_le (t : ℝ) : |zeroChainPhiDeriv2 t| ≤ 1 :=
  abs_arjevaniPhiDeriv2_le t

end LinkFunctions

/-! ### Deterministic chain hard instance `F_T` and its gradient `∇ F_T` -/

section ChainFunction

/-- Absolute initial-gap constant `Δ₀ = 12` for `Optimization.zeroChainFn`. -/
@[expose] def zeroChainDelta0 : ℝ := 12

theorem zeroChainDelta0_def : zeroChainDelta0 = 12 := rfl

/-- Absolute gradient Lipschitz constant `ℓ₁ = 152` for `Optimization.zeroChainFn`. -/
@[expose] def zeroChainEll1 : ℝ := 152

theorem zeroChainEll1_def : zeroChainEll1 = 152 := rfl

/-- Absolute coordinatewise gradient bound `γ_∞ = 23` for `Optimization.zeroChainGrad`. -/
@[expose] def zeroChainGammaInf : ℝ := 23

theorem zeroChainGammaInf_def : zeroChainGammaInf = 23 := rfl

/-- Predecessor coordinate `x_{i-1}` with boundary convention `x_0 = 1` when `i.val = 0`. -/
@[expose] def zeroChainPrev {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) : ℝ :=
  if _ : i.val = 0 then 1 else x ⟨i.val - 1, by omega⟩

theorem zeroChainPrev_def {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    zeroChainPrev x i = if _ : i.val = 0 then 1 else x ⟨i.val - 1, by omega⟩ := rfl

theorem zeroChainPrev_of_val_eq_zero {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) {i : Fin T}
    (hi : i.val = 0) : zeroChainPrev x i = 1 := by simp [zeroChainPrev_def, hi]

theorem zeroChainPrev_of_val_ne_zero {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) {i : Fin T}
    (hi : i.val ≠ 0) : zeroChainPrev x i = x ⟨i.val - 1, by omega⟩ := by
  simp [zeroChainPrev_def, hi]

/-- Deterministic nonconvex chain function `F_T : EuclideanSpace ℝ (Fin T) → ℝ`, factored onto
`Optimization.arjevaniHardChain`. -/
@[expose] def zeroChainFn (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  arjevaniHardChain T x

/-- Definitional identification `zeroChainFn T x = arjevaniHardChain T x`. -/
theorem zeroChainFn_eq_arjevaniHardChain (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainFn T x = arjevaniHardChain T x := rfl

theorem zeroChainFn_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainFn T x = ∑ i : Fin T, (zeroChainPsi (-zeroChainPrev x i) * zeroChainPhi (-x i) -
      zeroChainPsi (zeroChainPrev x i) * zeroChainPhi (x i)) := by
  cases T with
  | zero => simp [zeroChainFn]
  | succ n =>
    rw [zeroChainFn, arjevaniHardChain_def, dite_eq_left (Nat.succ_pos n), Fin.sum_univ_succ]
    congr 1
    rw [zeroChainPrev_of_val_eq_zero x (Fin.val_zero (n + 1)), zeroChainPsi_neg_one,
      zeroChainPsi_one, arjevaniPsi_one]
    simp [zeroChainPhi]

@[simp, grind =] theorem zeroChainFn_zero_dim (x : EuclideanSpace ℝ (Fin 0)) :
    zeroChainFn 0 x = 0 := arjevaniHardChain_zero_dim x

/-- Explicit decomposition of `zeroChainFn (n + 1)` into `-Ψ(1) Φ(x 0)` plus adjacent link terms. -/
theorem zeroChainFn_succ (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    zeroChainFn (n + 1) x = -zeroChainPsi 1 * zeroChainPhi (x 0) +
      ∑ k : Fin n, (zeroChainPsi (-x k.castSucc) * zeroChainPhi (-x k.succ) -
        zeroChainPsi (x k.castSucc) * zeroChainPhi (x k.succ)) := by
  rw [zeroChainFn, arjevaniHardChain_def, dite_eq_left (Nat.succ_pos n)]; rfl

/-- Explicit Euclidean gradient `∇ F_T(x)` of `Optimization.zeroChainFn`, factored onto
`Optimization.arjevaniHardChainGrad`. -/
@[expose] def zeroChainGrad (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  arjevaniHardChainGrad T x

/-- Definitional identification `zeroChainGrad T x = arjevaniHardChainGrad T x`. -/
theorem zeroChainGrad_eq_arjevaniHardChainGrad (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainGrad T x = arjevaniHardChainGrad T x := rfl

@[simp, grind =] theorem zeroChainGrad_apply (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    zeroChainGrad T x i = -(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
      zeroChainPhiDeriv (x i) - if h : i.val + 1 < T then
        zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
          zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0 := by
  rw [zeroChainGrad, arjevaniHardChainGrad_apply]
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left hi0, zeroChainPrev_of_val_eq_zero x hi0, zeroChainPsi_neg_one, zeroChainPsi_one]
    by_cases hn : i.val + 1 < T
    · simp [hn, zeroChainPsiDeriv, zeroChainPhi, zeroChainPhiDeriv]; ring
    · simp [hn, zeroChainPhiDeriv]
  · rw [ite_eq_right hi0, zeroChainPrev_of_val_ne_zero x hi0, arjevaniPhiDeriv_neg]
    by_cases hn : i.val + 1 < T <;>
      simp [hn, zeroChainPsi, zeroChainPsiDeriv, zeroChainPhi, zeroChainPhiDeriv] <;> ring

theorem zeroChainGrad_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainGrad T x = WithLp.toLp 2 fun i : Fin T ↦
      -(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
        zeroChainPhiDeriv (x i) - if h : i.val + 1 < T then
          zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
            zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0 := by
  ext i; exact zeroChainGrad_apply T x i

/-- Explicit `i`-th Hessian row `∇(∇_i F_T)(x)` of `Optimization.zeroChainFn`, expressed in the
orthonormal standard basis `EuclideanSpace.single`. -/
@[expose] def zeroChainHessRow (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    EuclideanSpace ℝ (Fin T) :=
  (if _ : i.val = 0 then 0
    else ((zeroChainPsiDeriv (-zeroChainPrev x i) - zeroChainPsiDeriv (zeroChainPrev x i)) *
        zeroChainPhiDeriv (x i)) • EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) (1 : ℝ)) +
    ((-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
        zeroChainPhiDeriv2 (x i) + if hn : i.val + 1 < T then
          zeroChainPsiDeriv2 (-x i) * zeroChainPhi (-x ⟨i.val + 1, hn⟩) -
            zeroChainPsiDeriv2 (x i) * zeroChainPhi (x ⟨i.val + 1, hn⟩) else 0) •
      EuclideanSpace.single i (1 : ℝ)) +
    (if hn : i.val + 1 < T then ((zeroChainPsiDeriv (-x i) - zeroChainPsiDeriv (x i)) *
      zeroChainPhiDeriv (x ⟨i.val + 1, hn⟩)) •
        EuclideanSpace.single (⟨i.val + 1, hn⟩ : Fin T) (1 : ℝ) else 0)

theorem zeroChainHessRow_def (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    zeroChainHessRow T x i =
      (if _ : i.val = 0 then 0
        else ((zeroChainPsiDeriv (-zeroChainPrev x i) - zeroChainPsiDeriv (zeroChainPrev x i)) *
            zeroChainPhiDeriv (x i)) •
          EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) (1 : ℝ)) +
        ((-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
            zeroChainPhiDeriv2 (x i) + if hn : i.val + 1 < T then
              zeroChainPsiDeriv2 (-x i) * zeroChainPhi (-x ⟨i.val + 1, hn⟩) -
                zeroChainPsiDeriv2 (x i) * zeroChainPhi (x ⟨i.val + 1, hn⟩) else 0) •
          EuclideanSpace.single i (1 : ℝ)) +
        (if hn : i.val + 1 < T then ((zeroChainPsiDeriv (-x i) - zeroChainPsiDeriv (x i)) *
          zeroChainPhiDeriv (x ⟨i.val + 1, hn⟩)) •
            EuclideanSpace.single (⟨i.val + 1, hn⟩ : Fin T) (1 : ℝ) else 0) := rfl

/-! #### Lower bound and optimality gap -/

/-- The deterministic chain function `zeroChainFn T` is bounded below on `ℝ^T`. -/
theorem bddBelow_range_zeroChainFn (T : ℕ) : BddBelow (range (zeroChainFn T)) :=
  bddBelow_range_arjevaniHardChain T

/-- Pointwise optimality-gap bound `zeroChainFn T 0 - zeroChainFn T x ≤ 12 * T`. -/
theorem zeroChainFn_zero_sub_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainFn T 0 - zeroChainFn T x ≤ zeroChainDelta0 * T :=
  arjevaniHardChain_zero_sub_le T x

/-- Initial optimality gap bound `zeroChainFn T 0 - sInf (range (zeroChainFn T)) ≤ 12 * T`. -/
theorem zeroChainFn_zero_sub_sInf_le (T : ℕ) :
    zeroChainFn T 0 - sInf (range (zeroChainFn T)) ≤ zeroChainDelta0 * T :=
  arjevaniHardChain_zero_sub_sInf_le T

/-! #### Fréchet derivatives of `zeroChainFn` and `zeroChainGrad` -/

private lemma hasFDerivAt_coord {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_fderiv (by ext v; simp [PiLp.inner_apply])

private lemma hasFDerivAt_comp_scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E → ℝ) {φ : ℝ → ℝ} {d : ℝ} {a' x : E}
    (hφ : HasDerivAt φ d (a x)) (ha : HasFDerivAt a (innerSL ℝ a') x) :
    HasFDerivAt (fun y ↦ φ (a y)) (innerSL ℝ (d • a')) x :=
  (hφ.comp_hasFDerivAt x ha).congr_fderiv (by ext v; simp)

private lemma hasFDerivAt_comp_neg_scalar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E → ℝ) {φ : ℝ → ℝ} {d : ℝ} {a' x : E}
    (hφ : HasDerivAt φ d (-a x)) (ha : HasFDerivAt a (innerSL ℝ a') x) :
    HasFDerivAt (fun y ↦ φ (-a y)) (innerSL ℝ ((-d) • a')) x :=
  hasFDerivAt_comp_scalar a
    (by simpa [Function.comp_def] using hφ.comp (a x) (hasDerivAt_neg (a x))) ha

private lemma hasFDerivAt_mul_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} {f' g' x : E}
    (hf : HasFDerivAt f (innerSL ℝ f') x) (hg : HasFDerivAt g (innerSL ℝ g') x) :
    HasFDerivAt (fun y ↦ f y * g y) (innerSL ℝ (g x • f' + f x • g')) x :=
  (hf.fun_mul hg).congr_fderiv (by ext v; simp; ring)

private def prevVec {T : ℕ} (i : Fin T) : EuclideanSpace ℝ (Fin T) :=
  if _ : i.val = 0 then 0 else EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) 1

private lemma hasFDerivAt_prev {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ zeroChainPrev y i)
      (innerSL ℝ (prevVec i)) x := by
  unfold zeroChainPrev prevVec; by_cases hi : i.val = 0
  · simp only [hi, ↓reduceDIte]; simpa using hasFDerivAt_const (1 : ℝ) x
  · simp only [hi, ↓reduceDIte]; exact hasFDerivAt_coord ⟨i.val - 1, by omega⟩ x

private lemma inner_single_one {T : ℕ} (i : Fin T) (v : EuclideanSpace ℝ (Fin T)) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by rw [real_inner_comm]; simp [PiLp.inner_apply]

private lemma inner_prevVec {T : ℕ} (i : Fin T) (v : EuclideanSpace ℝ (Fin T)) :
    ⟪prevVec i, v⟫ = if _ : i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩ := by
  unfold prevVec; split_ifs; exacts [inner_zero_left v, inner_single_one _ v]

/-- Global Fréchet derivative of `Optimization.zeroChainFn` with gradient `zeroChainGrad`. -/
theorem hasFDerivAt_zeroChainFn (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (zeroChainFn T) (innerSL ℝ (zeroChainGrad T x)) x :=
  hasFDerivAt_arjevaniHardChain T x

/-- Global Fréchet derivative of the `i`-th gradient coordinate `y ↦ zeroChainGrad T y i`. -/
theorem hasFDerivAt_zeroChainGrad_coord (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ zeroChainGrad T y i)
      (innerSL ℝ (zeroChainHessRow T x i)) x := by
  have ha := hasFDerivAt_prev i x; have hb := hasFDerivAt_coord i x
  have hpsi_sum : HasFDerivAt
      (fun y ↦ -(zeroChainPsi (-zeroChainPrev y i) + zeroChainPsi (zeroChainPrev y i)))
      (innerSL ℝ ((zeroChainPsiDeriv (-zeroChainPrev x i) -
        zeroChainPsiDeriv (zeroChainPrev x i)) • prevVec i)) x := by
    have h1 := hasFDerivAt_comp_neg_scalar (fun y ↦ zeroChainPrev y i)
      (hasDerivAt_zeroChainPsi (-zeroChainPrev x i)) ha
    have h2 := hasFDerivAt_comp_scalar (fun y ↦ zeroChainPrev y i)
      (hasDerivAt_zeroChainPsi (zeroChainPrev x i)) ha
    exact ((h1.fun_add h2).const_mul (-1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring) |>.congr_fderiv (by ext v; simp; ring)
  have hpart1 := hasFDerivAt_mul_innerSL hpsi_sum
    (hasFDerivAt_comp_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
      (hasDerivAt_zeroChainPhiDeriv (x i)) hb)
  have hpart2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin T) ↦ if h : i.val + 1 < T then
        zeroChainPsiDeriv (-y i) * zeroChainPhi (-y ⟨i.val + 1, h⟩) +
          zeroChainPsiDeriv (y i) * zeroChainPhi (y ⟨i.val + 1, h⟩) else 0)
      (innerSL ℝ (if h : i.val + 1 < T then
        (-(zeroChainPsiDeriv2 (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) -
            zeroChainPsiDeriv2 (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩))) •
          EuclideanSpace.single i (1 : ℝ) +
          (-(zeroChainPsiDeriv (-x i) - zeroChainPsiDeriv (x i)) *
            zeroChainPhiDeriv (x ⟨i.val + 1, h⟩)) •
            EuclideanSpace.single (⟨i.val + 1, h⟩ : Fin T) (1 : ℝ) else 0)) x := by
    by_cases hn : i.val + 1 < T
    · simp only [hn, ↓reduceDIte]; set k : Fin T := ⟨i.val + 1, hn⟩
      have hc := hasFDerivAt_coord k x
      have hm1 := hasFDerivAt_mul_innerSL
        (hasFDerivAt_comp_neg_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
          (hasDerivAt_zeroChainPsiDeriv (-x i)) hb)
        (hasFDerivAt_comp_neg_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y k)
          (hasDerivAt_zeroChainPhi (-x k)) hc)
      have hm2 := hasFDerivAt_mul_innerSL
        (hasFDerivAt_comp_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y i)
          (hasDerivAt_zeroChainPsiDeriv (x i)) hb)
        (hasFDerivAt_comp_scalar (fun y : EuclideanSpace ℝ (Fin T) ↦ y k)
          (hasDerivAt_zeroChainPhi (x k)) hc)
      exact (hm1.fun_add hm2).congr_fderiv (by ext v; simp [zeroChainPhiDeriv_neg]; ring)
    · simp only [hn, ↓reduceDIte]; simpa using hasFDerivAt_const (0 : ℝ) x
  have hcomb := hpart1.fun_sub hpart2
  rw [show (fun y : EuclideanSpace ℝ (Fin T) ↦
    -(zeroChainPsi (-zeroChainPrev y i) + zeroChainPsi (zeroChainPrev y i)) *
      zeroChainPhiDeriv (y i) - if h : i.val + 1 < T then
        zeroChainPsiDeriv (-y i) * zeroChainPhi (-y ⟨i.val + 1, h⟩) +
          zeroChainPsiDeriv (y i) * zeroChainPhi (y ⟨i.val + 1, h⟩) else 0) =
    fun y ↦ zeroChainGrad T y i from funext fun y ↦ (zeroChainGrad_apply T y i).symm] at hcomb
  refine hcomb.congr_fderiv ?_; ext v; rw [zeroChainHessRow_def]
  have hpv : ⟪if _ : i.val = 0 then (0 : EuclideanSpace ℝ (Fin T))
      else ((zeroChainPsiDeriv (-zeroChainPrev x i) - zeroChainPsiDeriv (zeroChainPrev x i)) *
          zeroChainPhiDeriv (x i)) •
        EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) (1 : ℝ), v⟫ =
      ((zeroChainPsiDeriv (-zeroChainPrev x i) - zeroChainPsiDeriv (zeroChainPrev x i)) *
        zeroChainPhiDeriv (x i)) * ⟪prevVec i, v⟫ := by
    rw [inner_prevVec]; split_ifs <;> simp [real_inner_smul_left, inner_single_one]
  by_cases hn : i.val + 1 < T <;>
    simp only [hn, ↓reduceDIte, sub_apply, innerSL_apply_apply, inner_add_left, hpv,
      real_inner_smul_left, inner_single_one, inner_zero_left, add_zero] <;> ring

/-- Global differentiability of `y ↦ zeroChainGrad T y i`. -/
theorem differentiable_zeroChainGrad_coord (T : ℕ) (i : Fin T) :
    Differentiable ℝ fun y : EuclideanSpace ℝ (Fin T) ↦ zeroChainGrad T y i :=
  fun x ↦ (hasFDerivAt_zeroChainGrad_coord T x i).differentiableAt

/-! #### Local and global Hessian bounds and smoothness -/

private lemma abs_offDiag_le (u v : ℝ) :
    |(zeroChainPsiDeriv (-u) - zeroChainPsiDeriv u) * zeroChainPhiDeriv v| ≤ Real.sqrt 54 := by
  have hsub : |zeroChainPsiDeriv (-u) - zeroChainPsiDeriv u| ≤ Real.sqrt (54 / Real.exp 1) := by
    by_cases hu : u ≤ 1 / 2
    · rw [zeroChainPsiDeriv_of_le_half hu, sub_zero, abs_of_nonneg (zeroChainPsiDeriv_nonneg _)]
      exact zeroChainPsiDeriv_le (-u)
    · rw [zeroChainPsiDeriv_of_le_half (by linarith), zero_sub, abs_neg,
        abs_of_nonneg (zeroChainPsiDeriv_nonneg _)]
      exact zeroChainPsiDeriv_le u
  rw [abs_mul, abs_of_pos (zeroChainPhiDeriv_pos v)]
  exact (mul_le_mul hsub (zeroChainPhiDeriv_le v) (zeroChainPhiDeriv_pos v).le
    (Real.sqrt_nonneg _)).trans_eq
    (by rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (Real.exp_pos 1).ne'])

private lemma abs_psiDeriv2_pair_le (u v : ℝ) :
    |zeroChainPsiDeriv2 (-u) * zeroChainPhi (-v) - zeroChainPsiDeriv2 u * zeroChainPhi v| ≤
      65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1) := by
  by_cases hu : u ≤ 1 / 2
  · rw [zeroChainPsiDeriv2_of_le_half hu, zero_mul, sub_zero, abs_mul,
      abs_of_pos (zeroChainPhi_pos (-v))]
    exact mul_le_mul (abs_zeroChainPsiDeriv2_le (-u)) (zeroChainPhi_lt (-v)).le
      (zeroChainPhi_pos _).le (by norm_num)
  · rw [zeroChainPsiDeriv2_of_le_half (by linarith), zero_mul, zero_sub, abs_neg, abs_mul,
      abs_of_pos (zeroChainPhi_pos v)]
    exact mul_le_mul (abs_zeroChainPsiDeriv2_le u) (zeroChainPhi_lt v).le
      (zeroChainPhi_pos _).le (by norm_num)

private lemma norm_single_one {T : ℕ} (i : Fin T) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]

/-- When `|x i| ≤ 1 / 2`, the Euclidean norm of `zeroChainHessRow T x i` is at most `79 / 10`. -/
theorem norm_zeroChainHessRow_le_of_abs_le_half {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hxi : |x i| ≤ 1 / 2) : ‖zeroChainHessRow T x i‖ ≤ 79 / 10 := by
  have hd1_p := zeroChainPsiDeriv_of_le_half (abs_le.1 hxi).2
  have hd1_n := zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hxi).1] : -x i ≤ 1 / 2)
  have hd2_p := zeroChainPsiDeriv2_of_le_half (abs_le.1 hxi).2
  have hd2_n := zeroChainPsiDeriv2_of_le_half (by linarith [(abs_le.1 hxi).1] : -x i ≤ 1 / 2)
  have hcDiag_sq : (-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
      zeroChainPhiDeriv2 (x i)) ^ 2 ≤ Real.exp 1 ^ 2 := by
    have habs : |-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
        zeroChainPhiDeriv2 (x i)| ≤ Real.exp 1 := by
      rw [abs_mul, abs_neg,
        abs_of_nonneg (add_nonneg (zeroChainPsi_nonneg _) (zeroChainPsi_nonneg _))]
      exact (mul_le_mul (zeroChainPsi_neg_add_lt_exp_one _).le (abs_zeroChainPhiDeriv2_le _)
        (abs_nonneg _) (Real.exp_pos 1).le).trans_eq (mul_one _)
    have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
  have hcPrev_sq : (((zeroChainPsiDeriv (-zeroChainPrev x i) -
      zeroChainPsiDeriv (zeroChainPrev x i)) * zeroChainPhiDeriv (x i))) ^ 2 ≤ 54 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_offDiag_le (zeroChainPrev x i) (x i)) 2
    rwa [sq_abs, Real.sq_sqrt (by norm_num)] at this
  have hsq_bound : ‖zeroChainHessRow T x i‖ ^ 2 ≤ 54 + Real.exp 1 ^ 2 := by
    rw [zeroChainHessRow_def]
    have ht2 : (if hn : i.val + 1 < T then
        zeroChainPsiDeriv2 (-x i) * zeroChainPhi (-x ⟨i.val + 1, hn⟩) -
          zeroChainPsiDeriv2 (x i) * zeroChainPhi (x ⟨i.val + 1, hn⟩) else 0) = 0 := by
      split_ifs <;> simp [hd2_p, hd2_n]
    have ht3 : (if hn : i.val + 1 < T then
        ((zeroChainPsiDeriv (-x i) - zeroChainPsiDeriv (x i)) *
            zeroChainPhiDeriv (x ⟨i.val + 1, hn⟩)) •
          EuclideanSpace.single (⟨i.val + 1, hn⟩ : Fin T) (1 : ℝ) else 0) = 0 := by
      split_ifs <;> simp [hd1_p, hd1_n]
    rw [ht2, add_zero, ht3, add_zero]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte, zero_add, norm_smul, Real.norm_eq_abs, norm_single_one,
        mul_one, sq_abs]
      linarith
    · simp only [hi0, ↓reduceDIte]
      set j0 : Fin T := ⟨i.val - 1, by omega⟩
      have hne : j0 ≠ i := by intro h; have := congr_arg Fin.val h; dsimp [j0] at this; omega
      have horth : ⟪((zeroChainPsiDeriv (-zeroChainPrev x i) -
          zeroChainPsiDeriv (zeroChainPrev x i)) * zeroChainPhiDeriv (x i)) •
            EuclideanSpace.single j0 (1 : ℝ),
          (-(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
            zeroChainPhiDeriv2 (x i)) • EuclideanSpace.single i (1 : ℝ)⟫ = 0 := by
        simp [real_inner_smul_left, real_inner_smul_right, inner_single_one,
          EuclideanSpace.single, hne]
      rw [norm_add_sq_real, horth]
      simp only [norm_smul, Real.norm_eq_abs, norm_single_one, mul_one, mul_zero, add_zero, sq_abs]
      linarith
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
  nlinarith [norm_nonneg (zeroChainHessRow T x i)]

/-- When `|x i| ≤ 1 / 2`, the Fréchet derivative of `y ↦ zeroChainGrad T y i` at `x` has operator
norm at most `79 / 10`. -/
theorem norm_fderiv_zeroChainGrad_coord_le_of_abs_le_half {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    {i : Fin T} (hxi : |x i| ≤ 1 / 2) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin T) ↦ zeroChainGrad T y i) x‖ ≤ 79 / 10 := by
  rw [(hasFDerivAt_zeroChainGrad_coord T x i).fderiv]
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans
    (norm_zeroChainHessRow_le_of_abs_le_half hxi)
  simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm _ v

private lemma diag_plus_two_off_le :
    2 * Real.sqrt 54 + (Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) ≤
      zeroChainEll1 := by
  rw [zeroChainEll1_def]
  have h2sqrt54 : 2 * Real.sqrt 54 < 147 / 10 := by
    have hsq : (2 * Real.sqrt 54) ^ 2 < (147 / 10 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 54]
  have he : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have h65 : 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1) < 13458 / 100 := by
    have hsq : (65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) ^ 2 < (13458 / 100 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [Real.pi_pos, Real.exp_pos 1]
    nlinarith [Real.sqrt_nonneg (2 * Real.pi * Real.exp 1)]
  linarith

private lemma abs_zeroChainGrad_sub_le_tri {T : ℕ} (x y : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |zeroChainGrad T x i - zeroChainGrad T y i| ≤
      Real.sqrt 54 * (if _ : i.val = 0 then 0 else |x ⟨i.val - 1, by omega⟩ -
          y ⟨i.val - 1, by omega⟩|) +
        (Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) * |x i - y i| +
        Real.sqrt 54 * (if hn : i.val + 1 < T then
          |x ⟨i.val + 1, hn⟩ - y ⟨i.val + 1, hn⟩| else 0) := by
  let φ : ℝ → ℝ := fun s ↦ zeroChainGrad T (y + s • (x - y)) i
  set C := Real.sqrt 54 * (if _ : i.val = 0 then 0 else |x ⟨i.val - 1, by omega⟩ -
        y ⟨i.val - 1, by omega⟩|) +
      (Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) * |x i - y i| +
      Real.sqrt 54 * (if hn : i.val + 1 < T then |x ⟨i.val + 1, hn⟩ - y ⟨i.val + 1, hn⟩| else 0)
  have hderiv : ∀ s : ℝ, HasDerivAt φ ⟪zeroChainHessRow T (y + s • (x - y)) i, x - y⟫ s :=
    fun s ↦ by
      have hseg : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) s := by
        simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
      simpa [φ, Function.comp_def] using
        (hasFDerivAt_zeroChainGrad_coord T (y + s • (x - y)) i).comp_hasDerivAt s hseg
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖⟪zeroChainHessRow T (y + s • (x - y)) i, x - y⟫‖ ≤ C := by
    intro s _; set z := y + s • (x - y)
    rw [Real.norm_eq_abs, zeroChainHessRow_def, inner_add_left, inner_add_left]
    have hp1 : |⟪if _ : i.val = 0 then (0 : EuclideanSpace ℝ (Fin T))
        else ((zeroChainPsiDeriv (-zeroChainPrev z i) - zeroChainPsiDeriv (zeroChainPrev z i)) *
            zeroChainPhiDeriv (z i)) •
          EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin T) (1 : ℝ), x - y⟫| ≤
        Real.sqrt 54 * (if _ : i.val = 0 then 0 else
          |x ⟨i.val - 1, by omega⟩ - y ⟨i.val - 1, by omega⟩|) := by
      split_ifs with hi0
      · simp
      · rw [real_inner_smul_left, inner_single_one, PiLp.sub_apply, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_offDiag_le _ _) (abs_nonneg _)
    have hp2 : |⟪(-(zeroChainPsi (-zeroChainPrev z i) + zeroChainPsi (zeroChainPrev z i)) *
          zeroChainPhiDeriv2 (z i) + if hn : i.val + 1 < T then
            zeroChainPsiDeriv2 (-z i) * zeroChainPhi (-z ⟨i.val + 1, hn⟩) -
              zeroChainPsiDeriv2 (z i) * zeroChainPhi (z ⟨i.val + 1, hn⟩) else 0) •
        EuclideanSpace.single i (1 : ℝ), x - y⟫| ≤
        (Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) * |x i - y i| := by
      rw [real_inner_smul_left, inner_single_one, PiLp.sub_apply, abs_mul]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      · rw [abs_mul, abs_neg,
          abs_of_nonneg (add_nonneg (zeroChainPsi_nonneg _) (zeroChainPsi_nonneg _))]
        exact (mul_le_mul (zeroChainPsi_neg_add_lt_exp_one _).le (abs_zeroChainPhiDeriv2_le _)
          (abs_nonneg _) (Real.exp_pos 1).le).trans_eq (mul_one _)
      · split_ifs with hn
        · exact abs_psiDeriv2_pair_le (z i) (z ⟨i.val + 1, hn⟩)
        · rw [abs_zero]; positivity
    have hp3 : |⟪if hn : i.val + 1 < T then
        ((zeroChainPsiDeriv (-z i) - zeroChainPsiDeriv (z i)) *
            zeroChainPhiDeriv (z ⟨i.val + 1, hn⟩)) •
          EuclideanSpace.single (⟨i.val + 1, hn⟩ : Fin T) (1 : ℝ) else 0, x - y⟫| ≤
        Real.sqrt 54 * (if hn : i.val + 1 < T then
          |x ⟨i.val + 1, hn⟩ - y ⟨i.val + 1, hn⟩| else 0) := by
      split_ifs with hn
      · rw [real_inner_smul_left, inner_single_one, PiLp.sub_apply, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_offDiag_le _ _) (abs_nonneg _)
      · simp
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    exact add_le_add (add_le_add hp1 hp2) hp3
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have h1 : φ 1 = zeroChainGrad T x i := by
    change zeroChainGrad T (y + (1 : ℝ) • (x - y)) i = _; rw [one_smul, add_sub_cancel]
  have h0 : φ 0 = zeroChainGrad T y i := by
    change zeroChainGrad T (y + (0 : ℝ) • (x - y)) i = _; rw [zero_smul, add_zero]
  rw [h1, h0] at hmvt; simpa [Real.norm_eq_abs] using hmvt

private lemma sum_shift_prev_le {T : ℕ} {f : Fin T → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin T, (if _ : i.val = 0 then 0 else f ⟨i.val - 1, by omega⟩) ≤ ∑ i : Fin T, f i := by
  cases T with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have heq : (∑ k : Fin n, if _ : (k.succ).val = 0 then 0
        else f ⟨(k.succ).val - 1, by omega⟩) = ∑ k : Fin n, f k.castSucc :=
      Finset.sum_congr rfl fun k _ ↦ by simp [Fin.val_succ]; rfl
    rw [heq]; simp [hf (Fin.last n)]

private lemma sum_shift_next_le {T : ℕ} {f : Fin T → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin T, (if hn : i.val + 1 < T then f ⟨i.val + 1, hn⟩ else 0) ≤ ∑ i : Fin T, f i := by
  cases T with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have heq : (∑ k : Fin n, if hn : (k.castSucc).val + 1 < n + 1 then
        f ⟨(k.castSucc).val + 1, hn⟩ else 0) = ∑ k : Fin n, f k.succ :=
      Finset.sum_congr rfl fun k _ ↦ by simp [Fin.val_castSucc]; rfl
    rw [heq]; simp [hf 0]

/-- Global $\ell_1$-Lipschitz continuity of `zeroChainGrad T` with constant `zeroChainEll1`. -/
theorem l1_lipschitz_zeroChainGrad (T : ℕ) (x y : EuclideanSpace ℝ (Fin T)) :
    ∑ i : Fin T, |zeroChainGrad T x i - zeroChainGrad T y i| ≤
      zeroChainEll1 * ∑ i : Fin T, |x i - y i| := by
  set M := Real.exp 1 + 65 / 2 * Real.sqrt (2 * Real.pi * Real.exp 1)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ abs_zeroChainGrad_sub_le_tri x y i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hp := mul_le_mul_of_nonneg_left
    (sum_shift_prev_le (f := fun j ↦ |x j - y j|) fun _ ↦ abs_nonneg _) (Real.sqrt_nonneg 54)
  have hn := mul_le_mul_of_nonneg_left
    (sum_shift_next_le (f := fun j ↦ |x j - y j|) fun _ ↦ abs_nonneg _) (Real.sqrt_nonneg 54)
  have hS : 0 ≤ ∑ j : Fin T, |x j - y j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [diag_plus_two_off_le]

/-- Coordinate-free `L`-smoothness (`TauCeti.HasLipschitzGrad`) of `zeroChainFn T` with gradient
`zeroChainGrad T` and smoothness constant `zeroChainEll1 = 152`. -/
theorem hasLipschitzGrad_zeroChainFn (T : ℕ) :
    TauCeti.HasLipschitzGrad zeroChainEll1 (zeroChainFn T) (zeroChainGrad T) :=
  hasLipschitzGrad_arjevaniHardChain T

/-! #### Uniform and local gradient magnitude bounds -/

/-- Local coordinate gradient bound: when `|x i| ≤ 1 / 2`,
`|zeroChainGrad T x i| ≤ exp (3 / 2)`. -/
theorem abs_zeroChainGrad_le_of_abs_le_half {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hxi : |x i| ≤ 1 / 2) : |zeroChainGrad T x i| ≤ Real.exp (3 / 2) := by
  rw [zeroChainGrad_apply]
  have hp := zeroChainPsiDeriv_of_le_half (abs_le.1 hxi).2
  have hn := zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hxi).1] : -x i ≤ 1 / 2)
  have htail0 : (if h : i.val + 1 < T then
      zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
        zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0) = 0 := by
    split_ifs <;> simp [hp, hn]
  rw [htail0, sub_zero, abs_mul, abs_neg,
    abs_of_nonneg (add_nonneg (zeroChainPsi_nonneg _) (zeroChainPsi_nonneg _)),
    abs_of_pos (zeroChainPhiDeriv_pos (x i))]
  exact (mul_le_mul (zeroChainPsi_neg_add_lt_exp_one _).le (zeroChainPhiDeriv_le (x i))
    (zeroChainPhiDeriv_pos _).le (Real.exp_pos 1).le).trans_eq
    (by rw [sqrt_exp_one_eq, ← Real.exp_add]; norm_num)

/-- Uniform $\ell_\infty$ gradient bound `|zeroChainGrad T x i| ≤ 23`. -/
theorem abs_zeroChainGrad_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |zeroChainGrad T x i| ≤ zeroChainGammaInf :=
  norm_arjevaniHardChainGrad_apply_le T x i

/-! #### Zero-chain progress bounds and large-gradient lower bounds -/

/-- Every gradient coordinate strictly beyond `zeroChainProg (1 / 2) x + 1` vanishes. -/
theorem zeroChainGrad_eq_zero_of_coordProg_half_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    {i : Fin T} (hi : zeroChainProg (1 / 2) x + 1 ≤ i.val) : zeroChainGrad T x i = 0 := by
  rw [zeroChainGrad_apply, zeroChainPrev_of_val_ne_zero x (by omega)]
  have hprev : |x ⟨i.val - 1, by omega⟩| ≤ 1 / 2 :=
    abs_le_of_zeroChainProg_le (show zeroChainProg (1 / 2) x ≤
      (⟨i.val - 1, by omega⟩ : Fin T).val by
      dsimp; omega)
  have hcur : |x i| ≤ 1 / 2 := abs_le_of_zeroChainProg_le (by omega)
  rw [zeroChainPsi_of_le_half (abs_le.1 hprev).2,
    zeroChainPsi_of_le_half (by linarith [(abs_le.1 hprev).1]),
    zeroChainPsiDeriv_of_le_half (abs_le.1 hcur).2,
    zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hcur).1])]
  split_ifs <;> ring

/-- Every Hessian row strictly beyond `zeroChainProg (1 / 2) x + 1` vanishes identically. -/
theorem zeroChainHessRow_eq_zero_of_coordProg_half_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    {i : Fin T} (hi : zeroChainProg (1 / 2) x + 1 ≤ i.val) : zeroChainHessRow T x i = 0 := by
  have hi0 : i.val ≠ 0 := by omega
  rw [zeroChainHessRow_def, zeroChainPrev_of_val_ne_zero x hi0]
  have hprev : |x ⟨i.val - 1, by omega⟩| ≤ 1 / 2 :=
    abs_le_of_zeroChainProg_le (show zeroChainProg (1 / 2) x ≤
      (⟨i.val - 1, by omega⟩ : Fin T).val by
      dsimp; omega)
  have hcur : |x i| ≤ 1 / 2 := abs_le_of_zeroChainProg_le (by omega)
  rw [zeroChainPsi_of_le_half (abs_le.1 hprev).2,
    zeroChainPsi_of_le_half (by linarith [(abs_le.1 hprev).1]),
    zeroChainPsiDeriv_of_le_half (abs_le.1 hprev).2,
    zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hprev).1]),
    zeroChainPsiDeriv_of_le_half (abs_le.1 hcur).2,
    zeroChainPsiDeriv_of_le_half (by linarith [(abs_le.1 hcur).1]),
    zeroChainPsiDeriv2_of_le_half (abs_le.1 hcur).2,
    zeroChainPsiDeriv2_of_le_half (by linarith [(abs_le.1 hcur).1])]
  by_cases hn : i.val + 1 < T <;> simp [hi0, hn]

/-- Strong zero-chain bound `zeroChainProg 0 (zeroChainGrad T x) ≤ zeroChainProg (1 / 2) x + 1`. -/
theorem coordProg_zeroChainGrad_le (T : ℕ) (x : EuclideanSpace ℝ (Fin T)) :
    zeroChainProg 0 (zeroChainGrad T x) ≤ zeroChainProg (1 / 2) x + 1 :=
  progressIndex_arjevaniHardChainGrad_le T x

/-- The deterministic chain gradient `zeroChainGrad T` is a first-order zero-chain. -/
theorem isFirstOrderZeroChain_zeroChainGrad (T : ℕ) :
    IsFirstOrderZeroChain (zeroChainGrad T) := fun x ↦
  (coordProg_zeroChainGrad_le T x).trans
    (Nat.add_le_add_right (zeroChainProg_antitone x (by norm_num : (0 : ℝ) ≤ 1 / 2)) 1)

private lemma abs_zeroChainGrad_eq {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |zeroChainGrad T x i| =
      (zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
        zeroChainPhiDeriv (x i) + if h : i.val + 1 < T then
          zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
            zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0 := by
  rw [zeroChainGrad_apply]
  set A := (zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
    zeroChainPhiDeriv (x i)
  set B := if h : i.val + 1 < T then
      zeroChainPsiDeriv (-x i) * zeroChainPhi (-x ⟨i.val + 1, h⟩) +
        zeroChainPsiDeriv (x i) * zeroChainPhi (x ⟨i.val + 1, h⟩) else 0
  have hA : 0 ≤ A := mul_nonneg (add_nonneg (zeroChainPsi_nonneg _) (zeroChainPsi_nonneg _))
    (zeroChainPhiDeriv_pos _).le
  have hB : 0 ≤ B := by
    dsimp [B]; split_ifs
    · exact add_nonneg (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
        (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
    · exact le_rfl
  rw [show -(zeroChainPsi (-zeroChainPrev x i) + zeroChainPsi (zeroChainPrev x i)) *
    zeroChainPhiDeriv (x i) - B = -(A + B) by dsimp [A]; ring,
    abs_neg, abs_of_nonneg (add_nonneg hA hB)]

private lemma abs_coord_le_norm {T : ℕ} (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (v i), norm_nonneg v]

private lemma one_lt_psi_sum_of_one_lt_abs {u : ℝ} (hu : 1 < |u|) :
    1 < zeroChainPsi (-u) + zeroChainPsi u := by
  rcases lt_abs.1 hu with hgt | hlt
  · linarith [zeroChainPsi_nonneg (-u), one_lt_zeroChainPsi_of_one_lt hgt]
  · linarith [zeroChainPsi_nonneg u, one_lt_zeroChainPsi_of_one_lt (show 1 < -u by linarith)]

/-- When `zeroChainProg 1 x < T`, the gradient coordinate at `zeroChainProg 1 x` has magnitude
`≥ 1`. -/
theorem one_le_abs_zeroChainGrad_of_coordProg_one_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    (h : zeroChainProg 1 x < T) : 1 ≤ |zeroChainGrad T x ⟨zeroChainProg 1 x, h⟩| := by
  set j : Fin T := ⟨zeroChainProg 1 x, h⟩; rw [abs_zeroChainGrad_eq]
  have hphi : 1 ≤ zeroChainPhiDeriv (x j) :=
    one_le_zeroChainPhiDeriv_of_abs_le (abs_le_of_zeroChainProg_le (le_refl (zeroChainProg 1 x)))
  have hpsi : 1 ≤ zeroChainPsi (-zeroChainPrev x j) + zeroChainPsi (zeroChainPrev x j) := by
    by_cases hj0 : j.val = 0
    · simp [zeroChainPrev_of_val_eq_zero x hj0]
    · rw [zeroChainPrev_of_val_ne_zero x hj0]
      exact (one_lt_psi_sum_of_one_lt_abs (lt_abs_zeroChainProg_sub_one (Nat.pos_of_ne_zero
          hj0))).le
  have htail : 0 ≤ (if hn : j.val + 1 < T then
      zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.val + 1, hn⟩) +
        zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.val + 1, hn⟩) else 0) := by
    split_ifs
    · exact add_nonneg (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
        (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
    · exact le_rfl
  nlinarith

/-- When `zeroChainProg 1 x < T`, the Euclidean gradient norm satisfies
`1 ≤ ‖zeroChainGrad T x‖`. -/
theorem one_le_norm_zeroChainGrad_of_coordProg_one_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    (h : zeroChainProg 1 x < T) : 1 ≤ ‖zeroChainGrad T x‖ :=
  one_le_norm_arjevaniHardChainGrad T x h

/-- For any threshold `α < 1`, if `zeroChainProg α x < T`, then `zeroChainProg 1 x < T` and the
gradient coordinate at `zeroChainProg 1 x` has magnitude strictly greater than `1`. -/
theorem one_lt_abs_zeroChainGrad_of_coordProg_lt {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (hα : α < 1) (h : zeroChainProg α x < T) :
    1 < |zeroChainGrad T x ⟨zeroChainProg 1 x, (zeroChainProg_antitone x hα.le).trans_lt h⟩| := by
  have hj_lt : zeroChainProg 1 x < T := (zeroChainProg_antitone x hα.le).trans_lt h
  set j : Fin T := ⟨zeroChainProg 1 x, hj_lt⟩; rw [abs_zeroChainGrad_eq]
  set B := if hn : j.val + 1 < T then
      zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.val + 1, hn⟩) +
        zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.val + 1, hn⟩) else 0
  have hB : 0 ≤ B := by
    dsimp [B]; split_ifs
    · exact add_nonneg (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
        (mul_nonneg (zeroChainPsiDeriv_nonneg _) (zeroChainPhi_pos _).le)
    · exact le_rfl
  have hxj : |x j| ≤ 1 := abs_le_of_zeroChainProg_le (le_refl (zeroChainProg 1 x))
  have hphi : 1 ≤ zeroChainPhiDeriv (x j) := one_le_zeroChainPhiDeriv_of_abs_le hxj
  by_cases hj0 : j.val = 0
  · rw [zeroChainPrev_of_val_eq_zero x hj0, zeroChainPsi_neg_one, zeroChainPsi_one, zero_add,
      one_mul]
    rcases hxj.lt_or_eq with hxj_lt | hxj_eq
    · linarith [one_lt_zeroChainPhiDeriv_of_abs_lt hxj_lt]
    · have hprog_pos : 0 < zeroChainProg α x := by
        have hlt := lt_zeroChainProg_of_lt_abs (α := α) (x := x) (i := j) (by linarith)
        rwa [hj0] at hlt
      have hn : j.val + 1 < T := by omega
      have hB_pos : 0 < B := by
        rw [show B = zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.val + 1, hn⟩) +
          zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.val + 1, hn⟩) by simp [B, hn]]
        have hd1 : zeroChainPsiDeriv 1 = 4 := by
          rw [zeroChainPsiDeriv_of_half_lt (by norm_num)]; norm_num
        rcases eq_or_eq_neg_of_abs_eq hxj_eq with hx1 | hx1 <;> [rw [hx1, hd1];
          rw [hx1, neg_neg, hd1]] <;>
          linarith [zeroChainPhi_pos (x ⟨j.val + 1, hn⟩), zeroChainPhi_pos (-x ⟨j.val + 1, hn⟩),
            mul_nonneg (zeroChainPsiDeriv_nonneg (-1)) (zeroChainPhi_pos (-x ⟨j.val + 1, hn⟩)).le,
            mul_nonneg (zeroChainPsiDeriv_nonneg (-1)) (zeroChainPhi_pos (x ⟨j.val + 1, hn⟩)).le]
      linarith
  · rw [zeroChainPrev_of_val_ne_zero x hj0]
    have hpsi_gt :=
      one_lt_psi_sum_of_one_lt_abs (lt_abs_zeroChainProg_sub_one (Nat.pos_of_ne_zero hj0))
    nlinarith

/-- For any threshold `α < 1`, if `zeroChainProg α x < T`, then `1 < ‖zeroChainGrad T x‖`
strictly. -/
theorem one_lt_norm_zeroChainGrad_of_coordProg_lt {T : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin T)}
    (hα : α < 1) (h : zeroChainProg α x < T) : 1 < ‖zeroChainGrad T x‖ :=
  (one_lt_abs_zeroChainGrad_of_coordProg_lt hα h).trans_le
    (abs_coord_le_norm (zeroChainGrad T x)
      ⟨zeroChainProg 1 x, (zeroChainProg_antitone x hα.le).trans_lt h⟩)

/-- Whenever `zeroChainProg 0 x < T`, `1 < ‖zeroChainGrad T x‖` strictly. -/
theorem one_lt_norm_zeroChainGrad_of_coordProg_zero_lt {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    (h : zeroChainProg 0 x < T) : 1 < ‖zeroChainGrad T x‖ :=
  one_lt_norm_zeroChainGrad_of_coordProg_lt (by norm_num : (0 : ℝ) < 1) h

/-! #### Boundary sharpness witnesses -/

/-- Sharpness at `α = 1`: for `T = 1` and `x = (1)`, `zeroChainProg 1 x = 0 < 1`, while
`zeroChainGrad 1 x 0 = -1` and `‖zeroChainGrad 1 x‖ = 1`. -/
theorem zeroChainGrad_fin1_one_eq :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    zeroChainProg 1 x = 0 ∧ zeroChainGrad 1 x 0 = -1 ∧ ‖zeroChainGrad 1 x‖ = 1 := by
  intro x
  have hprog : zeroChainProg 1 x = 0 := zeroChainProg_eq_zero_of_forall_abs_le fun _ ↦ by simp [x]
  have hgrad : zeroChainGrad 1 x 0 = -1 := by simp [zeroChainGrad_apply, zeroChainPrev_def, x]
  have hsq : ‖zeroChainGrad 1 x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, hgrad]; norm_num
  exact ⟨hprog, hgrad, by nlinarith [norm_nonneg (zeroChainGrad 1 x)]⟩

/-- Sharpness of active coordinate `zeroChainProg 1 x`: for `T = 3` and `x = (1 / 10, 1 / 10, 0)`,
`zeroChainProg 1 x = 0 < 3` and `zeroChainProg 0 x = 2 < 3`, yet `zeroChainGrad 3 x 2 = 0`. -/
theorem zeroChainGrad_fin3_counterexample :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 10, 1 / 10, 0]
    zeroChainProg 1 x = 0 ∧ zeroChainProg 0 x = 2 ∧ zeroChainGrad 3 x 2 = 0 ∧
      1 < |zeroChainGrad 3 x 0| := by
  intro x
  have hprog1 : zeroChainProg 1 x = 0 :=
    zeroChainProg_eq_zero_of_forall_abs_le fun i ↦ by fin_cases i <;> simp [x] <;> norm_num
  have hprog_half : zeroChainProg (1 / 2) x = 0 :=
    zeroChainProg_eq_zero_of_forall_abs_le fun i ↦ by fin_cases i <;> simp [x] <;> norm_num
  have hprog0 : zeroChainProg 0 x = 2 := by
    apply le_antisymm
    · rw [zeroChainProg, progressIndex_le_iff]; intro i hi
      fin_cases i <;> [exact absurd hi (by decide); exact absurd hi (by decide); simp [x]]
    · exact lt_zeroChainProg_of_lt_abs (i := (1 : Fin 3)) (by simp [x])
  exact ⟨hprog1, hprog0, zeroChainGrad_eq_zero_of_coordProg_half_lt (by rw [hprog_half]; decide),
    by simpa [hprog1] using (one_lt_abs_zeroChainGrad_of_coordProg_lt (x := x)
      (by norm_num : (0 : ℝ) < 1) (by rw [hprog0]; decide))⟩

end ChainFunction

end Optimization

end
