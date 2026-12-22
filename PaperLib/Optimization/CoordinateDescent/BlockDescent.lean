/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.CoordinateDescent.BlockDecomp
public import PaperLib.Optimization.CoordinateDescent.GradientDominance
public import PaperLib.Optimization.CoordinateDescent.ProductSampling

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Randomized Block Coordinate Descent (`O(1/k)` Convex and PL Linear Rates)

This module develops coordinate-free randomized block coordinate descent (RBCD) on real Hilbert
spaces equipped with an orthogonal block family `U i : B i →L[ℝ] E` and blockwise Lipschitz
gradient constants `L : Fin M → ℝ`:

1. **Importance block sampling (`Optimization.alphaBlockPMF`)**: `p_i = L_i^α / ∑_j L_j^α`
   interpolating between uniform (`α = 0`) and Lipschitz-proportional (`α = 1`) sampling, together
   with `Optimization.meanBlockLip` (`L̄_α = M⁻¹ ∑_j L_j^α`) and `Optimization.maxBlockLip`.
2. **RBCD iteration and deterministic block decrease**: `Optimization.rbcdStep`,
   `Optimization.rbcdIter`, `Optimization.rbcdIterFin`, one-step block decrease
   `f (rbcdStep U L g i y) ≤ f y - (2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2`, monotonicity of
   function values, and Nesterov's convex smoothness bound
   `f y - f yStar ≤ (1 / 2) * (∑ j, L_j^α) * blockWeightedNormSq U (fun i ↦ L_i^(1 - α)) ...`.
3. **Nesterov `O(1/k)` sublinear convergence** (`Optimization.rbcd_sub_expectation_le`):
   under convexity and level-set radius bound `R`,
   `𝔼[f (rbcdIter ... ω k) - fStar] ≤ (2 * M * meanBlockLip L α / (k + 4)) * R ^ 2`.
4. **Polyak–Łojasiewicz linear convergence** (`Optimization.rbcd_pl_expectation_le` and
   `Optimization.rbcd_pl_expectation_le_one`): for `α ∈ [0, 1]`,
   `𝔼[f (rbcdIter ... ω k) - fStar] ≤ (1 - μ / (M * meanBlockLip L α * maxBlockLip L ^ (1 - α))) ^ k
     * (f y₀ - fStar)`, collapsing at `α = 1` to `(1 - μ / (M * meanBlockLip L 1)) ^ k`.
5. **Witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` exact sublinear/linear witness and an
   explicit `Fin 3` unequal-block counterexample showing `meanBlockLip L 1` cannot replace
   `maxBlockLip L` when `α < 1`.

## References

* Lionel Tondji, Ion Necoara, Dirk A. Lorenz, *Acceleration and restart for the randomized
  Bregman-Kaczmarz method*, arXiv:2310.17338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Optimization

section BlockSamplingWeights

/-- `α`-importance sampling distribution on `Fin M` with weights `L_i^α / ∑_j L_j^α` for
strictly positive block Lipschitz constants `L : Fin M → ℝ`. -/
noncomputable def alphaBlockPMF {M : ℕ} [NeZero M] (L : Fin M → ℝ) (hL : ∀ i, 0 < L i)
    (α : ℝ) : PMF (Fin M) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal ((L i) ^ α / ∑ j : Fin M, (L j) ^ α)) (by
    have hpos : ∀ j : Fin M, 0 < (L j) ^ α := fun j ↦ Real.rpow_pos_of_pos (hL j) α
    have hsum_pos : 0 < ∑ j : Fin M, (L j) ^ α :=
      Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty
    have hnn : ∀ i : Fin M, 0 ≤ (L i) ^ α / ∑ j : Fin M, (L j) ^ α := fun i ↦
      div_nonneg (hpos i).le hsum_pos.le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn i), ← Finset.sum_div,
      div_self hsum_pos.ne', ENNReal.ofReal_one])

/-- Defining formula for `Optimization.alphaBlockPMF`. -/
theorem alphaBlockPMF_def {M : ℕ} [NeZero M] (L : Fin M → ℝ) (hL : ∀ i, 0 < L i) (α : ℝ) :
    alphaBlockPMF L hL α =
      PMF.ofFintype (fun i ↦ ENNReal.ofReal ((L i) ^ α / ∑ j : Fin M, (L j) ^ α)) (by
        have hpos : ∀ j : Fin M, 0 < (L j) ^ α := fun j ↦ Real.rpow_pos_of_pos (hL j) α
        have hsum_pos : 0 < ∑ j : Fin M, (L j) ^ α :=
          Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty
        have hnn : ∀ i : Fin M, 0 ≤ (L i) ^ α / ∑ j : Fin M, (L j) ^ α := fun i ↦
          div_nonneg (hpos i).le hsum_pos.le
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn i), ← Finset.sum_div,
          div_self hsum_pos.ne', ENNReal.ofReal_one]) :=
  rfl

/-- Evaluation formula for `Optimization.alphaBlockPMF`. -/
@[simp, grind =]
theorem alphaBlockPMF_apply {M : ℕ} [NeZero M] (L : Fin M → ℝ) (hL : ∀ i, 0 < L i) (α : ℝ)
    (i : Fin M) :
    alphaBlockPMF L hL α i = ENNReal.ofReal ((L i) ^ α / ∑ j : Fin M, (L j) ^ α) :=
  rfl

/-- Real-valued probability formula for `Optimization.alphaBlockPMF`. -/
theorem alphaBlockPMF_toReal {M : ℕ} [NeZero M] (L : Fin M → ℝ) (hL : ∀ i, 0 < L i) (α : ℝ)
    (i : Fin M) :
    (alphaBlockPMF L hL α i).toReal = (L i) ^ α / ∑ j : Fin M, (L j) ^ α := by
  have hpos : ∀ j : Fin M, 0 < (L j) ^ α := fun j ↦ Real.rpow_pos_of_pos (hL j) α
  have hsum_pos : 0 < ∑ j : Fin M, (L j) ^ α :=
    Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty
  rw [alphaBlockPMF_apply, ENNReal.toReal_ofReal (div_nonneg (hpos i).le hsum_pos.le)]

/-- At `α = 0`, `alphaBlockPMF` reduces to the uniform distribution `uniformFinPMF M`. -/
@[simp]
theorem alphaBlockPMF_zero {M : ℕ} [NeZero M] (L : Fin M → ℝ) (hL : ∀ i, 0 < L i) :
    alphaBlockPMF L hL 0 = uniformFinPMF M := by
  ext i
  simp [uniformFinPMF_apply, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos M))]

/-- Mean `α`-power block Lipschitz constant `L̄_α = (M : ℝ)⁻¹ * ∑ j, L_j^α`. -/
noncomputable def meanBlockLip {M : ℕ} (L : Fin M → ℝ) (α : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ j : Fin M, (L j) ^ α

/-- Defining formula for `Optimization.meanBlockLip`. -/
theorem meanBlockLip_def {M : ℕ} (L : Fin M → ℝ) (α : ℝ) :
    meanBlockLip L α = (M : ℝ)⁻¹ * ∑ j : Fin M, (L j) ^ α :=
  rfl

/-- Evaluation formula for `Optimization.meanBlockLip`. -/
@[simp, grind =]
theorem meanBlockLip_apply {M : ℕ} (L : Fin M → ℝ) (α : ℝ) :
    meanBlockLip L α = (M : ℝ)⁻¹ * ∑ j : Fin M, (L j) ^ α :=
  rfl

/-- At `α = 0` and `[NeZero M]`, `meanBlockLip L 0 = 1`. -/
theorem meanBlockLip_zero {M : ℕ} [NeZero M] (L : Fin M → ℝ) :
    meanBlockLip L 0 = 1 := by
  simp [NeZero.ne M]

/-- Relation `(M : ℝ) * meanBlockLip L α = ∑ j, L_j^α` when `[NeZero M]`. -/
theorem mul_meanBlockLip_eq_sum {M : ℕ} [NeZero M] (L : Fin M → ℝ) (α : ℝ) :
    (M : ℝ) * meanBlockLip L α = ∑ j : Fin M, (L j) ^ α := by
  rw [meanBlockLip_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M)), one_mul]

/-- Positivity of `meanBlockLip L α` when `[NeZero M]` and `∀ j, 0 < L j`. -/
theorem meanBlockLip_pos {M : ℕ} [NeZero M] {L : Fin M → ℝ} (hL : ∀ j, 0 < L j) (α : ℝ) :
    0 < meanBlockLip L α := by
  rw [meanBlockLip_def]
  have hsum : 0 < ∑ j : Fin M, (L j) ^ α :=
    Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hL j) α) Finset.univ_nonempty
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))) hsum

/-- Maximum block Lipschitz constant `L_max = max_{i} L_i` for `[NeZero M]`. -/
def maxBlockLip {M : ℕ} [NeZero M] (L : Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L

/-- Defining formula for `Optimization.maxBlockLip`. -/
theorem maxBlockLip_def {M : ℕ} [NeZero M] (L : Fin M → ℝ) :
    maxBlockLip L = Finset.univ.sup' Finset.univ_nonempty L :=
  rfl

/-- Coordinate upper bound `L i ≤ maxBlockLip L`. -/
theorem le_maxBlockLip {M : ℕ} [NeZero M] (L : Fin M → ℝ) (i : Fin M) :
    L i ≤ maxBlockLip L :=
  Finset.le_sup' L (Finset.mem_univ i)

/-- Positivity of `maxBlockLip L` when `∀ i, 0 < L i`. -/
theorem maxBlockLip_pos {M : ℕ} [NeZero M] {L : Fin M → ℝ} (hL : ∀ i, 0 < L i) :
    0 < maxBlockLip L :=
  (hL 0).trans_le (le_maxBlockLip L 0)

/-- The arithmetic mean `meanBlockLip L 1` is at most `maxBlockLip L`. -/
theorem meanBlockLip_one_le_maxBlockLip {M : ℕ} [NeZero M] (L : Fin M → ℝ) :
    meanBlockLip L 1 ≤ maxBlockLip L := by
  rw [meanBlockLip_def]
  have hsum : ∑ j : Fin M, (L j) ^ (1 : ℝ) ≤ (M : ℝ) * maxBlockLip L := by
    calc ∑ j : Fin M, (L j) ^ (1 : ℝ)
        = ∑ j : Fin M, L j := Finset.sum_congr rfl fun j _ ↦ Real.rpow_one _
      _ ≤ ∑ _j : Fin M, maxBlockLip L := Finset.sum_le_sum fun j _ ↦ le_maxBlockLip L j
      _ = (M : ℝ) * maxBlockLip L := by simp
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  calc (M : ℝ)⁻¹ * ∑ j : Fin M, (L j) ^ (1 : ℝ)
      ≤ (M : ℝ)⁻¹ * ((M : ℝ) * maxBlockLip L) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = maxBlockLip L := by rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

end BlockSamplingWeights

section RBCDDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]

/-- Single randomized block coordinate descent (RBCD) step along block `i : Fin M`. -/
noncomputable def rbcdStep (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (i : Fin M) (y : E) : E :=
  y - (L i)⁻¹ • U i ((U i).adjoint (g y))

/-- Defining formula for `Optimization.rbcdStep`. -/
theorem rbcdStep_def (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (i : Fin M) (y : E) :
    rbcdStep U L g i y = y - (L i)⁻¹ • U i ((U i).adjoint (g y)) :=
  rfl

/-- Evaluation formula for `Optimization.rbcdStep`. -/
@[simp, grind =]
theorem rbcdStep_apply (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (i : Fin M) (y : E) :
    rbcdStep U L g i y = y - (L i)⁻¹ • U i ((U i).adjoint (g y)) :=
  rfl

/-- RBCD iterate sequence along sample path `ω : ℕ → Fin M` starting from `y₀`. -/
noncomputable def rbcdIter (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E) (y₀ : E)
    (ω : ℕ → Fin M) : ℕ → E
  | 0 => y₀
  | k + 1 => rbcdStep U L g (ω k) (rbcdIter U L g y₀ ω k)

/-- Initial RBCD iterate `rbcdIter U L g y₀ ω 0 = y₀`. -/
@[simp, grind =]
theorem rbcdIter_zero (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E) (y₀ : E)
    (ω : ℕ → Fin M) : rbcdIter U L g y₀ ω 0 = y₀ :=
  rfl

/-- Recurrence step for `rbcdIter`. -/
@[simp, grind =]
theorem rbcdIter_succ (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E) (y₀ : E)
    (ω : ℕ → Fin M) (k : ℕ) :
    rbcdIter U L g y₀ ω (k + 1) = rbcdStep U L g (ω k) (rbcdIter U L g y₀ ω k) :=
  rfl

/-- Recursive characterization of `Optimization.rbcdIter`. -/
theorem rbcdIter_def (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E) (y₀ : E)
    (ω : ℕ → Fin M) (k : ℕ) :
    rbcdIter U L g y₀ ω k =
      Nat.casesOn k y₀ (fun m ↦ rbcdStep U L g (ω m) (rbcdIter U L g y₀ ω m)) := by
  cases k <;> rfl

/-- Finite-prefix version of `rbcdIter` depending only on `Fin k → Fin M`. -/
noncomputable def rbcdIterFin (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E) (y₀ : E) :
    ∀ k : ℕ, (Fin k → Fin M) → E
  | 0, _ => y₀
  | k + 1, u => rbcdStep U L g (u (Fin.last k)) (rbcdIterFin U L g y₀ k (Fin.init u))

/-- Exact prefix factorization:
`rbcdIter U L g y₀ ω k = rbcdIterFin U L g y₀ k (prefixView k ω)`. -/
@[simp]
theorem rbcdIter_eq_rbcdIterFin (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ : E) (ω : ℕ → Fin M) (k : ℕ) :
    rbcdIter U L g y₀ ω k = rbcdIterFin U L g y₀ k (prefixView k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rbcdIter_succ, rbcdIterFin]
    have hinit : Fin.init (prefixView (k + 1) ω) = prefixView k ω := by
      ext j; simp [Fin.init_def]
    rw [ih, hinit]
    rfl

end RBCDDefs

section DeterministicDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]

omit [CompleteSpace E] in
private lemma grad_eq_zero_of_hasFDerivAt_isMin {f : E → ℝ} {g : E → E} {xStar : E}
    (hd : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) (hmin : IsMinOn f Set.univ xStar) :
    g xStar = 0 := by
  have hloc : IsLocalMin f xStar := Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have h0 := hloc.hasFDerivAt_eq_zero hd
  have hsq : ‖g xStar‖ ^ 2 = 0 := by
    simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using
      DFunLike.congr_fun h0 (g xStar)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **One-step block descent inequality**: if `HasBlockLipschitzGrad U L f g` and `0 < L i`, then
`f (rbcdStep U L g i y) ≤ f y - (2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2`. -/
theorem rbcdStep_sub_le {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E}
    (hLip : HasBlockLipschitzGrad U L f g) {i : Fin M} (hLi : 0 < L i) (y : E) :
    f (rbcdStep U L g i y) ≤ f y - (2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2 := by
  have hstep := hLip.block_descent_le i y (-((L i)⁻¹ • (U i).adjoint (g y)))
  have hrew : y + U i (-((L i)⁻¹ • (U i).adjoint (g y))) = rbcdStep U L g i y := by
    rw [map_neg, map_smul, rbcdStep_apply]; abel
  rw [hrew, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLi.le), mul_pow] at hstep
  have hid : (L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2 -
      L i / 2 * ((L i)⁻¹ ^ 2 * ‖(U i).adjoint (g y)‖ ^ 2) =
      (2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2 := by
    have hne : L i ≠ 0 := hLi.ne'
    field_simp; ring
  linarith

/-- Deterministic monotonicity along a single RBCD step (`0 < L i`). -/
theorem rbcdStep_le {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E}
    (hLip : HasBlockLipschitzGrad U L f g) {i : Fin M} (hLi : 0 < L i) (y : E) :
    f (rbcdStep U L g i y) ≤ f y := by
  have h := rbcdStep_sub_le hLip hLi y
  have hnn : 0 ≤ (2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2 := by positivity
  linarith

/-- Pathwise monotonicity of `k ↦ f (rbcdIter U L g y₀ ω k)`. -/
theorem antitone_rbcdIter_apply {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ}
    {f : E → ℝ} {g : E → E} (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i)
    (y₀ : E) (ω : ℕ → Fin M) :
    Antitone (fun k ↦ f (rbcdIter U L g y₀ ω k)) :=
  antitone_nat_of_succ_le fun k ↦ rbcdStep_le hLip (hL (ω k)) _

/-- Every RBCD iterate improves or preserves the initial objective value `f y₀`. -/
theorem rbcdIter_le_init {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E}
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i) (y₀ : E) (ω : ℕ → Fin M)
    (k : ℕ) :
    f (rbcdIter U L g y₀ ω k) ≤ f y₀ :=
  antitone_rbcdIter_apply hLip hL y₀ ω (Nat.zero_le k)

/-- **Blockwise convex smoothness bound (Nesterov 2012)**: if `U` is an orthogonal block family,
`f` is convex on `Set.univ`, `HasBlockLipschitzGrad U L f g`, `∀ i, 0 < L i`, and `yStar` is a
global minimizer of `f`, then for every `α : ℝ` and `y : E`,
`f y - f yStar ≤ (1 / 2) * (∑ j, (L j) ^ α) *
  blockWeightedNormSq U (fun i ↦ (L i) ^ (1 - α)) (y - yStar)`. -/
theorem sub_le_half_weighted_norm_sq_of_hasBlockLipschitzGrad [NeZero M]
    {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E}
    (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i) (α : ℝ)
    {yStar : E} (hmin : IsMinOn f Set.univ yStar) (y : E) :
    f y - f yStar ≤
      (1 / 2 : ℝ) * (∑ j : Fin M, (L j) ^ α) *
        blockWeightedNormSq U (fun i ↦ (L i) ^ (1 - α)) (y - yStar) := by
  let S : ℝ := ∑ j : Fin M, (L j) ^ α
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hL j) α) Finset.univ_nonempty
  let w : Fin M → ℝ := fun i ↦ (L i) ^ α / S
  have hw_pos : ∀ i : Fin M, 0 < w i := fun i ↦ div_pos (Real.rpow_pos_of_pos (hL i) α) hS_pos
  have hw_nn : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ ↦ (hw_pos i).le
  have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
    rw [← Finset.sum_div, div_self hS_pos.ne']
  let z : Fin M → E := fun i ↦ yStar + (w i)⁻¹ • U i ((U i).adjoint (y - yStar))
  have hcomb : ∑ i ∈ Finset.univ, w i • z i = y := by
    simp only [z, smul_add, smul_smul, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin M, w i • yStar = yStar := by
      rw [← Finset.sum_smul, hw_sum, one_smul]
    have h2 : ∑ i : Fin M, (w i * (w i)⁻¹) • U i ((U i).adjoint (y - yStar)) = y - yStar := by
      have hterm : ∀ i : Fin M, (w i * (w i)⁻¹) • U i ((U i).adjoint (y - yStar)) =
          U i ((U i).adjoint (y - yStar)) := fun i ↦ by
        rw [mul_inv_cancel₀ (hw_pos i).ne', one_smul]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hU.sum_lift_adjoint]
    rw [h1, h2, add_sub_cancel]
  have hconv := hf.map_sum_le (p := z) hw_nn hw_sum fun _ _ ↦ mem_univ _
  rw [hcomb] at hconv
  have hg_star : g yStar = 0 := grad_eq_zero_of_hasFDerivAt_isMin (hLip.hasFDerivAt yStar) hmin
  have hterm_le : ∀ i : Fin M,
      w i * (f (z i) - f yStar) ≤
        (1 / 2 : ℝ) * S * (L i) ^ (1 - α) * ‖(U i).adjoint (y - yStar)‖ ^ 2 := fun i ↦ by
    have hdesc := hLip.block_descent_le i yStar ((w i)⁻¹ • (U i).adjoint (y - yStar))
    rw [map_smul] at hdesc
    change f (z i) ≤ f yStar + ⟪(U i).adjoint (g yStar),
        (w i)⁻¹ • (U i).adjoint (y - yStar)⟫_ℝ +
        L i / 2 * ‖(w i)⁻¹ • (U i).adjoint (y - yStar)‖ ^ 2 at hdesc
    rw [hg_star, map_zero, inner_zero_left, add_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hw_pos i).le), mul_pow] at hdesc
    have hsub : f (z i) - f yStar ≤ L i / 2 * ((w i)⁻¹ ^ 2 * ‖(U i).adjoint (y - yStar)‖ ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (hw_pos i).le
    have hid : w i * (L i / 2 * ((w i)⁻¹ ^ 2 * ‖(U i).adjoint (y - yStar)‖ ^ 2)) =
        (1 / 2 : ℝ) * S * (L i) ^ (1 - α) * ‖(U i).adjoint (y - yStar)‖ ^ 2 := by
      have hLi_pos := hL i
      have hLa_ne : (L i) ^ α ≠ 0 := (Real.rpow_pos_of_pos hLi_pos α).ne'
      have hpow : (L i) ^ (1 - α) = L i / (L i) ^ α := by
        rw [Real.rpow_sub hLi_pos, Real.rpow_one]
      have hw_ne : w i ≠ 0 := (hw_pos i).ne'
      dsimp only [w]
      rw [hpow]
      field_simp [hw_ne, hLa_ne, hS_pos.ne']
    exact hmul.trans_eq hid
  have hsum_le : ∑ i : Fin M, w i * (f (z i) - f yStar) ≤
      (1 / 2 : ℝ) * S * blockWeightedNormSq U (fun i ↦ (L i) ^ (1 - α)) (y - yStar) := by
    calc ∑ i : Fin M, w i * (f (z i) - f yStar)
        ≤ ∑ i : Fin M, ((1 / 2 : ℝ) * S * (L i) ^ (1 - α) * ‖(U i).adjoint (y - yStar)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (1 / 2 : ℝ) * S * blockWeightedNormSq U (fun i ↦ (L i) ^ (1 - α)) (y - yStar) := by
          simp only [blockWeightedNormSq_def, Finset.mul_sum, mul_assoc]
  have hdiff_eq :
      ∑ i : Fin M, w i * f (z i) - f yStar = ∑ i : Fin M, w i * (f (z i) - f yStar) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  simp only [smul_eq_mul] at hconv
  dsimp only [S] at hsum_le
  linarith

/-- **Blockwise Cauchy–Schwarz gradient lower bound**: for convex `f`,
`(f y - f yStar) ^ 2 ≤ ‖g y‖_{α - 1}^2 * ‖y - yStar‖_{1 - α}^2`. -/
theorem sq_sub_le_blockWeightedNormSq_mul {U : ∀ i : Fin M, B i →L[ℝ] E}
    (hU : IsOrthogonalBlockFamily U) {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {L : Fin M → ℝ} {g : E → E} (hL : ∀ i, 0 < L i)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (α : ℝ)
    {yStar : E} (y : E) (hlow : f yStar ≤ f y) :
    (f y - f yStar) ^ 2 ≤
      blockWeightedNormSq U (fun i ↦ (L i) ^ (α - 1)) (g y) *
        blockWeightedNormSq U (fun i ↦ (L i) ^ (1 - α)) (y - yStar) := by
  have hconv := hf.add_inner_le_of_hasFDerivAt (hd y) yStar
  have hinner : f y - f yStar ≤ ⟪g y, y - yStar⟫_ℝ := by
    have h1 : ⟪g y, y - yStar⟫_ℝ = -⟪g y, yStar - y⟫_ℝ := by
      rw [show y - yStar = -(yStar - y) by abel, inner_neg_right]
    linarith
  have hcs_sum : f y - f yStar ≤ ∑ i : Fin M,
      ((L i) ^ ((α - 1) / 2) * ‖(U i).adjoint (g y)‖) *
        ((L i) ^ ((1 - α) / 2) * ‖(U i).adjoint (y - yStar)‖) := by
    rw [hU.inner_eq_sum_adjoint] at hinner
    refine hinner.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hcs := real_inner_le_norm ((U i).adjoint (g y)) ((U i).adjoint (y - yStar))
    have hpow : (L i) ^ ((α - 1) / 2) * (L i) ^ ((1 - α) / 2) = 1 := by
      rw [← Real.rpow_add (hL i)]
      have hexp : (α - 1) / 2 + (1 - α) / 2 = 0 := by ring
      rw [hexp, Real.rpow_zero]
    calc ⟪(U i).adjoint (g y), (U i).adjoint (y - yStar)⟫_ℝ
        ≤ ‖(U i).adjoint (g y)‖ * ‖(U i).adjoint (y - yStar)‖ := hcs
      _ = ((L i) ^ ((α - 1) / 2) * (L i) ^ ((1 - α) / 2)) *
            (‖(U i).adjoint (g y)‖ * ‖(U i).adjoint (y - yStar)‖) := by rw [hpow, one_mul]
      _ = ((L i) ^ ((α - 1) / 2) * ‖(U i).adjoint (g y)‖) *
            ((L i) ^ ((1 - α) / 2) * ‖(U i).adjoint (y - yStar)‖) := by ring
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hlow) hcs_sum 2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin M ↦ (L i) ^ ((α - 1) / 2) * ‖(U i).adjoint (g y)‖)
    (fun i : Fin M ↦ (L i) ^ ((1 - α) / 2) * ‖(U i).adjoint (y - yStar)‖)
  have hlhs_sq : ∑ i : Fin M, ((L i) ^ ((α - 1) / 2) * ‖(U i).adjoint (g y)‖) ^ 2 =
      blockWeightedNormSq U (fun i ↦ (L i) ^ (α - 1)) (g y) := by
    rw [blockWeightedNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (hL i).le,
      show ((α - 1) / 2) * (2 : ℝ) = α - 1 by ring]
  have hrhs_sq : ∑ i : Fin M, ((L i) ^ ((1 - α) / 2) * ‖(U i).adjoint (y - yStar)‖) ^ 2 =
      blockWeightedNormSq U (fun i ↦ (L i) ^ (1 - α)) (y - yStar) := by
    rw [blockWeightedNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (hL i).le,
      show ((1 - α) / 2) * (2 : ℝ) = 1 - α by ring]
  rw [hlhs_sq, hrhs_sq] at hCS
  exact hsq.trans hCS

end DeterministicDescent

section SublinearRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]

/-- **Nesterov `O(1/k)` convergence rate for RBCD**: under convexity, blockwise smoothness
`HasBlockLipschitzGrad U L f g` (`∀ i, 0 < L i`), global lower bound `fStar ≤ f`, and level-set
radius bound `R ≥ 0` in the `‖·‖_{1 - α}` weighted norm, the expected optimality gap decays as
`2 * M * meanBlockLip L α / (k + 4) * R ^ 2`. -/
theorem rbcd_sub_expectation_le [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ}
    {f : E → ℝ} {g : E → E} (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i) (α : ℝ)
    {fStar R : ℝ} (hlow : ∀ y : E, fStar ≤ f y) (hR_nonneg : 0 ≤ R) (y₀ : E)
    (hlevel : ∀ y : E, f y ≤ f y₀ → ∃ yStar : E,
      f yStar = fStar ∧ blockWeightedNormSq U (fun i ↦ (L i) ^ (1 - α)) (y - yStar) ≤ R ^ 2)
    (k : ℕ) :
    ∫ ω, (f (rbcdIter U L g y₀ ω k) - fStar) ∂iidSampleMeasure (alphaBlockPMF L hL α) ≤
      (2 * (M : ℝ) * meanBlockLip L α / ((k : ℝ) + 4)) * R ^ 2 := by
  let p := alphaBlockPMF L hL α
  let S : ℝ := ∑ j : Fin M, (L j) ^ α
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hL j) α) Finset.univ_nonempty
  have hS_eq : (M : ℝ) * meanBlockLip L α = S := mul_meanBlockLip_eq_sum L α
  rw [mul_assoc 2 (M : ℝ) (meanBlockLip L α), hS_eq]
  rcases hR_nonneg.eq_or_lt with hR0 | hR_pos
  · rw [← hR0, zero_pow two_ne_zero, mul_zero]
    have hzero : ∀ ω : ℕ → Fin M, f (rbcdIter U L g y₀ ω k) - fStar = 0 := fun ω ↦ by
      obtain ⟨yStar, hyStar, hnorm⟩ := hlevel _ (rbcdIter_le_init hLip hL y₀ ω k)
      rw [← hR0, zero_pow two_ne_zero, blockWeightedNormSq_def] at hnorm
      have hadj : ∀ i : Fin M, (U i).adjoint (rbcdIter U L g y₀ ω k - yStar) = 0 := fun i ↦ by
        have hi_le : (L i) ^ (1 - α) * ‖(U i).adjoint (rbcdIter U L g y₀ ω k - yStar)‖ ^ 2 ≤ 0 :=
          (Finset.single_le_sum
            (f := fun j ↦ (L j) ^ (1 - α) * ‖(U j).adjoint (rbcdIter U L g y₀ ω k - yStar)‖ ^ 2)
            (fun j _ ↦ mul_nonneg (Real.rpow_pos_of_pos (hL j) (1 - α)).le (sq_nonneg _))
            (Finset.mem_univ i)).trans hnorm
        have hpos_r : 0 < (L i) ^ (1 - α) := Real.rpow_pos_of_pos (hL i) (1 - α)
        have hsq0 : ‖(U i).adjoint (rbcdIter U L g y₀ ω k - yStar)‖ ^ 2 ≤ 0 :=
          nonpos_of_mul_nonpos_right hi_le hpos_r
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
      have heq : rbcdIter U L g y₀ ω k = yStar := by
        have hrec := hU.sum_lift_adjoint (rbcdIter U L g y₀ ω k - yStar)
        have hsum0 : ∑ i : Fin M, U i ((U i).adjoint (rbcdIter U L g y₀ ω k - yStar)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hadj i, map_zero]
        rw [hsum0] at hrec
        exact sub_eq_zero.mp hrec.symm
      rw [heq, hyStar, sub_self]
    simp only [hzero, integral_zero, le_rfl]
  · let Δ : ℕ → ℝ := fun n ↦
      ∫ ω, (f (rbcdIter U L g y₀ ω n) - fStar) ∂iidSampleMeasure p
    have hΔ_nonneg : ∀ n : ℕ, 0 ≤ Δ n := fun n ↦
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow _)
    let γ : ℝ := (2 * S * R ^ 2)⁻¹
    have hγ_pos : 0 < γ := by positivity
    have hstep_quad : ∀ n : ℕ, γ * Δ n ^ 2 ≤ Δ n - Δ (n + 1) := fun n ↦ by
      have hlhs_eq : Δ (n + 1) =
          ∫ ω, (∑ i : Fin M, (p i).toReal *
            (f (rbcdStep U L g i (rbcdIterFin U L g y₀ n (prefixView n ω))) - fStar))
            ∂iidSampleMeasure p := by
        dsimp only [Δ]
        have hrew : (fun ω ↦ f (rbcdIter U L g y₀ ω (n + 1)) - fStar) =
            fun ω ↦ (fun u (i : Fin M) ↦
              f (rbcdStep U L g i (rbcdIterFin U L g y₀ n u)) - fStar)
              (prefixView n ω) (ω n) := by
          ext ω; rw [rbcdIter_succ, rbcdIter_eq_rbcdIterFin]
        have hint := integral_prefix_step_iid_eq p n
          (fun u (i : Fin M) ↦ f (rbcdStep U L g i (rbcdIterFin U L g y₀ n u)) - fStar)
        simp only [smul_eq_mul] at hint
        rw [hrew, hint]
      have hrhs_eq : Δ n =
          ∫ ω, (f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) ∂iidSampleMeasure p := by
        dsimp only [Δ]; congr 1; ext ω; rw [rbcdIter_eq_rbcdIterFin]
      have hpoint : ∀ u : Fin n → Fin M,
          (∃ ω : ℕ → Fin M, prefixView n ω = u) →
          ∑ i : Fin M, (p i).toReal * (f (rbcdStep U L g i (rbcdIterFin U L g y₀ n u)) - fStar) ≤
            (f (rbcdIterFin U L g y₀ n u) - fStar) -
              γ * (f (rbcdIterFin U L g y₀ n u) - fStar) ^ 2 := fun u ⟨ω, hωu⟩ ↦ by
        set y := rbcdIterFin U L g y₀ n u
        have hy_init : f y ≤ f y₀ := by
          simpa [y, ← hωu, ← rbcdIter_eq_rbcdIterFin] using rbcdIter_le_init hLip hL y₀ ω n
        obtain ⟨yStar, hyStar, hnorm⟩ := hlevel y hy_init
        have hstep_i : ∀ i : Fin M,
            f (rbcdStep U L g i y) - fStar ≤
              (f y - fStar) - (2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2 := fun i ↦ by
          linarith [rbcdStep_sub_le hLip (hL i) y]
        have hp_sum : ∑ i : Fin M, (p i).toReal = 1 := by
          simp only [p, alphaBlockPMF_toReal, ← Finset.sum_div]
          exact div_self hS_pos.ne'
        have hsum1 : ∑ i : Fin M, (p i).toReal * (f (rbcdStep U L g i y) - fStar) ≤
            (f y - fStar) -
              (2 * S)⁻¹ * blockWeightedNormSq U (fun i ↦ (L i) ^ (α - 1)) (g y) := by
          calc ∑ i : Fin M, (p i).toReal * (f (rbcdStep U L g i y) - fStar)
              ≤ ∑ i : Fin M, (p i).toReal *
                  ((f y - fStar) - (2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2) :=
                Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_left (hstep_i i) ENNReal.toReal_nonneg
            _ = (∑ i : Fin M, (p i).toReal) * (f y - fStar) -
                  ∑ i : Fin M, (p i).toReal * ((2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2) := by
                simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            _ = (f y - fStar) -
                  (2 * S)⁻¹ * blockWeightedNormSq U (fun i ↦ (L i) ^ (α - 1)) (g y) := by
                rw [hp_sum, one_mul, blockWeightedNormSq_def, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hLi_pos := hL i
                have hpow : (L i) ^ (α - 1) = (L i) ^ α / L i := by
                  rw [Real.rpow_sub hLi_pos, Real.rpow_one]
                simp only [p, alphaBlockPMF_toReal, hpow]
                ring
        have hsq_gap : (f y - fStar) ^ 2 ≤
            blockWeightedNormSq U (fun i ↦ (L i) ^ (α - 1)) (g y) * R ^ 2 := by
          have h1 := sq_sub_le_blockWeightedNormSq_mul hU hf hL hLip.hasFDerivAt α y
            (hyStar ▸ hlow y)
          rw [← hyStar]
          exact h1.trans (mul_le_mul_of_nonneg_left hnorm
            (blockWeightedNormSq_nonneg (fun i ↦ (Real.rpow_pos_of_pos (hL i) (α - 1)).le) (g y)))
        have hdiv_sq : γ * (f y - fStar) ^ 2 ≤
            (2 * S)⁻¹ * blockWeightedNormSq U (fun i ↦ (L i) ^ (α - 1)) (g y) := by
          have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR_pos
          have h1 : (f y - fStar) ^ 2 / R ^ 2 ≤
              blockWeightedNormSq U (fun i ↦ (L i) ^ (α - 1)) (g y) :=
            (div_le_iff₀ hR2).mpr hsq_gap
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * S)⁻¹)
          refine (le_of_eq ?_).trans h2
          dsimp only [γ]; ring
        linarith
      have hex_u : ∀ u : Fin n → Fin M, ∃ ω : ℕ → Fin M, prefixView n ω = u := fun u ↦
        ⟨fun m ↦ if hm : m < n then u ⟨m, hm⟩ else 0, by
          ext j; simp [prefixView_apply, j.isLt]⟩
      have hint_mono : Δ (n + 1) ≤ Δ n - γ *
          ∫ ω, (f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) ^ 2 ∂iidSampleMeasure p := by
        rw [hlhs_eq, hrhs_eq]
        have hconst :
            ∫ ω, (f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) ∂iidSampleMeasure p -
              γ * ∫ ω, (f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) ^ 2
                ∂iidSampleMeasure p =
            ∫ ω, ((f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) -
              γ * (f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) ^ 2)
              ∂iidSampleMeasure p := by
          have hi1 : Integrable (fun ω ↦ f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar)
              (iidSampleMeasure p) := by
            rw [iidSampleMeasure_def]
            exact integrable_comp_prefixView (fun _ ↦ p) n
              (fun u ↦ f (rbcdIterFin U L g y₀ n u) - fStar)
          have hi2 : Integrable
              (fun ω ↦ γ * (f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) ^ 2)
              (iidSampleMeasure p) := by
            rw [iidSampleMeasure_def]
            exact (integrable_comp_prefixView (fun _ ↦ p) n
              (fun u ↦ (f (rbcdIterFin U L g y₀ n u) - fStar) ^ 2)).const_mul γ
          rw [← integral_const_mul, ← integral_sub hi1 hi2]
        rw [hconst]
        have hintL : Integrable (fun ω ↦ ∑ i : Fin M, (p i).toReal *
            (f (rbcdStep U L g i (rbcdIterFin U L g y₀ n (prefixView n ω))) - fStar))
            (iidSampleMeasure p) := by
          rw [iidSampleMeasure_def]
          exact integrable_comp_prefixView (fun _ ↦ p) n
            (fun u ↦ ∑ i : Fin M,
              (p i).toReal * (f (rbcdStep U L g i (rbcdIterFin U L g y₀ n u)) - fStar))
        have hintR : Integrable (fun ω ↦
            (f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) -
              γ * (f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) ^ 2)
            (iidSampleMeasure p) := by
          rw [iidSampleMeasure_def]
          exact integrable_comp_prefixView (fun _ ↦ p) n
            (fun u ↦ (f (rbcdIterFin U L g y₀ n u) - fStar) -
              γ * (f (rbcdIterFin U L g y₀ n u) - fStar) ^ 2)
        exact integral_mono hintL hintR fun ω ↦ hpoint (prefixView n ω) ⟨ω, rfl⟩
      have hjensen : Δ n ^ 2 ≤
          ∫ ω, (f (rbcdIterFin U L g y₀ n (prefixView n ω)) - fStar) ^ 2 ∂iidSampleMeasure p := by
        have hiL := integral_comp_prefixView (fun _ ↦ p) n
          (fun u ↦ f (rbcdIterFin U L g y₀ n u) - fStar)
        have hiR := integral_comp_prefixView (fun _ ↦ p) n
          (fun u ↦ (f (rbcdIterFin U L g y₀ n u) - fStar) ^ 2)
        rw [← iidSampleMeasure_def] at hiL hiR
        rw [hrhs_eq, hiL, hiR]
        let w : (Fin n → Fin M) → ℝ := fun u ↦ ∏ j : Fin n, (p (u j)).toReal
        have hw_nn : ∀ u, 0 ≤ w u := fun u ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        have hw_sum : ∑ u : Fin n → Fin M, w u = 1 := by
          have h1 : (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂iidSampleMeasure p := by simp
          rw [h1, iidSampleMeasure_def, integral_comp_prefixView (fun _ ↦ p) n (fun _ ↦ (1 : ℝ))]
          simp [w]
        have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Fin M))
          (fun u ↦ Real.sqrt (w u) * (f (rbcdIterFin U L g y₀ n u) - fStar))
          (fun u ↦ Real.sqrt (w u))
        have hlhs_w : ∑ u : Fin n → Fin M,
            Real.sqrt (w u) * (f (rbcdIterFin U L g y₀ n u) - fStar) * Real.sqrt (w u) =
            ∑ u : Fin n → Fin M, w u • (f (rbcdIterFin U L g y₀ n u) - fStar) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [smul_eq_mul, mul_right_comm, Real.mul_self_sqrt (hw_nn u)]
        have hsq1 : ∑ u : Fin n → Fin M,
            (Real.sqrt (w u) * (f (rbcdIterFin U L g y₀ n u) - fStar)) ^ 2 =
            ∑ u : Fin n → Fin M, w u • (f (rbcdIterFin U L g y₀ n u) - fStar) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hw_nn u), smul_eq_mul]
        have hsq2 : ∑ u : Fin n → Fin M, Real.sqrt (w u) ^ 2 = 1 := by
          simpa [Real.sq_sqrt (hw_nn _)] using hw_sum
        rw [hlhs_w, hsq1, hsq2, mul_one] at hCS
        exact hCS
      have hmul_jensen := mul_le_mul_of_nonneg_left hjensen hγ_pos.le
      linarith
    have hΔ0_le : Δ 0 ≤ (1 / 2 : ℝ) * S * R ^ 2 := by
      have hΔ0_eq : Δ 0 = f y₀ - fStar := by simp [Δ, rbcdIterFin]
      obtain ⟨yStar, hyStar, hnorm0⟩ := hlevel y₀ le_rfl
      have hmin : IsMinOn f Set.univ yStar := isMinOn_univ_iff.mpr fun z ↦ hyStar.symm ▸ hlow z
      have hsub0 := sub_le_half_weighted_norm_sq_of_hasBlockLipschitzGrad hU hf hLip hL α hmin y₀
      rw [hΔ0_eq, ← hyStar]
      exact hsub0.trans (mul_le_mul_of_nonneg_left hnorm0 (by positivity))
    have hquad := Optimization.quad_descent_le_anchored hγ_pos.le (fun j _ ↦ hΔ_nonneg j)
      (fun j _ ↦ hstep_quad j) (Nat.zero_le k)
    rw [Nat.sub_zero] at hquad
    let M₀ : ℝ := (1 / 2 : ℝ) * S * R ^ 2
    have hM₀_pos : 0 < M₀ := by positivity
    have hden1 : 0 < 1 + γ * Δ 0 * (k : ℝ) := by
      have hnn : 0 ≤ γ * Δ 0 * (k : ℝ) := mul_nonneg (mul_nonneg hγ_pos.le (hΔ_nonneg 0))
        (Nat.cast_nonneg k)
      linarith
    have hden2 : 0 < 1 + γ * M₀ * (k : ℝ) := by
      have hnn : 0 ≤ γ * M₀ * (k : ℝ) := mul_nonneg (mul_nonneg hγ_pos.le hM₀_pos.le)
        (Nat.cast_nonneg k)
      linarith
    have hmono_frac : Δ 0 / (1 + γ * Δ 0 * (k : ℝ)) ≤ M₀ / (1 + γ * M₀ * (k : ℝ)) := by
      rw [div_le_div_iff₀ hden1 hden2]
      have halg : Δ 0 * (1 + γ * M₀ * (k : ℝ)) - M₀ * (1 + γ * Δ 0 * (k : ℝ)) = Δ 0 - M₀ := by
        ring
      have hle0 : Δ 0 ≤ M₀ := hΔ0_le
      linarith
    have heq_frac : M₀ / (1 + γ * M₀ * (k : ℝ)) = (2 * S / ((k : ℝ) + 4)) * R ^ 2 := by
      have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR_pos).ne'
      have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
      dsimp only [M₀, γ]
      field_simp [hS_pos.ne', hR2, hk4]
      ring
    exact hquad.trans (hmono_frac.trans_eq heq_frac)

end SublinearRate

section PLRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]

/-- **One-step conditional PL contraction for RBCD**: under `HasBlockLipschitzGrad U L f g`
(`∀ i, 0 < L i`), `IsPolyakLojasiewicz μ fStar f g`, and `α ∈ Icc 0 1`,
`𝔼[f(rbcdIter ... (k + 1)) - fStar] ≤
  (1 - μ / (M * meanBlockLip L α * maxBlockLip L ^ (1 - α))) * 𝔼[f(rbcdIter ... k) - fStar]`. -/
theorem rbcd_pl_step_expectation_le [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ}
    {f : E → ℝ} {g : E → E} {μ fStar : ℝ}
    (hU : IsOrthogonalBlockFamily U) (hLip : HasBlockLipschitzGrad U L f g)
    (hL : ∀ i, 0 < L i) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (y₀ : E) (k : ℕ) :
    ∫ ω, (f (rbcdIter U L g y₀ ω (k + 1)) - fStar) ∂iidSampleMeasure (alphaBlockPMF L hL α) ≤
      (1 - μ / ((M : ℝ) * meanBlockLip L α * maxBlockLip L ^ (1 - α))) *
        ∫ ω, (f (rbcdIter U L g y₀ ω k) - fStar) ∂iidSampleMeasure (alphaBlockPMF L hL α) := by
  let p := alphaBlockPMF L hL α
  let S : ℝ := ∑ j : Fin M, (L j) ^ α
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hL j) α) Finset.univ_nonempty
  have hLmax_pos : 0 < maxBlockLip L := maxBlockLip_pos hL
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hrew : (fun ω ↦ f (rbcdIter U L g y₀ ω (k + 1)) - fStar) =
      fun ω ↦ (fun u (i : Fin M) ↦
        f (rbcdStep U L g i (rbcdIterFin U L g y₀ k u)) - fStar)
        (prefixView k ω) (ω k) := by
    ext ω; rw [rbcdIter_succ, rbcdIter_eq_rbcdIterFin]
  change ∫ ω, (f (rbcdIter U L g y₀ ω (k + 1)) - fStar) ∂iidSampleMeasure p ≤
    (1 - μ / ((M : ℝ) * meanBlockLip L α * maxBlockLip L ^ (1 - α))) *
      ∫ ω, (f (rbcdIter U L g y₀ ω k) - fStar) ∂iidSampleMeasure p
  have hint := integral_prefix_step_iid_eq p k
    (fun u (i : Fin M) ↦ f (rbcdStep U L g i (rbcdIterFin U L g y₀ k u)) - fStar)
  simp only [smul_eq_mul] at hint
  rw [hrew, hint]
  let c : ℝ := μ / ((M : ℝ) * meanBlockLip L α * maxBlockLip L ^ (1 - α))
  have hc_eq : c = μ / (S * maxBlockLip L ^ (1 - α)) := by
    dsimp only [c]
    rw [mul_meanBlockLip_eq_sum L α]
  have hpoint : ∀ y : E,
      ∑ i : Fin M, (p i).toReal * (f (rbcdStep U L g i y) - fStar) ≤ (1 - c) * (f y - fStar) := by
    intro y
    have hp_sum : ∑ i : Fin M, (p i).toReal = 1 := by
      simp only [p, alphaBlockPMF_toReal, ← Finset.sum_div]
      exact div_self hS_pos.ne'
    have hsum1 : ∑ i : Fin M, (p i).toReal * (f (rbcdStep U L g i y) - fStar) ≤
        (f y - fStar) -
          (2 * S)⁻¹ * ∑ i : Fin M, (L i) ^ (α - 1) * ‖(U i).adjoint (g y)‖ ^ 2 := by
      calc ∑ i : Fin M, (p i).toReal * (f (rbcdStep U L g i y) - fStar)
          ≤ ∑ i : Fin M, (p i).toReal *
              ((f y - fStar) - (2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (by linarith [rbcdStep_sub_le hLip (hL i) y])
                ENNReal.toReal_nonneg
        _ = (∑ i : Fin M, (p i).toReal) * (f y - fStar) -
              ∑ i : Fin M, (p i).toReal * ((2 * L i)⁻¹ * ‖(U i).adjoint (g y)‖ ^ 2) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = (f y - fStar) -
              (2 * S)⁻¹ * ∑ i : Fin M, (L i) ^ (α - 1) * ‖(U i).adjoint (g y)‖ ^ 2 := by
            rw [hp_sum, one_mul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpow : (L i) ^ (α - 1) = (L i) ^ α / L i := by
              rw [Real.rpow_sub (hL i), Real.rpow_one]
            simp only [p, alphaBlockPMF_toReal, hpow]
            ring
    have hLmax_rpow_pos : 0 < maxBlockLip L ^ (1 - α) := Real.rpow_pos_of_pos hLmax_pos (1 - α)
    have hgrad_lb : (maxBlockLip L ^ (1 - α))⁻¹ * ‖g y‖ ^ 2 ≤
        ∑ i : Fin M, (L i) ^ (α - 1) * ‖(U i).adjoint (g y)‖ ^ 2 := by
      rw [hU.norm_sq_eq_sum_adjoint, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hLi_rpow : (L i) ^ (1 - α) ≤ maxBlockLip L ^ (1 - α) :=
        Real.rpow_le_rpow (hL i).le (le_maxBlockLip L i) h1α_nn
      have hinv : (maxBlockLip L ^ (1 - α))⁻¹ ≤ (L i) ^ (α - 1) := by
        have hinv1 := inv_anti₀ (Real.rpow_pos_of_pos (hL i) (1 - α)) hLi_rpow
        have hpow_neg : ((L i) ^ (1 - α))⁻¹ = (L i) ^ (α - 1) := by
          rw [← Real.rpow_neg (hL i).le, neg_sub]
        rwa [hpow_neg] at hinv1
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    have hpl_bd := hpl.two_mul_sub_le_norm_sq y
    have hcomb : c * (f y - fStar) ≤
        (2 * S)⁻¹ * ∑ i : Fin M, (L i) ^ (α - 1) * ‖(U i).adjoint (g y)‖ ^ 2 := by
      rw [hc_eq]
      calc (μ / (S * maxBlockLip L ^ (1 - α))) * (f y - fStar)
          = (2 * S * maxBlockLip L ^ (1 - α))⁻¹ * (2 * μ * (f y - fStar)) := by
              have h2 : (2 : ℝ) ≠ 0 := by norm_num
              field_simp [h2, hS_pos.ne', hLmax_rpow_pos.ne']
        _ ≤ (2 * S * maxBlockLip L ^ (1 - α))⁻¹ * ‖g y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hpl_bd (by positivity)
        _ = (2 * S)⁻¹ * ((maxBlockLip L ^ (1 - α))⁻¹ * ‖g y‖ ^ 2) := by
            rw [mul_inv, ← mul_assoc]
        _ ≤ (2 * S)⁻¹ * ∑ i : Fin M, (L i) ^ (α - 1) * ‖(U i).adjoint (g y)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hgrad_lb (by positivity)
    linarith
  have hle_int : ∫ ω, (∑ i : Fin M, (p i).toReal *
      (f (rbcdStep U L g i (rbcdIterFin U L g y₀ k (prefixView k ω))) - fStar))
      ∂iidSampleMeasure p ≤
      ∫ ω, ((1 - c) * (f (rbcdIterFin U L g y₀ k (prefixView k ω)) - fStar))
        ∂iidSampleMeasure p := by
    have hintL : Integrable (fun ω ↦ ∑ i : Fin M, (p i).toReal *
        (f (rbcdStep U L g i (rbcdIterFin U L g y₀ k (prefixView k ω))) - fStar))
        (iidSampleMeasure p) := by
      rw [iidSampleMeasure_def]
      exact integrable_comp_prefixView (fun _ ↦ p) k
        (fun u ↦ ∑ i : Fin M,
          (p i).toReal * (f (rbcdStep U L g i (rbcdIterFin U L g y₀ k u)) - fStar))
    have hintR : Integrable (fun ω ↦
        (1 - c) * (f (rbcdIterFin U L g y₀ k (prefixView k ω)) - fStar))
        (iidSampleMeasure p) := by
      rw [iidSampleMeasure_def]
      exact integrable_comp_prefixView (fun _ ↦ p) k
        (fun u ↦ (1 - c) * (f (rbcdIterFin U L g y₀ k u) - fStar))
    exact integral_mono hintL hintR fun ω ↦ hpoint (rbcdIterFin U L g y₀ k (prefixView k ω))
  refine hle_int.trans_eq ?_
  rw [integral_const_mul]
  congr 2; ext ω; rw [rbcdIter_eq_rbcdIterFin]

/-- **PL linear convergence for RBCD**: for all `k : ℕ` and `α ∈ Icc 0 1`,
`𝔼[f(rbcdIter ... ω k) - fStar] ≤
  (1 - μ / (M * meanBlockLip L α * maxBlockLip L ^ (1 - α))) ^ k * (f y₀ - fStar)`. -/
theorem rbcd_pl_expectation_le [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ}
    {f : E → ℝ} {g : E → E} {μ fStar : ℝ}
    (hU : IsOrthogonalBlockFamily U) (hLip : HasBlockLipschitzGrad U L f g)
    (hL : ∀ i, 0 < L i) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (y₀ : E) (k : ℕ) :
    ∫ ω, (f (rbcdIter U L g y₀ ω k) - fStar) ∂iidSampleMeasure (alphaBlockPMF L hL α) ≤
      (1 - μ / ((M : ℝ) * meanBlockLip L α * maxBlockLip L ^ (1 - α))) ^ k * (f y₀ - fStar) := by
  let p := alphaBlockPMF L hL α
  let Δ : ℕ → ℝ := fun n ↦
    ∫ ω, (f (rbcdIter U L g y₀ ω n) - fStar) ∂iidSampleMeasure p
  let ρ : ℝ := 1 - μ / ((M : ℝ) * meanBlockLip L α * maxBlockLip L ^ (1 - α))
  have hΔ_nn : ∀ n : ℕ, 0 ≤ Δ n := fun n ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr (hpl.le_apply _)
  have hstep : ∀ n : ℕ, Δ (n + 1) ≤ ρ * Δ n := fun n ↦
    rbcd_pl_step_expectation_le hU hLip hL hpl hα y₀ n
  rcases (hpl.sub_nonneg y₀).eq_or_lt with h0 | hpos
  · have hΔ0 : Δ 0 = 0 := by
      have h' : Δ 0 = f y₀ - fStar := by simp [Δ, rbcdIterFin]
      exact h'.trans h0.symm
    have hconst : ∀ n : ℕ, Δ n = 0 := fun n ↦ by
      have hrew_n : (fun ω ↦ f (rbcdIter U L g y₀ ω n) - fStar) =
          fun ω ↦ (fun u ↦ f (rbcdIterFin U L g y₀ n u) - fStar) (prefixView n ω) := by
        ext ω; rw [rbcdIter_eq_rbcdIterFin]
      have hle : Δ n ≤ f y₀ - fStar := by
        have h1 : Δ n ≤ ∫ _ω, (f y₀ - fStar) ∂iidSampleMeasure p := by
          dsimp only [Δ]
          rw [hrew_n]
          exact integral_mono
            (integrable_comp_prefixView (fun _ ↦ p) n
              (fun u ↦ f (rbcdIterFin U L g y₀ n u) - fStar))
            (integrable_const _) fun ω ↦ by
              simpa [← rbcdIter_eq_rbcdIterFin] using rbcdIter_le_init hLip hL y₀ ω n
        simpa using h1
      exact le_antisymm (by linarith) (hΔ_nn n)
    rw [show ∫ ω, (f (rbcdIter U L g y₀ ω k) - fStar) ∂iidSampleMeasure p = Δ k from rfl,
      hconst k, ← h0, mul_zero]
  · have hΔ0_pos : 0 < Δ 0 := by
      have h' : Δ 0 = f y₀ - fStar := by simp [Δ, rbcdIterFin]
      exact h'.symm ▸ hpos
    have hρ_nn : 0 ≤ ρ := by
      have h1 := hstep 0
      exact nonneg_of_mul_nonneg_left ((hΔ_nn 1).trans h1) hΔ0_pos
    have hmain : ∀ n : ℕ, Δ n ≤ ρ ^ n * (f y₀ - fStar) := fun n ↦ by
      induction n with
      | zero => simp [Δ, rbcdIterFin]
      | succ n ih =>
        calc Δ (n + 1) ≤ ρ * Δ n := hstep n
          _ ≤ ρ * (ρ ^ n * (f y₀ - fStar)) := mul_le_mul_of_nonneg_left ih hρ_nn
          _ = ρ ^ (n + 1) * (f y₀ - fStar) := by ring
    exact hmain k

/-- At `α = 1` (Lipschitz-proportional sampling), the `maxBlockLip L ^ (1 - α)` factor equals `1`,
recovering `(1 - μ / (M * meanBlockLip L 1)) ^ k * (f y₀ - fStar)`. -/
theorem rbcd_pl_expectation_le_one [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ}
    {f : E → ℝ} {g : E → E} {μ fStar : ℝ}
    (hU : IsOrthogonalBlockFamily U) (hLip : HasBlockLipschitzGrad U L f g)
    (hL : ∀ i, 0 < L i) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (y₀ : E) (k : ℕ) :
    ∫ ω, (f (rbcdIter U L g y₀ ω k) - fStar) ∂iidSampleMeasure (alphaBlockPMF L hL 1) ≤
      (1 - μ / ((M : ℝ) * meanBlockLip L 1)) ^ k * (f y₀ - fStar) := by
  have h := rbcd_pl_expectation_le hU hLip hL hpl ⟨zero_le_one, le_rfl⟩ y₀ k
  simpa [sub_self, Real.rpow_zero, mul_one] using h

end PLRate

section Witnesses

/-- Positive witness: on `EuclideanSpace ℝ (Fin 2)` with standard coordinate blocks `M = 2`,
`f y = (1/2) ‖y‖^2`, uniform RBCD contracts expected suboptimality by exact factor `1 / 2` per step
(`(1 - 1 / 2) = 1 / 2`, matching `rbcd_pl_expectation_le` with `μ = 1, L = ![1, 1]`). -/
theorem exists_nontrivial_rbcd_witness :
    let blockOf : Fin 2 → Fin 2 := id
    let U := partitionBlockU blockOf
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    IsOrthogonalBlockFamily U ∧
      HasBlockLipschitzGrad U L (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) id ∧
      ∫ ω, ((1 / 2 : ℝ) * ‖rbcdIter U L id y₀ ω 1‖ ^ 2) ∂uniformIidMeasure 2 = 1 / 2 ∧
      (1 / 2 : ℝ) * ‖y₀‖ ^ 2 = 1 := by
  dsimp only
  let blockOf : Fin 2 → Fin 2 := id
  let U := partitionBlockU blockOf
  let L : Fin 2 → ℝ := fun _ ↦ 1
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hU := isOrthogonalBlockFamily_partition blockOf
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) id := by
    simpa [div_eq_inv_mul] using
      (TauCeti.hasLipschitzGrad_half_norm_sq : TauCeti.HasLipschitzGrad (1 : ℝ)
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) id)
  have hLip := HasBlockLipschitzGrad.of_hasLipschitzGrad hU hsmooth
  have hy₀ : (1 / 2 : ℝ) * ‖y₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [y₀]; norm_num
  have hstep0 : rbcdStep U L id 0 y₀ = WithLp.toLp 2 ![0, 1] := by
    ext r
    fin_cases r
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, adjoint_partitionBlockU_apply,
        blockOf]
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, blockOf]
  have hstep1 : rbcdStep U L id 1 y₀ = WithLp.toLp 2 ![1, 0] := by
    ext r
    fin_cases r
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, blockOf]
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, adjoint_partitionBlockU_apply,
        blockOf]
  have hint : ∫ ω, ((1 / 2 : ℝ) * ‖rbcdIter U L id y₀ ω 1‖ ^ 2) ∂uniformIidMeasure 2 = 1 / 2 := by
    let F : (Fin 1 → Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖rbcdStep U L id (u 0) y₀‖ ^ 2
    have hcomp : (fun ω ↦ (1 / 2 : ℝ) * ‖rbcdIter U L id y₀ ω 1‖ ^ 2) =
        fun ω ↦ F (prefixView 1 ω) := by
      ext ω; rfl
    rw [hcomp, uniformIidMeasure_def, iidSampleMeasure_def, integral_comp_prefixView]
    let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
      { toFun := fun a _ ↦ a
        invFun := fun u ↦ u 0
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by ext i; fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    simp only [e, Equiv.coe_fn_mk, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      uniformFinPMF_apply, smul_eq_mul, F, hstep0, hstep1]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp; norm_num
  exact ⟨hU, hLip, hint, hy₀⟩

/-- Negative sharpness witness: on `EuclideanSpace ℝ (Fin 4)` partitioned into `M = 3` blocks
`![0, 1, 2, 2]` with objective `f y = (1/2) ((y 0 + y 1 + 10 y 2)^2 + (y 3 - 1)^2)`, `f` is
`1`-PL with sharp block Lipschitz constants `L = ![1, 1, 100]` (`meanBlockLip L 1 = 34`), yet
starting from `y₀ = 0`, one step of uniform RBCD (`α = 0`) has expectation `29801 / 60000`,
strictly exceeding `(1 - 1 / (3 * meanBlockLip L 1)) * f y₀ = 101 / 204`. Thus `meanBlockLip L 1`
cannot replace `maxBlockLip L` in `rbcd_pl_expectation_le` when `α < 1`. -/
theorem exists_rbcd_meanBlockLip_counterexample :
    let blockOf : Fin 4 → Fin 3 := ![0, 1, 2, 2]
    let U := partitionBlockU blockOf
    let L : Fin 3 → ℝ := ![1, 1, 100]
    let f : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * ((y 0 + y 1 + 10 * y 2) ^ 2 + (y 3 - 1) ^ 2)
    let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun y ↦
        let s := y 0 + y 1 + 10 * y 2
        WithLp.toLp 2 ![s, s, 10 * s, y 3 - 1]
    let y₀ : EuclideanSpace ℝ (Fin 4) := 0
    (∀ i, 0 < L i) ∧
      HasBlockLipschitzGrad U L f g ∧
      TauCeti.IsPolyakLojasiewicz 1 0 f g ∧
      (1 - 1 / ((3 : ℝ) * meanBlockLip L 1)) * (f y₀ - 0) <
        ∫ ω, (f (rbcdIter U L g y₀ ω 1) - 0) ∂uniformIidMeasure 3 := by
  dsimp only
  let blockOf : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  let U := partitionBlockU blockOf
  let L : Fin 3 → ℝ := ![1, 1, 100]
  let f : EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * ((y 0 + y 1 + 10 * y 2) ^ 2 + (y 3 - 1) ^ 2)
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun y ↦
      let s := y 0 + y 1 + 10 * y 2
      WithLp.toLp 2 ![s, s, 10 * s, y 3 - 1]
  let y₀ : EuclideanSpace ℝ (Fin 4) := 0
  have hL : ∀ i : Fin 3, 0 < L i := fun i ↦ by fin_cases i <;> norm_num [L]
  have hfderiv : ∀ y : EuclideanSpace ℝ (Fin 4), HasFDerivAt f (innerSL ℝ (g y)) y := fun y ↦ by
    let p : Fin 4 → (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
    have hp : ∀ j : Fin 4, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z j) (p j) y :=
      fun j ↦ (p j).hasFDerivAt
    have hlin1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 + z 1 + 10 * z 2)
        ((p 0 + p 1) + (10 : ℝ) • p 2) y :=
      ((hp 0).add (hp 1)).add ((hp 2).const_mul 10)
    have hlin2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 3 - 1) (p 3) y :=
      (hp 3).sub_const 1
    have hsq1 := hlin1.mul hlin1
    have hsq2 := hlin2.mul hlin2
    have hsum := ((hsq1.add hsq2).const_mul (1 / 2 : ℝ))
    have hfeq : (fun y : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) *
        (((fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 + z 1 + 10 * z 2) *
            (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 + z 1 + 10 * z 2) +
          (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 3 - 1) *
            (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 3 - 1)) y)) = f := by
      ext z; simp only [Pi.add_apply, Pi.mul_apply, f, sq]
    rw [hfeq] at hsum
    refine hsum.congr_fderiv ?_
    ext v
    have hg0 : g y 0 = y 0 + y 1 + 10 * y 2 := rfl
    have hg1 : g y 1 = y 0 + y 1 + 10 * y 2 := rfl
    have hg2 : g y 2 = 10 * (y 0 + y 1 + 10 * y 2) := rfl
    have hg3 : g y 3 = y 3 - 1 := rfl
    simp only [p, smul_apply, add_apply, PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_four, smul_eq_mul]
    rw [hg0, hg1, hg2, hg3]
    ring
  have hLip : HasBlockLipschitzGrad U L f g := by
    refine ⟨fun i ↦ (hL i).le, hfderiv, ?_⟩
    intro i y h
    have hsq_le : ‖(U i).adjoint (g (y + U i h)) - (U i).adjoint (g y)‖ ^ 2 ≤
        (L i * ‖h‖) ^ 2 := by
      have hcoord : ∀ r : partitionBlockIndex blockOf i,
          ((U i).adjoint (g (y + U i h)) - (U i).adjoint (g y)) r =
            g (y + U i h) r.val - g y r.val := fun r ↦ by
        simp [U, adjoint_partitionBlockU_apply]
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [hcoord r]
      by_cases hi0 : i = 0
      · subst hi0
        have hr0 : r.val = 0 := by
          rcases r with ⟨r, hr⟩
          fin_cases r <;> first | rfl | (exfalso; revert hr; simp [blockOf])
        have heq : g (y + U 0 h) r.val - g y r.val = h r := by
          have heta : r = ⟨0, rfl⟩ := Subtype.ext hr0
          rw [heta]
          simp [g, U, partitionBlockU_apply, blockOf]
        rw [heq]; simp [L]
      · by_cases hi1 : i = 1
        · subst hi1
          have hr1 : r.val = 1 := by
            rcases r with ⟨r, hr⟩
            fin_cases r <;> first | rfl | (exfalso; revert hr; simp [blockOf])
          have heq : g (y + U 1 h) r.val - g y r.val = h r := by
            have heta : r = ⟨1, rfl⟩ := Subtype.ext hr1
            rw [heta]
            simp [g, U, partitionBlockU_apply, blockOf]
          rw [heq]; simp [L]
        · have hi2 : i = 2 := by
            rcases i with ⟨i, hi⟩
            have hi0' : i ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
            have hi1' : i ≠ 1 := fun h1 ↦ hi1 (Fin.ext h1)
            exact Fin.ext (by omega)
          subst hi2
          have hr23 : r.val = 2 ∨ r.val = 3 := by
            rcases r with ⟨r, hr⟩
            fin_cases r <;>
              first | (left; rfl) | (right; rfl) | (exfalso; revert hr; simp [blockOf])
          rcases hr23 with h2 | h3
          · have heq : g (y + U 2 h) r.val - g y r.val = 100 * h r := by
              have heta : r = ⟨2, rfl⟩ := Subtype.ext h2
              rw [heta]
              simp [g, U, partitionBlockU_apply, blockOf]
              ring
            have hL2 : L 2 = 100 := by simp [L]
            rw [heq, hL2]; ring_nf; exact le_rfl
          · have heq : g (y + U 2 h) r.val - g y r.val = h r := by
              have heta : r = ⟨3, rfl⟩ := Subtype.ext h3
              rw [heta]
              simp [g, U, partitionBlockU_apply, blockOf]
            have hL2 : L 2 = 100 := by simp [L]
            rw [heq, hL2]
            nlinarith [sq_nonneg (h r)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hL i).le (norm_nonneg h))).mp hsq_le
  have hpl : TauCeti.IsPolyakLojasiewicz 1 0 f g := by
    refine ⟨one_pos, fun y ↦ ⟨by dsimp [f]; positivity, ?_⟩⟩
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    dsimp [f, g]
    nlinarith [sq_nonneg (y 0 + y 1 + 10 * y 2)]
  have hy₀_val : f y₀ = 1 / 2 := by simp [f, y₀]
  have hmean : (3 : ℝ) * meanBlockLip L 1 = 102 := by
    dsimp [meanBlockLip]
    rw [Fin.sum_univ_three]
    simp [L]
    norm_num
  have hs0 : rbcdStep U L g 0 y₀ = 0 := by
    ext r; fin_cases r <;>
      simp [rbcdStep_apply, U, L, g, y₀, partitionBlockU_apply, adjoint_partitionBlockU_apply,
        blockOf]
  have hs1 : rbcdStep U L g 1 y₀ = 0 := by
    ext r; fin_cases r <;>
      simp [rbcdStep_apply, U, L, g, y₀, partitionBlockU_apply, adjoint_partitionBlockU_apply,
        blockOf]
  have hs2 : rbcdStep U L g 2 y₀ = WithLp.toLp 2 ![0, 0, 0, 1 / 100] := by
    ext r
    fin_cases r <;>
      simp [rbcdStep_apply, U, L, g, y₀, partitionBlockU_apply, adjoint_partitionBlockU_apply,
        blockOf]
  have hint : ∫ ω, (f (rbcdIter U L g y₀ ω 1) - 0) ∂uniformIidMeasure 3 = 29801 / 60000 := by
    let F : (Fin 1 → Fin 3) → ℝ := fun u ↦ f (rbcdStep U L g (u 0) y₀) - 0
    have hcomp : (fun ω ↦ f (rbcdIter U L g y₀ ω 1) - 0) = fun ω ↦ F (prefixView 1 ω) := by
      ext ω; rfl
    rw [hcomp, uniformIidMeasure_def, iidSampleMeasure_def, integral_comp_prefixView]
    let e : Fin 3 ≃ (Fin 1 → Fin 3) :=
      { toFun := fun a _ ↦ a
        invFun := fun u ↦ u 0
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by ext i; fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fin.sum_univ_three]
    simp only [e, Equiv.coe_fn_mk, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      uniformFinPMF_apply, smul_eq_mul, F, hs0, hs1, hs2]
    dsimp [f]
    norm_num
  refine ⟨hL, hLip, hpl, ?_⟩
  change (1 - 1 / ((3 : ℝ) * meanBlockLip L 1)) * (f y₀ - 0) <
    ∫ ω, (f (rbcdIter U L g y₀ ω 1) - 0) ∂uniformIidMeasure 3
  rw [hmean, hy₀_val, hint]
  norm_num

end Witnesses

end Optimization
