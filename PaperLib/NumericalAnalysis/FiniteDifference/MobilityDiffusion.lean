module

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real

/-!
# Discrete $h$-Weighted Inner Products and Variable-Mobility Diffusion Operators

This module develops discrete mesh-weighted $L^2$ inner products and variable-mobility
one-dimensional finite-difference diffusion operators under periodic and homogeneous Neumann
boundary conditions, together with exact summation-by-parts identities, spectral upper bounds,
variational gradient-energy differences, skew-adjoint centered differences, and explicit witnesses:

1. **Discrete $h$-weighted inner product and norm** (`discreteInner`, `discreteNormSq`) on an
   arbitrary finite index type `[Fintype ι]`, with bilinearity, symmetry, nonnegativity for
   $0 \le \Delta x$, and the discrete Cauchy–Schwarz inequalities.
2. **Periodic 1D operators on `ZMod N`** (`[NeZero N]`): forward, backward, and centered
   difference quotients `periodicForwardDiff`, `periodicBackwardDiff`, `periodicCenteredDiff`,
   the nodal squared-gradient average `periodicGradSqAvg`, the symmetric variable-mobility
   diffusion matrix `periodicMobilityDiffOp N dx M`, unit-mobility recovery of
   `Matrix.periodicLaplacian`, exact summation by parts without any spurious factor of $1/2$,
   symmetry, positive semidefiniteness, operator Cauchy–Schwarz, discrete mass conservation,
   constant kernel, $L^2$-to-energy bound with constant $4 M_{\max} / \Delta x^2$, discrete
   variational identity for `periodicGradSqAvg`, and skew-adjointness of `periodicCenteredDiff`.
3. **Neumann 1D operators on `Fin N`**: forward face difference `neumannForwardDiff`,
   ghost-reflected squared-gradient average `neumannGradSqAvg` with exact face-energy identity,
   symmetric variable-mobility diffusion matrix `neumannMobilityDiffOp N dx M` recovering
   `Matrix.neumannLaplacian1D`, exact summation by parts, symmetry, positive semidefiniteness,
   operator Cauchy–Schwarz, mass conservation, constant kernel, $4 M_{\max} / \Delta x^2$
   energy bound, discrete variational identity for `neumannGradSqAvg`, and dual even/odd
   ghost-reflected centered differences `neumannCenteredDiffEven` and `neumannCenteredDiffOdd`.
4. **Non-vacuity and sharpness witnesses** on `ZMod 3` and `Fin 3` verifying exact summation by
   parts and refuting a spurious $1/2$ factor (`LHS = 2 * RHS ≠ RHS`).

## Main declarations

* `NumericalAnalysis.DiscreteVariational.discreteInner`,
  `NumericalAnalysis.DiscreteVariational.discreteNormSq`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_sq_le`,
  `NumericalAnalysis.DiscreteVariational.abs_discreteInner_le`.
* `NumericalAnalysis.DiscreteVariational.periodicForwardDiff`,
  `NumericalAnalysis.DiscreteVariational.periodicBackwardDiff`,
  `NumericalAnalysis.DiscreteVariational.periodicCenteredDiff`,
  `NumericalAnalysis.DiscreteVariational.periodicGradSqAvg`,
  `NumericalAnalysis.DiscreteVariational.periodicMobilityDiffOp`,
  `NumericalAnalysis.DiscreteVariational.periodicMobilityDiffOp_mulVec`,
  `NumericalAnalysis.DiscreteVariational.periodicMobilityDiffOp_one`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_periodicMobilityDiffOp_mulVec`,
  `NumericalAnalysis.DiscreteVariational.isSymm_periodicMobilityDiffOp`,
  `NumericalAnalysis.DiscreteVariational.posSemidef_periodicMobilityDiffOp`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_periodicMobilityDiffOp_nonneg`,
  `NumericalAnalysis.DiscreteVariational.abs_discreteInner_periodicMobilityDiffOp_le`,
  `NumericalAnalysis.DiscreteVariational.sum_periodicMobilityDiffOp_mulVec`,
  `NumericalAnalysis.DiscreteVariational.periodicMobilityDiffOp_mulVec_const`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_periodicMobilityDiffOp_self_le`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_periodicGradSqAvg_sub`,
  `NumericalAnalysis.DiscreteVariational.half_sum_periodicGradSqAvg_sub`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_periodicCenteredDiff_add_comm`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_periodicCenteredDiff_eq_zero`.
* `NumericalAnalysis.DiscreteVariational.neumannForwardDiff`,
  `NumericalAnalysis.DiscreteVariational.neumannGradSqAvg`,
  `NumericalAnalysis.DiscreteVariational.sum_neumannGradSqAvg_mul_eq`,
  `NumericalAnalysis.DiscreteVariational.neumannMobilityDiffOp`,
  `NumericalAnalysis.DiscreteVariational.neumannCenteredDiffEven`,
  `NumericalAnalysis.DiscreteVariational.neumannCenteredDiffOdd`,
  `NumericalAnalysis.DiscreteVariational.neumannMobilityDiffOp_mulVec`,
  `NumericalAnalysis.DiscreteVariational.neumannMobilityDiffOp_one`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_neumannMobilityDiffOp_mulVec`,
  `NumericalAnalysis.DiscreteVariational.isSymm_neumannMobilityDiffOp`,
  `NumericalAnalysis.DiscreteVariational.posSemidef_neumannMobilityDiffOp`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_neumannMobilityDiffOp_nonneg`,
  `NumericalAnalysis.DiscreteVariational.abs_discreteInner_neumannMobilityDiffOp_le`,
  `NumericalAnalysis.DiscreteVariational.sum_neumannMobilityDiffOp_mulVec`,
  `NumericalAnalysis.DiscreteVariational.neumannMobilityDiffOp_mulVec_const`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_neumannMobilityDiffOp_self_le`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_neumannGradSqAvg_sub`,
  `NumericalAnalysis.DiscreteVariational.half_sum_neumannGradSqAvg_sub`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_neumannCenteredDiff_add_comm`,
  `NumericalAnalysis.DiscreteVariational.discreteInner_neumannCenteredDiff_eq_zero`.

## References

* Jizu Huang, Chao Yang, *Parallel energy stable phase field simulations of Ni-based alloys
  system*, arXiv:2209.08001 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace NumericalAnalysis.DiscreteVariational

/-! ### 1. Discrete $h$-Weighted Inner Product and Norm -/

section DiscreteInner

/-- Discrete mesh-weighted $L^2$ inner product $\langle u, v \rangle_{\Delta x} =
\sum_{i \in \iota} u_i v_i \Delta x$ on an arbitrary finite grid `ι`. -/
@[expose] def discreteInner {ι : Type*} [Fintype ι] (dx : ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * v i * dx

/-- Definitional unfolding of `discreteInner`. -/
theorem discreteInner_def {ι : Type*} [Fintype ι] (dx : ℝ) (u v : ι → ℝ) :
    discreteInner dx u v = ∑ i : ι, u i * v i * dx :=
  rfl

/-- Component sum formula for `discreteInner`. -/
@[simp, grind =]
theorem discreteInner_apply {ι : Type*} [Fintype ι] (dx : ℝ) (u v : ι → ℝ) :
    discreteInner dx u v = ∑ i : ι, u i * v i * dx :=
  rfl

/-- Symmetry of `discreteInner`: $\langle u, v \rangle_{\Delta x} =
\langle v, u \rangle_{\Delta x}$. -/
theorem discreteInner_comm {ι : Type*} [Fintype ι] (dx : ℝ) (u v : ι → ℝ) :
    discreteInner dx u v = discreteInner dx v u := by
  simp only [discreteInner_apply]
  refine Finset.sum_congr rfl fun i _hi ↦ ?_
  ring

/-- Euclidean dot-product form of `discreteInner`:
$\langle u, v \rangle_{\Delta x} = (u \cdot v) \Delta x$. -/
theorem discreteInner_eq_dotProduct_mul {ι : Type*} [Fintype ι] (dx : ℝ) (u v : ι → ℝ) :
    discreteInner dx u v = dotProduct u v * dx := by
  simp only [discreteInner_apply, dotProduct, Finset.sum_mul]

/-- Left zero law for `discreteInner`. -/
theorem discreteInner_zero_left {ι : Type*} [Fintype ι] (dx : ℝ) (v : ι → ℝ) :
    discreteInner dx 0 v = 0 := by
  simp

/-- Right zero law for `discreteInner`. -/
theorem discreteInner_zero_right {ι : Type*} [Fintype ι] (dx : ℝ) (u : ι → ℝ) :
    discreteInner dx u 0 = 0 := by
  simp

/-- Left additivity of `discreteInner`. -/
theorem discreteInner_add_left {ι : Type*} [Fintype ι] (dx : ℝ) (u₁ u₂ v : ι → ℝ) :
    discreteInner dx (u₁ + u₂) v = discreteInner dx u₁ v + discreteInner dx u₂ v := by
  simp only [discreteInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `discreteInner`. -/
theorem discreteInner_add_right {ι : Type*} [Fintype ι] (dx : ℝ) (u v₁ v₂ : ι → ℝ) :
    discreteInner dx u (v₁ + v₂) = discreteInner dx u v₁ + discreteInner dx u v₂ := by
  rw [discreteInner_comm, discreteInner_add_left, discreteInner_comm dx v₁ u,
    discreteInner_comm dx v₂ u]

/-- Left subtraction linearity of `discreteInner`. -/
theorem discreteInner_sub_left {ι : Type*} [Fintype ι] (dx : ℝ) (u₁ u₂ v : ι → ℝ) :
    discreteInner dx (u₁ - u₂) v = discreteInner dx u₁ v - discreteInner dx u₂ v := by
  simp only [discreteInner_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `discreteInner`. -/
theorem discreteInner_sub_right {ι : Type*} [Fintype ι] (dx : ℝ) (u v₁ v₂ : ι → ℝ) :
    discreteInner dx u (v₁ - v₂) = discreteInner dx u v₁ - discreteInner dx u v₂ := by
  rw [discreteInner_comm, discreteInner_sub_left, discreteInner_comm dx v₁ u,
    discreteInner_comm dx v₂ u]

/-- Left negation linearity of `discreteInner`. -/
theorem discreteInner_neg_left {ι : Type*} [Fintype ι] (dx : ℝ) (u v : ι → ℝ) :
    discreteInner dx (-u) v = -discreteInner dx u v := by
  simp only [discreteInner_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Right negation linearity of `discreteInner`. -/
theorem discreteInner_neg_right {ι : Type*} [Fintype ι] (dx : ℝ) (u v : ι → ℝ) :
    discreteInner dx u (-v) = -discreteInner dx u v := by
  rw [discreteInner_comm, discreteInner_neg_left, discreteInner_comm]

/-- Left scalar homogeneity of `discreteInner`. -/
theorem discreteInner_smul_left {ι : Type*} [Fintype ι] (dx c : ℝ) (u v : ι → ℝ) :
    discreteInner dx (c • u) v = c * discreteInner dx u v := by
  simp only [discreteInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _hi ↦ ?_
  ring

/-- Right scalar homogeneity of `discreteInner`. -/
theorem discreteInner_smul_right {ι : Type*} [Fintype ι] (dx c : ℝ) (u v : ι → ℝ) :
    discreteInner dx u (c • v) = c * discreteInner dx u v := by
  rw [discreteInner_comm, discreteInner_smul_left, discreteInner_comm]

/-- Nonnegativity of `discreteInner dx u u` whenever `0 ≤ dx`. -/
theorem discreteInner_self_nonneg {ι : Type*} [Fintype ι] {dx : ℝ} (hdx : 0 ≤ dx)
    (u : ι → ℝ) : 0 ≤ discreteInner dx u u := by
  rw [discreteInner_apply]
  exact Finset.sum_nonneg fun i _hi ↦ mul_nonneg (mul_self_nonneg (u i)) hdx

/-- Squared discrete $h$-weighted $L^2$ norm $\|u\|_{\Delta x}^2 =
\langle u, u \rangle_{\Delta x} = \sum_{i \in \iota} u_i^2 \Delta x$. -/
@[expose] def discreteNormSq {ι : Type*} [Fintype ι] (dx : ℝ) (u : ι → ℝ) : ℝ :=
  discreteInner dx u u

/-- Definitional unfolding of `discreteNormSq`. -/
theorem discreteNormSq_def {ι : Type*} [Fintype ι] (dx : ℝ) (u : ι → ℝ) :
    discreteNormSq dx u = discreteInner dx u u :=
  rfl

/-- Component sum formula for `discreteNormSq`. -/
@[simp, grind =]
theorem discreteNormSq_apply {ι : Type*} [Fintype ι] (dx : ℝ) (u : ι → ℝ) :
    discreteNormSq dx u = ∑ i : ι, u i ^ 2 * dx := by
  simp only [discreteNormSq_def, discreteInner_apply, sq]

/-- Nonnegativity of `discreteNormSq dx u` whenever `0 ≤ dx`. -/
theorem discreteNormSq_nonneg {ι : Type*} [Fintype ι] {dx : ℝ} (hdx : 0 ≤ dx)
    (u : ι → ℝ) : 0 ≤ discreteNormSq dx u :=
  discreteInner_self_nonneg hdx u

/-- Positive definiteness of `discreteNormSq dx` whenever `0 < dx`. -/
theorem discreteNormSq_eq_zero_iff {ι : Type*} [Fintype ι] {dx : ℝ} (hdx : 0 < dx)
    (u : ι → ℝ) : discreteNormSq dx u = 0 ↔ u = 0 := by
  rw [discreteNormSq_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _hi ↦ mul_nonneg (sq_nonneg (u i)) hdx.le)]
  constructor
  · intro h
    ext i
    rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with hui | hdx0
    · exact sq_eq_zero_iff.mp hui
    · exact absurd hdx0 hdx.ne'
  · intro hu i _hi
    simp [hu]

/-- Zero law for `discreteNormSq`. -/
theorem discreteNormSq_zero {ι : Type*} [Fintype ι] (dx : ℝ) :
    discreteNormSq dx (0 : ι → ℝ) = 0 := by
  simp

/-- Negation invariance of `discreteNormSq`. -/
theorem discreteNormSq_neg {ι : Type*} [Fintype ι] (dx : ℝ) (u : ι → ℝ) :
    discreteNormSq dx (-u) = discreteNormSq dx u := by
  simp only [discreteNormSq_def, discreteInner_neg_left, discreteInner_neg_right, neg_neg]

/-- Quadratic scaling of `discreteNormSq`. -/
theorem discreteNormSq_smul {ι : Type*} [Fintype ι] (dx c : ℝ) (u : ι → ℝ) :
    discreteNormSq dx (c • u) = c ^ 2 * discreteNormSq dx u := by
  rw [discreteNormSq_def, discreteInner_smul_left, discreteInner_smul_right, sq, mul_assoc,
    ← discreteNormSq_def]

/-- Squared discrete Cauchy–Schwarz inequality:
$\langle u, v \rangle_{\Delta x}^2 \le \|u\|_{\Delta x}^2 \|v\|_{\Delta x}^2$. -/
theorem discreteInner_sq_le {ι : Type*} [Fintype ι] (dx : ℝ) (u v : ι → ℝ) :
    discreteInner dx u v ^ 2 ≤ discreteNormSq dx u * discreteNormSq dx v := by
  have hcs : (∑ i : ι, u i * v i) ^ 2 ≤ (∑ i : ι, u i ^ 2) * (∑ i : ι, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hscaled := mul_le_mul_of_nonneg_left hcs (sq_nonneg dx)
  have hlhs : discreteInner dx u v ^ 2 = dx ^ 2 * (∑ i : ι, u i * v i) ^ 2 := by
    rw [discreteInner_apply, ← Finset.sum_mul]
    ring
  have hrhs :
      discreteNormSq dx u * discreteNormSq dx v =
        dx ^ 2 * ((∑ i : ι, u i ^ 2) * (∑ i : ι, v i ^ 2)) := by
    rw [discreteNormSq_apply, discreteNormSq_apply, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  linarith

/-- Discrete Cauchy–Schwarz inequality in square-root norm form: for `0 ≤ dx`,
$|\langle u, v \rangle_{\Delta x}| \le \sqrt{\|u\|_{\Delta x}^2} \sqrt{\|v\|_{\Delta x}^2}$. -/
theorem abs_discreteInner_le {ι : Type*} [Fintype ι] {dx : ℝ} (hdx : 0 ≤ dx)
    (u v : ι → ℝ) :
    |discreteInner dx u v| ≤
      Real.sqrt (discreteNormSq dx u) * Real.sqrt (discreteNormSq dx v) := by
  have hsq := Real.sqrt_le_sqrt (discreteInner_sq_le dx u v)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (discreteNormSq_nonneg hdx u)] at hsq
  exact hsq

end DiscreteInner

private lemma posSemidef_dotProduct_mulVec_sq_le {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x y : ι → ℝ) :
    (x ⬝ᵥ (A *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  by_cases hy : y ⬝ᵥ (A *ᵥ y) = 0
  · have hAy : A *ᵥ y = 0 :=
      hA.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hy)
    simp [hAy]
  · have hyy : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg y
    have hyy_pos : 0 < y ⬝ᵥ (A *ᵥ y) := lt_of_le_of_ne hyy (Ne.symm hy)
    set a := x ⬝ᵥ (A *ᵥ x)
    set b := x ⬝ᵥ (A *ᵥ y)
    set c := y ⬝ᵥ (A *ᵥ y)
    have hT : Aᵀ = A := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hsym : y ⬝ᵥ (A *ᵥ x) = b := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
    have hnn := hA.dotProduct_mulVec_nonneg (c • x - b • y)
    simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hnn
    have hquad : 0 ≤ c * (a * c - b ^ 2) := by
      calc
        0 ≤ c * (c * a - b * b) - b * (c * b - b * c) := by
          simpa only [a, b, c, hsym] using hnn
        _ = c * (a * c - b ^ 2) := by ring
    have hsub : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hquad hyy_pos
    linarith

private lemma posSemidef_abs_discreteInner_mulVec_le {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (dx : ℝ) (x y : ι → ℝ) :
    |discreteInner dx x (A *ᵥ y)| ^ 2 ≤
      discreteInner dx x (A *ᵥ x) * discreteInner dx y (A *ᵥ y) := by
  rw [sq_abs, discreteInner_eq_dotProduct_mul, discreteInner_eq_dotProduct_mul,
    discreteInner_eq_dotProduct_mul]
  have hscaled := mul_le_mul_of_nonneg_right (posSemidef_dotProduct_mulVec_sq_le hA x y)
    (sq_nonneg dx)
  linarith

/-! ### 2. Periodic 1D Operators on `ZMod N` -/

section PeriodicMobilityDiffusion

/-- Periodic forward finite-difference quotient `(φ (i + 1) - φ i) / dx` on `ZMod N`. -/
@[expose] noncomputable def periodicForwardDiff {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) :
    ℝ :=
  (φ (i + 1) - φ i) / dx

/-- Definitional unfolding of `periodicForwardDiff`. -/
theorem periodicForwardDiff_def {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) :
    periodicForwardDiff dx φ = fun i ↦ (φ (i + 1) - φ i) / dx :=
  rfl

/-- Component formula for `periodicForwardDiff`. -/
@[simp, grind =]
theorem periodicForwardDiff_apply {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) :
    periodicForwardDiff dx φ i = (φ (i + 1) - φ i) / dx :=
  rfl

/-- Relation between `periodicForwardDiff` and `Matrix.periodicDiffMatrix`:
`periodicForwardDiff dx φ i = (Matrix.periodicDiffMatrix N *ᵥ φ) i / dx`. -/
theorem periodicForwardDiff_eq_periodicDiffMatrix_mulVec_div {N : ℕ} [NeZero N]
    (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) :
    periodicForwardDiff dx φ i = (Matrix.periodicDiffMatrix N *ᵥ φ) i / dx := by
  rw [periodicForwardDiff_apply, Matrix.periodicDiffMatrix_mulVec]

/-- Periodic backward finite-difference quotient `(φ i - φ (i - 1)) / dx` on `ZMod N`. -/
@[expose] noncomputable def periodicBackwardDiff {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) :
    ℝ :=
  (φ i - φ (i - 1)) / dx

/-- Definitional unfolding of `periodicBackwardDiff`. -/
theorem periodicBackwardDiff_def {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) :
    periodicBackwardDiff dx φ = fun i ↦ (φ i - φ (i - 1)) / dx :=
  rfl

/-- Component formula for `periodicBackwardDiff`. -/
@[simp, grind =]
theorem periodicBackwardDiff_apply {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) :
    periodicBackwardDiff dx φ i = (φ i - φ (i - 1)) / dx :=
  rfl

/-- Shift identity relating `periodicBackwardDiff` and `periodicForwardDiff`:
`periodicBackwardDiff dx φ i = periodicForwardDiff dx φ (i - 1)`. -/
theorem periodicBackwardDiff_eq_periodicForwardDiff_sub {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ)
    (i : ZMod N) :
    periodicBackwardDiff dx φ i = periodicForwardDiff dx φ (i - 1) := by
  rw [periodicBackwardDiff_apply, periodicForwardDiff_apply, sub_add_cancel]

/-- Periodic centered finite-difference quotient `(φ (i + 1) - φ (i - 1)) / (2 * dx)` on
`ZMod N`. -/
@[expose] noncomputable def periodicCenteredDiff {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) :
    ℝ :=
  (φ (i + 1) - φ (i - 1)) / (2 * dx)

/-- Definitional unfolding of `periodicCenteredDiff`. -/
theorem periodicCenteredDiff_def {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) :
    periodicCenteredDiff dx φ = fun i ↦ (φ (i + 1) - φ (i - 1)) / (2 * dx) :=
  rfl

/-- Component formula for `periodicCenteredDiff`. -/
@[simp, grind =]
theorem periodicCenteredDiff_apply {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) :
    periodicCenteredDiff dx φ i = (φ (i + 1) - φ (i - 1)) / (2 * dx) :=
  rfl

/-- Average-of-one-sided form of `periodicCenteredDiff`. -/
theorem periodicCenteredDiff_eq_avg {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) :
    periodicCenteredDiff dx φ i =
      (periodicForwardDiff dx φ i + periodicBackwardDiff dx φ i) / 2 := by
  rw [periodicCenteredDiff_apply, periodicForwardDiff_apply, periodicBackwardDiff_apply]
  ring

/-- Periodic nodal squared-gradient average
`(periodicForwardDiff dx φ i ^ 2 + periodicBackwardDiff dx φ i ^ 2) / 2` on `ZMod N`. -/
@[expose] noncomputable def periodicGradSqAvg {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (periodicForwardDiff dx φ i ^ 2 + periodicBackwardDiff dx φ i ^ 2) / 2

/-- Definitional unfolding of `periodicGradSqAvg`. -/
theorem periodicGradSqAvg_def {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) :
    periodicGradSqAvg dx φ =
      fun i ↦ (periodicForwardDiff dx φ i ^ 2 + periodicBackwardDiff dx φ i ^ 2) / 2 :=
  rfl

/-- Component formula for `periodicGradSqAvg`. -/
@[simp, grind =]
theorem periodicGradSqAvg_apply {N : ℕ} (dx : ℝ) (φ : ZMod N → ℝ) (i : ZMod N) :
    periodicGradSqAvg dx φ i =
      (periodicForwardDiff dx φ i ^ 2 + periodicBackwardDiff dx φ i ^ 2) / 2 :=
  rfl

/-- Exact summation identity: the weighted sum of `periodicGradSqAvg dx φ` equals the weighted
sum of squared periodic forward differences. -/
theorem sum_periodicGradSqAvg_mul_eq (N : ℕ) [NeZero N] (dx : ℝ) (φ : ZMod N → ℝ) :
    ∑ i : ZMod N, periodicGradSqAvg dx φ i * dx =
      ∑ i : ZMod N, periodicForwardDiff dx φ i ^ 2 * dx := by
  simp only [periodicGradSqAvg_apply, periodicBackwardDiff_eq_periodicForwardDiff_sub,
    div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib]
  have hshift :
      ∑ i : ZMod N, periodicForwardDiff dx φ (i - 1) ^ 2 * dx =
        ∑ i : ZMod N, periodicForwardDiff dx φ i ^ 2 * dx :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ periodicForwardDiff dx φ i ^ 2 * dx)
  rw [hshift]
  ring

/-- Variable-mobility 1D periodic diffusion operator on `ZMod N`:
$L_{\mathrm{per}}(M) = (\Delta x^2)^{-1} D_N^\top \mathrm{diag}(M) D_N$. -/
@[expose] noncomputable def periodicMobilityDiffOp (N : ℕ) [NeZero N] (dx : ℝ) (M : ZMod N → ℝ) :
    Matrix (ZMod N) (ZMod N) ℝ :=
  (dx ^ 2)⁻¹ • ((Matrix.periodicDiffMatrix N)ᵀ * Matrix.diagonal M * Matrix.periodicDiffMatrix N)

/-- Definitional unfolding of `periodicMobilityDiffOp`. -/
theorem periodicMobilityDiffOp_def (N : ℕ) [NeZero N] (dx : ℝ) (M : ZMod N → ℝ) :
    periodicMobilityDiffOp N dx M =
      (dx ^ 2)⁻¹ •
        ((Matrix.periodicDiffMatrix N)ᵀ * Matrix.diagonal M * Matrix.periodicDiffMatrix N) :=
  rfl

private lemma periodicDiffMatrix_transpose_mulVec_aux (N : ℕ) [NeZero N] (y : ZMod N → ℝ)
    (i : ZMod N) :
    ((Matrix.periodicDiffMatrix N)ᵀ *ᵥ y) i = y (i - 1) - y i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.periodicDiffMatrix_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have h1 : (∑ x : ZMod N, if i = x + 1 then y x else 0) = y (i - 1) := by
    have hiff : ∀ x : ZMod N, (i = x + 1) ↔ (x = i - 1) := fun x ↦
      ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
    simp_rw [hiff]
    simp
  simp [h1]

/-- Exact flux-difference stencil of `periodicMobilityDiffOp N dx M` on a grid vector `φ` for
`dx ≠ 0`: `(L *ᵥ φ) i = -(M i * D_x^+ φ i - M (i - 1) * D_x^- φ i) / dx`. -/
theorem periodicMobilityDiffOp_mulVec (N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (M φ : ZMod N → ℝ) (i : ZMod N) :
    (periodicMobilityDiffOp N dx M *ᵥ φ) i =
      -(M i * periodicForwardDiff dx φ i - M (i - 1) * periodicBackwardDiff dx φ i) / dx := by
  rw [periodicMobilityDiffOp_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    periodicDiffMatrix_transpose_mulVec_aux, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, Matrix.periodicDiffMatrix_mulVec, Matrix.periodicDiffMatrix_mulVec,
    sub_add_cancel, periodicForwardDiff_apply, periodicBackwardDiff_apply]
  field_simp [hdx]
  ring

/-- Uniform entry formula for `periodicMobilityDiffOp N dx M`, valid for all `N` with `[NeZero N]`
(including `N = 1` and `N = 2`). -/
@[simp, grind =]
theorem periodicMobilityDiffOp_apply (N : ℕ) [NeZero N] (dx : ℝ) (M : ZMod N → ℝ)
    (i j : ZMod N) :
    periodicMobilityDiffOp N dx M i j =
      (dx ^ 2)⁻¹ *
        ((if j = i then M i + M (i - 1) else 0) -
          (if j = i + 1 then M i else 0) -
          (if j = i - 1 then M (i - 1) else 0)) := by
  have hcol :
      (periodicMobilityDiffOp N dx M *ᵥ Pi.single j (1 : ℝ)) i =
        periodicMobilityDiffOp N dx M i j := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← hcol, periodicMobilityDiffOp_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    periodicDiffMatrix_transpose_mulVec_aux, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
    Matrix.periodicDiffMatrix_mulVec, Matrix.periodicDiffMatrix_mulVec, sub_add_cancel]
  simp only [Pi.single_apply, eq_comm (a := j)]
  split_ifs <;> ring

/-- With unit step `dx = 1` and constant unit mobility `M = fun _ ↦ 1`, `periodicMobilityDiffOp`
recovers `Matrix.periodicLaplacian N`. -/
theorem periodicMobilityDiffOp_one (N : ℕ) [NeZero N] :
    periodicMobilityDiffOp N 1 (fun _ ↦ 1) = Matrix.periodicLaplacian N := by
  rw [periodicMobilityDiffOp_def, Matrix.periodicLaplacian_def]
  simp

/-- **Exact periodic summation by parts** without any factor of $1/2$: for `dx ≠ 0`,
$\langle \varphi, L_{\mathrm{per}}(M)\psi \rangle_{\Delta x} =
\sum_i M_i (D_x^+ \varphi)_i (D_x^+ \psi)_i \Delta x$. -/
theorem discreteInner_periodicMobilityDiffOp_mulVec (N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (M φ ψ : ZMod N → ℝ) :
    discreteInner dx φ (periodicMobilityDiffOp N dx M *ᵥ ψ) =
      ∑ i : ZMod N, M i * periodicForwardDiff dx φ i * periodicForwardDiff dx ψ i * dx := by
  rw [discreteInner_eq_dotProduct_mul, periodicMobilityDiffOp_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.periodicDiffMatrix_mulVec,
    periodicForwardDiff_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _hi ↦ ?_
  field_simp [hdx]

/-- `periodicMobilityDiffOp N dx M` is symmetric for every `dx : ℝ` and `M`. -/
theorem isSymm_periodicMobilityDiffOp (N : ℕ) [NeZero N] (dx : ℝ) (M : ZMod N → ℝ) :
    (periodicMobilityDiffOp N dx M).IsSymm := by
  rw [Matrix.IsSymm, periodicMobilityDiffOp_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- `periodicMobilityDiffOp N dx M` is positive semidefinite whenever `∀ i, 0 ≤ M i`. -/
theorem posSemidef_periodicMobilityDiffOp (N : ℕ) [NeZero N] (dx : ℝ) {M : ZMod N → ℝ}
    (hM : ∀ i, 0 ≤ M i) : (periodicMobilityDiffOp N dx M).PosSemidef := by
  rw [periodicMobilityDiffOp_def]
  have hdiag : (Matrix.diagonal M).PosSemidef := Matrix.PosSemidef.diagonal hM
  have hconj :
      ((Matrix.periodicDiffMatrix N)ᵀ * Matrix.diagonal M *
        Matrix.periodicDiffMatrix N).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.conjTranspose_mul_mul_same (Matrix.periodicDiffMatrix N)
  exact hconj.smul (by positivity)

/-- Nonnegativity of the periodic variable-mobility quadratic form for `0 ≤ dx` and `M ≥ 0`. -/
theorem discreteInner_periodicMobilityDiffOp_nonneg (N : ℕ) [NeZero N] {dx : ℝ} (hdx : 0 ≤ dx)
    {M : ZMod N → ℝ} (hM : ∀ i, 0 ≤ M i) (φ : ZMod N → ℝ) :
    0 ≤ discreteInner dx φ (periodicMobilityDiffOp N dx M *ᵥ φ) := by
  rw [discreteInner_eq_dotProduct_mul]
  have hnn : 0 ≤ φ ⬝ᵥ (periodicMobilityDiffOp N dx M *ᵥ φ) := by
    simpa only [star_trivial] using
      (posSemidef_periodicMobilityDiffOp N dx hM).dotProduct_mulVec_nonneg φ
  exact mul_nonneg hnn hdx

/-- Cauchy–Schwarz inequality for the periodic variable-mobility bilinear form:
whenever `∀ i, 0 ≤ M i`,
$|\langle \varphi, L \psi \rangle_{\Delta x}|^2 \le
\langle \varphi, L \varphi \rangle_{\Delta x} \langle \psi, L \psi \rangle_{\Delta x}$. -/
theorem abs_discreteInner_periodicMobilityDiffOp_le (N : ℕ) [NeZero N] (dx : ℝ)
    {M : ZMod N → ℝ} (hM : ∀ i, 0 ≤ M i) (φ ψ : ZMod N → ℝ) :
    |discreteInner dx φ (periodicMobilityDiffOp N dx M *ᵥ ψ)| ^ 2 ≤
      discreteInner dx φ (periodicMobilityDiffOp N dx M *ᵥ φ) *
        discreteInner dx ψ (periodicMobilityDiffOp N dx M *ᵥ ψ) :=
  posSemidef_abs_discreteInner_mulVec_le (posSemidef_periodicMobilityDiffOp N dx hM) dx φ ψ

/-- Discrete mass conservation for `periodicMobilityDiffOp N dx M`:
$\sum_i (L_{\mathrm{per}}(M) \varphi)_i \Delta x = 0$. -/
theorem sum_periodicMobilityDiffOp_mulVec (N : ℕ) [NeZero N] (dx : ℝ) (M φ : ZMod N → ℝ) :
    ∑ i : ZMod N, (periodicMobilityDiffOp N dx M *ᵥ φ) i * dx = 0 := by
  rw [periodicMobilityDiffOp_def, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  simp_rw [Pi.smul_apply, smul_eq_mul, periodicDiffMatrix_transpose_mulVec_aux, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  set y : ZMod N → ℝ :=
    (Matrix.diagonal M * Matrix.periodicDiffMatrix N) *ᵥ φ
  have hshift : ∑ i : ZMod N, y (i - 1) = ∑ i : ZMod N, y i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) y
  rw [hshift, sub_self, mul_zero, zero_mul]

/-- Constant grid functions lie in the kernel of `periodicMobilityDiffOp N dx M`. -/
theorem periodicMobilityDiffOp_mulVec_const (N : ℕ) [NeZero N] (dx : ℝ) (M : ZMod N → ℝ)
    (c : ℝ) :
    periodicMobilityDiffOp N dx M *ᵥ (fun _ ↦ c) = 0 := by
  rw [periodicMobilityDiffOp_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hdiff : Matrix.periodicDiffMatrix N *ᵥ (fun _ ↦ c) = 0 := by
    ext i
    rw [Matrix.periodicDiffMatrix_mulVec, Pi.zero_apply, sub_self]
  rw [hdiff, Matrix.mulVec_zero, smul_zero]

/-- $L^2$-to-energy spectral bound for `periodicMobilityDiffOp N dx M`: if `0 < dx` and
`∀ i, 0 ≤ M i ∧ M i ≤ M_max`, then
$\|L_{\mathrm{per}}(M)\varphi\|_{\Delta x}^2 \le
\frac{4 M_{\max}}{\Delta x^2} \langle \varphi, L_{\mathrm{per}}(M)\varphi \rangle_{\Delta x}$. -/
theorem discreteInner_periodicMobilityDiffOp_self_le (N : ℕ) [NeZero N] {dx : ℝ}
    (hdx : 0 < dx) {M : ZMod N → ℝ} {M_max : ℝ}
    (hM : ∀ i, 0 ≤ M i ∧ M i ≤ M_max) (φ : ZMod N → ℝ) :
    discreteNormSq dx (periodicMobilityDiffOp N dx M *ᵥ φ) ≤
      (4 * M_max / dx ^ 2) * discreteInner dx φ (periodicMobilityDiffOp N dx M *ᵥ φ) := by
  have hdx_ne : dx ≠ 0 := hdx.ne'
  let g : ZMod N → ℝ := fun i ↦ M i * periodicForwardDiff dx φ i
  have hmul : ∀ i : ZMod N,
      (periodicMobilityDiffOp N dx M *ᵥ φ) i = (g (i - 1) - g i) / dx := fun i ↦ by
    rw [periodicMobilityDiffOp_mulVec N hdx_ne, periodicBackwardDiff_eq_periodicForwardDiff_sub]
    dsimp [g]
    ring
  have hpt : ∀ i : ZMod N,
      (g (i - 1) - g i) ^ 2 ≤ 2 * g (i - 1) ^ 2 + 2 * g i ^ 2 := fun i ↦ by
    nlinarith [sq_nonneg (g (i - 1) + g i)]
  have hsum_sq :
      ∑ i : ZMod N, (g (i - 1) - g i) ^ 2 * dx ≤ 4 * ∑ i : ZMod N, g i ^ 2 * dx := by
    have hle :
        ∑ i : ZMod N, (g (i - 1) - g i) ^ 2 * dx ≤
          ∑ i : ZMod N, (2 * g (i - 1) ^ 2 + 2 * g i ^ 2) * dx :=
      Finset.sum_le_sum fun i _hi ↦ mul_le_mul_of_nonneg_right (hpt i) hdx.le
    have hshift :
        ∑ i : ZMod N, g (i - 1) ^ 2 * dx = ∑ i : ZMod N, g i ^ 2 * dx :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ g i ^ 2 * dx)
    calc
      ∑ i : ZMod N, (g (i - 1) - g i) ^ 2 * dx
          ≤ ∑ i : ZMod N, (2 * g (i - 1) ^ 2 + 2 * g i ^ 2) * dx := hle
      _ = 2 * (∑ i : ZMod N, g (i - 1) ^ 2 * dx) + 2 * (∑ i : ZMod N, g i ^ 2 * dx) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * ∑ i : ZMod N, g i ^ 2 * dx := by rw [hshift]; ring
  have hmob :
      ∑ i : ZMod N, g i ^ 2 * dx ≤
        M_max * discreteInner dx φ (periodicMobilityDiffOp N dx M *ᵥ φ) := by
    rw [discreteInner_periodicMobilityDiffOp_mulVec N hdx_ne, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _hi ↦ ?_
    have hle : M i * M i ≤ M_max * M i := mul_le_mul_of_nonneg_right (hM i).2 (hM i).1
    have hnn : 0 ≤ periodicForwardDiff dx φ i ^ 2 * dx :=
      mul_nonneg (sq_nonneg _) hdx.le
    calc
      g i ^ 2 * dx = (M i * M i) * (periodicForwardDiff dx φ i ^ 2 * dx) := by
          dsimp [g]; ring
      _ ≤ (M_max * M i) * (periodicForwardDiff dx φ i ^ 2 * dx) :=
          mul_le_mul_of_nonneg_right hle hnn
      _ = M_max * (M i * periodicForwardDiff dx φ i * periodicForwardDiff dx φ i * dx) := by
          ring
  have hnorm :
      discreteNormSq dx (periodicMobilityDiffOp N dx M *ᵥ φ) =
        (dx ^ 2)⁻¹ * ∑ i : ZMod N, (g (i - 1) - g i) ^ 2 * dx := by
    rw [discreteNormSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _hi ↦ ?_
    rw [hmul i]
    field_simp [hdx_ne]
  rw [hnorm]
  calc
    (dx ^ 2)⁻¹ * ∑ i : ZMod N, (g (i - 1) - g i) ^ 2 * dx
        ≤ (dx ^ 2)⁻¹ * (4 * ∑ i : ZMod N, g i ^ 2 * dx) :=
        mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ ≤ (dx ^ 2)⁻¹ * (4 * (M_max * discreteInner dx φ (periodicMobilityDiffOp N dx M *ᵥ φ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmob (by positivity)) (by positivity)
    _ = (4 * M_max / dx ^ 2) * discreteInner dx φ (periodicMobilityDiffOp N dx M *ᵥ φ) := by
        ring

/-- **Periodic discrete gradient-energy variation identity**: for `dx ≠ 0`,
$\sum_i (\mathrm{gradSqAvg}(\varphi_1)_i - \mathrm{gradSqAvg}(\varphi_0)_i)\,\Delta x =
2 \langle L_{\mathrm{per}}(1) \frac{\varphi_1 + \varphi_0}{2},
\, \varphi_1 - \varphi_0 \rangle_{\Delta x}$. -/
theorem discreteInner_periodicGradSqAvg_sub (N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (φ₁ φ₀ : ZMod N → ℝ) :
    ∑ i : ZMod N, (periodicGradSqAvg dx φ₁ i - periodicGradSqAvg dx φ₀ i) * dx =
      2 * discreteInner dx
        (periodicMobilityDiffOp N dx (fun _ ↦ 1) *ᵥ (fun i ↦ (φ₁ i + φ₀ i) / 2))
        (fun i ↦ φ₁ i - φ₀ i) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, sum_periodicGradSqAvg_mul_eq]
  rw [discreteInner_comm, discreteInner_periodicMobilityDiffOp_mulVec N hdx, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _hi ↦ ?_
  simp only [one_mul, periodicForwardDiff_apply]
  ring

/-- Half-scaled periodic gradient-energy variation matching $\frac{1}{2} |\nabla \varphi|^2$:
for `dx ≠ 0`,
$\frac{1}{2} \sum_i (\mathrm{gradSqAvg}(\varphi_1)_i - \mathrm{gradSqAvg}(\varphi_0)_i)\,\Delta x
= \langle L_{\mathrm{per}}(1) \frac{\varphi_1 + \varphi_0}{2},
\, \varphi_1 - \varphi_0 \rangle_{\Delta x}$. -/
theorem half_sum_periodicGradSqAvg_sub (N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (φ₁ φ₀ : ZMod N → ℝ) :
    (1 / 2 : ℝ) * ∑ i : ZMod N, (periodicGradSqAvg dx φ₁ i - periodicGradSqAvg dx φ₀ i) * dx =
      discreteInner dx
        (periodicMobilityDiffOp N dx (fun _ ↦ 1) *ᵥ (fun i ↦ (φ₁ i + φ₀ i) / 2))
        (fun i ↦ φ₁ i - φ₀ i) := by
  rw [discreteInner_periodicGradSqAvg_sub N hdx]
  ring

/-- Skew-adjointness of `periodicCenteredDiff` under `discreteInner`:
$\langle D_x^c u, \sigma \rangle_{\Delta x} + \langle u, D_x^c \sigma \rangle_{\Delta x} = 0$. -/
theorem discreteInner_periodicCenteredDiff_add_comm (N : ℕ) [NeZero N] (dx : ℝ)
    (u σ : ZMod N → ℝ) :
    discreteInner dx (periodicCenteredDiff dx u) σ +
      discreteInner dx u (periodicCenteredDiff dx σ) = 0 := by
  simp only [discreteInner_apply, periodicCenteredDiff_apply]
  let c : ℝ := dx / (2 * dx)
  have h1 : ∀ i : ZMod N,
      (u (i + 1) - u (i - 1)) / (2 * dx) * σ i * dx =
        c * (u (i + 1) * σ i - u (i - 1) * σ i) := fun i ↦ by
    dsimp [c]; ring
  have h2 : ∀ i : ZMod N,
      u i * ((σ (i + 1) - σ (i - 1)) / (2 * dx)) * dx =
        c * (u i * σ (i + 1) - u i * σ (i - 1)) := fun i ↦ by
    dsimp [c]; ring
  simp_rw [h1, h2, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hs1 : ∑ i : ZMod N, u (i + 1) * σ i = ∑ i : ZMod N, u i * σ (i - 1) := by
    have hcomp := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i ↦ u i * σ (i - 1))
    simpa only [Equiv.coe_addRight, add_sub_cancel_right] using hcomp
  have hs2 : ∑ i : ZMod N, u (i - 1) * σ i = ∑ i : ZMod N, u i * σ (i + 1) := by
    have hcomp := Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ u i * σ (i + 1))
    simpa only [Equiv.subRight_apply, sub_add_cancel] using hcomp
  rw [hs1, hs2]
  ring

/-- Orthogonality corollary for `periodicCenteredDiff`: if `periodicCenteredDiff dx σ = 0`, then
$\langle D_x^c u, \sigma \rangle_{\Delta x} = 0$. -/
theorem discreteInner_periodicCenteredDiff_eq_zero (N : ℕ) [NeZero N] (dx : ℝ)
    (u : ZMod N → ℝ) {σ : ZMod N → ℝ} (hσ : periodicCenteredDiff dx σ = 0) :
    discreteInner dx (periodicCenteredDiff dx u) σ = 0 := by
  have h := discreteInner_periodicCenteredDiff_add_comm N dx u σ
  rw [hσ, discreteInner_zero_right, add_zero] at h
  exact h

end PeriodicMobilityDiffusion

/-! ### 3. Neumann 1D Operators on `Fin N` -/

section NeumannMobilityDiffusion

/-- Neumann forward face difference quotient `(φ (i + 1) - φ i) / dx` on `Fin (N - 1)`. -/
@[expose] noncomputable def neumannForwardDiff {N : ℕ} (dx : ℝ) (φ : Fin N → ℝ)
    (i : Fin (N - 1)) : ℝ :=
  (φ ⟨i.val + 1, by omega⟩ - φ ⟨i.val, by omega⟩) / dx

/-- Definitional unfolding of `neumannForwardDiff`. -/
theorem neumannForwardDiff_def {N : ℕ} (dx : ℝ) (φ : Fin N → ℝ) :
    neumannForwardDiff dx φ = fun i ↦ (φ ⟨i.val + 1, by omega⟩ - φ ⟨i.val, by omega⟩) / dx :=
  rfl

/-- Component formula for `neumannForwardDiff`. -/
@[simp, grind =]
theorem neumannForwardDiff_apply {N : ℕ} (dx : ℝ) (φ : Fin N → ℝ) (i : Fin (N - 1)) :
    neumannForwardDiff dx φ i = (φ ⟨i.val + 1, by omega⟩ - φ ⟨i.val, by omega⟩) / dx :=
  rfl

/-- Relation between `neumannForwardDiff` and `Matrix.neumannDiffMatrix`:
`neumannForwardDiff dx φ i = (Matrix.neumannDiffMatrix N *ᵥ φ) i / dx`. -/
theorem neumannForwardDiff_eq_neumannDiffMatrix_mulVec_div {N : ℕ} (dx : ℝ) (φ : Fin N → ℝ)
    (i : Fin (N - 1)) :
    neumannForwardDiff dx φ i = (Matrix.neumannDiffMatrix N *ᵥ φ) i / dx := by
  rw [neumannForwardDiff_apply, Matrix.neumannDiffMatrix_mulVec]

/-- Neumann nodal squared-gradient average on `Fin N` using homogeneous Neumann ghost reflection
($D_x^- \varphi_0 = 0$ and $D_x^+ \varphi_{N - 1} = 0$). -/
@[expose] noncomputable def neumannGradSqAvg {N : ℕ} (dx : ℝ) (φ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((if _hR : i.val + 1 < N then neumannForwardDiff dx φ ⟨i.val, by omega⟩ else 0) ^ 2 +
    (if _hL : 0 < i.val then neumannForwardDiff dx φ ⟨i.val - 1, by omega⟩ else 0) ^ 2) / 2

/-- Definitional unfolding of `neumannGradSqAvg`. -/
theorem neumannGradSqAvg_def {N : ℕ} (dx : ℝ) (φ : Fin N → ℝ) :
    neumannGradSqAvg dx φ = fun i ↦
      ((if _hR : i.val + 1 < N then neumannForwardDiff dx φ ⟨i.val, by omega⟩ else 0) ^ 2 +
        (if _hL : 0 < i.val then neumannForwardDiff dx φ ⟨i.val - 1, by omega⟩ else 0) ^ 2) / 2 :=
  rfl

/-- Component formula for `neumannGradSqAvg`. -/
@[simp, grind =]
theorem neumannGradSqAvg_apply {N : ℕ} (dx : ℝ) (φ : Fin N → ℝ) (i : Fin N) :
    neumannGradSqAvg dx φ i =
      ((if _hR : i.val + 1 < N then neumannForwardDiff dx φ ⟨i.val, by omega⟩ else 0) ^ 2 +
        (if _hL : 0 < i.val then neumannForwardDiff dx φ ⟨i.val - 1, by omega⟩ else 0) ^ 2) / 2 :=
  rfl

private lemma sum_fin_right_shift {N : ℕ} (f : Fin (N - 1) → ℝ) :
    ∑ i : Fin N, (if _hR : i.val + 1 < N then f ⟨i.val, by omega⟩ else 0) =
      ∑ k : Fin (N - 1), f k := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    split_ifs with hlast
    · simp at hlast
    · rw [add_zero]
      refine Finset.sum_congr rfl fun k _hk ↦ ?_
      split_ifs with hklt
      · congr 1
      · exact absurd (Nat.succ_lt_succ k.isLt) hklt

private lemma sum_fin_left_shift {N : ℕ} (f : Fin (N - 1) → ℝ) :
    ∑ i : Fin N, (if _hL : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) =
      ∑ k : Fin (N - 1), f k := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ]
    split_ifs with h0
    · simp at h0
    · rw [zero_add]
      refine Finset.sum_congr rfl fun k _hk ↦ ?_
      split_ifs with hkpos
      · congr 1
      · exact absurd (Nat.succ_pos k.val) hkpos

/-- Exact face-energy identity for `neumannGradSqAvg`:
$\sum_{i=0}^{N-1} \mathrm{neumannGradSqAvg}(\varphi)_i \Delta x =
\sum_{i=0}^{N-2} (D_x^+ \varphi_i)^2 \Delta x$. -/
theorem sum_neumannGradSqAvg_mul_eq (N : ℕ) (dx : ℝ) (φ : Fin N → ℝ) :
    ∑ i : Fin N, neumannGradSqAvg dx φ i * dx =
      ∑ i : Fin (N - 1), neumannForwardDiff dx φ i ^ 2 * dx := by
  have h1 :
      ∑ i : Fin N,
          (if _hR : i.val + 1 < N then neumannForwardDiff dx φ ⟨i.val, by omega⟩ else 0) ^ 2 * dx =
        ∑ k : Fin (N - 1), neumannForwardDiff dx φ k ^ 2 * dx := by
    have hpt : ∀ i : Fin N,
        (if _hR : i.val + 1 < N then neumannForwardDiff dx φ ⟨i.val, by omega⟩ else 0) ^ 2 * dx =
          if _hR : i.val + 1 < N then neumannForwardDiff dx φ ⟨i.val, by omega⟩ ^ 2 * dx else 0 :=
      fun i ↦ by split_ifs <;> ring
    simp_rw [hpt]
    exact sum_fin_right_shift (fun k ↦ neumannForwardDiff dx φ k ^ 2 * dx)
  have h2 :
      ∑ i : Fin N,
          (if _hL : 0 < i.val then neumannForwardDiff dx φ ⟨i.val - 1, by omega⟩ else 0) ^ 2 * dx =
        ∑ k : Fin (N - 1), neumannForwardDiff dx φ k ^ 2 * dx := by
    have hpt : ∀ i : Fin N,
        (if _hL : 0 < i.val then neumannForwardDiff dx φ ⟨i.val - 1, by omega⟩ else 0) ^ 2 * dx =
          if _hL : 0 < i.val then neumannForwardDiff dx φ ⟨i.val - 1, by omega⟩ ^ 2 * dx else 0 :=
      fun i ↦ by split_ifs <;> ring
    simp_rw [hpt]
    exact sum_fin_left_shift (fun k ↦ neumannForwardDiff dx φ k ^ 2 * dx)
  simp only [neumannGradSqAvg_apply, div_mul_eq_mul_div, ← Finset.sum_div, add_mul,
    Finset.sum_add_distrib, h1, h2]
  ring

/-- Variable-mobility 1D Neumann diffusion operator on `Fin N`:
$L_{\mathrm{Neu}}(M) = (\Delta x^2)^{-1} D_N^\top \mathrm{diag}(M) D_N$. -/
@[expose] noncomputable def neumannMobilityDiffOp (N : ℕ) (dx : ℝ) (M : Fin (N - 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (dx ^ 2)⁻¹ • ((Matrix.neumannDiffMatrix N)ᵀ * Matrix.diagonal M * Matrix.neumannDiffMatrix N)

/-- Definitional unfolding of `neumannMobilityDiffOp`. -/
theorem neumannMobilityDiffOp_def (N : ℕ) (dx : ℝ) (M : Fin (N - 1) → ℝ) :
    neumannMobilityDiffOp N dx M =
      (dx ^ 2)⁻¹ •
        ((Matrix.neumannDiffMatrix N)ᵀ * Matrix.diagonal M * Matrix.neumannDiffMatrix N) :=
  rfl

private lemma neumannDiffMatrix_transpose_mulVec_aux (N : ℕ) (w : Fin (N - 1) → ℝ)
    (i : Fin N) :
    ((Matrix.neumannDiffMatrix N)ᵀ *ᵥ w) i =
      (if _h1 : 0 < i.val then w ⟨i.val - 1, by omega⟩ else 0) -
        (if _h2 : i.val + 1 < N then w ⟨i.val, by omega⟩ else 0) := by
  have hpt : ∀ r : Fin (N - 1),
      Matrix.neumannDiffMatrix N r i * w r =
        (if i.val = r.val + 1 then w r else 0) - (if i.val = r.val then w r else 0) := fun r ↦ by
    simp only [Matrix.neumannDiffMatrix_apply]
    split_ifs <;> try omega
    all_goals ring
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [hpt, Finset.sum_sub_distrib]
  congr 1
  · split_ifs with h1
    · have heq : ∀ r : Fin (N - 1),
          (if i.val = r.val + 1 then w r else 0) = if r = ⟨i.val - 1, by omega⟩ then w r else 0 :=
        fun r ↦ by simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · exact Finset.sum_eq_zero fun r _hr ↦ by split_ifs <;> [omega; rfl]
  · split_ifs with h2
    · have heq : ∀ r : Fin (N - 1),
          (if i.val = r.val then w r else 0) = if r = ⟨i.val, by omega⟩ then w r else 0 :=
        fun r ↦ by simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · exact Finset.sum_eq_zero fun r _hr ↦ by split_ifs <;> [omega; rfl]

/-- Exact flux-difference stencil of `neumannMobilityDiffOp N dx M` on a grid vector `φ` for
`dx ≠ 0`. -/
theorem neumannMobilityDiffOp_mulVec (N : ℕ) {dx : ℝ} (hdx : dx ≠ 0)
    (M : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (i : Fin N) :
    (neumannMobilityDiffOp N dx M *ᵥ φ) i =
      -((if _hR : i.val + 1 < N then
          M ⟨i.val, by omega⟩ * neumannForwardDiff dx φ ⟨i.val, by omega⟩ else 0) -
        (if _hL : 0 < i.val then
          M ⟨i.val - 1, by omega⟩ * neumannForwardDiff dx φ ⟨i.val -
              1, by omega⟩ else 0)) / dx := by
  rw [neumannMobilityDiffOp_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    neumannDiffMatrix_transpose_mulVec_aux]
  simp only [Matrix.mulVec_diagonal, neumannForwardDiff_apply, Matrix.neumannDiffMatrix_mulVec]
  split_ifs <;> field_simp [hdx] <;> ring

/-- Uniform entry formula for `neumannMobilityDiffOp N dx M`, valid for all `N : ℕ`. -/
@[simp, grind =]
theorem neumannMobilityDiffOp_apply (N : ℕ) (dx : ℝ) (M : Fin (N - 1) → ℝ) (i j : Fin N) :
    neumannMobilityDiffOp N dx M i j =
      (dx ^ 2)⁻¹ *
        (if i = j then
          (if _hR : i.val + 1 < N then M ⟨i.val, by omega⟩ else 0) +
            (if _hL : 0 < i.val then M ⟨i.val - 1, by omega⟩ else 0)
        else if _h1 : i.val + 1 = j.val then -M ⟨i.val, by omega⟩
        else if _h2 : j.val + 1 = i.val then -M ⟨j.val, by omega⟩
        else 0) := by
  rw [neumannMobilityDiffOp_def, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mul_apply]
  have hterm : ∀ r : Fin (N - 1),
      ((Matrix.neumannDiffMatrix N)ᵀ * Matrix.diagonal M) i r *
        Matrix.neumannDiffMatrix N r j =
      M r * Matrix.neumannDiffMatrix N r i * Matrix.neumannDiffMatrix N r j := fun r ↦ by
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsplit : ∀ r : Fin (N - 1),
        M r * Matrix.neumannDiffMatrix N r i * Matrix.neumannDiffMatrix N r i =
          (if r.val = i.val then M r else 0) + (if r.val + 1 = i.val then M r else 0) := fun r ↦ by
      rw [Matrix.neumannDiffMatrix_apply]
      split_ifs <;> try omega
      all_goals ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · split_ifs with hR
      · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · simp
        · intro r _hr hne
          exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq) hne
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · exact Finset.sum_eq_zero fun r _hr ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hR
    · split_ifs with hL
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · simp [show i.val - 1 + 1 = i.val by omega]
        · intro r _hr hne
          exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by dsimp; omega)) hne
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · exact Finset.sum_eq_zero fun r _hr ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hL
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    split_ifs with h1 h2
    · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · simp only [Matrix.neumannDiffMatrix_apply]
        split_ifs <;> try omega
        ring
      · intro r _hr hne
        simp only [Matrix.neumannDiffMatrix_apply]
        have hne' : r.val ≠ i.val := fun h ↦ hne (Fin.ext h)
        split_ifs <;> try omega
        all_goals ring
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp only [Matrix.neumannDiffMatrix_apply]
        split_ifs <;> try omega
        ring
      · intro r _hr hne
        simp only [Matrix.neumannDiffMatrix_apply]
        have hne' : r.val ≠ j.val := fun h ↦ hne (Fin.ext h)
        split_ifs <;> try omega
        all_goals ring
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · exact Finset.sum_eq_zero fun r _hr ↦ by
        simp only [Matrix.neumannDiffMatrix_apply]
        split_ifs <;> try omega
        all_goals ring

/-- With unit step `dx = 1` and constant unit mobility `M = fun _ ↦ 1`, `neumannMobilityDiffOp`
recovers `Matrix.neumannLaplacian1D N`. -/
theorem neumannMobilityDiffOp_one (N : ℕ) :
    neumannMobilityDiffOp N 1 (fun _ ↦ 1) = Matrix.neumannLaplacian1D N := by
  rw [neumannMobilityDiffOp_def, Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff]
  simp

/-- **Exact Neumann summation by parts** without any factor of $1/2$: for `dx ≠ 0`,
$\langle \varphi, L_{\mathrm{Neu}}(M)\psi \rangle_{\Delta x} =
\sum_{i=0}^{N-2} M_i (D_x^+ \varphi)_i (D_x^+ \psi)_i \Delta x$. -/
theorem discreteInner_neumannMobilityDiffOp_mulVec (N : ℕ) {dx : ℝ} (hdx : dx ≠ 0)
    (M : Fin (N - 1) → ℝ) (φ ψ : Fin N → ℝ) :
    discreteInner dx φ (neumannMobilityDiffOp N dx M *ᵥ ψ) =
      ∑ i : Fin (N - 1), M i * neumannForwardDiff dx φ i * neumannForwardDiff dx ψ i * dx := by
  rw [discreteInner_eq_dotProduct_mul, neumannMobilityDiffOp_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.neumannDiffMatrix_mulVec,
    neumannForwardDiff_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _hi ↦ ?_
  field_simp [hdx]

/-- `neumannMobilityDiffOp N dx M` is symmetric for every `N : ℕ`, `dx : ℝ`, and `M`. -/
theorem isSymm_neumannMobilityDiffOp (N : ℕ) (dx : ℝ) (M : Fin (N - 1) → ℝ) :
    (neumannMobilityDiffOp N dx M).IsSymm := by
  rw [Matrix.IsSymm, neumannMobilityDiffOp_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- `neumannMobilityDiffOp N dx M` is positive semidefinite whenever `∀ i, 0 ≤ M i`. -/
theorem posSemidef_neumannMobilityDiffOp (N : ℕ) (dx : ℝ) {M : Fin (N - 1) → ℝ}
    (hM : ∀ i, 0 ≤ M i) : (neumannMobilityDiffOp N dx M).PosSemidef := by
  rw [neumannMobilityDiffOp_def]
  have hdiag : (Matrix.diagonal M).PosSemidef := Matrix.PosSemidef.diagonal hM
  have hconj :
      ((Matrix.neumannDiffMatrix N)ᵀ * Matrix.diagonal M *
        Matrix.neumannDiffMatrix N).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.conjTranspose_mul_mul_same (Matrix.neumannDiffMatrix N)
  exact hconj.smul (by positivity)

/-- Nonnegativity of the Neumann variable-mobility quadratic form for `0 ≤ dx` and `M ≥ 0`. -/
theorem discreteInner_neumannMobilityDiffOp_nonneg (N : ℕ) {dx : ℝ} (hdx : 0 ≤ dx)
    {M : Fin (N - 1) → ℝ} (hM : ∀ i, 0 ≤ M i) (φ : Fin N → ℝ) :
    0 ≤ discreteInner dx φ (neumannMobilityDiffOp N dx M *ᵥ φ) := by
  rw [discreteInner_eq_dotProduct_mul]
  have hnn : 0 ≤ φ ⬝ᵥ (neumannMobilityDiffOp N dx M *ᵥ φ) := by
    simpa only [star_trivial] using
      (posSemidef_neumannMobilityDiffOp N dx hM).dotProduct_mulVec_nonneg φ
  exact mul_nonneg hnn hdx

/-- Cauchy–Schwarz inequality for the Neumann variable-mobility bilinear form:
whenever `∀ i, 0 ≤ M i`,
$|\langle \varphi, L \psi \rangle_{\Delta x}|^2 \le
\langle \varphi, L \varphi \rangle_{\Delta x} \langle \psi, L \psi \rangle_{\Delta x}$. -/
theorem abs_discreteInner_neumannMobilityDiffOp_le (N : ℕ) (dx : ℝ)
    {M : Fin (N - 1) → ℝ} (hM : ∀ i, 0 ≤ M i) (φ ψ : Fin N → ℝ) :
    |discreteInner dx φ (neumannMobilityDiffOp N dx M *ᵥ ψ)| ^ 2 ≤
      discreteInner dx φ (neumannMobilityDiffOp N dx M *ᵥ φ) *
        discreteInner dx ψ (neumannMobilityDiffOp N dx M *ᵥ ψ) :=
  posSemidef_abs_discreteInner_mulVec_le (posSemidef_neumannMobilityDiffOp N dx hM) dx φ ψ

/-- Constant grid functions lie in the kernel of `neumannMobilityDiffOp N dx M`. -/
theorem neumannMobilityDiffOp_mulVec_const (N : ℕ) (dx : ℝ) (M : Fin (N - 1) → ℝ) (c : ℝ) :
    neumannMobilityDiffOp N dx M *ᵥ (fun _ ↦ c) = 0 := by
  rw [neumannMobilityDiffOp_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hdiff : Matrix.neumannDiffMatrix N *ᵥ (fun _ ↦ c) = 0 := by
    ext i
    rw [Matrix.neumannDiffMatrix_mulVec, Pi.zero_apply, sub_self]
  rw [hdiff, Matrix.mulVec_zero, smul_zero]

/-- Discrete mass conservation for `neumannMobilityDiffOp N dx M`:
$\sum_{i=0}^{N-1} (L_{\mathrm{Neu}}(M) \varphi)_i \Delta x = 0$. -/
theorem sum_neumannMobilityDiffOp_mulVec (N : ℕ) (dx : ℝ) (M : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) :
    ∑ i : Fin N, (neumannMobilityDiffOp N dx M *ᵥ φ) i * dx = 0 := by
  have hdot :
      ∑ i : Fin N, (neumannMobilityDiffOp N dx M *ᵥ φ) i =
        (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (neumannMobilityDiffOp N dx M *ᵥ φ) := by
    simp [dotProduct]
  have hzero : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (neumannMobilityDiffOp N dx M *ᵥ φ) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_neumannMobilityDiffOp N dx M).eq, neumannMobilityDiffOp_mulVec_const,
      zero_dotProduct]
  rw [← Finset.sum_mul, hdot, hzero, zero_mul]

/-- $L^2$-to-energy spectral bound for `neumannMobilityDiffOp N dx M`: if `0 < dx` and
`∀ i, 0 ≤ M i ∧ M i ≤ M_max`, then
$\|L_{\mathrm{Neu}}(M)\varphi\|_{\Delta x}^2 \le
\frac{4 M_{\max}}{\Delta x^2} \langle \varphi, L_{\mathrm{Neu}}(M)\varphi \rangle_{\Delta x}$. -/
theorem discreteInner_neumannMobilityDiffOp_self_le (N : ℕ) {dx : ℝ} (hdx : 0 < dx)
    {M : Fin (N - 1) → ℝ} {M_max : ℝ} (hM : ∀ i, 0 ≤ M i ∧ M i ≤ M_max)
    (φ : Fin N → ℝ) :
    discreteNormSq dx (neumannMobilityDiffOp N dx M *ᵥ φ) ≤
      (4 * M_max / dx ^ 2) * discreteInner dx φ (neumannMobilityDiffOp N dx M *ᵥ φ) := by
  have hdx_ne : dx ≠ 0 := hdx.ne'
  let g : Fin (N - 1) → ℝ := fun r ↦ M r * neumannForwardDiff dx φ r
  let gL : Fin N → ℝ := fun i ↦ if _hL : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0
  let gR : Fin N → ℝ := fun i ↦ if _hR : i.val + 1 < N then g ⟨i.val, by omega⟩ else 0
  have hmul : ∀ i : Fin N, (neumannMobilityDiffOp N dx M *ᵥ φ) i = (gL i - gR i) / dx :=
    fun i ↦ by
      rw [neumannMobilityDiffOp_mulVec N hdx_ne]
      dsimp [gL, gR, g]
      ring
  have hpt : ∀ i : Fin N, (gL i - gR i) ^ 2 ≤ 2 * gL i ^ 2 + 2 * gR i ^ 2 := fun i ↦ by
    nlinarith [sq_nonneg (gL i + gR i)]
  have hsumL : ∑ i : Fin N, gL i ^ 2 * dx = ∑ r : Fin (N - 1), g r ^ 2 * dx := by
    have hptL : ∀ i : Fin N,
        gL i ^ 2 * dx = if _hL : 0 < i.val then g ⟨i.val - 1, by omega⟩ ^ 2 * dx else 0 :=
      fun i ↦ by dsimp [gL]; split_ifs <;> ring
    simp_rw [hptL]
    exact sum_fin_left_shift (fun r ↦ g r ^ 2 * dx)
  have hsumR : ∑ i : Fin N, gR i ^ 2 * dx = ∑ r : Fin (N - 1), g r ^ 2 * dx := by
    have hptR : ∀ i : Fin N,
        gR i ^ 2 * dx = if _hR : i.val + 1 < N then g ⟨i.val, by omega⟩ ^ 2 * dx else 0 :=
      fun i ↦ by dsimp [gR]; split_ifs <;> ring
    simp_rw [hptR]
    exact sum_fin_right_shift (fun r ↦ g r ^ 2 * dx)
  have hsum_sq :
      ∑ i : Fin N, (gL i - gR i) ^ 2 * dx ≤ 4 * ∑ r : Fin (N - 1), g r ^ 2 * dx := by
    have hle :
        ∑ i : Fin N, (gL i - gR i) ^ 2 * dx ≤
          ∑ i : Fin N, (2 * gL i ^ 2 + 2 * gR i ^ 2) * dx :=
      Finset.sum_le_sum fun i _hi ↦ mul_le_mul_of_nonneg_right (hpt i) hdx.le
    calc
      ∑ i : Fin N, (gL i - gR i) ^ 2 * dx
          ≤ ∑ i : Fin N, (2 * gL i ^ 2 + 2 * gR i ^ 2) * dx := hle
      _ = 2 * (∑ i : Fin N, gL i ^ 2 * dx) + 2 * (∑ i : Fin N, gR i ^ 2 * dx) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * ∑ r : Fin (N - 1), g r ^ 2 * dx := by rw [hsumL, hsumR]; ring
  have hmob :
      ∑ r : Fin (N - 1), g r ^ 2 * dx ≤
        M_max * discreteInner dx φ (neumannMobilityDiffOp N dx M *ᵥ φ) := by
    rw [discreteInner_neumannMobilityDiffOp_mulVec N hdx_ne, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _hr ↦ ?_
    have hle : M r * M r ≤ M_max * M r := mul_le_mul_of_nonneg_right (hM r).2 (hM r).1
    have hnn : 0 ≤ neumannForwardDiff dx φ r ^ 2 * dx :=
      mul_nonneg (sq_nonneg _) hdx.le
    calc
      g r ^ 2 * dx = (M r * M r) * (neumannForwardDiff dx φ r ^ 2 * dx) := by
          dsimp [g]; ring
      _ ≤ (M_max * M r) * (neumannForwardDiff dx φ r ^ 2 * dx) :=
          mul_le_mul_of_nonneg_right hle hnn
      _ = M_max * (M r * neumannForwardDiff dx φ r * neumannForwardDiff dx φ r * dx) := by
          ring
  have hnorm :
      discreteNormSq dx (neumannMobilityDiffOp N dx M *ᵥ φ) =
        (dx ^ 2)⁻¹ * ∑ i : Fin N, (gL i - gR i) ^ 2 * dx := by
    rw [discreteNormSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _hi ↦ ?_
    rw [hmul i]
    field_simp [hdx_ne]
  rw [hnorm]
  calc
    (dx ^ 2)⁻¹ * ∑ i : Fin N, (gL i - gR i) ^ 2 * dx
        ≤ (dx ^ 2)⁻¹ * (4 * ∑ r : Fin (N - 1), g r ^ 2 * dx) :=
        mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ ≤ (dx ^ 2)⁻¹ * (4 * (M_max * discreteInner dx φ (neumannMobilityDiffOp N dx M *ᵥ φ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmob (by positivity)) (by positivity)
    _ = (4 * M_max / dx ^ 2) * discreteInner dx φ (neumannMobilityDiffOp N dx M *ᵥ φ) := by
        ring

/-- **Neumann discrete gradient-energy variation identity**: for `dx ≠ 0`,
$\sum_i (\mathrm{neumannGradSqAvg}(\varphi_1)_i -
\mathrm{neumannGradSqAvg}(\varphi_0)_i)\,\Delta x =
2 \langle L_{\mathrm{Neu}}(1) \frac{\varphi_1 + \varphi_0}{2},
\, \varphi_1 - \varphi_0 \rangle_{\Delta x}$. -/
theorem discreteInner_neumannGradSqAvg_sub (N : ℕ) {dx : ℝ} (hdx : dx ≠ 0)
    (φ₁ φ₀ : Fin N → ℝ) :
    ∑ i : Fin N, (neumannGradSqAvg dx φ₁ i - neumannGradSqAvg dx φ₀ i) * dx =
      2 * discreteInner dx
        (neumannMobilityDiffOp N dx (fun _ ↦ 1) *ᵥ (fun i ↦ (φ₁ i + φ₀ i) / 2))
        (fun i ↦ φ₁ i - φ₀ i) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, sum_neumannGradSqAvg_mul_eq]
  rw [discreteInner_comm, discreteInner_neumannMobilityDiffOp_mulVec N hdx, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _hi ↦ ?_
  simp only [one_mul, neumannForwardDiff_apply]
  ring

/-- Half-scaled Neumann gradient-energy variation matching $\frac{1}{2} |\nabla \varphi|^2$:
for `dx ≠ 0`,
$\frac{1}{2} \sum_i (\mathrm{neumannGradSqAvg}(\varphi_1)_i -
\mathrm{neumannGradSqAvg}(\varphi_0)_i)\,\Delta x =
\langle L_{\mathrm{Neu}}(1) \frac{\varphi_1 + \varphi_0}{2},
\, \varphi_1 - \varphi_0 \rangle_{\Delta x}$. -/
theorem half_sum_neumannGradSqAvg_sub (N : ℕ) {dx : ℝ} (hdx : dx ≠ 0)
    (φ₁ φ₀ : Fin N → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin N, (neumannGradSqAvg dx φ₁ i - neumannGradSqAvg dx φ₀ i) * dx =
      discreteInner dx
        (neumannMobilityDiffOp N dx (fun _ ↦ 1) *ᵥ (fun i ↦ (φ₁ i + φ₀ i) / 2))
        (fun i ↦ φ₁ i - φ₀ i) := by
  rw [discreteInner_neumannGradSqAvg_sub N hdx]
  ring

/-- Neumann centered difference with **even** boundary ghost reflection
($u_{-1} = u_0$ and $u_N = u_{N-1}$). -/
@[expose] noncomputable def neumannCenteredDiffEven {N : ℕ} (dx : ℝ) (u : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ((if hR : i.val + 1 < N then u ⟨i.val + 1, hR⟩ else u i) -
    (if _hL : 0 < i.val then u ⟨i.val - 1, by omega⟩ else u i)) / (2 * dx)

/-- Definitional unfolding of `neumannCenteredDiffEven`. -/
theorem neumannCenteredDiffEven_def {N : ℕ} (dx : ℝ) (u : Fin N → ℝ) :
    neumannCenteredDiffEven dx u = fun i ↦
      ((if hR : i.val + 1 < N then u ⟨i.val + 1, hR⟩ else u i) -
        (if _hL : 0 < i.val then u ⟨i.val - 1, by omega⟩ else u i)) / (2 * dx) :=
  rfl

/-- Component formula for `neumannCenteredDiffEven`. -/
@[simp, grind =]
theorem neumannCenteredDiffEven_apply {N : ℕ} (dx : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    neumannCenteredDiffEven dx u i =
      ((if hR : i.val + 1 < N then u ⟨i.val + 1, hR⟩ else u i) -
        (if _hL : 0 < i.val then u ⟨i.val - 1, by omega⟩ else u i)) / (2 * dx) :=
  rfl

/-- Neumann centered difference with **odd** boundary ghost reflection
($\sigma_{-1} = -\sigma_0$ and $\sigma_N = -\sigma_{N-1}$). -/
@[expose] noncomputable def neumannCenteredDiffOdd {N : ℕ} (dx : ℝ) (σ : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ((if hR : i.val + 1 < N then σ ⟨i.val + 1, hR⟩ else -σ i) -
    (if _hL : 0 < i.val then σ ⟨i.val - 1, by omega⟩ else -σ i)) / (2 * dx)

/-- Definitional unfolding of `neumannCenteredDiffOdd`. -/
theorem neumannCenteredDiffOdd_def {N : ℕ} (dx : ℝ) (σ : Fin N → ℝ) :
    neumannCenteredDiffOdd dx σ = fun i ↦
      ((if hR : i.val + 1 < N then σ ⟨i.val + 1, hR⟩ else -σ i) -
        (if _hL : 0 < i.val then σ ⟨i.val - 1, by omega⟩ else -σ i)) / (2 * dx) :=
  rfl

/-- Component formula for `neumannCenteredDiffOdd`. -/
@[simp, grind =]
theorem neumannCenteredDiffOdd_apply {N : ℕ} (dx : ℝ) (σ : Fin N → ℝ) (i : Fin N) :
    neumannCenteredDiffOdd dx σ i =
      ((if hR : i.val + 1 < N then σ ⟨i.val + 1, hR⟩ else -σ i) -
        (if _hL : 0 < i.val then σ ⟨i.val - 1, by omega⟩ else -σ i)) / (2 * dx) :=
  rfl

/-- Dual skew-adjointness of `neumannCenteredDiffEven` and `neumannCenteredDiffOdd`:
$\langle D_{\mathrm{even}}^c u, \sigma \rangle_{\Delta x} +
\langle u, D_{\mathrm{odd}}^c \sigma \rangle_{\Delta x} = 0$. -/
theorem discreteInner_neumannCenteredDiff_add_comm (N : ℕ) (dx : ℝ) (u σ : Fin N → ℝ) :
    discreteInner dx (neumannCenteredDiffEven dx u) σ +
      discreteInner dx u (neumannCenteredDiffOdd dx σ) = 0 := by
  cases N with
  | zero => simp
  | succ n =>
    simp only [discreteInner_apply, neumannCenteredDiffEven_apply, neumannCenteredDiffOdd_apply]
    let c : ℝ := dx / (2 * dx)
    let uR : Fin (n + 1) → ℝ := fun i ↦ if hR : i.val + 1 < n + 1 then u ⟨i.val + 1, hR⟩ else u i
    let uL : Fin (n + 1) → ℝ := fun i ↦ if _hL : 0 < i.val then u ⟨i.val - 1, by omega⟩ else u i
    let sR : Fin (n + 1) → ℝ := fun i ↦ if hR : i.val + 1 < n + 1 then σ ⟨i.val + 1, hR⟩ else -σ i
    let sL : Fin (n + 1) → ℝ := fun i ↦ if _hL : 0 < i.val then σ ⟨i.val - 1, by omega⟩ else -σ i
    have h1 : ∀ i : Fin (n + 1),
        ((if hR : i.val + 1 < n + 1 then u ⟨i.val + 1, hR⟩ else u i) -
          (if _hL : 0 < i.val then u ⟨i.val - 1, by omega⟩ else u i)) / (2 * dx) * σ i * dx =
          c * (uR i * σ i - uL i * σ i) := fun i ↦ by
      dsimp [c, uR, uL]; ring
    have h2 : ∀ i : Fin (n + 1),
        u i * (((if hR : i.val + 1 < n + 1 then σ ⟨i.val + 1, hR⟩ else -σ i) -
          (if _hL : 0 < i.val then σ ⟨i.val - 1, by omega⟩ else -σ i)) / (2 * dx)) * dx =
          c * (u i * sR i - u i * sL i) := fun i ↦ by
      dsimp [c, sR, sL]; ring
    simp_rw [h1, h2, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have huRs :
        ∑ i : Fin (n + 1), uR i * σ i =
          (∑ k : Fin n, u k.succ * σ k.castSucc) + u (Fin.last n) * σ (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _hk ↦ ?_
        dsimp [uR]
        split_ifs with hlt
        · have hidx : (⟨k.val + 1, hlt⟩ : Fin (n + 1)) = k.succ :=
            Fin.ext (by simp [Fin.val_succ])
          rw [hidx]
        · exact absurd (Nat.succ_lt_succ k.isLt) hlt
      · dsimp [uR]
        split_ifs with hnot
        · simp at hnot
        · rfl
    have husL :
        ∑ i : Fin (n + 1), u i * sL i =
          -u 0 * σ 0 + ∑ k : Fin n, u k.succ * σ k.castSucc := by
      rw [Fin.sum_univ_succ]
      congr 1
      dsimp [sL]
      ring
    have huLs :
        ∑ i : Fin (n + 1), uL i * σ i =
          u 0 * σ 0 + ∑ k : Fin n, u k.castSucc * σ k.succ := by
      rw [Fin.sum_univ_succ]
      congr 1
    have husR :
        ∑ i : Fin (n + 1), u i * sR i =
          (∑ k : Fin n, u k.castSucc * σ k.succ) + -u (Fin.last n) * σ (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _hk ↦ ?_
        dsimp [sR]
        split_ifs with hlt
        · have hidx : (⟨k.val + 1, hlt⟩ : Fin (n + 1)) = k.succ :=
            Fin.ext (by simp [Fin.val_succ])
          rw [hidx]
        · exact absurd (Nat.succ_lt_succ k.isLt) hlt
      · dsimp [sR]
        split_ifs with hnot
        · simp at hnot
        · ring
    rw [huRs, husL, huLs, husR]
    ring

/-- Orthogonality corollary for Neumann centered differences: if `neumannCenteredDiffOdd dx σ = 0`,
then $\langle D_{\mathrm{even}}^c u, \sigma \rangle_{\Delta x} = 0$. -/
theorem discreteInner_neumannCenteredDiff_eq_zero (N : ℕ) (dx : ℝ) (u : Fin N → ℝ)
    {σ : Fin N → ℝ} (hσ : neumannCenteredDiffOdd dx σ = 0) :
    discreteInner dx (neumannCenteredDiffEven dx u) σ = 0 := by
  have h := discreteInner_neumannCenteredDiff_add_comm N dx u σ
  rw [hσ, discreteInner_zero_right, add_zero] at h
  exact h

end NeumannMobilityDiffusion

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `ZMod 3` and `Fin 3` -/

section Witnesses

/-- Non-vacuity and sharpness witness on `ZMod 3` with step `dx = 1 / 2` and nonconstant positive
mobility `M i = i.val + 1`: exact summation by parts holds with `LHS = RHS = 62`, whereas a
spurious $1/2$ factor yields `LHS = 2 * ((1 / 2) * RHS) ≠ (1 / 2) * RHS`. -/
private theorem periodicMobilityDiffOp_three_sbp_witness :
    let dx : ℝ := 1 / 2
    let M : ZMod 3 → ℝ := fun i ↦ (i.val : ℝ) + 1
    let φ : ZMod 3 → ℝ := fun i ↦ (i.val : ℝ)
    let ψ : ZMod 3 → ℝ := fun i ↦ (i.val : ℝ) ^ 2
    let rhs : ℝ := ∑ i : ZMod 3, M i * periodicForwardDiff dx φ i * periodicForwardDiff dx ψ i * dx
    discreteInner dx φ (periodicMobilityDiffOp 3 dx M *ᵥ ψ) = 62 ∧
      rhs = 62 ∧
      discreteInner dx φ (periodicMobilityDiffOp 3 dx M *ᵥ ψ) = 2 * ((1 / 2 : ℝ) * rhs) ∧
      discreteInner dx φ (periodicMobilityDiffOp 3 dx M *ᵥ ψ) ≠ (1 / 2 : ℝ) * rhs := by
  intro dx M φ ψ rhs
  have hdx : dx ≠ 0 := by norm_num [dx]
  have hsbp : discreteInner dx φ (periodicMobilityDiffOp 3 dx M *ᵥ ψ) = rhs :=
    discreteInner_periodicMobilityDiffOp_mulVec 3 hdx M φ ψ
  have hrhs : rhs = 62 := by
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    dsimp [rhs, dx, M, φ, ψ]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have h0 : ((0 : ZMod 3) + 1 : ZMod 3).val = 1 := by decide
    have h1 : ((1 : ZMod 3) + 1 : ZMod 3).val = 2 := by decide
    have h2 : ((2 : ZMod 3) + 1 : ZMod 3).val = 0 := by decide
    have hv0 : (0 : ZMod 3).val = 0 := by decide
    have hv1 : (1 : ZMod 3).val = 1 := by decide
    have hv2 : (2 : ZMod 3).val = 2 := by decide
    rw [h0, h1, h2, hv0, hv1, hv2]
    norm_num
  refine ⟨hsbp.trans hrhs, hrhs, ?_, ?_⟩
  · rw [hsbp, hrhs]; norm_num
  · rw [hsbp, hrhs]; norm_num

/-- Non-vacuity and sharpness witness on `Fin 3` with step `dx = 1 / 2` and nonconstant positive
mobility `M = ![1, 3]`: exact Neumann summation by parts holds with `LHS = RHS = 22`, whereas a
spurious $1/2$ factor yields `LHS = 2 * ((1 / 2) * RHS) ≠ (1 / 2) * RHS`. -/
private theorem neumannMobilityDiffOp_three_sbp_witness :
    let dx : ℝ := 1 / 2
    let M : Fin 2 → ℝ := ![1, 3]
    let φ : Fin 3 → ℝ := ![0, 1, 3]
    let ψ : Fin 3 → ℝ := ![1, 0, 2]
    let rhs : ℝ := ∑ i : Fin 2, M i * neumannForwardDiff dx φ i * neumannForwardDiff dx ψ i * dx
    discreteInner dx φ (neumannMobilityDiffOp 3 dx M *ᵥ ψ) = 22 ∧
      rhs = 22 ∧
      discreteInner dx φ (neumannMobilityDiffOp 3 dx M *ᵥ ψ) = 2 * ((1 / 2 : ℝ) * rhs) ∧
      discreteInner dx φ (neumannMobilityDiffOp 3 dx M *ᵥ ψ) ≠ (1 / 2 : ℝ) * rhs := by
  intro dx M φ ψ rhs
  have hdx : dx ≠ 0 := by norm_num [dx]
  have hsbp : discreteInner dx φ (neumannMobilityDiffOp 3 dx M *ᵥ ψ) = rhs :=
    discreteInner_neumannMobilityDiffOp_mulVec 3 hdx M φ ψ
  have hrhs : rhs = 22 := by
    dsimp [rhs, dx, M, φ, ψ]
    rw [Fin.sum_univ_two]
    norm_num [neumannForwardDiff_apply]
  refine ⟨hsbp.trans hrhs, hrhs, ?_, ?_⟩
  · rw [hsbp, hrhs]; norm_num
  · rw [hsbp, hrhs]; norm_num

/-- Sharpness witness on `ZMod 3`: `periodicMobilityDiffOp 3 (1 / 2) M` is positive semidefinite
but NOT positive definite, because constant vectors lie in its kernel. -/
theorem periodicMobilityDiffOp_three_not_posDef :
    let M : ZMod 3 → ℝ := fun i ↦ (i.val : ℝ) + 1
    (periodicMobilityDiffOp 3 (1 / 2) M).PosSemidef ∧
      ¬ (periodicMobilityDiffOp 3 (1 / 2) M).PosDef := by
  intro M
  refine ⟨posSemidef_periodicMobilityDiffOp 3 (1 / 2) fun i ↦ by dsimp [M]; positivity, ?_⟩
  intro hpd
  have hne : (fun _ : ZMod 3 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [periodicMobilityDiffOp_mulVec_const, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Sharpness witness on `Fin 3`: `neumannMobilityDiffOp 3 (1 / 2) ![1, 3]` is positive
semidefinite but NOT positive definite, because constant vectors lie in its kernel. -/
theorem neumannMobilityDiffOp_three_not_posDef :
    (neumannMobilityDiffOp 3 (1 / 2) ![1, 3]).PosSemidef ∧
      ¬ (neumannMobilityDiffOp 3 (1 / 2) ![1, 3]).PosDef := by
  refine ⟨posSemidef_neumannMobilityDiffOp 3 (1 / 2) fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  intro hpd
  have hne : (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [neumannMobilityDiffOp_mulVec_const, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Explicit `ZMod 3` witness for `discreteInner_periodicGradSqAvg_sub` and
`half_sum_periodicGradSqAvg_sub` (`LHS = 2`, `discreteInner = 1`). -/
private theorem discreteInner_periodicGradSqAvg_sub_witness :
    let φ₁ : ZMod 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let φ₀ : ZMod 3 → ℝ := 0
    (∑ i : ZMod 3, (periodicGradSqAvg 1 φ₁ i - periodicGradSqAvg 1 φ₀ i) * 1 = 2) ∧
      (discreteInner 1
        (periodicMobilityDiffOp 3 1 (fun _ ↦ 1) *ᵥ (fun i ↦ (φ₁ i + φ₀ i) / 2))
        (fun i ↦ φ₁ i - φ₀ i) = 1) := by
  intro φ₁ φ₀
  have h1 :
      discreteInner 1
        (periodicMobilityDiffOp 3 1 (fun _ ↦ 1) *ᵥ (fun i ↦ (φ₁ i + φ₀ i) / 2))
        (fun i ↦ φ₁ i - φ₀ i) = 1 := by
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [discreteInner_comm, discreteInner_periodicMobilityDiffOp_mulVec 3 one_ne_zero]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have h01 : (0 : ZMod 3) + 1 = 1 := by decide
    have h11 : (1 : ZMod 3) + 1 = 2 := by decide
    have h21 : (2 : ZMod 3) + 1 = 0 := by decide
    have hf0 : φ₁ 0 = 1 := rfl
    have hf1 : φ₁ 1 = 0 := rfl
    have hf2 : φ₁ 2 = 0 := rfl
    simp only [periodicForwardDiff_apply, one_mul, mul_one, h01, h11, h21, hf0, hf1, hf2]
    norm_num
  have h2 :
      ∑ i : ZMod 3, (periodicGradSqAvg 1 φ₁ i - periodicGradSqAvg 1 φ₀ i) * 1 = 2 := by
    rw [discreteInner_periodicGradSqAvg_sub 3 one_ne_zero, h1]
    norm_num
  exact ⟨h2, h1⟩

/-- Explicit `Fin 3` witness for `discreteInner_neumannGradSqAvg_sub` and
`half_sum_neumannGradSqAvg_sub` (`LHS = 1`, `discreteInner = 1 / 2`). -/
private theorem discreteInner_neumannGradSqAvg_sub_witness :
    let φ₁ : Fin 3 → ℝ := ![1, 0, 0]
    let φ₀ : Fin 3 → ℝ := 0
    (∑ i : Fin 3, (neumannGradSqAvg 1 φ₁ i - neumannGradSqAvg 1 φ₀ i) * 1 = 1) ∧
      (discreteInner 1
        (neumannMobilityDiffOp 3 1 (fun _ ↦ 1) *ᵥ (fun i ↦ (φ₁ i + φ₀ i) / 2))
        (fun i ↦ φ₁ i - φ₀ i) = 1 / 2) := by
  intro φ₁ φ₀
  have h1 :
      discreteInner 1
        (neumannMobilityDiffOp 3 1 (fun _ ↦ 1) *ᵥ (fun i ↦ (φ₁ i + φ₀ i) / 2))
        (fun i ↦ φ₁ i - φ₀ i) = 1 / 2 := by
    rw [discreteInner_comm, discreteInner_neumannMobilityDiffOp_mulVec 3 one_ne_zero]
    dsimp [φ₁, φ₀]
    rw [Fin.sum_univ_two]
    norm_num [neumannForwardDiff_apply]
  have h2 :
      ∑ i : Fin 3, (neumannGradSqAvg 1 φ₁ i - neumannGradSqAvg 1 φ₀ i) * 1 = 1 := by
    rw [discreteInner_neumannGradSqAvg_sub 3 one_ne_zero, h1]
    norm_num
  exact ⟨h2, h1⟩

end Witnesses

end NumericalAnalysis.DiscreteVariational
