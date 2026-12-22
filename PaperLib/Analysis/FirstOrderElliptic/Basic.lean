/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.WholeSpaceKorn
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Trace

import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear

/-!
# First-Order Constant-Coefficient Elliptic Differential Operators

This module develops the linear-algebraic, symbol-calculus, and $L^p$ Calderón--Zygmund theory of
first-order homogeneous constant-coefficient differential operators between finite-dimensional real
inner product spaces `E`, `V`, and `W`.

A first-order constant-coefficient symbol is represented canonically as a continuous linear map
`A : E →L[ℝ] (V →L[ℝ] W)`, acting on maps `u : E → V` by
`firstOrderApply A u x = ∑ i, A (e_i) (fderiv ℝ u x (e_i))` for any orthonormal basis `{e_i}` of
`E`. Ellipticity (`IsEllipticSymbol A`) is the injectivity of `A ξ : V →L[ℝ] W` for all nonzero
frequencies `ξ ≠ 0`. Equivalently, the self-adjoint normal symbol `A(ξ)^* ∘ A(ξ)` is invertible for
`ξ ≠ 0`, yielding the `(-1)`-homogeneous smooth parametrix symbol
`M(ξ) = (A(ξ)^* ∘ A(ξ))⁻¹ ∘ A(ξ)^*` and the `0`-homogeneous smooth gradient-recovery symbol
`Σ_v(ξ) = ⟪ξ, v⟫ • M(ξ)`.

Applying the Mihlin--Hörmander multiplier theorem to the matrix entries of `Σ_{e_i}` yields the
whole-space $L^p$ elliptic Korn inequality `‖Du‖_{L^p} ≤ C ‖A(D)u‖_{L^p}` for all `1 < p < ∞` on
smooth compactly supported fields and, via mollification, on $C^1_c(\Omega; V)$ for any open set
`Ω`. We instantiate the theory for the full gradient, the symmetric gradient, and the trace-free
symmetric gradient, establish the algebraic non-factorization of the full gradient through the
symmetric and trace-free symmetric gradients (together with exact dimension-one sharpness), and
prove the $L^1$ factorization sufficiency bound.

## Main declarations

* `TauCeti.firstOrderApply`, `TauCeti.firstOrderApply_eq_sum`, `TauCeti.firstOrderApply_planeWave`:
  application of a first-order constant-coefficient symbol, basis independence, and action on plane
  waves.
* `TauCeti.IsEllipticSymbol`, `TauCeti.adjointSymbol`, `TauCeti.normalSymbol`,
  `TauCeti.IsEllipticSymbol.normalSymbolEquiv`, `TauCeti.IsEllipticSymbol.exists_ellipticity_const`:
  ellipticity, normal symbol invertibility, and uniform quantitative coercivity.
* `TauCeti.parametrixSymbol`, `TauCeti.gradRecoverySymbol`,
  `TauCeti.contDiffOn_parametrixSymbol`, `TauCeti.contDiffOn_gradRecoverySymbol`:
  smoothness, homogeneity, and left-inverse identities for the parametrix and gradient-recovery
  symbols.
* `TauCeti.IsEllipticSymbol.exists_eLpNorm_fderiv_le`,
  `TauCeti.IsEllipticSymbol.exists_eLpNorm_fderiv_le_contDiff_one`: proved in Lean with standard
  axioms, $L^p$ elliptic Korn inequalities (`1 < p < ∞`) via Mihlin--Hörmander and mollification.
* `TauCeti.fullGradSymbol`, `TauCeti.symmGradSymbol`, `TauCeti.traceFreeSymmGradSymbol`,
  `TauCeti.isEllipticSymbol_fullGradSymbol`, `TauCeti.isEllipticSymbol_symmGradSymbol`,
  `TauCeti.isEllipticSymbol_traceFreeSymmGradSymbol`,
  `TauCeti.not_isEllipticSymbol_traceFreeSymmGradSymbol_finOne`,
  `TauCeti.exists_eLpNorm_fderiv_le_symmPartOp`:
  canonical first-order symbols, their ellipticity, dimension-one sharpness, and the $L^p$ Korn
  inequality for the symmetric gradient.
* `TauCeti.not_exists_factor_fullGrad_through_symmGrad`,
  `TauCeti.not_exists_factor_fullGrad_through_traceFreeSymmGrad`,
  `TauCeti.exists_factor_fullGrad_through_symmGrad_of_finrank_eq_one`,
  `TauCeti.eLpNorm_one_le_of_ae_factor`:
  algebraic non-factorization results, dimension-one factorization sharpness, and $L^1$
  factorization sufficiency.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace LineDeriv NNReal Real
  SchwartzMap Topology

namespace TauCeti

/-! ### Section 1: First-Order Operators, Symbols, Ellipticity, and Parametrix -/

section FirstOrderApply

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Contraction of a symbol `A` against a linear map `L : E →L[ℝ] V` is independent of the choice
of orthonormal basis of `E`. -/
private theorem sum_symbol_apply_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E)
    (A : E →L[ℝ] (V →L[ℝ] W)) (L : E →L[ℝ] V) :
    ∑ i, A (b₁ i) (L (b₁ i)) = ∑ j, A (b₂ j) (L (b₂ j)) := by
  calc ∑ i, A (b₁ i) (L (b₁ i))
      = ∑ i, ∑ j, ⟪b₂ j, b₁ i⟫_ℝ • A (b₁ i) (L (b₂ j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => arg 2; rw [← b₂.sum_repr' (b₁ i)]
        simp only [map_sum, map_smul]
    _ = ∑ j, ∑ i, ⟪b₁ i, b₂ j⟫_ℝ • A (b₁ i) (L (b₂ j)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
    _ = ∑ j, A (b₂ j) (L (b₂ j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_rhs => arg 1; rw [← b₁.sum_repr' (b₂ j)]
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
          Pi.smul_apply]

variable [FiniteDimensional ℝ E]

/-- Application of a first-order homogeneous constant-coefficient differential operator with symbol
`A : E →L[ℝ] (V →L[ℝ] W)` to a map `u : E → V` at `x : E`, defined by contracting `A` against
`fderiv ℝ u x` in an orthonormal basis of `E`. -/
def firstOrderApply (A : E →L[ℝ] (V →L[ℝ] W)) (u : E → V) (x : E) : W :=
  ∑ i, A (stdOrthonormalBasis ℝ E i) (fderiv ℝ u x (stdOrthonormalBasis ℝ E i))

/-- Definitional expansion of `firstOrderApply`. -/
theorem firstOrderApply_def (A : E →L[ℝ] (V →L[ℝ] W)) (u : E → V) (x : E) :
    firstOrderApply A u x =
      ∑ i, A (stdOrthonormalBasis ℝ E i) (fderiv ℝ u x (stdOrthonormalBasis ℝ E i)) := by
  rfl

/-- `firstOrderApply A u x` is independent of the choice of orthonormal basis of `E`. -/
theorem firstOrderApply_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] (V →L[ℝ] W)) (u : E → V) (x : E) :
    firstOrderApply A u x = ∑ i, A (b i) (fderiv ℝ u x (b i)) :=
  sum_symbol_apply_eq (stdOrthonormalBasis ℝ E) b A (fderiv ℝ u x)

@[simp, grind =]
theorem firstOrderApply_zero (A : E →L[ℝ] (V →L[ℝ] W)) (x : E) :
    firstOrderApply A (0 : E → V) x = 0 := by simp [firstOrderApply]

@[simp]
theorem firstOrderApply_const (A : E →L[ℝ] (V →L[ℝ] W)) (v : V) (x : E) :
    firstOrderApply A (fun _ ↦ v) x = 0 := by simp [firstOrderApply]

/-- `firstOrderApply A` is additive on functions differentiable at `x`. -/
theorem firstOrderApply_add (A : E →L[ℝ] (V →L[ℝ] W)) {u₁ u₂ : E → V} {x : E}
    (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x) :
    firstOrderApply A (u₁ + u₂) x = firstOrderApply A u₁ x + firstOrderApply A u₂ x := by
  simp only [firstOrderApply, fderiv_add h₁ h₂, add_apply, map_add, Finset.sum_add_distrib]

/-- `firstOrderApply A` respects scalar multiplication on functions differentiable at `x`. -/
theorem firstOrderApply_smul (A : E →L[ℝ] (V →L[ℝ] W)) (c : ℝ) {u : E → V} {x : E}
    (hu : DifferentiableAt ℝ u x) :
    firstOrderApply A (c • u) x = c • firstOrderApply A u x := by
  simp only [firstOrderApply, fderiv_const_smul hu, smul_apply, map_smul, Finset.smul_sum]

@[simp, grind =]
theorem firstOrderApply_neg (A : E →L[ℝ] (V →L[ℝ] W)) (u : E → V) (x : E) :
    firstOrderApply A (-u) x = -firstOrderApply A u x := by
  simp only [firstOrderApply, fderiv_neg, neg_apply, map_neg, Finset.sum_neg_distrib]

/-- Action of a first-order constant-coefficient operator on a plane wave `y ↦ φ ⟪ξ, y⟫ • v`. -/
theorem firstOrderApply_planeWave (A : E →L[ℝ] (V →L[ℝ] W)) {φ : ℝ → ℝ} (ξ : E) (v : V) {x : E}
    (hφ : DifferentiableAt ℝ φ ⟪ξ, x⟫_ℝ) :
    firstOrderApply A (fun y ↦ φ ⟪ξ, y⟫_ℝ • v) x = deriv φ ⟪ξ, x⟫_ℝ • A ξ v := by
  have hu : HasFDerivAt (fun y : E ↦ φ ⟪ξ, y⟫_ℝ • v)
      ((deriv φ ⟪ξ, x⟫_ℝ • InnerProductSpace.toDual ℝ E ξ).smulRight v) x :=
    (hφ.hasDerivAt.comp_hasFDerivAt x (InnerProductSpace.toDual ℝ E ξ).hasFDerivAt).smul_const v
  rw [firstOrderApply, hu.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, mul_smul, map_smul, ← Finset.smul_sum]
  congr 1
  conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' ξ]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

/-- Pointwise norm bound for `firstOrderApply A u x` in terms of `‖fderiv ℝ u x‖`. -/
theorem norm_firstOrderApply_le (A : E →L[ℝ] (V →L[ℝ] W)) (u : E → V) (x : E) :
    ‖firstOrderApply A u x‖ ≤ (∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖) * ‖fderiv ℝ u x‖ := by
  rw [firstOrderApply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa [(stdOrthonormalBasis ℝ E).orthonormal.1 i] using
    (fderiv ℝ u x).le_opNorm (stdOrthonormalBasis ℝ E i)

/-- Support of `firstOrderApply A u` is contained in the support of `fderiv ℝ u`. -/
theorem support_firstOrderApply_subset (A : E →L[ℝ] (V →L[ℝ] W)) (u : E → V) :
    Function.support (firstOrderApply A u) ⊆ Function.support (fderiv ℝ u) := by
  intro x hx h0; exact hx (by simp [firstOrderApply, h0])

/-- A first-order constant-coefficient operator preserves compact support. -/
theorem hasCompactSupport_firstOrderApply (A : E →L[ℝ] (V →L[ℝ] W)) {u : E → V}
    (hc : HasCompactSupport u) : HasCompactSupport (firstOrderApply A u) :=
  HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ)
    ((support_firstOrderApply_subset A u).trans (subset_tsupport _))

/-- `firstOrderApply A u` is `C^∞` whenever `u` is `C^∞`. -/
theorem contDiff_firstOrderApply (A : E →L[ℝ] (V →L[ℝ] W)) {u : E → V}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (firstOrderApply A u) := by
  change ContDiff ℝ ∞ (fun x ↦
    ∑ i, A (stdOrthonormalBasis ℝ E i) (fderiv ℝ u x (stdOrthonormalBasis ℝ E i)))
  exact ContDiff.sum fun i _ ↦ (A (stdOrthonormalBasis ℝ E i)).contDiff.comp
    ((ContinuousLinearMap.apply ℝ V (stdOrthonormalBasis ℝ E i)).contDiff.comp
      (hu.fderiv_right (by simp)))

end FirstOrderApply

section EllipticDef

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A first-order constant-coefficient symbol `A : E →L[ℝ] (V →L[ℝ] W)` is elliptic if `A ξ` is
injective for every nonzero frequency `ξ ≠ 0`. -/
def IsEllipticSymbol (A : E →L[ℝ] (V →L[ℝ] W)) : Prop :=
  ∀ ξ : E, ξ ≠ 0 → Function.Injective (A ξ)

/-- Definitional unfolding of `IsEllipticSymbol`. -/
theorem isEllipticSymbol_def (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsEllipticSymbol A ↔ ∀ ξ : E, ξ ≠ 0 → Function.Injective (A ξ) := Iff.rfl

@[simp, grind =]
theorem isEllipticSymbol_iff (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsEllipticSymbol A ↔ ∀ ξ : E, ξ ≠ 0 → Function.Injective (A ξ) := Iff.rfl

/-- The zero symbol is not elliptic when both the domain `E` and target `V` are nontrivial. -/
theorem not_isEllipticSymbol_zero [Nontrivial E] [Nontrivial V] :
    ¬ IsEllipticSymbol (0 : E →L[ℝ] (V →L[ℝ] W)) := by
  intro h
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv ((h ξ hξ) (by simp))

/-- Quantitative ellipticity coercivity: an elliptic symbol on finite-dimensional `E` and `V`
satisfies a uniform lower bound `c * ‖ξ‖^2 * ‖v‖^2 ≤ ‖A ξ v‖^2` for some `c > 0`. -/
theorem IsEllipticSymbol.exists_ellipticity_const [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : E, ∀ v : V, c * ‖ξ‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖A ξ v‖ ^ 2 := by
  by_cases hE : Nontrivial E
  · by_cases hV : Nontrivial V
    · have hS : IsCompact (sphere (0 : E) 1 ×ˢ sphere (0 : V) 1) :=
        (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
      have hSne : (sphere (0 : E) 1 ×ˢ sphere (0 : V) 1).Nonempty := by
        obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : E)
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
        exact ⟨(‖ξ₀‖⁻¹ • ξ₀, ‖v₀‖⁻¹ • v₀),
          by simp [norm_smul, (norm_pos_iff.2 hξ₀).ne'],
          by simp [norm_smul, (norm_pos_iff.2 hv₀).ne']⟩
      have hcont : Continuous (fun p : E × V ↦ ‖A p.1 p.2‖ ^ 2) :=
        (((A.continuous.comp continuous_fst).clm_apply continuous_snd).norm).pow 2
      obtain ⟨⟨ξ₀, v₀⟩, hmem, hmin⟩ := hS.exists_isMinOn hSne hcont.continuousOn
      have hξ₀ : ξ₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨ξ₀, hmem.1⟩
      have hv₀ : v₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨v₀, hmem.2⟩
      have hc : 0 < ‖A ξ₀ v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦
        hv₀ ((injective_iff_map_eq_zero (A ξ₀)).1 (hA ξ₀ hξ₀) v₀ h0))
      refine ⟨‖A ξ₀ v₀‖ ^ 2, hc, fun ξ v ↦ ?_⟩
      rcases eq_or_ne ξ 0 with rfl | hξ; · simp
      rcases eq_or_ne v 0 with rfl | hv; · simp
      have hnξ : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hle : ‖A ξ₀ v₀‖ ^ 2 ≤ ‖A (‖ξ‖⁻¹ • ξ) (‖v‖⁻¹ • v)‖ ^ 2 :=
        @hmin (‖ξ‖⁻¹ • ξ, ‖v‖⁻¹ • v)
          ⟨by simp [norm_smul, hnξ.ne'], by simp [norm_smul, hnv.ne']⟩
      have hscale : ‖A (‖ξ‖⁻¹ • ξ) (‖v‖⁻¹ • v)‖ ^ 2 = (‖ξ‖ ^ 2 * ‖v‖ ^ 2)⁻¹ * ‖A ξ v‖ ^ 2 := by
        simp only [map_smul, smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]; ring
      rw [hscale] at hle
      have hpos : 0 < ‖ξ‖ ^ 2 * ‖v‖ ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      linarith
    · rw [not_nontrivial_iff_subsingleton] at hV
      exact ⟨1, one_pos, fun ξ v ↦ by simp [Subsingleton.elim v 0]⟩
  · rw [not_nontrivial_iff_subsingleton] at hE
    exact ⟨1, one_pos, fun ξ v ↦ by simp [Subsingleton.elim ξ 0]⟩

end EllipticDef

section AdjointNormalParametrix

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The formal adjoint symbol `ξ ↦ (A ξ)* : W →L[ℝ] V`. -/
def adjointSymbol (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) : W →L[ℝ] V :=
  ContinuousLinearMap.adjoint (A ξ)

/-- Definitional expansion of `adjointSymbol`. -/
theorem adjointSymbol_def (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) :
    adjointSymbol A ξ = ContinuousLinearMap.adjoint (A ξ) := by rfl

@[simp, grind =]
theorem adjointSymbol_zero (A : E →L[ℝ] (V →L[ℝ] W)) : adjointSymbol A 0 = 0 := by
  simp [adjointSymbol]

theorem adjointSymbol_add (A : E →L[ℝ] (V →L[ℝ] W)) (ξ₁ ξ₂ : E) :
    adjointSymbol A (ξ₁ + ξ₂) = adjointSymbol A ξ₁ + adjointSymbol A ξ₂ := by simp [adjointSymbol]

theorem adjointSymbol_smul (A : E →L[ℝ] (V →L[ℝ] W)) (c : ℝ) (ξ : E) :
    adjointSymbol A (c • ξ) = c • adjointSymbol A ξ := by simp [adjointSymbol]

theorem inner_adjointSymbol_right (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) (v : V) (w : W) :
    ⟪v, adjointSymbol A ξ w⟫_ℝ = ⟪A ξ v, w⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right (A ξ) v w

theorem inner_adjointSymbol_left (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) (w : W) (v : V) :
    ⟪adjointSymbol A ξ w, v⟫_ℝ = ⟪w, A ξ v⟫_ℝ := by
  rw [real_inner_comm, inner_adjointSymbol_right, real_inner_comm]

/-- `adjointSymbol A` is smooth on `E`. -/
theorem contDiff_adjointSymbol (A : E →L[ℝ] (V →L[ℝ] W)) : ContDiff ℝ ∞ (adjointSymbol A) :=
  ContinuousLinearMap.adjoint.toContinuousLinearEquiv.contDiff.comp A.contDiff

/-- The normal symbol `ξ ↦ (A ξ)* ∘ (A ξ) : V →L[ℝ] V`. -/
def normalSymbol (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) : V →L[ℝ] V :=
  (adjointSymbol A ξ).comp (A ξ)

/-- Definitional expansion of `normalSymbol`. -/
theorem normalSymbol_def (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) :
    normalSymbol A ξ = (adjointSymbol A ξ).comp (A ξ) := by rfl

@[simp, grind =]
theorem normalSymbol_zero (A : E →L[ℝ] (V →L[ℝ] W)) : normalSymbol A 0 = 0 := by
  simp [normalSymbol]

theorem normalSymbol_smul (A : E →L[ℝ] (V →L[ℝ] W)) (c : ℝ) (ξ : E) :
    normalSymbol A (c • ξ) = (c ^ 2) • normalSymbol A ξ := by
  simp only [normalSymbol, adjointSymbol_smul, map_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_smul, sq]

/-- The normal symbol is self-adjoint at every frequency `ξ`. -/
theorem adjoint_normalSymbol (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) :
    ContinuousLinearMap.adjoint (normalSymbol A ξ) = normalSymbol A ξ := by
  simp [normalSymbol, adjointSymbol, ContinuousLinearMap.adjoint_comp]

/-- Quadratic form of the normal symbol: `⟪normalSymbol A ξ v, v⟫ = ‖A ξ v‖^2`. -/
theorem inner_normalSymbol_self (A : E →L[ℝ] (V →L[ℝ] W)) (ξ : E) (v : V) :
    ⟪normalSymbol A ξ v, v⟫_ℝ = ‖A ξ v‖ ^ 2 := by
  rw [normalSymbol, ContinuousLinearMap.comp_apply, inner_adjointSymbol_left,
    real_inner_self_eq_norm_sq]

/-- `normalSymbol A` is smooth on `E`. -/
theorem contDiff_normalSymbol (A : E →L[ℝ] (V →L[ℝ] W)) : ContDiff ℝ ∞ (normalSymbol A) :=
  (contDiff_adjointSymbol A).clm_comp A.contDiff

/-- Ellipticity of `A` is equivalent to injectivity of its normal symbol away from `0`. -/
theorem isEllipticSymbol_iff_normalSymbol_injective (A : E →L[ℝ] (V →L[ℝ] W)) :
    IsEllipticSymbol A ↔ ∀ ξ : E, ξ ≠ 0 → Function.Injective (normalSymbol A ξ) := by
  constructor
  · intro hA ξ hξ
    refine (injective_iff_map_eq_zero (normalSymbol A ξ)).2 fun v hv ↦ ?_
    have hsq : ‖A ξ v‖ ^ 2 = 0 := by rw [← inner_normalSymbol_self A ξ v, hv, inner_zero_left]
    exact (injective_iff_map_eq_zero (A ξ)).1 (hA ξ hξ) v (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
  · intro hN ξ hξ
    refine (injective_iff_map_eq_zero (A ξ)).2 fun v hv ↦ ?_
    exact (injective_iff_map_eq_zero (normalSymbol A ξ)).1 (hN ξ hξ) v (by simp [normalSymbol, hv])

/-- For an elliptic symbol `A`, the normal symbol is bijective at every nonzero frequency. -/
theorem IsEllipticSymbol.normalSymbol_bijective {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) {ξ : E} (hξ : ξ ≠ 0) : Function.Bijective (normalSymbol A ξ) :=
  have hinj := (isEllipticSymbol_iff_normalSymbol_injective A).1 hA ξ hξ
  ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- For an elliptic symbol `A` and `ξ ≠ 0`, the normal symbol as a continuous linear equivalence
`V ≃L[ℝ] V`. -/
def IsEllipticSymbol.normalSymbolEquiv {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) {ξ : E} (hξ : ξ ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.ofBijective (normalSymbol A ξ).toLinearMap
    (hA.normalSymbol_bijective hξ)).toContinuousLinearEquiv

@[simp, grind =]
theorem IsEllipticSymbol.normalSymbolEquiv_apply {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) {ξ : E} (hξ : ξ ≠ 0) (v : V) :
    hA.normalSymbolEquiv hξ v = normalSymbol A ξ v := by rfl

@[simp]
theorem IsEllipticSymbol.coe_normalSymbolEquiv {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) {ξ : E} (hξ : ξ ≠ 0) :
    (hA.normalSymbolEquiv hξ : V →L[ℝ] V) = normalSymbol A ξ := by rfl

/-- The `(-1)`-homogeneous parametrix symbol `M(ξ) = (A(ξ)* ∘ A(ξ))⁻¹ ∘ A(ξ)*` for `ξ ≠ 0`,
extended by `0` at `ξ = 0`. -/
def parametrixSymbol {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) (ξ : E) : W →L[ℝ] V := by
  classical
  exact if hξ : ξ = 0 then 0 else
    ((hA.normalSymbolEquiv hξ).symm : V →L[ℝ] V).comp (adjointSymbol A ξ)

/-- Definitional unfolding of `parametrixSymbol`. -/
theorem parametrixSymbol_def {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) (ξ : E) :
    parametrixSymbol hA ξ =
      let _ := Classical.dec (ξ = 0)
      if hξ : ξ = 0 then 0 else
        ((hA.normalSymbolEquiv hξ).symm : V →L[ℝ] V).comp (adjointSymbol A ξ) := by rfl

@[simp, grind =]
theorem parametrixSymbol_zero {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) :
    parametrixSymbol hA 0 = 0 := by classical simp [parametrixSymbol]

/-- Explicit formula for `parametrixSymbol` away from the origin. -/
theorem parametrixSymbol_of_ne_zero {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {ξ : E} (hξ : ξ ≠ 0) :
    parametrixSymbol hA ξ =
      ((hA.normalSymbolEquiv hξ).symm : V →L[ℝ] V).comp (adjointSymbol A ξ) := by
  classical simp [parametrixSymbol, hξ]

/-- Global representation of `parametrixSymbol` via `ContinuousLinearMap.inverse`. -/
theorem parametrixSymbol_eq_inverse_comp_adjoint {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) (ξ : E) :
    parametrixSymbol hA ξ =
      (ContinuousLinearMap.inverse (normalSymbol A ξ)).comp (adjointSymbol A ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · rw [parametrixSymbol_of_ne_zero hA hξ, ← hA.coe_normalSymbolEquiv hξ,
      ContinuousLinearMap.inverse_equiv]

/-- Left-inverse identity: `M(ξ) ∘ A(ξ) = id_V` for all `ξ ≠ 0`. -/
theorem parametrixSymbol_comp_symbol {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {ξ : E} (hξ : ξ ≠ 0) :
    (parametrixSymbol hA ξ).comp (A ξ) = ContinuousLinearMap.id ℝ V := by
  rw [parametrixSymbol_of_ne_zero hA hξ, ContinuousLinearMap.comp_assoc]
  ext v
  exact (hA.normalSymbolEquiv hξ).symm_apply_apply v

/-- Exact `(-1)`-homogeneity of the parametrix symbol under positive dilations. -/
theorem parametrixSymbol_smul {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {t : ℝ} (ht : 0 < t) (ξ : E) :
    parametrixSymbol hA (t • ξ) = t⁻¹ • parametrixSymbol hA ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp
  have htξ : t • ξ ≠ 0 := smul_ne_zero ht.ne' hξ
  rw [parametrixSymbol_of_ne_zero hA htξ, parametrixSymbol_of_ne_zero hA hξ]
  have hinv : ((hA.normalSymbolEquiv htξ).symm : V →L[ℝ] V) =
      (t ^ 2)⁻¹ • ((hA.normalSymbolEquiv hξ).symm : V →L[ℝ] V) := by
    ext v
    apply (hA.normalSymbolEquiv htξ).injective
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      smul_apply, IsEllipticSymbol.normalSymbolEquiv_apply, normalSymbol_smul, map_smul, smul_smul]
    rw [inv_mul_cancel₀ (pow_ne_zero 2 ht.ne'), one_smul]
    exact ((hA.normalSymbolEquiv hξ).apply_symm_apply v).symm
  rw [hinv, adjointSymbol_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    smul_smul]
  congr 1; field_simp

/-- Norm decay bound `‖M(ξ)‖ ≤ C / ‖ξ‖` for the parametrix symbol. -/
theorem exists_norm_parametrixSymbol_le [FiniteDimensional ℝ E] {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : E, ξ ≠ 0 → ‖parametrixSymbol hA ξ‖ ≤ C / ‖ξ‖ := by
  obtain ⟨c, hc, hcoerc⟩ := hA.exists_ellipticity_const
  refine ⟨(Real.sqrt c)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hc), fun ξ hξ ↦ ?_⟩
  have hnξ : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  set v : V := parametrixSymbol hA ξ w
  have hNv : normalSymbol A ξ v = adjointSymbol A ξ w := by
    change hA.normalSymbolEquiv hξ v = adjointSymbol A ξ w
    simp [v, parametrixSymbol_of_ne_zero hA hξ]
  have hAv_le : ‖A ξ v‖ ≤ ‖w‖ := by
    have hsq : ‖A ξ v‖ ^ 2 ≤ ‖w‖ * ‖A ξ v‖ := by
      rw [← inner_normalSymbol_self A ξ v, hNv, inner_adjointSymbol_left]
      exact real_inner_le_norm w (A ξ v)
    by_cases h0 : ‖A ξ v‖ = 0
    · rw [h0]; exact norm_nonneg w
    · have : 0 < ‖A ξ v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); nlinarith
  have hv_sq : c * ‖ξ‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    (hcoerc ξ v).trans (pow_le_pow_left₀ (norm_nonneg _) hAv_le 2)
  have htarget : ‖v‖ ^ 2 ≤ ((Real.sqrt c)⁻¹ / ‖ξ‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, div_pow, inv_pow, Real.sq_sqrt hc.le, div_eq_mul_inv, ← mul_inv]
    have hpos : 0 < c * ‖ξ‖ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hv_sq (inv_nonneg.2 hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    linarith
  exact le_of_sq_le_sq htarget (by positivity)

/-- The parametrix symbol is smooth away from the origin. -/
theorem contDiffOn_parametrixSymbol {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) :
    ContDiffOn ℝ ∞ (parametrixSymbol hA) {0}ᶜ := by
  rw [funext (parametrixSymbol_eq_inverse_comp_adjoint hA)]
  intro ξ hξ
  have hmap : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (normalSymbol A ξ) := by
    rw [← hA.coe_normalSymbolEquiv hξ]
    exact contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (hA.normalSymbolEquiv hξ)
  exact ((hmap.comp ξ (contDiff_normalSymbol A).contDiffAt).clm_comp
    (contDiff_adjointSymbol A).contDiffAt).contDiffWithinAt

end AdjointNormalParametrix

section GradRecoverySymbol

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The `0`-homogeneous gradient-recovery symbol `Σ_v(ξ) = ⟪ξ, v⟫ • M(ξ)`. -/
def gradRecoverySymbol {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) (v : E) (ξ : E) :
    W →L[ℝ] V :=
  ⟪ξ, v⟫_ℝ • parametrixSymbol hA ξ

/-- Definitional expansion of `gradRecoverySymbol`. -/
theorem gradRecoverySymbol_def {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) (v ξ : E) :
    gradRecoverySymbol hA v ξ = ⟪ξ, v⟫_ℝ • parametrixSymbol hA ξ := by rfl

@[simp, grind =]
theorem gradRecoverySymbol_zero {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) (v : E) :
    gradRecoverySymbol hA v 0 = 0 := by simp [gradRecoverySymbol]

/-- Exact `0`-homogeneity of the gradient-recovery symbol under positive dilations. -/
theorem gradRecoverySymbol_smul {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) (v : E)
    {t : ℝ} (ht : 0 < t) (ξ : E) :
    gradRecoverySymbol hA v (t • ξ) = gradRecoverySymbol hA v ξ := by
  rw [gradRecoverySymbol, gradRecoverySymbol, real_inner_smul_left, parametrixSymbol_smul hA ht,
    smul_smul]
  congr 1; field_simp

/-- The gradient-recovery symbol is smooth away from the origin. -/
theorem contDiffOn_gradRecoverySymbol {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) (v : E) :
    ContDiffOn ℝ ∞ (gradRecoverySymbol hA v) {0}ᶜ :=
  ((contDiff_id.inner ℝ contDiff_const).contDiffOn).smul (contDiffOn_parametrixSymbol hA)

/-- Algebraic recovery identity: `Σ_v(ξ) ∘ A(ξ) = ⟪ξ, v⟫ • id_V` for `ξ ≠ 0`. -/
theorem gradRecoverySymbol_comp_symbol {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) (v : E)
    {ξ : E} (hξ : ξ ≠ 0) :
    (gradRecoverySymbol hA v ξ).comp (A ξ) = ⟪ξ, v⟫_ℝ • ContinuousLinearMap.id ℝ V := by
  rw [gradRecoverySymbol, ContinuousLinearMap.smul_comp, parametrixSymbol_comp_symbol hA hξ]

/-- Uniform operator-norm bound for the `0`-homogeneous gradient-recovery symbol. -/
theorem exists_norm_gradRecoverySymbol_le [FiniteDimensional ℝ E] {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ξ : E, ‖gradRecoverySymbol hA v ξ‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hM⟩ := exists_norm_parametrixSymbol_le hA
  refine ⟨C, hC, fun v ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [mul_nonneg hC.le (norm_nonneg v)]
  have hnξ : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [gradRecoverySymbol, norm_smul, Real.norm_eq_abs]
  calc |⟪ξ, v⟫_ℝ| * ‖parametrixSymbol hA ξ‖
      ≤ (‖ξ‖ * ‖v‖) * (C / ‖ξ‖) := by gcongr; exacts [abs_real_inner_le_norm ξ v, hM ξ hξ]
    _ = C * ‖v‖ := by field_simp

end GradRecoverySymbol

/-! ### Section 2: standard Lean axioms $L^p$ Elliptic Korn Inequality via Mihlin--Hörmander -/

section LpEllipticKornInner

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Scalar complex-valued matrix entry of `gradRecoverySymbol hA`. -/
private def recoveryEntrySymbol {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    (e : E) (w : W) (v : V) (ξ : E) : ℂ :=
  ((⟪gradRecoverySymbol hA e ξ w, v⟫_ℝ : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_recoveryEntrySymbol {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) (e : E) (w : W) (v : V) :
    ContDiffOn ℝ ∞ (recoveryEntrySymbol hA e w v) {0}ᶜ :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn <|
    ((ContinuousLinearMap.apply ℝ V w).contDiff.comp_contDiffOn
      (contDiffOn_gradRecoverySymbol hA e)).inner ℝ contDiffOn_const

omit [FiniteDimensional ℝ E] in
private theorem recoveryEntrySymbol_smul {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsEllipticSymbol A) (e : E) (w : W) (v : V) {t : ℝ} (ht : 0 < t) (ξ : E) :
    recoveryEntrySymbol hA e w v (t • ξ) = recoveryEntrySymbol hA e w v ξ := by
  simp [recoveryEntrySymbol, gradRecoverySymbol_smul hA e ht]

private theorem memLp_recoveryEntrySymbol [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) (e : E) (w : W) (v : V) :
    MemLp (recoveryEntrySymbol hA e w v) (∞ : ℝ≥0∞) (volume : Measure E) := by
  obtain ⟨C, _, hbd⟩ := exists_norm_gradRecoverySymbol_le hA
  have hres : (volume : Measure E).restrict ({0}ᶜ : Set E) = volume :=
    Measure.restrict_eq_self_of_ae_mem (Measure.ae_ne volume 0)
  have haesm : AEStronglyMeasurable (recoveryEntrySymbol hA e w v) (volume : Measure E) :=
    hres ▸ (contDiffOn_recoveryEntrySymbol hA e w v).continuousOn.aestronglyMeasurable
      isOpen_compl_singleton.measurableSet
  refine memLp_top_of_bound haesm (C * ‖e‖ * ‖w‖ * ‖v‖) (.of_forall fun ξ ↦ ?_)
  rw [recoveryEntrySymbol, Complex.norm_real, Real.norm_eq_abs]
  calc |⟪gradRecoverySymbol hA e ξ w, v⟫_ℝ|
      ≤ ‖gradRecoverySymbol hA e ξ w‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖gradRecoverySymbol hA e ξ‖ * ‖w‖) * ‖v‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * ‖e‖ * ‖w‖) * ‖v‖ := by gcongr; exact hbd e ξ

/-- Complexified coordinate component of a `C_c^∞` map as a Schwartz function. -/
private def compSchwartz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : E → H} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : H) : 𝓢(E, ℂ) :=
  (hc.comp_left (g := fun y : H ↦ ((⟪y, w⟫_ℝ : ℝ) : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hf.inner ℝ contDiff_const))

omit [FiniteDimensional ℝ E] in
private theorem compSchwartz_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : E → H} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : H) (x : E) :
    compSchwartz hf hc w x = ((⟪f x, w⟫_ℝ : ℝ) : ℂ) := rfl

omit [FiniteDimensional ℝ E] in
private theorem lineDerivOp_compSchwartz_apply {f : E → V} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (v : V) (e x : E) :
    (∂_{e} (compSchwartz hf hc v)) x = ((⟪fderiv ℝ f x e, v⟫_ℝ : ℝ) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  set L : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ V v)
  have hfun : (compSchwartz hf hc v : E → ℂ) = ⇑L ∘ f := by
    ext y; simp [L, compSchwartz_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hfun, (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- Coercion of a finite sum in `Lp` equals the pointwise sum almost everywhere. -/
private theorem lp_coeFn_sum {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp F p μ) :
    (⇑(∑ i ∈ s, f i) : α → F) =ᵐ[μ] ∑ i ∈ s, (⇑(f i) : α → F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero F p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.add_apply]

/-- Fourier-side recovery identity for every coordinate derivative of a `C_c^∞` field. -/
private theorem fourier_lineDerivOp_compSchwartz_eq_sum [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {u : E → V} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (i : Fin (Module.finrank ℝ E)) (k : Fin (Module.finrank ℝ V)) (ξ : E) :
    𝓕 (∂_{stdOrthonormalBasis ℝ E i} (compSchwartz hu hc (stdOrthonormalBasis ℝ V k))) ξ =
      ∑ j : Fin (Module.finrank ℝ W),
        recoveryEntrySymbol hA (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ W j)
          (stdOrthonormalBasis ℝ V k) ξ *
        𝓕 (compSchwartz (contDiff_firstOrderApply A hu) (hasCompactSupport_firstOrderApply A hc)
          (stdOrthonormalBasis ℝ W j)) ξ := by
  set bE := stdOrthonormalBasis ℝ E
  set bV := stdOrthonormalBasis ℝ V
  set bW := stdOrthonormalBasis ℝ W
  set uS : Fin (Module.finrank ℝ V) → 𝓢(E, ℂ) := fun l ↦ compSchwartz hu hc (bV l)
  set gS : Fin (Module.finrank ℝ W) → 𝓢(E, ℂ) := fun j ↦
    compSchwartz (contDiff_firstOrderApply A hu) (hasCompactSupport_firstOrderApply A hc) (bW j)
  have hg_eq : ∀ j, gS j = ∑ r, ∑ l,
      ((⟪A (bE r) (bV l), bW j⟫_ℝ : ℝ) : ℂ) • (∂_{bE r} (uS l)) := by
    intro j; ext x
    simp only [gS, uS, compSchwartz_apply, sum_apply, smul_apply, lineDerivOp_compSchwartz_apply,
      smul_eq_mul]
    rw [firstOrderApply_def, sum_inner]; push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    conv_lhs => rw [← bV.sum_repr' (fderiv ℝ u x (bE r))]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]; push_cast
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm (bV l)]; ring
  have hFg : ∀ j, 𝓕 (gS j) ξ =
      ∑ r, ∑ l, ((⟪A (bE r) (bV l), bW j⟫_ℝ : ℝ) : ℂ) *
        ((2 * (π : ℂ) * Complex.I * ((⟪ξ, bE r⟫_ℝ : ℝ) : ℂ)) * 𝓕 (uS l) ξ) := fun j ↦ by
    change (SchwartzMap.fourierTransformCLM ℂ (gS j)) ξ = _
    rw [hg_eq j, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul]
    change _ * (𝓕 (∂_{bE r} (uS l)) ξ) = _
    rw [SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul]
  change 𝓕 (∂_{bE i} (uS k)) ξ =
    ∑ j, recoveryEntrySymbol hA (bE i) (bW j) (bV k) ξ * 𝓕 (gS j) ξ
  simp_rw [hFg, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hinner_eval : ∀ l,
      ∑ r, ∑ j, recoveryEntrySymbol hA (bE i) (bW j) (bV k) ξ *
          (((⟪A (bE r) (bV l), bW j⟫_ℝ : ℝ) : ℂ) *
            ((2 * (π : ℂ) * Complex.I * ((⟪ξ, bE r⟫_ℝ : ℝ) : ℂ)) * 𝓕 (uS l) ξ)) =
      (2 * (π : ℂ) * Complex.I *
        ((⟪gradRecoverySymbol hA (bE i) ξ (A ξ (bV l)), bV k⟫_ℝ : ℝ) : ℂ)) * 𝓕 (uS l) ξ := by
    intro l
    have hreal :
        ∑ r, ⟪ξ, bE r⟫_ℝ * ∑ j,
          ⟪gradRecoverySymbol hA (bE i) ξ (bW j), bV k⟫_ℝ * ⟪A (bE r) (bV l), bW j⟫_ℝ =
        ⟪gradRecoverySymbol hA (bE i) ξ (A ξ (bV l)), bV k⟫_ℝ := by
      have hW : ∀ r, ∑ j, ⟪gradRecoverySymbol hA (bE i) ξ (bW j), bV k⟫_ℝ *
            ⟪A (bE r) (bV l), bW j⟫_ℝ =
          ⟪gradRecoverySymbol hA (bE i) ξ (A (bE r) (bV l)), bV k⟫_ℝ := fun r ↦ by
        conv_rhs => rw [← bW.sum_repr' (A (bE r) (bV l))]
        simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (bW j), mul_comm]
      simp_rw [hW]
      have hAξ : A ξ (bV l) = ∑ r, ⟪ξ, bE r⟫_ℝ • A (bE r) (bV l) := by
        conv_lhs => rw [← bE.sum_repr' ξ]
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
          Pi.smul_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_comm (bE r) ξ]
      rw [hAξ, map_sum, sum_inner]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, real_inner_smul_left]
    have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
    push_cast at hcast
    calc _ = (2 * (π : ℂ) * Complex.I * ∑ r, ((⟪ξ, bE r⟫_ℝ : ℝ) : ℂ) *
            ∑ j, ((⟪gradRecoverySymbol hA (bE i) ξ (bW j), bV k⟫_ℝ : ℝ) : ℂ) *
              ((⟪A (bE r) (bV l), bW j⟫_ℝ : ℝ) : ℂ)) * 𝓕 (uS l) ξ := by
          simp_rw [recoveryEntrySymbol, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [hcast]
  simp_rw [hinner_eval]
  rw [SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul]
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp
  have hcomp : ∀ l, ⟪gradRecoverySymbol hA (bE i) ξ (A ξ (bV l)), bV k⟫_ℝ =
      if l = k then ⟪ξ, bE i⟫_ℝ else 0 := fun l ↦ by
    have h := congrArg (fun L : V →L[ℝ] V ↦ L (bV l)) (gradRecoverySymbol_comp_symbol hA (bE i) hξ)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at h
    rw [h, real_inner_smul_left]
    by_cases hlk : l = k
    · subst hlk; rw [real_inner_self_eq_norm_sq, bV.orthonormal.1 l]; simp
    · rw [bV.orthonormal.2 hlk]; simp [hlk]
  simp_rw [hcomp]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [hlk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- `L^2` Fourier-multiplier representation for every coordinate derivative of a `C_c^∞` field. -/
private theorem toLp_lineDerivOp_compSchwartz_eq_sum [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {u : E → V} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (i : Fin (Module.finrank ℝ E)) (k : Fin (Module.finrank ℝ V)) :
    (∂_{stdOrthonormalBasis ℝ E i} (compSchwartz hu hc (stdOrthonormalBasis ℝ V k))).toLp 2
      (volume : Measure E) =
    ∑ j : Fin (Module.finrank ℝ W),
      Lp.fourierMultiplierCLM ℂ
        ((memLp_recoveryEntrySymbol hA (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ W j)
          (stdOrthonormalBasis ℝ V k)).toLp _)
        ((compSchwartz (contDiff_firstOrderApply A hu) (hasCompactSupport_firstOrderApply A hc)
          (stdOrthonormalBasis ℝ W j)).toLp 2 (volume : Measure E)) := by
  set bE := stdOrthonormalBasis ℝ E; set bV := stdOrthonormalBasis ℝ V
  set bW := stdOrthonormalBasis ℝ W
  set mLp : Fin (Module.finrank ℝ W) → Lp ℂ ∞ (volume : Measure E) :=
    fun j ↦ (memLp_recoveryEntrySymbol hA (bE i) (bW j) (bV k)).toLp _
  set gS : Fin (Module.finrank ℝ W) → 𝓢(E, ℂ) := fun j ↦
    compSchwartz (contDiff_firstOrderApply A hu) (hasCompactSupport_firstOrderApply A hc) (bW j)
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  rw [map_sum]
  change 𝓕 ((∂_{bE i} (compSchwartz hu hc (bV k))).toLp 2 (volume : Measure E)) =
    ∑ j, 𝓕 (Lp.fourierMultiplierCLM ℂ (mLp j) ((gS j).toLp 2 (volume : Measure E)))
  rw [SchwartzMap.toLp_fourier_eq]
  simp only [Lp.fourier_fourierMultiplierCLM, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have hsum_ae := lp_coeFn_sum Finset.univ
    (fun j ↦ (mLp j • (𝓕 (gS j)).toLp 2 (volume : Measure E) : Lp ℂ 2 (volume : Measure E)))
  have hsmul_ae : ∀ᵐ ξ ∂(volume : Measure E), ∀ j,
      ((mLp j • (𝓕 (gS j)).toLp 2 (volume : Measure E) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ =
      recoveryEntrySymbol hA (bE i) (bW j) (bV k) ξ * 𝓕 (gS j) ξ := by
    rw [ae_all_iff]; intro j
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (mLp j) ((𝓕 (gS j)).toLp 2 (volume : Measure E)),
      (memLp_recoveryEntrySymbol hA (bE i) (bW j) (bV k)).coeFn_toLp,
      (𝓕 (gS j)).coeFn_toLp (p := 2) (by simp) (volume : Measure E)] with ξ h₁ h₂ h₃
    rw [h₁, Pi.smul_apply', h₂, h₃, smul_eq_mul]
  filter_upwards [(𝓕 (∂_{bE i} (compSchwartz hu hc (bV k)))).coeFn_toLp (p := 2) (by simp)
      (volume : Measure E),
    hsum_ae, hsmul_ae] with ξ hL hS hM
  rw [hL, hS, Finset.sum_apply, fourier_lineDerivOp_compSchwartz_eq_sum hA hu hc i k ξ]
  exact Finset.sum_congr rfl fun j _ ↦ (hM j).symm

/-- Inner-product-codomain $L^p$ elliptic Korn inequality on $C_c^\infty(E; V)$. -/
private theorem exists_eLpNorm_fderiv_le_inner [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → V, ContDiff ℝ ∞ u → HasCompactSupport u →
      eLpNorm (fderiv ℝ u) p volume ≤
        ENNReal.ofReal C * eLpNorm (firstOrderApply A u) p volume := by
  set bE := stdOrthonormalBasis ℝ E; set bV := stdOrthonormalBasis ℝ V
  set bW := stdOrthonormalBasis ℝ W
  set N : ℕ := Module.finrank ℝ E + 1
  obtain ⟨C_MH, hMH⟩ := exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := E) (F := ℂ) (N := N) (by omega) hp hp_top
  have hMih : ∀ i j k, ∃ M : ℝ≥0, ∀ l ≤ N, ∀ ξ ≠ 0,
      ‖iteratedFDeriv ℝ l (recoveryEntrySymbol hA (bE i) (bW j) (bV k)) ξ‖ ≤ M / ‖ξ‖ ^ l :=
    fun i j k ↦ exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq (N := N)
      ((contDiffOn_recoveryEntrySymbol hA (bE i) (bW j) (bV k)).of_le (by simp))
      (fun t ht ξ ↦ recoveryEntrySymbol_smul hA (bE i) (bW j) (bV k) ht ξ)
  choose M hM using hMih
  set C₀ : ℝ≥0 := ∑ i, ∑ k, ∑ j, C_MH * M i j k
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun u hu hc ↦ ?_⟩
  set gS : Fin (Module.finrank ℝ W) → 𝓢(E, ℂ) := fun j ↦
    compSchwartz (contDiff_firstOrderApply A hu) (hasCompactSupport_firstOrderApply A hc) (bW j)
  have hcoord : ∀ i k,
      eLpNorm (⇑(∂_{bE i} (compSchwartz hu hc (bV k)) : 𝓢(E, ℂ))) p volume ≤
        ((∑ j, C_MH * M i j k : ℝ≥0) : ℝ≥0∞) * eLpNorm (firstOrderApply A u) p volume := by
    intro i k
    set mLp : Fin (Module.finrank ℝ W) → Lp ℂ ∞ (volume : Measure E) :=
      fun j ↦ (memLp_recoveryEntrySymbol hA (bE i) (bW j) (bV k)).toLp _
    rw [← eLpNorm_congr_ae ((∂_{bE i} (compSchwartz hu hc (bV k))).coeFn_toLp (p := 2) (by simp)
        volume),
      toLp_lineDerivOp_compSchwartz_eq_sum hA hu hc i k,
      eLpNorm_congr_ae (lp_coeFn_sum Finset.univ _)]
    calc eLpNorm (∑ j, ⇑(Lp.fourierMultiplierCLM ℂ (mLp j) ((gS j).toLp 2 volume))) p volume
        ≤ ∑ j, eLpNorm (⇑(Lp.fourierMultiplierCLM ℂ (mLp j) ((gS j).toLp 2 volume))) p volume :=
          eLpNorm_sum_le hp.le
      _ ≤ ∑ j, (C_MH : ℝ≥0∞) * (M i j k : ℝ≥0∞) * eLpNorm (⇑((gS j).toLp 2 volume)) p volume :=
          Finset.sum_le_sum fun j _ ↦ hMH
            ((contDiffOn_recoveryEntrySymbol hA (bE i) (bW j) (bV k)).of_le (by simp))
            (hM i j k) _ (memLp_recoveryEntrySymbol hA (bE i) (bW j) (bV k)).coeFn_toLp _
      _ ≤ ∑ j, (C_MH : ℝ≥0∞) * (M i j k : ℝ≥0∞) * eLpNorm (firstOrderApply A u) p volume := by
          refine Finset.sum_le_sum fun j _ ↦ ?_; gcongr
          rw [eLpNorm_congr_ae ((gS j).coeFn_toLp (p := 2) (by simp) volume)]
          refine eLpNorm_mono (gS j).continuous.aestronglyMeasurable fun x ↦ ?_
          rw [compSchwartz_apply, Complex.norm_real, Real.norm_eq_abs]
          simpa [bW.orthonormal.1 j] using abs_real_inner_le_norm (firstOrderApply A u x) (bW j)
      _ = ((∑ j, C_MH * M i j k : ℝ≥0) : ℝ≥0∞) * eLpNorm (firstOrderApply A u) p volume := by
          rw [← Finset.sum_mul]; congr 1; push_cast; rfl
  have hpt : ∀ x, ‖fderiv ℝ u x‖ ≤ ∑ i, ∑ k, ‖(∂_{bE i} (compSchwartz hu hc (bV k))) x‖ := by
    intro x
    refine ((fderiv ℝ u x).opNorm_le_sum_norm_apply_orthonormalBasis bE).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    conv_lhs => rw [← bV.sum_repr' (fderiv ℝ u x (bE i))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, bV.orthonormal.1 k, mul_one, Real.norm_eq_abs, lineDerivOp_compSchwartz_apply,
      Complex.norm_real, Real.norm_eq_abs, real_inner_comm]
  calc eLpNorm (fderiv ℝ u) p volume
      ≤ eLpNorm (∑ i, ∑ k, fun x ↦ ‖(∂_{bE i} (compSchwartz hu hc (bV k))) x‖) p volume := by
        refine eLpNorm_mono_real (hu.continuous_fderiv (by simp)).aestronglyMeasurable fun x ↦ ?_
        simpa only [Finset.sum_apply] using hpt x
    _ ≤ ∑ i, eLpNorm (∑ k, fun x ↦ ‖(∂_{bE i} (compSchwartz hu hc (bV k))) x‖) p volume :=
        eLpNorm_sum_le hp.le
    _ ≤ ∑ i, ∑ k, eLpNorm (fun x ↦ ‖(∂_{bE i} (compSchwartz hu hc (bV k))) x‖) p volume :=
        Finset.sum_le_sum fun i _ ↦ eLpNorm_sum_le hp.le
    _ = ∑ i, ∑ k, eLpNorm (⇑(∂_{bE i} (compSchwartz hu hc (bV k)) : 𝓢(E, ℂ))) p volume :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
          eLpNorm_norm _ (∂_{bE i} (compSchwartz hu hc (bV k))).continuous.aestronglyMeasurable
    _ ≤ ∑ i, ∑ k, ((∑ j, C_MH * M i j k : ℝ≥0) : ℝ≥0∞) * eLpNorm (firstOrderApply A u) p volume :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hcoord i k
    _ = (C₀ : ℝ≥0∞) * eLpNorm (firstOrderApply A u) p volume := by
        simp_rw [← Finset.sum_mul]; congr 1; simp only [C₀]; push_cast; rfl
    _ ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) * eLpNorm (firstOrderApply A u) p volume := by
        gcongr; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)

end LpEllipticKornInner

section LpEllipticKorn

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **standard Lean axioms $L^p$ elliptic Korn inequality on $C_c^\infty(E; V)$**: for every
elliptic symbol
`A : E →L[ℝ] (V →L[ℝ] W)` valued in a finite-dimensional real normed space `W` (in particular any
finite-dimensional inner product space or matrix space `E →L[ℝ] E`) and every `1 < p < ∞`, there
exists `C > 0` such that `‖Du‖_{L^p} ≤ C ‖A(D)u‖_{L^p}` for all smooth compactly supported
`u : E → V`. -/
theorem IsEllipticSymbol.exists_eLpNorm_fderiv_le [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → V, ContDiff ℝ ∞ u → HasCompactSupport u →
      eLpNorm (fderiv ℝ u) p volume ≤
        ENNReal.ofReal C * eLpNorm (firstOrderApply A u) p volume := by
  set W' := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  let eW : W ≃L[ℝ] W' :=
    (LinearEquiv.ofFinrankEq W W' (by simp [W'])).toContinuousLinearEquiv
  set A' : E →L[ℝ] (V →L[ℝ] W') :=
    (ContinuousLinearMap.compL ℝ V W W' (eW : W →L[ℝ] W')).comp A
  have hA' : IsEllipticSymbol A' := fun ξ hξ ↦ eW.injective.comp (hA ξ hξ)
  obtain ⟨C, hC, hK⟩ := exists_eLpNorm_fderiv_le_inner hA' hp hp_top
  refine ⟨C * (‖(eW : W →L[ℝ] W')‖ + 1), by positivity, fun u hu hc ↦ ?_⟩
  have hAe : firstOrderApply A' u = fun x ↦ eW (firstOrderApply A u x) := by
    ext x
    simp only [firstOrderApply, A', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearEquiv.coe_coe, map_sum]
  have hle : eLpNorm (firstOrderApply A' u) p volume ≤
      ENNReal.ofReal (‖(eW : W →L[ℝ] W')‖ + 1) * eLpNorm (firstOrderApply A u) p volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (contDiff_firstOrderApply A' hu).continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_) p
    rw [hAe]
    exact ((eW : W →L[ℝ] W').le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  calc eLpNorm (fderiv ℝ u) p volume
      ≤ ENNReal.ofReal C * eLpNorm (firstOrderApply A' u) p volume := hK u hu hc
    _ ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (‖(eW : W →L[ℝ] W')‖ + 1) * eLpNorm (firstOrderApply A u) p volume) := by
        gcongr
    _ = ENNReal.ofReal (C * (‖(eW : W →L[ℝ] W')‖ + 1)) *
          eLpNorm (firstOrderApply A u) p volume := by
        rw [← mul_assoc, ENNReal.ofReal_mul hC.le]

/-- Helper bounding `eLpNorm f p volume` for a continuous function `f` supported in a compact `K`.
-/
private theorem eLpNorm_le_of_compact_bound [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {K : Set E}
    (hf : Continuous f) (hsupp : ∀ x, x ∉ K → f x = 0)
    {M : ℝ} (hbd : ∀ x, ‖f x‖ ≤ M) {p : ℝ≥0∞} :
    eLpNorm f p (volume : Measure E) ≤ ENNReal.ofReal M * (volume K) ^ (1 / p.toReal) := by
  rw [← eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable (fun x hx ↦ by
    by_contra hnot; exact hx (hsupp x hnot))]
  simpa only [Measure.restrict_apply_univ, one_div, mul_comm] using
    eLpNorm_le_of_ae_bound (C := M) hf.aestronglyMeasurable.restrict (.of_forall hbd)

/-- Triangle inequality `‖f‖_p ≤ ‖g‖_p + ‖f - g‖_p` for `1 ≤ p`. -/
private theorem eLpNorm_le_add_sub {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (f g : α → F) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm f p μ ≤ eLpNorm g p μ + eLpNorm (f - g) p μ := by
  have h : f = g + (f - g) := by ext x; simp
  conv_lhs => rw [h]
  exact eLpNorm_add_le hp

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Pointwise bound on `‖firstOrderApply A φ x - firstOrderApply A u x‖` from
`‖fderiv ℝ φ x - fderiv ℝ u x‖`. -/
private theorem norm_firstOrderApply_sub_le (A : E →L[ℝ] (V →L[ℝ] W)) (φ u : E → V) (x : E) :
    ‖firstOrderApply A φ x - firstOrderApply A u x‖ ≤
      (∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖) * ‖fderiv ℝ φ x - fderiv ℝ u x‖ := by
  have hlin : firstOrderApply A φ x - firstOrderApply A u x =
      ∑ i, A (stdOrthonormalBasis ℝ E i)
        ((fderiv ℝ φ x - fderiv ℝ u x) (stdOrthonormalBasis ℝ E i)) := by
    simp only [firstOrderApply, ← Finset.sum_sub_distrib, ← map_sub, sub_apply]
  rw [hlin, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa [(stdOrthonormalBasis ℝ E).orthonormal.1 i] using
    (fderiv ℝ φ x - fderiv ℝ u x).le_opNorm (stdOrthonormalBasis ℝ E i)

/-- **standard Lean axioms $L^p$ elliptic Korn inequality on $C^1_c(\Omega; V)$**: extends the
smooth
elliptic Korn estimate by mollification to all `C¹` compactly supported fields with
`tsupport u ⊆ Ω`, with a constant independent of `Ω`. -/
theorem IsEllipticSymbol.exists_eLpNorm_fderiv_le_contDiff_one [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E) (u : E → V),
      ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ (Ω : Set E) →
      eLpNorm (fderiv ℝ u) p (volume.restrict (Ω : Set E)) ≤
        ENNReal.ofReal C * eLpNorm (firstOrderApply A u) p (volume.restrict (Ω : Set E)) := by
  obtain ⟨C, hC, hsmooth⟩ := hA.exists_eLpNorm_fderiv_le hp hp_top
  refine ⟨C, hC, fun Ω u hu hc hΩ ↦ ?_⟩
  have hDu_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hAu_cont : Continuous (firstOrderApply A u) := by
    change Continuous (fun x ↦
      ∑ i, A (stdOrthonormalBasis ℝ E i) (fderiv ℝ u x (stdOrthonormalBasis ℝ E i)))
    fun_prop
  have hsupp_Du : Function.support (fderiv ℝ u) ⊆ (Ω : Set E) :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans hΩ)
  rw [eLpNorm_restrict_eq_of_support_subset hDu_cont.aestronglyMeasurable hsupp_Du,
    eLpNorm_restrict_eq_of_support_subset hAu_cont.aestronglyMeasurable
      ((support_firstOrderApply_subset A u).trans hsupp_Du)]
  set K₁ : Set E := cthickening 1 (tsupport u)
  have hK₁_rpow_ne : (volume K₁) ^ (1 / p.toReal) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hc.cthickening.measure_lt_top.ne
  set MA : ℝ := ∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖
  have hMA : 0 ≤ MA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set denom : ℝ := (C * MA + 1) * ((volume K₁) ^ (1 / p.toReal)).toReal + 1
  have hdenom_pos : 0 < denom := by positivity
  set δ : ℝ := (ε : ℝ) / denom
  have hδ : 0 < δ := div_pos (NNReal.coe_pos.2 hε) hdenom_pos
  obtain ⟨φ, hφ_supp, hφ_dist⟩ :=
    hu.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := (⊤ : Opens E)) hc subset_rfl
      zero_lt_one (subset_univ _) hδ
  have hDφ_cont : Continuous (fderiv ℝ (φ : E → V)) := φ.contDiff.continuous_fderiv (by simp)
  have hAφ_cont : Continuous (firstOrderApply A (φ : E → V)) :=
    (contDiff_firstOrderApply A φ.contDiff).continuous
  have hdiff_D_supp : ∀ x, x ∉ K₁ → fderiv ℝ u x - fderiv ℝ (φ : E → V) x = 0 := fun x hx ↦ by
    have hDu0 : fderiv ℝ u x = 0 := by
      by_contra hne
      exact hx (self_subset_cthickening (tsupport u)
        (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
    have hDφ0 : fderiv ℝ (φ : E → V) x = 0 := by
      by_contra hne; exact hx (hφ_supp (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
    simp [hDu0, hDφ0]
  have hdiff_A_supp : ∀ x, x ∉ K₁ → firstOrderApply A (φ : E → V) x - firstOrderApply A u x = 0 :=
    fun x hx ↦ by
      have hD_eq : fderiv ℝ (φ : E → V) x = fderiv ℝ u x := (sub_eq_zero.1 (hdiff_D_supp x hx)).symm
      simp [firstOrderApply, hD_eq]
  have hL_D := eLpNorm_le_of_compact_bound (p := p) (hDu_cont.sub hDφ_cont) hdiff_D_supp (M := δ)
    (fun x ↦ by rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]; exact (hφ_dist x).2)
  have hL_A := eLpNorm_le_of_compact_bound (p := p) (hAφ_cont.sub hAu_cont) hdiff_A_supp
    (M := MA * δ) fun x ↦ by
      rw [Pi.sub_apply]
      exact (norm_firstOrderApply_sub_le A φ u x).trans
        (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hφ_dist x).2) hMA)
  have htri_D := eLpNorm_le_add_sub (μ := (volume : Measure E))
    (fderiv ℝ u) (fderiv ℝ (φ : E → V)) hp.le
  have htri_A := eLpNorm_le_add_sub (μ := (volume : Measure E))
    (firstOrderApply A (φ : E → V)) (firstOrderApply A u) hp.le
  have herr_le :
      ENNReal.ofReal C * (ENNReal.ofReal (MA * δ) * (volume K₁) ^ (1 / p.toReal)) +
        ENNReal.ofReal δ * (volume K₁) ^ (1 / p.toReal) ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hK₁_rpow_ne, ← mul_assoc, ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcalc : C * (MA * δ) * ((volume K₁) ^ (1 / p.toReal)).toReal +
        δ * ((volume K₁) ^ (1 / p.toReal)).toReal =
        δ * ((C * MA + 1) * ((volume K₁) ^ (1 / p.toReal)).toReal) := by ring
    rw [hcalc]
    calc δ * ((C * MA + 1) * ((volume K₁) ^ (1 / p.toReal)).toReal)
        ≤ δ * denom := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = (ε : ℝ) := div_mul_cancel₀ _ hdenom_pos.ne'
  calc eLpNorm (fderiv ℝ u) p volume
      ≤ eLpNorm (fderiv ℝ (φ : E → V)) p volume +
          eLpNorm (fderiv ℝ u - fderiv ℝ (φ : E → V)) p volume := htri_D
    _ ≤ ENNReal.ofReal C * eLpNorm (firstOrderApply A (φ : E → V)) p volume +
          ENNReal.ofReal δ * (volume K₁) ^ (1 / p.toReal) :=
        add_le_add (hsmooth φ φ.contDiff φ.hasCompactSupport) hL_D
    _ ≤ ENNReal.ofReal C * (eLpNorm (firstOrderApply A u) p volume +
            ENNReal.ofReal (MA * δ) * (volume K₁) ^ (1 / p.toReal)) +
          ENNReal.ofReal δ * (volume K₁) ^ (1 / p.toReal) := by
        gcongr; exact htri_A.trans (add_le_add le_rfl hL_A)
    _ = ENNReal.ofReal C * eLpNorm (firstOrderApply A u) p volume +
          (ENNReal.ofReal C * (ENNReal.ofReal (MA * δ) * (volume K₁) ^ (1 / p.toReal)) +
            ENNReal.ofReal δ * (volume K₁) ^ (1 / p.toReal)) := by rw [mul_add, add_assoc]
    _ ≤ ENNReal.ofReal C * eLpNorm (firstOrderApply A u) p volume + ε :=
        add_le_add le_rfl herr_le

end LpEllipticKorn

/-! ### Section 3: Canonical Symbols, Non-Factorization, and $L^1$ Sufficiency -/

section CanonicalSymbols

variable (E V : Type*)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Riesz map `E →L[ℝ] StrongDual ℝ E` bundled as an `ℝ`-linear continuous map. -/
private def toDualCLM : E →L[ℝ] StrongDual ℝ E :=
  { toFun := InnerProductSpace.toDual ℝ E
    map_add' := map_add _
    map_smul' := fun c x ↦ by simp
    cont := (InnerProductSpace.toDual ℝ E).continuous }

/-- The operator adjoint `(E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)` bundled as an `ℝ`-linear continuous map. -/
private def adjointCLM : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  { toFun := ContinuousLinearMap.adjoint
    map_add' := map_add _
    map_smul' := fun c L ↦ by simp
    cont := ContinuousLinearMap.adjoint.continuous }

/-- The full gradient symbol `ξ, v ↦ (h ↦ ⟪ξ, h⟫ • v)`. -/
def fullGradSymbol : E →L[ℝ] (V →L[ℝ] (E →L[ℝ] V)) :=
  (StrongDual.smulRightL ℝ E V).comp (toDualCLM E)

/-- Definitional expansion of `fullGradSymbol`. -/
theorem fullGradSymbol_def (ξ : E) (v : V) :
    fullGradSymbol E V ξ v = (InnerProductSpace.toDual ℝ E ξ).smulRight v := by rfl

@[simp, grind =]
theorem fullGradSymbol_apply (ξ : E) (v : V) :
    fullGradSymbol E V ξ v = (InnerProductSpace.toDual ℝ E ξ).smulRight v := by rfl

theorem fullGradSymbol_apply_apply (ξ : E) (v : V) (h : E) :
    fullGradSymbol E V ξ v h = ⟪ξ, h⟫_ℝ • v := by simp

/-- Applying `fullGradSymbol E V` as a first-order differential operator recovers `fderiv ℝ u x`. -/
theorem firstOrderApply_fullGradSymbol (u : E → V) (x : E) :
    firstOrderApply (fullGradSymbol E V) u x = fderiv ℝ u x := by
  ext h
  simp only [firstOrderApply, fullGradSymbol_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' h]
  simp only [map_sum, map_smul]

/-- The full gradient symbol is elliptic. -/
theorem isEllipticSymbol_fullGradSymbol : IsEllipticSymbol (fullGradSymbol E V) := by
  intro ξ hξ
  refine (injective_iff_map_eq_zero (fullGradSymbol E V ξ)).2 fun v hv ↦ ?_
  have h := congrArg (fun L : E →L[ℝ] V ↦ L ξ) hv
  simp only [fullGradSymbol_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at h
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ))

/-- The symmetric gradient symbol `ξ, v ↦ symmPartOp ((toDual ℝ E ξ).smulRight v)`. -/
def symmGradSymbol : E →L[ℝ] (E →L[ℝ] (E →L[ℝ] E)) :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (E →L[ℝ] E) + adjointCLM E))).comp
    (fullGradSymbol E E)

/-- Definitional expansion of `symmGradSymbol`. -/
theorem symmGradSymbol_def (ξ v : E) :
    symmGradSymbol E ξ v =
      TauCeti.PDE.symmPartOp ((InnerProductSpace.toDual ℝ E ξ).smulRight v) := by
  ext u
  apply ext_inner_right ℝ; intro w
  rw [TauCeti.PDE.inner_symmPartOp]
  simp only [symmGradSymbol, adjointCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, fullGradSymbol_apply, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    conj_trivial]

@[simp, grind =]
theorem symmGradSymbol_apply (ξ v : E) :
    symmGradSymbol E ξ v =
      TauCeti.PDE.symmPartOp ((InnerProductSpace.toDual ℝ E ξ).smulRight v) :=
  symmGradSymbol_def E ξ v

theorem symmGradSymbol_apply_apply (ξ v h : E) :
    symmGradSymbol E ξ v h = (1 / 2 : ℝ) • (⟪ξ, h⟫_ℝ • v + ⟪v, h⟫_ℝ • ξ) := by
  apply ext_inner_right ℝ; intro y
  rw [symmGradSymbol_apply, TauCeti.PDE.inner_symmPartOp]
  simp only [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, inner_add_left, real_inner_smul_right, conj_trivial]
  rw [real_inner_comm h v, real_inner_comm y v, real_inner_comm y ξ]; ring

/-- `symmGradSymbol E` is symmetric in `(ξ, v)`. -/
theorem symmGradSymbol_comm (ξ v : E) : symmGradSymbol E ξ v = symmGradSymbol E v ξ := by
  ext h; rw [symmGradSymbol_apply_apply, symmGradSymbol_apply_apply, add_comm]

/-- Applying `symmGradSymbol E` as a first-order operator yields `symmPartOp (fderiv ℝ u x)`. -/
theorem firstOrderApply_symmGradSymbol (u : E → E) (x : E) :
    firstOrderApply (symmGradSymbol E) u x = TauCeti.PDE.symmPartOp (fderiv ℝ u x) := by
  rw [← firstOrderApply_fullGradSymbol E E u x, firstOrderApply, firstOrderApply]
  have hlin : ∀ (s : Finset (Fin (Module.finrank ℝ E))) (f : Fin (Module.finrank ℝ E) → E →L[ℝ] E),
      ∑ i ∈ s, TauCeti.PDE.symmPartOp (f i) = TauCeti.PDE.symmPartOp (∑ i ∈ s, f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, TauCeti.PDE.symmPartOp_add, ih]
  simpa only [symmGradSymbol_apply, fullGradSymbol_apply] using
    hlin Finset.univ (fun i ↦ fullGradSymbol E E (stdOrthonormalBasis ℝ E i)
      (fderiv ℝ u x (stdOrthonormalBasis ℝ E i)))

/-- The symmetric gradient symbol is elliptic in every dimension. -/
theorem isEllipticSymbol_symmGradSymbol : IsEllipticSymbol (symmGradSymbol E) := by
  intro ξ hξ
  refine (injective_iff_map_eq_zero (symmGradSymbol E ξ)).2 fun v hv ↦ ?_
  have h1 : symmGradSymbol E ξ v ξ = 0 := congrArg (fun L : E →L[ℝ] E ↦ L ξ) hv
  rw [symmGradSymbol_apply_apply, real_inner_self_eq_norm_sq] at h1
  have hsum : ‖ξ‖ ^ 2 • v + ⟪v, ξ⟫_ℝ • ξ = 0 := (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have hinner : ⟪‖ξ‖ ^ 2 • v + ⟪v, ξ⟫_ℝ • ξ, ξ⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hinner
  have hξ2 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  have hvξ : ⟪v, ξ⟫_ℝ = 0 := by
    have : (2 * ‖ξ‖ ^ 2) * ⟪v, ξ⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hξ2)
  rw [hvξ, zero_smul, add_zero] at hsum
  exact (smul_eq_zero.1 hsum).resolve_left hξ2

/-- **Full $L^p$ Korn's inequality (`1 < p < ∞`) for the symmetric gradient** on `C^1_c(Ω; E)`. -/
theorem exists_eLpNorm_fderiv_le_symmPartOp [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E) (u : E → E),
      ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ (Ω : Set E) →
      eLpNorm (fderiv ℝ u) p (volume.restrict (Ω : Set E)) ≤
        ENNReal.ofReal C *
          eLpNorm (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ u x)) p
            (volume.restrict (Ω : Set E)) := by
  obtain ⟨C, hC, hK⟩ :=
    (isEllipticSymbol_symmGradSymbol E).exists_eLpNorm_fderiv_le_contDiff_one hp hp_top
  refine ⟨C, hC, fun Ω u hu hc hΩ ↦ ?_⟩
  have heq : firstOrderApply (symmGradSymbol E) u =
      fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ u x) := funext (firstOrderApply_symmGradSymbol E u)
  rw [← heq]
  exact hK Ω u hu hc hΩ

/-- The trace-free symmetric gradient symbol
`ξ, v ↦ symmGradSymbol E ξ v - (⟪ξ, v⟫ / dim E) • id_E`. -/
def traceFreeSymmGradSymbol : E →L[ℝ] (E →L[ℝ] (E →L[ℝ] E)) :=
  symmGradSymbol E -
    ((Module.finrank ℝ E : ℝ)⁻¹ •
      (((StrongDual.smulRightL ℝ E (E →L[ℝ] E)).flip
        (ContinuousLinearMap.id ℝ E)).comp (toDualCLM E)))

/-- Definitional expansion of `traceFreeSymmGradSymbol`. -/
theorem traceFreeSymmGradSymbol_def (ξ v : E) :
    traceFreeSymmGradSymbol E ξ v =
      symmGradSymbol E ξ v -
        (⟪ξ, v⟫_ℝ / (Module.finrank ℝ E : ℝ)) • ContinuousLinearMap.id ℝ E := by
  change symmGradSymbol E ξ v -
      (Module.finrank ℝ E : ℝ)⁻¹ • (⟪ξ, v⟫_ℝ • ContinuousLinearMap.id ℝ E) = _
  rw [smul_smul, div_eq_inv_mul]

@[simp, grind =]
theorem traceFreeSymmGradSymbol_apply (ξ v : E) :
    traceFreeSymmGradSymbol E ξ v =
      symmGradSymbol E ξ v -
        (⟪ξ, v⟫_ℝ / (Module.finrank ℝ E : ℝ)) • ContinuousLinearMap.id ℝ E :=
  traceFreeSymmGradSymbol_def E ξ v

/-- `traceFreeSymmGradSymbol E` is symmetric in `(ξ, v)`. -/
theorem traceFreeSymmGradSymbol_comm (ξ v : E) :
    traceFreeSymmGradSymbol E ξ v = traceFreeSymmGradSymbol E v ξ := by
  rw [traceFreeSymmGradSymbol_apply, traceFreeSymmGradSymbol_apply, symmGradSymbol_comm,
    real_inner_comm]

/-- Applying `traceFreeSymmGradSymbol E` as a first-order operator produces the trace-free
symmetric gradient `symmPartOp (Du) - (tr(Du) / dim E) • id_E`. -/
theorem firstOrderApply_traceFreeSymmGradSymbol (u : E → E) (x : E) :
    firstOrderApply (traceFreeSymmGradSymbol E) u x =
      TauCeti.PDE.symmPartOp (fderiv ℝ u x) -
        (LinearMap.trace ℝ E (fderiv ℝ u x).toLinearMap / (Module.finrank ℝ E : ℝ)) •
          ContinuousLinearMap.id ℝ E := by
  have htr : LinearMap.trace ℝ E (fderiv ℝ u x).toLinearMap =
      ∑ i, ⟪stdOrthonormalBasis ℝ E i, fderiv ℝ u x (stdOrthonormalBasis ℝ E i)⟫_ℝ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (stdOrthonormalBasis ℝ E).toBasis]
    simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [htr, ← firstOrderApply_symmGradSymbol E u x, firstOrderApply, firstOrderApply]
  simp only [traceFreeSymmGradSymbol_apply, Finset.sum_sub_distrib, ← Finset.sum_smul,
    Finset.sum_div]

/-- The trace-free symmetric gradient symbol is elliptic whenever `dim E ≥ 2`. -/
theorem isEllipticSymbol_traceFreeSymmGradSymbol (hE : 2 ≤ Module.finrank ℝ E) :
    IsEllipticSymbol (traceFreeSymmGradSymbol E) := by
  intro ξ hξ
  refine (injective_iff_map_eq_zero (traceFreeSymmGradSymbol E ξ)).2 fun v hv ↦ ?_
  have h1 : traceFreeSymmGradSymbol E ξ v ξ = 0 := congrArg (fun L : E →L[ℝ] E ↦ L ξ) hv
  simp only [traceFreeSymmGradSymbol_apply, sub_apply, symmGradSymbol_apply_apply,
    smul_apply, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, sub_eq_zero] at h1
  have hinner := congrArg (fun y : E ↦ ⟪y, ξ⟫_ℝ) h1
  simp only [inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, conj_trivial] at hinner
  have hξ2 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  have hdim_gt : (1 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
  have hEq : ⟪ξ, v⟫_ℝ * ‖ξ‖ ^ 2 = (⟪ξ, v⟫_ℝ / (Module.finrank ℝ E : ℝ)) * ‖ξ‖ ^ 2 := by
    rw [real_inner_comm ξ v] at hinner
    linarith
  have hξv : ⟪ξ, v⟫_ℝ = 0 := by
    have hmul : ⟪ξ, v⟫_ℝ * (1 - (Module.finrank ℝ E : ℝ)⁻¹) = 0 := by
      have hc := mul_right_cancel₀ hξ2 hEq
      rw [div_eq_mul_inv] at hc; linarith
    refine (mul_eq_zero.1 hmul).resolve_right fun h0 ↦ ?_
    have : (Module.finrank ℝ E : ℝ) = 1 := inv_eq_one.1 (by linarith)
    linarith
  have hvξ : ⟪v, ξ⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [hvξ, hξv, zero_div, zero_smul, add_zero] at h1
  exact (smul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))).resolve_left hξ2

/-- In a `1`-dimensional inner product space, every vector is a scalar multiple of the single
standard orthonormal basis vector. -/
private theorem eq_inner_smul_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) (x : E) :
    x = ⟪stdOrthonormalBasis ℝ E ⟨0, by omega⟩, x⟫_ℝ • stdOrthonormalBasis ℝ E ⟨0, by omega⟩ := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : ∑ i : Fin (Module.finrank ℝ E), ⟪b i, x⟫_ℝ • b i =
      ⟪b ⟨0, by omega⟩, x⟫_ℝ • b ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro i _ hi; exact absurd (by ext; omega : i = ⟨0, by omega⟩) hi
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [← hsum]; exact (b.sum_repr' x).symm

/-- In dimension `1`, the symmetric gradient symbol coincides with the full gradient symbol. -/
theorem symmGradSymbol_eq_fullGradSymbol_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) :
    symmGradSymbol E = fullGradSymbol E E := by
  let e : E := stdOrthonormalBasis ℝ E ⟨0, by omega⟩
  have hrepr := eq_inner_smul_of_finrank_eq_one E hE
  have he : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, by omega⟩, one_pow]
  ext ξ v h
  rw [symmGradSymbol_apply_apply, fullGradSymbol_apply_apply]
  conv_lhs => rw [hrepr ξ, hrepr v, hrepr h]
  conv_rhs => rw [hrepr ξ, hrepr v, hrepr h]
  simp only [e, real_inner_smul_left, real_inner_smul_right, he, mul_one, smul_smul]
  rw [← add_smul, smul_smul]; congr 1; ring

/-- In dimension `1`, the trace-free symmetric gradient symbol vanishes identically. -/
theorem traceFreeSymmGradSymbol_eq_zero_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) :
    traceFreeSymmGradSymbol E = 0 := by
  let e : E := stdOrthonormalBasis ℝ E ⟨0, by omega⟩
  have hrepr := eq_inner_smul_of_finrank_eq_one E hE
  have he : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, by omega⟩, one_pow]
  ext ξ v h
  simp only [traceFreeSymmGradSymbol_apply, symmGradSymbol_eq_fullGradSymbol_of_finrank_eq_one E hE,
    hE, Nat.cast_one, div_one, sub_apply, fullGradSymbol_apply_apply, smul_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  conv_lhs => rw [hrepr ξ, hrepr v, hrepr h]
  simp only [e, real_inner_smul_left, real_inner_smul_right, he, mul_one, smul_smul, ← sub_smul]
  rw [show ⟪e, h⟫_ℝ * ⟪e, ξ⟫_ℝ * ⟪e, v⟫_ℝ - ⟪e, v⟫_ℝ * ⟪e, ξ⟫_ℝ * ⟪e, h⟫_ℝ = 0 by ring, zero_smul]

/-- Sharpness counterexample: in dimension `1`, the trace-free symmetric gradient symbol is not
elliptic. -/
theorem not_isEllipticSymbol_traceFreeSymmGradSymbol_finOne (hE : Module.finrank ℝ E = 1) :
    ¬ IsEllipticSymbol (traceFreeSymmGradSymbol E) := by
  rw [traceFreeSymmGradSymbol_eq_zero_of_finrank_eq_one E hE]
  have : Nontrivial E := ⟨⟨stdOrthonormalBasis ℝ E ⟨0, by omega⟩, 0, fun h0 ↦ by
    have hn : ‖stdOrthonormalBasis ℝ E ⟨0, by omega⟩‖ = 1 :=
      (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, by omega⟩
    simp [h0] at hn⟩⟩
  exact not_isEllipticSymbol_zero

/-- Any symbol `B` symmetric in `(ξ, v)` cannot factor `fullGradSymbol E E` when `dim E ≥ 2`. -/
private theorem not_exists_factor_of_symm {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (hE : 2 ≤ Module.finrank ℝ E) (B : E →L[ℝ] (E →L[ℝ] W')) (hsymm : ∀ ξ v, B ξ v = B v ξ) :
    ¬ ∃ C : W' →L[ℝ] (E →L[ℝ] E), ∀ ξ : E, fullGradSymbol E E ξ = C.comp (B ξ) := by
  rintro ⟨C, hC⟩
  let b := stdOrthonormalBasis ℝ E
  let e₀ : E := b ⟨0, by omega⟩
  let e₁ : E := b ⟨1, by omega⟩
  have heq : fullGradSymbol E E e₀ e₁ = fullGradSymbol E E e₁ e₀ := by
    calc fullGradSymbol E E e₀ e₁ = C (B e₀ e₁) := by rw [hC e₀]; rfl
      _ = C (B e₁ e₀) := by rw [hsymm]
      _ = fullGradSymbol E E e₁ e₀ := by rw [hC e₁]; rfl
  have heval := congrArg (fun L : E →L[ℝ] E ↦ L e₀) heq
  simp only [fullGradSymbol_apply_apply] at heval
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 ⟨0, by omega⟩, one_pow]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := b.orthonormal.2 (Fin.ne_of_val_ne (by norm_num))
  rw [h00, h10, one_smul, zero_smul] at heval
  have hn1 : ‖e₁‖ = 1 := b.orthonormal.1 ⟨1, by omega⟩
  simp [heval] at hn1

/-- **Algebraic non-factorization (symmetric gradient)**: when `dim E ≥ 2`, the full gradient
symbol does not factor through the symmetric gradient symbol via any linear map `C`. -/
theorem not_exists_factor_fullGrad_through_symmGrad (hE : 2 ≤ Module.finrank ℝ E) :
    ¬ ∃ C : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E),
      ∀ ξ : E, fullGradSymbol E E ξ = C.comp (symmGradSymbol E ξ) :=
  not_exists_factor_of_symm E hE (symmGradSymbol E) (symmGradSymbol_comm E)

/-- **Algebraic non-factorization (trace-free symmetric gradient)**: when `dim E ≥ 1`, the full
gradient symbol does not factor through the trace-free symmetric gradient symbol via any linear
map `C`. -/
theorem not_exists_factor_fullGrad_through_traceFreeSymmGrad (hE : 1 ≤ Module.finrank ℝ E) :
    ¬ ∃ C : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E),
      ∀ ξ : E, fullGradSymbol E E ξ = C.comp (traceFreeSymmGradSymbol E ξ) := by
  by_cases h1 : Module.finrank ℝ E = 1
  · rintro ⟨C, hC⟩
    let b := stdOrthonormalBasis ℝ E
    let e₀ : E := b ⟨0, by omega⟩
    have hzero := traceFreeSymmGradSymbol_eq_zero_of_finrank_eq_one E h1
    have hfe := congrArg (fun L : E →L[ℝ] E ↦ L e₀)
      (congrArg (fun L : E →L[ℝ] (E →L[ℝ] E) ↦ L e₀) (hC e₀))
    simp only [hzero, zero_apply, ContinuousLinearMap.comp_zero, fullGradSymbol_apply_apply,
      real_inner_self_eq_norm_sq] at hfe
    have hn0 : ‖e₀‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
    rw [hn0, one_pow, one_smul] at hfe
    simp [hfe] at hn0
  · exact not_exists_factor_of_symm E (by omega) (traceFreeSymmGradSymbol E)
      (traceFreeSymmGradSymbol_comm E)

/-- Sharpness in dimension `1`: the full gradient symbol factors through the symmetric gradient
symbol via the identity operator. -/
theorem exists_factor_fullGrad_through_symmGrad_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) :
    ∃ C : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E),
      ∀ ξ : E, fullGradSymbol E E ξ = C.comp (symmGradSymbol E ξ) :=
  ⟨ContinuousLinearMap.id ℝ (E →L[ℝ] E), fun ξ ↦ by
    rw [symmGradSymbol_eq_fullGradSymbol_of_finrank_eq_one E hE, ContinuousLinearMap.id_comp]⟩

end CanonicalSymbols

section L1FactorSufficiency

variable {I E V W X : Type*} [Fintype I] [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Factorization sufficiency for `L¹` domination estimates**: if a finite linear
differential system `∑ i, A₂ i x (Dφ i x)` factors almost everywhere through
`∑ i, A₁ i x (Dφ i x)` via a uniformly bounded operator field `C : E → W →L[ℝ] X` (`‖C x‖ ≤ c`
a.e.), then the `L¹` seminorm satisfies the corresponding domination bound with constant `c`. -/
theorem eLpNorm_one_le_of_ae_factor (μ : Measure E)
    (A₁ : I → E → V →L[ℝ] W) (A₂ : I → E → V →L[ℝ] X) (Dφ : I → E → V)
    (C : E → W →L[ℝ] X) (c : ℝ)
    (hmeas : AEStronglyMeasurable (fun x ↦ ∑ i, A₂ i x (Dφ i x)) μ)
    (hC : ∀ᵐ x ∂μ, ‖C x‖ ≤ c)
    (hfac : ∀ i, ∀ᵐ x ∂μ, A₂ i x = (C x).comp (A₁ i x)) :
    eLpNorm (fun x ↦ ∑ i, A₂ i x (Dφ i x)) 1 μ ≤
      ENNReal.ofReal c * eLpNorm (fun x ↦ ∑ i, A₁ i x (Dφ i x)) 1 μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas ?_ 1
  filter_upwards [hC, ae_all_iff.2 hfac] with x hxC hxfac
  have hsum : ∑ i, A₂ i x (Dφ i x) = C x (∑ i, A₁ i x (Dφ i x)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hxfac i, ContinuousLinearMap.comp_apply]
  rw [hsum]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hxC (norm_nonneg _))

end L1FactorSufficiency

end TauCeti
