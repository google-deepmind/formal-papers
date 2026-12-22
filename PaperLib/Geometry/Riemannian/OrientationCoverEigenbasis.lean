/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.OrientationCoverL2

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Sphere.Connected
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Unoriented Closed-Manifold Eigenbases and Orientation Double-Cover Weyl Decomposition

This module extends the closed-manifold Laplace–Beltrami eigenbasis and Weyl counting theory
to arbitrary (possibly non-orientable) compact boundaryless Hausdorff smooth Riemannian manifolds
`(M, g)` via the canonically oriented Riemannian orientation double cover
`proj : OrientationCoverWithMetric I M → M`:

1. **Deck-odd spectrum and simultaneous even/odd eigenbasis**:
   `oddHodgeH1Submodule`, `oddLaplaceEigenvalue`, `oddLaplaceEigenvalueCounting`,
   `oddLaplaceEigenvalueStrictCounting`, and `exists_orientationCover_even_odd_eigenbasis`
   decompose `H¹` and `L²` on `OrientationCoverWithMetric I M` into `τ`-even and `τ`-odd
   eigenbases, descending to `M` and yielding `N_W(Λ) = N_M(Λ) + N_odd(Λ)`.
2. **Unoriented closed-manifold eigenbasis and Weyl counting invariance**:
   * `exists_hilbertBasis_laplaceBeltrami` produces a `ℕ`-indexed orthonormal basis of smooth
     Laplace–Beltrami eigenfunctions in `Lp ℝ 2 (riemannianVolume I M)` without an orientability
     assumption.
   * `eigenvalueCounting_eq_laplaceEigenvalueCounting` proves that any `ℕ`-indexed smooth
     orthonormal eigenbasis reproduces `laplaceEigenvalueCounting I M Λ` and
     `laplaceEigenvalueStrictCounting I M Λ`.
   * `laplaceEigenvalueCounting_orientationCover_eq` and
     `laplaceEigenvalueCounting_le_orientationCover` prove `N_W(Λ) = N_M(Λ) + N_odd(Λ) ≥ N_M(Λ)`
     (and the strict `< Λ` counterpart).
3. **Concrete non-vacuity witnesses**:
   Explicit spectral and counting witnesses on the flat unit circle
   `WithMetric (flatAddCircleMetric 1)` and on the unoriented round `2`-sphere `UnitSphereTwo`
   with its orientation double cover.

## Main declarations

* `TauCeti.Manifold.oddHodgeH1Submodule`, `TauCeti.Manifold.oddHodgeL2Submodule`,
  `TauCeti.Manifold.oddLaplaceEigenvalue`, `TauCeti.Manifold.oddLaplaceEigenvalueCounting`,
  `TauCeti.Manifold.oddLaplaceEigenvalueStrictCounting`: deck-odd variational subspaces,
  spectrum, and Weyl counting functions on `OrientationCoverWithMetric I M`.
* `TauCeti.Manifold.exists_orientationCover_even_odd_eigenbasis`: simultaneous `τ`-even and `τ`-odd
  orthonormal eigenbases with `N_W(Λ) = N_M(Λ) + N_odd(Λ)`.
* `TauCeti.Manifold.exists_hilbertBasis_laplaceBeltrami`: unoriented `ℕ`-indexed smooth
  orthonormal Laplace–Beltrami eigenbasis on `M`.
* `TauCeti.Manifold.eigenvalueCounting_eq_laplaceEigenvalueCounting`: basis-independence of Weyl
  counting functions on unoriented closed manifolds.
* `TauCeti.Manifold.laplaceEigenvalueCounting_orientationCover_eq`,
  `TauCeti.Manifold.laplaceEigenvalueCounting_le_orientationCover`,
  `TauCeti.Manifold.laplaceEigenvalueStrictCounting_orientationCover_eq`,
  `TauCeti.Manifold.laplaceEigenvalueStrictCounting_le_orientationCover`: double-cover Weyl
  counting identities and inequalities.
* `TauCeti.Manifold.witness_closedEigenbasis_unitAddCircle`,
  `TauCeti.Manifold.witness_closedEigenbasis_unitSphereTwo`: concrete `[Nontrivial]` witnesses.

## References

* Yuval Zelig, Shai Dekel, *Numerical Methods For PDEs Over Manifolds Using Spectral Physics
  Informed Neural Networks*, arXiv:2302.05322 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

namespace TauCeti.Manifold

private lemma eigenvalueCounting_sum_eq
    {s₁ s₂ : Type*} (f₁ : s₁ → ℝ) (f₂ : s₂ → ℝ) (Λ : ℝ)
    (hfin₁ : {x : s₁ | f₁ x ≤ Λ}.Finite) (hfin₂ : {y : s₂ | f₂ y ≤ Λ}.Finite) :
    Nat.card {z : s₁ ⊕ s₂ | Sum.elim f₁ f₂ z ≤ Λ} =
      Nat.card {x : s₁ | f₁ x ≤ Λ} + Nat.card {y : s₂ | f₂ y ≤ Λ} := by
  let _ : Fintype {x : s₁ | f₁ x ≤ Λ} := hfin₁.fintype
  let _ : Fintype {y : s₂ | f₂ y ≤ Λ} := hfin₂.fintype
  let e : ↥{z : s₁ ⊕ s₂ | Sum.elim f₁ f₂ z ≤ Λ} ≃
      ↥{x : s₁ | f₁ x ≤ Λ} ⊕ ↥{y : s₂ | f₂ y ≤ Λ} :=
    { toFun := fun z ↦ match z with
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
        | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
      invFun := fun w ↦ match w with
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := fun z ↦ by rcases z with ⟨x | y, h⟩ <;> rfl
      right_inv := fun w ↦ by rcases w with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum]

private lemma eigenvalueStrictCounting_sum_eq
    {s₁ s₂ : Type*} (f₁ : s₁ → ℝ) (f₂ : s₂ → ℝ) (Λ : ℝ)
    (hfin₁ : {x : s₁ | f₁ x < Λ}.Finite) (hfin₂ : {y : s₂ | f₂ y < Λ}.Finite) :
    Nat.card {z : s₁ ⊕ s₂ | Sum.elim f₁ f₂ z < Λ} =
      Nat.card {x : s₁ | f₁ x < Λ} + Nat.card {y : s₂ | f₂ y < Λ} := by
  let _ : Fintype {x : s₁ | f₁ x < Λ} := hfin₁.fintype
  let _ : Fintype {y : s₂ | f₂ y < Λ} := hfin₂.fintype
  let e : ↥{z : s₁ ⊕ s₂ | Sum.elim f₁ f₂ z < Λ} ≃
      ↥{x : s₁ | f₁ x < Λ} ⊕ ↥{y : s₂ | f₂ y < Λ} :=
    { toFun := fun z ↦ match z with
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
        | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
      invFun := fun w ↦ match w with
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := fun z ↦ by rcases z with ⟨x | y, h⟩ <;> rfl
      right_inv := fun w ↦ by rcases w with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum]

private lemma isometricInvolution_even_odd_spectral
    {V H₀ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    (J : V →L[ℝ] H₀) (hJ_comp : IsCompactOperator J)
    (hJ_inj : Function.Injective J) (hJ_dense : DenseRange J)
    (hJ_norm : ∀ w : V, ‖J w‖ ≤ ‖w‖)
    (D : V →L[ℝ] V →L[ℝ] ℝ)
    (hD_apply : ∀ u v : V, D u v = ⟪u, v⟫_ℝ - ⟪J u, J v⟫_ℝ)
    (hD_symm : ∀ u v : V, D u v = D v u)
    (T_V : V ≃ₗᵢ[ℝ] V) (hTV_inv : Function.Involutive T_V)
    (T_H : H₀ ≃ₗᵢ[ℝ] H₀) (hTH_inv : Function.Involutive T_H)
    (hJT : ∀ w : V, T_H (J w) = J (T_V w))
    (VNeg : Submodule ℝ V)
    (hVNeg : VNeg = LinearMap.ker (T_V.toLinearMap + LinearMap.id))
    (HPos HNeg : Submodule ℝ H₀)
    (hHPos : HPos = LinearMap.ker (T_H.toLinearMap - LinearMap.id))
    (hHNeg : HNeg = LinearMap.ker (T_H.toLinearMap + LinearMap.id))
    (hinfPos : ¬ FiniteDimensional ℝ HPos)
    (hinfNeg : ¬ FiniteDimensional ℝ HNeg) :
    ∃ (bPos : HilbertBasis ℕ ℝ HPos)
      (lamPos : ℕ → ℝ) (uPos : ℕ → V)
      (bNeg : HilbertBasis ℕ ℝ HNeg)
      (lamNeg : ℕ → ℝ) (uNeg : ℕ → V)
      (bAll : HilbertBasis ℕ ℝ H₀) (eAll : ℕ ≃ ℕ ⊕ ℕ),
      IsClosed (HPos : Set H₀) ∧
      Monotone lamPos ∧ 0 ≤ lamPos 0 ∧ Tendsto lamPos atTop atTop ∧
      (∀ R : ℝ, {k : ℕ | lamPos k ≤ R}.Finite) ∧
      (∀ k, J (uPos k) = (bPos k).val) ∧
      (∀ k, T_H (bPos k).val = (bPos k).val) ∧
      (∀ k (v : V), D (uPos k) v = lamPos k * ⟪(bPos k).val, J v⟫_ℝ) ∧
      Monotone lamNeg ∧ 0 ≤ lamNeg 0 ∧ Tendsto lamNeg atTop atTop ∧
      (∀ R : ℝ, {k : ℕ | lamNeg k ≤ R}.Finite) ∧
      (∀ k, J (uNeg k) = (bNeg k).val) ∧
      (∀ k, T_H (bNeg k).val = -(bNeg k).val) ∧
      (∀ k (v : V), D (uNeg k) v = lamNeg k * ⟪(bNeg k).val, J v⟫_ℝ) ∧
      (∀ k, lamNeg k =
        ((D.bilinearComp VNeg.subtypeL VNeg.subtypeL).toBilinForm.courantFischer
          (((innerSL ℝ).bilinearComp J J).bilinearComp
            VNeg.subtypeL VNeg.subtypeL).toBilinForm ⊤ k)) ∧
      Monotone (Sum.elim lamPos lamNeg ∘ eAll) ∧
      (∀ k, bAll k = Sum.elim (fun i ↦ (bPos i).val) (fun j ↦ (bNeg j).val) (eAll k)) := by
  classical
  obtain ⟨hclVPos, hclVNeg, horthV, hsupV⟩ := isometricInvolution_split T_V hTV_inv
  rw [← hVNeg] at hclVNeg horthV hsupV
  obtain ⟨hclHPos, hclHNeg, horthH, hsupH⟩ := isometricInvolution_split T_H hTH_inv
  rw [← hHPos] at hclHPos horthH hsupH
  rw [← hHNeg] at hclHNeg horthH hsupH
  let VPos : Submodule ℝ V := LinearMap.ker (T_V.toLinearMap - LinearMap.id)
  let _ : CompleteSpace VPos := hclVPos.completeSpace_coe
  let _ : CompleteSpace VNeg := hclVNeg.completeSpace_coe
  let _ : CompleteSpace HPos := hclHPos.completeSpace_coe
  let _ : CompleteSpace HNeg := hclHNeg.completeSpace_coe
  have hJ_memPos : ∀ w : VPos, J w.val ∈ HPos := fun ⟨w, hw⟩ ↦ by
    have hw' : T_V w = w := sub_eq_zero.mp hw
    rw [hHPos, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
    change T_H (J w) - J w = 0
    rw [hJT w, hw', sub_self]
  have hJ_memNeg : ∀ w : VNeg, J w.val ∈ HNeg := fun ⟨w, hw⟩ ↦ by
    rw [hVNeg] at hw
    have hw' : T_V w = -w := add_eq_zero_iff_eq_neg.mp hw
    rw [hHNeg, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    change T_H (J w) + J w = 0
    rw [hJT w, hw', map_neg, neg_add_cancel]
  let JPos : VPos →L[ℝ] HPos := (J.comp VPos.subtypeL).codRestrict HPos hJ_memPos
  let JNeg : VNeg →L[ℝ] HNeg := (J.comp VNeg.subtypeL).codRestrict HNeg hJ_memNeg
  have hJPos_comp : IsCompactOperator JPos :=
    isCompactOperator_codRestrict_of_isClosed hclHPos (hJ_comp.comp_clm VPos.subtypeL) hJ_memPos
  have hJNeg_comp : IsCompactOperator JNeg :=
    isCompactOperator_codRestrict_of_isClosed hclHNeg (hJ_comp.comp_clm VNeg.subtypeL) hJ_memNeg
  have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hJPos_dense : DenseRange JPos := by
    rw [Metric.denseRange_iff]
    rintro ⟨y, hy⟩ ε hε
    rw [hHPos] at hy
    have hy_eq : T_H y = y := sub_eq_zero.mp hy
    have hy_half : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by rw [← add_smul, h12, one_smul]
    obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp hJ_dense y ε hε
    have hvPos : (1 / 2 : ℝ) • (v + T_V v) ∈ VPos := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      change T_V ((1 / 2 : ℝ) • (v + T_V v)) - (1 / 2 : ℝ) • (v + T_V v) = 0
      rw [map_smul, map_add, hTV_inv v, add_comm (T_V v) v, sub_self]
    refine ⟨⟨(1 / 2 : ℝ) • (v + T_V v), hvPos⟩, ?_⟩
    rw [Subtype.dist_eq]
    change dist y (J ((1 / 2 : ℝ) • (v + T_V v))) < ε
    rw [dist_comm, map_smul, map_add, ← hJT v, dist_eq_norm]
    have hdiff : (1 / 2 : ℝ) • (J v + T_H (J v)) - y =
        (1 / 2 : ℝ) • ((J v - y) + T_H (J v - y)) :=
      calc (1 / 2 : ℝ) • (J v + T_H (J v)) - y
          = (1 / 2 : ℝ) • J v + (1 / 2 : ℝ) • T_H (J v) -
              ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y) := by rw [smul_add, hy_half]
        _ = ((1 / 2 : ℝ) • J v - (1 / 2 : ℝ) • y) +
              ((1 / 2 : ℝ) • T_H (J v) - (1 / 2 : ℝ) • y) := by abel
        _ = (1 / 2 : ℝ) • ((J v - y) + T_H (J v - y)) := by
              rw [map_sub, hy_eq, smul_add, smul_sub, smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : ‖(J v - y) + T_H (J v - y)‖ ≤ ‖J v - y‖ + ‖T_H (J v - y)‖ := norm_add_le _ _
    rw [T_H.norm_map] at htri
    rw [dist_comm, dist_eq_norm] at hv
    calc (1 / 2 : ℝ) * ‖(J v - y) + T_H (J v - y)‖
        ≤ (1 / 2 : ℝ) * (‖J v - y‖ + ‖J v - y‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ < (1 / 2 : ℝ) * (ε + ε) :=
          mul_lt_mul_of_pos_left (add_lt_add hv hv) (by positivity)
      _ = ε := by ring
  have hJNeg_dense : DenseRange JNeg := by
    rw [Metric.denseRange_iff]
    rintro ⟨y, hy⟩ ε hε
    rw [hHNeg] at hy
    have hy_eq : T_H y = -y := add_eq_zero_iff_eq_neg.mp hy
    have hy_half : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by rw [← add_smul, h12, one_smul]
    obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp hJ_dense y ε hε
    have hvNeg : (1 / 2 : ℝ) • (v - T_V v) ∈ VNeg := by
      rw [hVNeg, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
      change T_V ((1 / 2 : ℝ) • (v - T_V v)) + (1 / 2 : ℝ) • (v - T_V v) = 0
      rw [map_smul, map_sub, hTV_inv v, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
    refine ⟨⟨(1 / 2 : ℝ) • (v - T_V v), hvNeg⟩, ?_⟩
    rw [Subtype.dist_eq]
    change dist y (J ((1 / 2 : ℝ) • (v - T_V v))) < ε
    rw [dist_comm, map_smul, map_sub, ← hJT v, dist_eq_norm]
    have hdiff : (1 / 2 : ℝ) • (J v - T_H (J v)) - y =
        (1 / 2 : ℝ) • ((J v - y) - T_H (J v - y)) :=
      calc (1 / 2 : ℝ) • (J v - T_H (J v)) - y
          = (1 / 2 : ℝ) • J v - (1 / 2 : ℝ) • T_H (J v) -
              ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y) := by rw [smul_sub, hy_half]
        _ = ((1 / 2 : ℝ) • J v - (1 / 2 : ℝ) • y) -
              ((1 / 2 : ℝ) • T_H (J v) + (1 / 2 : ℝ) • y) := by abel
        _ = (1 / 2 : ℝ) • ((J v - y) - T_H (J v - y)) := by
              rw [map_sub, hy_eq, sub_neg_eq_add, smul_sub, smul_sub, smul_add]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : ‖(J v - y) - T_H (J v - y)‖ ≤ ‖J v - y‖ + ‖T_H (J v - y)‖ := norm_sub_le _ _
    rw [T_H.norm_map] at htri
    rw [dist_comm, dist_eq_norm] at hv
    calc (1 / 2 : ℝ) * ‖(J v - y) - T_H (J v - y)‖
        ≤ (1 / 2 : ℝ) * (‖J v - y‖ + ‖J v - y‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ < (1 / 2 : ℝ) * (ε + ε) :=
          mul_lt_mul_of_pos_left (add_lt_add hv hv) (by positivity)
      _ = ε := by ring
  let BPos : VPos →L[ℝ] VPos →L[ℝ] ℝ := (innerSL ℝ).bilinearComp VPos.subtypeL VPos.subtypeL
  let BNeg : VNeg →L[ℝ] VNeg →L[ℝ] ℝ := (innerSL ℝ).bilinearComp VNeg.subtypeL VNeg.subtypeL
  have hBPos : IsCoercive BPos := ⟨1, one_pos, fun w ↦ by
    change 1 * ‖w‖ * ‖w‖ ≤ ⟪w.val, w.val⟫_ℝ
    rw [one_mul, ← sq, real_inner_self_eq_norm_sq, Submodule.norm_coe]⟩
  have hBNeg : IsCoercive BNeg := ⟨1, one_pos, fun w ↦ by
    change 1 * ‖w‖ * ‖w‖ ≤ ⟪w.val, w.val⟫_ℝ
    rw [one_mul, ← sq, real_inner_self_eq_norm_sq, Submodule.norm_coe]⟩
  obtain ⟨sPos, bPos₀, kappaPos, uPos₀, hbPos₀_coe, hkappaPos_pos, huPos_ne, hJuPos, heqPos,
      hsumPos⟩ :=
    hBPos.exists_hilbertBasis_forall_apply_eq_smul_inner hJPos_comp hJPos_dense
      (fun u v ↦ real_inner_comm v.val u.val)
  obtain ⟨sNeg, bNeg₀, kappaNeg, uNeg₀, hbNeg₀_coe, hkappaNeg_pos, huNeg_ne, hJuNeg, heqNeg,
      hsumNeg⟩ :=
    hBNeg.exists_hilbertBasis_forall_apply_eq_smul_inner hJNeg_comp hJNeg_dense
      (fun u v ↦ real_inner_comm v.val u.val)
  have hkappaPos_ge : ∀ i : sPos, 1 ≤ kappaPos i := fun i ↦ by
    have hself : ‖(uPos₀ i).val‖ ^ 2 = kappaPos i * ‖(JPos (uPos₀ i)).val‖ ^ 2 := by
      have h1 : BPos (uPos₀ i) (uPos₀ i) = kappaPos i * ⟪JPos (uPos₀ i), JPos (uPos₀ i)⟫_ℝ :=
        heqPos i (uPos₀ i)
      change ⟪(uPos₀ i).val, (uPos₀ i).val⟫_ℝ =
          kappaPos i * ⟪(JPos (uPos₀ i)).val, (JPos (uPos₀ i)).val⟫_ℝ
        at h1
      rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    have hnorm_le : ‖(JPos (uPos₀ i)).val‖ ^ 2 ≤ ‖(uPos₀ i).val‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hJ_norm (uPos₀ i).val) 2
    have hu_pos : 0 < ‖(uPos₀ i).val‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ huPos_ne i (Subtype.ext h0))
    have hle : ‖(uPos₀ i).val‖ ^ 2 ≤ kappaPos i * ‖(uPos₀ i).val‖ ^ 2 :=
      hself.le.trans (mul_le_mul_of_nonneg_left hnorm_le (hkappaPos_pos i).le)
    nlinarith
  have hkappaNeg_ge : ∀ j : sNeg, 1 ≤ kappaNeg j := fun j ↦ by
    have hself : ‖(uNeg₀ j).val‖ ^ 2 = kappaNeg j * ‖(JNeg (uNeg₀ j)).val‖ ^ 2 := by
      have h1 : BNeg (uNeg₀ j) (uNeg₀ j) = kappaNeg j * ⟪JNeg (uNeg₀ j), JNeg (uNeg₀ j)⟫_ℝ :=
        heqNeg j (uNeg₀ j)
      change ⟪(uNeg₀ j).val, (uNeg₀ j).val⟫_ℝ =
          kappaNeg j * ⟪(JNeg (uNeg₀ j)).val, (JNeg (uNeg₀ j)).val⟫_ℝ
        at h1
      rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    have hnorm_le : ‖(JNeg (uNeg₀ j)).val‖ ^ 2 ≤ ‖(uNeg₀ j).val‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hJ_norm (uNeg₀ j).val) 2
    have hu_pos : 0 < ‖(uNeg₀ j).val‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ huNeg_ne j (Subtype.ext h0))
    have hle : ‖(uNeg₀ j).val‖ ^ 2 ≤ kappaNeg j * ‖(uNeg₀ j).val‖ ^ 2 :=
      hself.le.trans (mul_le_mul_of_nonneg_left hnorm_le (hkappaNeg_pos j).le)
    nlinarith
  have hSxPos : ∀ i : sPos, hBPos.formSolutionOperator JPos (bPos₀ i) =
      ((kappaPos i - 1) + 1)⁻¹ • bPos₀ i := fun i ↦ by
    have hs1 := hsumPos (bPos₀ i)
    have hsing : ∀ y : sPos, (kappaPos y)⁻¹ • bPos₀.repr (bPos₀ i) y • bPos₀ y =
        if y = i then (kappaPos i)⁻¹ • bPos₀ i else 0 := fun y ↦ by
      rw [bPos₀.repr_apply_apply, orthonormal_iff_ite.mp bPos₀.orthonormal y i]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hsing] at hs1
    rw [show (kappaPos i - 1) + 1 = kappaPos i by ring]
    exact hs1.unique (hasSum_ite_eq i ((kappaPos i)⁻¹ • bPos₀ i))
  have hSxNeg : ∀ j : sNeg, hBNeg.formSolutionOperator JNeg (bNeg₀ j) =
      ((kappaNeg j - 1) + 1)⁻¹ • bNeg₀ j := fun j ↦ by
    have hs1 := hsumNeg (bNeg₀ j)
    have hsing : ∀ y : sNeg, (kappaNeg y)⁻¹ • bNeg₀.repr (bNeg₀ j) y • bNeg₀ y =
        if y = j then (kappaNeg j)⁻¹ • bNeg₀ j else 0 := fun y ↦ by
      rw [bNeg₀.repr_apply_apply, orthonormal_iff_ite.mp bNeg₀.orthonormal y j]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hsing] at hs1
    rw [show (kappaNeg j - 1) + 1 = kappaNeg j by ring]
    exact hs1.unique (hasSum_ite_eq j ((kappaNeg j)⁻¹ • bNeg₀ j))
  have hfinPos₀ : ∀ R : ℝ, {i : sPos | kappaPos i - 1 ≤ R}.Finite := fun R ↦
    finite_setOf_le_of_compact_diag bPos₀ (hBPos.formSolutionOperator JPos)
      (hBPos.isCompactOperator_formSolutionOperator hJPos_comp) (fun i ↦ kappaPos i - 1)
      (fun i ↦ sub_nonneg.mpr (hkappaPos_ge i)) hSxPos R
  have hfinNeg₀ : ∀ R : ℝ, {j : sNeg | kappaNeg j - 1 ≤ R}.Finite := fun R ↦
    finite_setOf_le_of_compact_diag bNeg₀ (hBNeg.formSolutionOperator JNeg)
      (hBNeg.isCompactOperator_formSolutionOperator hJNeg_comp) (fun j ↦ kappaNeg j - 1)
      (fun j ↦ sub_nonneg.mpr (hkappaNeg_ge j)) hSxNeg R
  have _ : Infinite sPos := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have _ : Fintype sPos := Fintype.ofFinite sPos
    exact hinfPos (Module.Finite.of_basis bPos₀.toOrthonormalBasis.toBasis)
  have _ : Infinite sNeg := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have _ : Fintype sNeg := Fintype.ofFinite sNeg
    exact hinfNeg (Module.Finite.of_basis bNeg₀.toOrthonormalBasis.toBasis)
  obtain ⟨ePos, hePos_mono, hePos_tend⟩ :=
    exists_equiv_monotone_of_finite_sublevel (fun i : sPos ↦ kappaPos i - 1) hfinPos₀
  obtain ⟨eNeg, heNeg_mono, heNeg_tend⟩ :=
    exists_equiv_monotone_of_finite_sublevel (fun j : sNeg ↦ kappaNeg j - 1) hfinNeg₀
  obtain ⟨bPos, hbPos⟩ :=
    hilbertBasis_nat_of_isometryEquiv bPos₀ ePos (LinearIsometryEquiv.refl ℝ HPos)
  obtain ⟨bNeg, hbNeg⟩ :=
    hilbertBasis_nat_of_isometryEquiv bNeg₀ eNeg (LinearIsometryEquiv.refl ℝ HNeg)
  let lamPos : ℕ → ℝ := fun k ↦ kappaPos (ePos k) - 1
  let lamNeg : ℕ → ℝ := fun k ↦ kappaNeg (eNeg k) - 1
  let uPos : ℕ → V := fun k ↦ (uPos₀ (ePos k)).val
  let uNeg : ℕ → V := fun k ↦ (uNeg₀ (eNeg k)).val
  have hfinPos : ∀ R : ℝ, {k : ℕ | lamPos k ≤ R}.Finite := fun R ↦
    (hfinPos₀ R).preimage ePos.injective.injOn
  have hfinNeg : ∀ R : ℝ, {k : ℕ | lamNeg k ≤ R}.Finite := fun R ↦
    (hfinNeg₀ R).preimage eNeg.injective.injOn
  have huPos_J : ∀ k, J (uPos k) = (bPos k).val := fun k ↦ by
    rw [hbPos k]
    change J (uPos k) = (bPos₀ (ePos k)).val
    rw [hbPos₀_coe]
    exact congrArg Subtype.val (hJuPos (ePos k))
  have huNeg_J : ∀ k, J (uNeg k) = (bNeg k).val := fun k ↦ by
    rw [hbNeg k]
    change J (uNeg k) = (bNeg₀ (eNeg k)).val
    rw [hbNeg₀_coe]
    exact congrArg Subtype.val (hJuNeg (eNeg k))
  have hD_uPos : ∀ k (v : V), D (uPos k) v = lamPos k * ⟪(bPos k).val, J v⟫_ℝ := fun k v ↦ by
    have hv_mem : v ∈ VPos ⊔ VNeg := hsupV ▸ Submodule.mem_top
    obtain ⟨vPos, hvPos, vNeg, hvNeg, rfl⟩ := Submodule.mem_sup.mp hv_mem
    have h1 : ⟪uPos k, vPos⟫_ℝ = kappaPos (ePos k) * ⟪J (uPos k), J vPos⟫_ℝ :=
      heqPos (ePos k) ⟨vPos, hvPos⟩
    have h2 : ⟪uPos k, vNeg⟫_ℝ = 0 := horthV (uPos k) (uPos₀ (ePos k)).property vNeg hvNeg
    have h3 : ⟪J (uPos k), J vNeg⟫_ℝ = 0 :=
      horthH _ (hJ_memPos (uPos₀ (ePos k))) _ (hJ_memNeg ⟨vNeg, hvNeg⟩)
    have h_all : ⟪uPos k, vPos + vNeg⟫_ℝ =
        kappaPos (ePos k) * ⟪J (uPos k), J (vPos + vNeg)⟫_ℝ := by
      rw [inner_add_right, map_add, inner_add_right, h1, h2, h3]
      ring
    rw [hD_apply, h_all, huPos_J k]
    dsimp only [lamPos]
    ring
  have hD_uNeg : ∀ k (v : V), D (uNeg k) v = lamNeg k * ⟪(bNeg k).val, J v⟫_ℝ := fun k v ↦ by
    have hv_mem : v ∈ VPos ⊔ VNeg := hsupV ▸ Submodule.mem_top
    obtain ⟨vPos, hvPos, vNeg, hvNeg, rfl⟩ := Submodule.mem_sup.mp hv_mem
    have h1 : ⟪uNeg k, vNeg⟫_ℝ = kappaNeg (eNeg k) * ⟪J (uNeg k), J vNeg⟫_ℝ :=
      heqNeg (eNeg k) ⟨vNeg, hvNeg⟩
    have h2 : ⟪uNeg k, vPos⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact horthV vPos hvPos (uNeg k) (uNeg₀ (eNeg k)).property
    have h3 : ⟪J (uNeg k), J vPos⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact horthH _ (hJ_memPos ⟨vPos, hvPos⟩) _ (hJ_memNeg (uNeg₀ (eNeg k)))
    have h_all : ⟪uNeg k, vPos + vNeg⟫_ℝ =
        kappaNeg (eNeg k) * ⟪J (uNeg k), J (vPos + vNeg)⟫_ℝ := by
      rw [inner_add_right, map_add, inner_add_right, h1, h2, h3]
      ring
    rw [hD_apply, h_all, huNeg_J k]
    dsimp only [lamNeg]
    ring
  have hcourantNeg : ∀ k, lamNeg k =
      ((D.bilinearComp VNeg.subtypeL VNeg.subtypeL).toBilinForm.courantFischer
        (((innerSL ℝ).bilinearComp J J).bilinearComp
          VNeg.subtypeL VNeg.subtypeL).toBilinForm ⊤ k) := by
    let DNeg : VNeg →L[ℝ] VNeg →L[ℝ] ℝ := D.bilinearComp VNeg.subtypeL VNeg.subtypeL
    have hDNeg_symm : ∀ u v : VNeg, DNeg u v = DNeg v u := fun u v ↦ hD_symm u.val v.val
    have hDNeg_nn : ∀ w : VNeg, 0 ≤ DNeg w w := fun w ↦ by
      change 0 ≤ D w.val w.val
      rw [hD_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sub_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _) (hJ_norm w.val) 2
    have hJNeg_inj : Function.Injective JNeg := fun w₁ w₂ hEq ↦
      Subtype.ext (hJ_inj (congrArg Subtype.val hEq))
    have hJNeg_eq : ((innerSL ℝ).bilinearComp JNeg JNeg).toBilinForm =
        (((innerSL ℝ).bilinearComp J J).bilinearComp VNeg.subtypeL VNeg.subtypeL).toBilinForm := by
      ext u v; rfl
    have hJuNeg_nat : ∀ k, JNeg (uNeg₀ (eNeg k)) = bNeg k := fun k ↦ by
      rw [hbNeg k]
      change JNeg (uNeg₀ (eNeg k)) = bNeg₀ (eNeg k)
      rw [hbNeg₀_coe]
      exact hJuNeg (eNeg k)
    have heigNeg_nat : ∀ k (v : VNeg),
        DNeg (uNeg₀ (eNeg k)) v = lamNeg k * ⟪bNeg k, JNeg v⟫_ℝ := fun k v ↦
      hD_uNeg k v.val
    have hlamNeg_nn : ∀ k, 0 ≤ lamNeg k := fun k ↦ sub_nonneg.mpr (hkappaNeg_ge (eNeg k))
    intro k
    rw [← hJNeg_eq]
    exact (bessel_dirichletForm_ineq DNeg hDNeg_symm hDNeg_nn JNeg hJNeg_inj bNeg lamNeg
      heNeg_mono hlamNeg_nn (fun k ↦ uNeg₀ (eNeg k)) hJuNeg_nat heigNeg_nat k).symm
  obtain ⟨bSum, hbSumL, hbSumR⟩ :=
    hilbertBasis_sum_orthogonal_submodules horthH hsupH bPos bNeg
  have hfinSum : ∀ R : ℝ, {z : ℕ ⊕ ℕ | Sum.elim lamPos lamNeg z ≤ R}.Finite := fun R ↦ by
    have hsub : {z : ℕ ⊕ ℕ | Sum.elim lamPos lamNeg z ≤ R} ⊆
        (Sum.inl '' {i : ℕ | lamPos i ≤ R}) ∪ (Sum.inr '' {j : ℕ | lamNeg j ≤ R}) := by
      rintro (i | j) h
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr ⟨j, h, rfl⟩
    exact ((hfinPos R).image Sum.inl |>.union ((hfinNeg R).image Sum.inr)).subset hsub
  obtain ⟨eAll, heAll_mono, _⟩ :=
    exists_equiv_monotone_of_finite_sublevel (Sum.elim lamPos lamNeg) hfinSum
  obtain ⟨bAll, hbAll⟩ :=
    hilbertBasis_nat_of_isometryEquiv bSum eAll (LinearIsometryEquiv.refl ℝ H₀)
  refine ⟨bPos, lamPos, uPos, bNeg, lamNeg, uNeg, bAll, eAll, hclHPos,
    hePos_mono, sub_nonneg.mpr (hkappaPos_ge (ePos 0)), hePos_tend, hfinPos,
    huPos_J,
    fun k ↦ by
      have hk : (bPos k).val ∈ LinearMap.ker (T_H.toLinearMap - LinearMap.id) :=
        hHPos ▸ (bPos k).property
      exact sub_eq_zero.mp hk,
    hD_uPos,
    heNeg_mono, sub_nonneg.mpr (hkappaNeg_ge (eNeg 0)), heNeg_tend, hfinNeg,
    huNeg_J,
    fun k ↦ by
      have hk : (bNeg k).val ∈ LinearMap.ker (T_H.toLinearMap + LinearMap.id) :=
        hHNeg ▸ (bNeg k).property
      exact add_eq_zero_iff_eq_neg.mp hk,
    hD_uNeg, hcourantNeg, heAll_mono, fun k ↦ ?_⟩
  rw [hbAll k]
  change bSum (eAll k) = _
  rcases eAll k with i | j
  · exact hbSumL i
  · exact hbSumR j

section UnorientedEigenbasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The `τ`-odd `H¹` closed submodule on `OrientationCoverWithMetric I M`, where `τ` is the
orientation-reversing deck involution `orientationCoverDeckIsometry I M`. -/
def oddHodgeH1Submodule [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    Submodule ℝ (HodgeH1 (orientationCoverOrientation I M) h0m) :=
  LinearMap.ker ((deckHodgeH1 I M h0m).toLinearMap + LinearMap.id)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Definitional expansion of `oddHodgeH1Submodule`. -/
@[simp]
theorem oddHodgeH1Submodule_def [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    oddHodgeH1Submodule I M h0m =
      LinearMap.ker ((deckHodgeH1 I M h0m).toLinearMap + LinearMap.id) := by rfl

variable (I M) in
/-- The `k`-th (0-indexed) `τ`-odd variational Laplace–Beltrami eigenvalue on the orientation
double cover `OrientationCoverWithMetric I M`. -/
def oddLaplaceEigenvalue [NeZero (Module.finrank ℝ E)] (k : ℕ) : ℝ :=
  let h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E := Nat.zero_add _
  let VNeg := oddHodgeH1Submodule I M h0m
  ((hodgeDirichlet (orientationCoverOrientation I M) h0m).bilinearComp
      VNeg.subtypeL VNeg.subtypeL).toBilinForm.courantFischer
    (((innerSL ℝ).bilinearComp (hodgeInc (orientationCoverOrientation I M) h0m)
      (hodgeInc (orientationCoverOrientation I M) h0m)).bilinearComp
      VNeg.subtypeL VNeg.subtypeL).toBilinForm ⊤ k

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Definitional expansion of `oddLaplaceEigenvalue`. -/
@[simp]
theorem oddLaplaceEigenvalue_def [NeZero (Module.finrank ℝ E)] (k : ℕ) :
    oddLaplaceEigenvalue I M k =
      let h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E := Nat.zero_add _
      let VNeg := oddHodgeH1Submodule I M h0m
      ((hodgeDirichlet (orientationCoverOrientation I M) h0m).bilinearComp
          VNeg.subtypeL VNeg.subtypeL).toBilinForm.courantFischer
        (((innerSL ℝ).bilinearComp (hodgeInc (orientationCoverOrientation I M) h0m)
          (hodgeInc (orientationCoverOrientation I M) h0m)).bilinearComp
          VNeg.subtypeL VNeg.subtypeL).toBilinForm ⊤ k := by rfl

variable (I M) in
/-- Non-strict Weyl counting function `N_odd(Λ) = #{k : ℕ | λ_k^{odd}(M) ≤ Λ}` for the
deck-odd Laplace–Beltrami spectrum on `OrientationCoverWithMetric I M`. -/
def oddLaplaceEigenvalueCounting [NeZero (Module.finrank ℝ E)] (Λ : ℝ) : ℕ :=
  eigenvalueCounting (oddLaplaceEigenvalue I M) Λ

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Definitional expansion of `oddLaplaceEigenvalueCounting`. -/
@[simp]
theorem oddLaplaceEigenvalueCounting_def [NeZero (Module.finrank ℝ E)] (Λ : ℝ) :
    oddLaplaceEigenvalueCounting I M Λ =
      Nat.card {k : ℕ | oddLaplaceEigenvalue I M k ≤ Λ} := by
  exact eigenvalueCounting_def (oddLaplaceEigenvalue I M) Λ

variable (I M) in
/-- Strict Weyl counting function `#{k : ℕ | λ_k^{odd}(M) < Λ}` for the deck-odd
Laplace–Beltrami spectrum on `OrientationCoverWithMetric I M`. -/
def oddLaplaceEigenvalueStrictCounting [NeZero (Module.finrank ℝ E)] (Λ : ℝ) : ℕ :=
  eigenvalueStrictCounting (oddLaplaceEigenvalue I M) Λ

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Definitional expansion of `oddLaplaceEigenvalueStrictCounting`. -/
@[simp]
theorem oddLaplaceEigenvalueStrictCounting_def [NeZero (Module.finrank ℝ E)] (Λ : ℝ) :
    oddLaplaceEigenvalueStrictCounting I M Λ =
      Nat.card {k : ℕ | oddLaplaceEigenvalue I M k < Λ} := by
  exact eigenvalueStrictCounting_def (oddLaplaceEigenvalue I M) Λ

omit [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma evenForm_descend_smooth_and_eigen
    (α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0)
    {μ : ℝ}
    (hsm_α : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ α.val y 0))
    (h_eig : ∀ y : OrientationCoverWithMetric I M,
      laplaceBeltrami I (fun z ↦ α.val z 0) y = -μ * α.val y 0)
    (φ : M → ℝ)
    (hφ_comp : ∀ y : OrientationCoverWithMetric I M,
      φ (orientationCoverProj I M y) = Real.sqrt 2 * α.val y 0) :
    ContMDiff I 𝓘(ℝ) ∞ φ ∧ ∀ x : M, laplaceBeltrami I φ x = -μ * φ x := by
  have hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ := fun x₀ ↦ by
    obtain ⟨y₀, rfl⟩ := orientationCoverProj_surjective I M x₀
    let hp := (OrientationCover.isCoveringMap_proj I M).isLocalHomeomorph
    let L := hp.localInverseAt y₀.ofWithMetric
    have hx₀_src : orientationCoverProj I M y₀ ∈ L.source := by
      simpa only [orientationCoverProj_def, Function.comp_apply] using
        hp.apply_self_mem_localInverseAt_source (x := y₀.ofWithMetric)
    have hs_on :
        ContMDiffOn I I ∞ (WithMetric.toWithMetric (orientationCoverMetric I M) ∘ L) L.source :=
      WithMetric.contMDiff_toWithMetric.comp_contMDiffOn
        (hp.contMDiffOn_chartedSpaceComap_iff.2 ⟨L.continuousOn,
          contMDiffOn_id.congr fun z hz ↦ hp.apply_localInverseAt_of_mem hz⟩)
    have hs_at : ContMDiffAt I I ∞ (WithMetric.toWithMetric (orientationCoverMetric I M) ∘ L)
        (orientationCoverProj I M y₀) :=
      hs_on.contMDiffAt (L.open_source.mem_nhds hx₀_src)
    have hsm_W : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.sqrt 2 * α.val y 0) :=
      contMDiff_const.mul hsm_α
    refine (hsm_W.contMDiffAt.comp (orientationCoverProj I M y₀) hs_at).congr_of_eventuallyEq ?_
    filter_upwards [L.open_source.mem_nhds hx₀_src] with z hz
    have hpi_s :
        orientationCoverProj I M (WithMetric.toWithMetric (orientationCoverMetric I M) (L z)) =
          z :=
      (orientationCoverProj_toWithMetric I M (L z)).trans (hp.apply_localInverseAt_of_mem hz)
    change φ z = Real.sqrt 2 * α.val (WithMetric.toWithMetric (orientationCoverMetric I M) (L z)) 0
    rw [← hφ_comp (WithMetric.toWithMetric (orientationCoverMetric I M) (L z)), hpi_s]
  refine ⟨hφ_sm, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := orientationCoverProj_surjective I M x
  have hiso := isLocalRiemannianIsometry_orientationCoverProj I M
  rw [← hiso.laplaceBeltrami_comp (x := y) ((hφ_sm.of_le (by simp)) (orientationCoverProj I M y))]
  have hfun : φ ∘ orientationCoverProj I M = Real.sqrt 2 • fun z ↦ α.val z 0 := funext hφ_comp
  rw [hfun, laplaceBeltrami_smul (I := I) (Real.sqrt 2) (hsm_α.of_le (by simp)) y,
    h_eig y, hφ_comp y]
  ring

variable (I M) in
private def evenHodgeL2Submodule [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    Submodule ℝ (HodgeL2 (orientationCoverOrientation I M) h0m) :=
  LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap - LinearMap.id)

variable (I M) in
omit [T2Space M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma evenHodgeL2Submodule_def [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    evenHodgeL2Submodule I M h0m =
      LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap - LinearMap.id) := by rfl

variable (I M) in
/-- The `τ`-odd `L²` closed submodule on `OrientationCoverWithMetric I M`, where `τ` is the
orientation-reversing deck involution `orientationCoverDeckIsometry I M`. -/
def oddHodgeL2Submodule [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    Submodule ℝ (HodgeL2 (orientationCoverOrientation I M) h0m) :=
  LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap + LinearMap.id)

omit [T2Space M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Definitional expansion of `oddHodgeL2Submodule`. -/
@[simp]
theorem oddHodgeL2Submodule_def [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    oddHodgeL2Submodule I M h0m =
      LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap + LinearMap.id) := by rfl

variable (I M) in
omit [T2Space M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma completeSpace_evenHodgeL2Submodule [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    CompleteSpace (evenHodgeL2Submodule I M h0m) := by
  rw [evenHodgeL2Submodule_def I M h0m]
  exact (isometricInvolution_split (deckHodgeL2 I M h0m)
    (deckHodgeL2_involutive h0m)).1.completeSpace_coe

/-- `oddHodgeL2Submodule I M h0m` is a complete Hilbert subspace. -/
instance oddHodgeL2Submodule.instCompleteSpace [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    CompleteSpace (oddHodgeL2Submodule I M h0m) := by
  rw [oddHodgeL2Submodule_def h0m]
  exact (isometricInvolution_split (deckHodgeL2 I M h0m)
    (deckHodgeL2_involutive h0m)).2.1.completeSpace_coe

variable (I M) in
private def evenHodgeL2ToLpEquiv [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    evenHodgeL2Submodule I M h0m ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  ({ toLinearEquiv := LinearEquiv.ofEq _ _ (evenHodgeL2Submodule_def I M h0m)
     norm_map' := fun _ ↦ rfl } :
    evenHodgeL2Submodule I M h0m ≃ₗᵢ[ℝ]
      LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap - LinearMap.id)).trans
    (lpEquivEvenHodgeL2 I M h0m).symm

omit [I.Boundaryless] in
private lemma evenHodgeL2ToLpEquiv_apply [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (z : evenHodgeL2Submodule I M h0m) :
    evenHodgeL2ToLpEquiv I M h0m z =
      (lpEquivEvenHodgeL2 I M h0m).symm ⟨z.val,
          (evenHodgeL2Submodule_def I M h0m) ▸ z.property⟩ := by rfl

omit [I.Boundaryless] in
private lemma evenForm_lpEquiv_symm_ae_eq [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (z : LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap - LinearMap.id))
    (α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0)
    (hα_toH : toH (orientationCoverOrientation I M) h0m α = z.val)
    (φ : M → ℝ) (hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_comp : ∀ y : OrientationCoverWithMetric I M,
      φ (orientationCoverProj I M y) = Real.sqrt 2 * α.val y 0) :
    (lpEquivEvenHodgeL2 I M h0m).symm z =ᵐ[riemannianVolume I M] φ := by
  let gM : C^∞⟮I, M; ℝ⟯ := ⟨φ, hφ_sm⟩
  have hb_eq : (lpEquivEvenHodgeL2 I M h0m).symm z =
      ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (ContinuousMap.ofClass gM) := by
    apply (lpEquivEvenHodgeL2 I M h0m).injective
    rw [(lpEquivEvenHodgeL2 I M h0m).apply_symm_apply]
    apply Subtype.val_injective
    rw [coe_lpEquivEvenHodgeL2_apply, pullbackLpToHodgeL2_toLp_ofSmooth, ← map_smul, ← hα_toH]
    refine congrArg (toH (orientationCoverOrientation I M) h0m) ?_
    refine SmoothBundleForm.ext fun y v ↦ ?_
    rw [Subsingleton.elim v 0]
    let projMap : C^∞⟮I, OrientationCoverWithMetric I M; I, M⟯ :=
      ⟨orientationCoverProj I M, contMDiff_orientationCoverProj I M⟩
    have hL : (SmoothForm.ofFunction (gM.comp projMap)).val y 0 =
        φ (orientationCoverProj I M y) :=
      congrFun (SmoothForm.ofFunction_apply_zero (gM.comp projMap)) y
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
    change α.val y 0 = (Real.sqrt 2)⁻¹ * (SmoothForm.ofFunction (gM.comp projMap)).val y 0
    rw [hL, hφ_comp y, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), one_mul]
  rw [hb_eq]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M)
    (ContinuousMap.ofClass gM)

variable (I M) in
omit [T2Space M] [CompactSpace M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_descended_fun_of_deck_invariant
    (f : OrientationCoverWithMetric I M → ℝ)
    (hf_deck : ∀ y : OrientationCoverWithMetric I M,
      f (orientationCoverDeckIsometry I M y) = f y) :
    ∃ φ : M → ℝ, ∀ y : OrientationCoverWithMetric I M,
      φ (orientationCoverProj I M y) = Real.sqrt 2 * f y := by
  obtain ⟨sec, hsec⟩ := Classical.axiomOfChoice (orientationCoverProj_surjective I M)
  refine ⟨fun x ↦ Real.sqrt 2 * f (sec x), fun y ↦ ?_⟩
  dsimp only
  have hpi : orientationCoverProj I M (sec (orientationCoverProj I M y)) =
      orientationCoverProj I M y :=
    hsec (orientationCoverProj I M y)
  rcases VectorBundleOrientationCover.eq_or_eq_deck
      (Fintype.card_fin (Module.finrank ℝ E)) hpi with heq | heq
  · rw [WithMetric.ofWithMetric_injective heq]
  · have hdeck : sec (orientationCoverProj I M y) = orientationCoverDeckIsometry I M y :=
      WithMetric.ofWithMetric_injective (by simpa [orientationCoverDeckIsometry_apply] using heq)
    rw [hdeck, hf_deck y]

private lemma exists_even_descended_eigenfunction [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (z : evenHodgeL2Submodule I M h0m)
    (u_w : HodgeH1 (orientationCoverOrientation I M) h0m) (lam : ℝ)
    (hu_J : hodgeInc (orientationCoverOrientation I M) h0m u_w = z.val)
    (hz_deck : deckHodgeL2 I M h0m z.val = z.val)
    (hD_u : ∀ v : HodgeH1 (orientationCoverOrientation I M) h0m,
      hodgeDirichlet (orientationCoverOrientation I M) h0m u_w v =
        lam * ⟪z.val, hodgeInc (orientationCoverOrientation I M) h0m v⟫_ℝ) :
    ∃ (α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0) (φ : M → ℝ),
      toH (orientationCoverOrientation I M) h0m α = z.val ∧
      SmoothForm.hodgeLaplacian (orientationCoverOrientation I M) h0m α = lam • α ∧
      ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (evenHodgeL2ToLpEquiv I M h0m z =ᵐ[riemannianVolume I M] φ) ∧
      (∀ x : M, laplaceBeltrami I φ x = -lam * φ x) := by
  obtain ⟨α, hα_toH, hα_lap⟩ :=
    exists_smoothForm_of_weak_hodgeLaplacian_eigenform
      (orientationCoverOrientation I M) h0m z.val lam fun ψ ↦ by
      rw [← hu_J, ← hodgeDirichlet_toV_right (orientationCoverOrientation I M) h0m u_w ψ,
        hD_u (toV (orientationCoverOrientation I M) h0m ψ), hu_J, hodgeInc_toV]
  have hα_deck : ∀ y : OrientationCoverWithMetric I M,
      α.val (orientationCoverDeckIsometry I M y) 0 = α.val y 0 := fun y ↦ by
    have hH : toH (orientationCoverOrientation I M) h0m (deckZeroForm I M α) =
        toH (orientationCoverOrientation I M) h0m α := by
      rw [← deckHodgeL2_toH, hα_toH, hz_deck]
    have hform : deckZeroForm I M α = α :=
      toH_injective (orientationCoverOrientation I M) h0m hH
    have hpt :=
      congrArg (fun γ : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0 ↦ γ.val y 0) hform
    simpa only [deckZeroForm_apply_zero] using hpt
  obtain ⟨φ, hφ_comp⟩ := exists_descended_fun_of_deck_invariant I M (fun y ↦ α.val y 0) hα_deck
  obtain ⟨hsm_α, heig_α⟩ :=
    smoothForm_zero_eigen_to_fun (orientationCoverOrientation I M) h0m α lam hα_lap
  obtain ⟨hφ_sm, hφ_eig⟩ := evenForm_descend_smooth_and_eigen α hsm_α heig_α φ hφ_comp
  refine ⟨α, φ, hα_toH, hα_lap, hφ_sm, ?_, hφ_eig⟩
  rw [evenHodgeL2ToLpEquiv_apply]
  exact evenForm_lpEquiv_symm_ae_eq h0m ⟨z.val, (evenHodgeL2Submodule_def I M h0m) ▸ z.property⟩
    α hα_toH φ hφ_sm hφ_comp

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_odd_smooth_eigenfunction [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (z : oddHodgeL2Submodule I M h0m)
    (u_w : HodgeH1 (orientationCoverOrientation I M) h0m) (lam : ℝ)
    (hu_J : hodgeInc (orientationCoverOrientation I M) h0m u_w = z.val)
    (hz_deck : deckHodgeL2 I M h0m z.val = -z.val)
    (hD_u : ∀ v : HodgeH1 (orientationCoverOrientation I M) h0m,
      hodgeDirichlet (orientationCoverOrientation I M) h0m u_w v =
        lam * ⟪z.val, hodgeInc (orientationCoverOrientation I M) h0m v⟫_ℝ) :
    ∃ α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0,
      toH (orientationCoverOrientation I M) h0m α = z.val ∧
      SmoothForm.hodgeLaplacian (orientationCoverOrientation I M) h0m α = lam • α ∧
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ α.val y 0) ∧
      (∀ y : OrientationCoverWithMetric I M,
        α.val (orientationCoverDeckIsometry I M y) 0 = -α.val y 0) ∧
      (∀ y : OrientationCoverWithMetric I M,
        laplaceBeltrami I (fun w ↦ α.val w 0) y = -lam * α.val y 0) := by
  obtain ⟨α, hα_toH, hα_lap⟩ :=
    exists_smoothForm_of_weak_hodgeLaplacian_eigenform
      (orientationCoverOrientation I M) h0m z.val lam fun ψ ↦ by
      rw [← hu_J, ← hodgeDirichlet_toV_right (orientationCoverOrientation I M) h0m u_w ψ,
        hD_u (toV (orientationCoverOrientation I M) h0m ψ), hu_J, hodgeInc_toV]
  have hα_deck : ∀ y : OrientationCoverWithMetric I M,
      α.val (orientationCoverDeckIsometry I M y) 0 = -α.val y 0 := fun y ↦ by
    have hH : toH (orientationCoverOrientation I M) h0m (deckZeroForm I M α) =
        toH (orientationCoverOrientation I M) h0m (-α) := by
      rw [← deckHodgeL2_toH, map_neg, hα_toH, hz_deck]
    have hform : deckZeroForm I M α = -α :=
      toH_injective (orientationCoverOrientation I M) h0m hH
    have hpt :=
      congrArg (fun γ : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0 ↦ γ.val y 0) hform
    simpa only [deckZeroForm_apply_zero, NegMemClass.coe_neg, Pi.neg_apply,
      neg_apply] using hpt
  obtain ⟨hsm, heig⟩ :=
    smoothForm_zero_eigen_to_fun (orientationCoverOrientation I M) h0m α lam hα_lap
  exact ⟨α, hα_toH, hα_lap, hsm, hα_deck, heig⟩

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma sum_eigenvalues_eq_laplaceEigenvalue_orientationCover
    [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (bAll : HilbertBasis ℕ ℝ (HodgeL2 (orientationCoverOrientation I M) h0m))
    (eAll : ℕ ≃ ℕ ⊕ ℕ) (lamPos lamNeg : ℕ → ℝ)
    (αPos αNeg : ℕ → SmoothForm I (OrientationCoverWithMetric I M) ℝ 0)
    (heAll_mono : Monotone (Sum.elim lamPos lamNeg ∘ eAll))
    (hbAll_toH : ∀ k, toH (orientationCoverOrientation I M) h0m
      (Sum.elim αPos αNeg (eAll k)) = bAll k)
    (hαPos_lap : ∀ i,
      SmoothForm.hodgeLaplacian (orientationCoverOrientation I M) h0m (αPos i) =
        lamPos i • αPos i)
    (hαNeg_lap : ∀ j,
      SmoothForm.hodgeLaplacian (orientationCoverOrientation I M) h0m (αNeg j) =
        lamNeg j • αNeg j) :
    ∀ k, (Sum.elim lamPos lamNeg ∘ eAll) k =
      laplaceEigenvalue I (OrientationCoverWithMetric I M) k := by
  obtain ⟨bW, hbW⟩ := hilbertBasis_nat_of_isometryEquiv bAll (Equiv.refl ℕ)
    (hodgeL2ZeroEquivLp (orientationCoverOrientation I M) h0m)
  have hbW_ae : ∀ k, bW k =ᵐ[riemannianVolume I (OrientationCoverWithMetric I M)]
      fun y ↦ (Sum.elim αPos αNeg (eAll k)).val y 0 := fun k ↦ by
    rw [hbW k, Equiv.refl_apply, ← hbAll_toH k]
    exact hodgeL2ZeroEquivLp_ae_eq (orientationCoverOrientation I M) h0m
      (Sum.elim αPos αNeg (eAll k))
  exact laplaceEigenvalue_eq_of_hilbertBasis bW (Sum.elim lamPos lamNeg ∘ eAll)
    (fun k y ↦ (Sum.elim αPos αNeg (eAll k)).val y 0) heAll_mono
    (fun k ↦ by
      rcases eAll k with i | j
      · exact (smoothForm_zero_eigen_to_fun (orientationCoverOrientation I M) h0m
          (αPos i) (lamPos i) (hαPos_lap i)).1
      · exact (smoothForm_zero_eigen_to_fun (orientationCoverOrientation I M) h0m
          (αNeg j) (lamNeg j) (hαNeg_lap j)).1)
    hbW_ae
    (fun k y ↦ by
      dsimp only [Function.comp_apply]
      rcases eAll k with i | j
      · exact (smoothForm_zero_eigen_to_fun (orientationCoverOrientation I M) h0m
          (αPos i) (lamPos i) (hαPos_lap i)).2 y
      · exact (smoothForm_zero_eigen_to_fun (orientationCoverOrientation I M) h0m
          (αNeg j) (lamNeg j) (hαNeg_lap j)).2 y)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_compactOperator_hodgeInc_orientationCover
    (hdim : 0 < Module.finrank ℝ E)
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
    IsCompactOperator (hodgeInc (orientationCoverOrientation I M) h0m) := by
  intro _
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  exact isCompactOperator_hodgeInc (orientationCoverOrientation I M) h0m

private lemma not_finiteDimensional_evenHodgeL2Submodule [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E)
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
    ¬ FiniteDimensional ℝ (evenHodgeL2Submodule I M h0m) := by
  intro _
  rw [evenHodgeL2Submodule_def I M h0m]
  intro hfd
  have _ := hfd
  have hfd_lp : FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M)) :=
    (lpEquivEvenHodgeL2 I M h0m).symm.toLinearEquiv.finiteDimensional
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  exact not_finiteDimensional_Lp_riemannianVolume (I := I) (M := M) hdim hfd_lp

/-- **Orientation double-cover even/odd spectral decomposition**: for any nonempty compact
boundaryless Hausdorff smooth Riemannian manifold `(M, g)` of positive dimension
`0 < Module.finrank ℝ E` (without assuming orientability), `W := OrientationCoverWithMetric I M`
splits into `τ`-even and `τ`-odd orthogonal eigenbases, descending to an orthonormal smooth
eigenbasis on `M` and yielding the exact eigenvalue-counting decomposition
`N_W(Λ) = N_M(Λ) + N_odd(Λ)`. -/
theorem exists_orientationCover_even_odd_eigenbasis [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) :
    let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
    ∃ (bM : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
      (φM : ℕ → M → ℝ)
      (bOdd : HilbertBasis ℕ ℝ (oddHodgeL2Submodule I M (Nat.zero_add (Module.finrank ℝ E))))
      (χOdd : ℕ → OrientationCoverWithMetric I M → ℝ),
      Monotone (laplaceEigenvalue I M) ∧
      0 ≤ laplaceEigenvalue I M 0 ∧
      Tendsto (laplaceEigenvalue I M) atTop atTop ∧
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (φM k)) ∧
      (∀ k, bM k =ᵐ[riemannianVolume I M] φM k) ∧
      (∀ k x, laplaceBeltrami I (φM k) x = -(laplaceEigenvalue I M k) * φM k x) ∧
      Monotone (oddLaplaceEigenvalue I M) ∧
      0 ≤ oddLaplaceEigenvalue I M 0 ∧
      Tendsto (oddLaplaceEigenvalue I M) atTop atTop ∧
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (χOdd k)) ∧
      (∀ k, hodgeL2ZeroEquivLp (orientationCoverOrientation I M)
        (Nat.zero_add (Module.finrank ℝ E)) (bOdd k).val =ᵐ[riemannianVolume I
          (OrientationCoverWithMetric I M)] χOdd k) ∧
      (∀ k y, χOdd k (orientationCoverDeckIsometry I M y) = -χOdd k y) ∧
      (∀ k y, laplaceBeltrami I (χOdd k) y = -(oddLaplaceEigenvalue I M k) * χOdd k y) ∧
      (∀ Λ : ℝ, laplaceEigenvalueCounting I (OrientationCoverWithMetric I M) Λ =
        laplaceEigenvalueCounting I M Λ + oddLaplaceEigenvalueCounting I M Λ) ∧
      (∀ Λ : ℝ, laplaceEigenvalueStrictCounting I (OrientationCoverWithMetric I M) Λ =
        laplaceEigenvalueStrictCounting I M Λ + oddLaplaceEigenvalueStrictCounting I M Λ) := by
  classical
  intro _
  have h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E := Nat.zero_add _
  have hJ_dense : DenseRange (hodgeInc (orientationCoverOrientation I M) h0m) := by
    refine (denseRange_toH (orientationCoverOrientation I M) h0m).mono ?_
    rintro _ ⟨α, rfl⟩
    exact ⟨toV (orientationCoverOrientation I M) h0m α,
      hodgeInc_toV (orientationCoverOrientation I M) h0m α⟩
  have hinfNeg : ¬ FiniteDimensional ℝ (oddHodgeL2Submodule I M h0m) := by
    rw [oddHodgeL2Submodule_def h0m]
    exact exists_infinite_orthogonal_oddHodgeL2 (I := I) (M := M) hdim h0m
  obtain ⟨bPos, lamPos, uPos, bOdd, lamNeg, uNeg, bAll, eAll, _,
      hlamPos_mono, hlamPos_nn0, hlamPos_tend, hfinPos, huPos_J, hbPos_deck, hD_uPos,
      hlamNeg_mono, hlamNeg_nn0, hlamNeg_tend, hfinNeg, huNeg_J, hbOdd_deck, hD_uNeg, hcourantNeg,
      heAll_mono, hbAll_eq⟩ :=
    isometricInvolution_even_odd_spectral
      (hodgeInc (orientationCoverOrientation I M) h0m)
      (exists_compactOperator_hodgeInc_orientationCover hdim h0m)
      (hodgeInc_injective (orientationCoverOrientation I M) h0m)
      hJ_dense
      (norm_hodgeInc_apply_le (orientationCoverOrientation I M) h0m)
      (hodgeDirichlet (orientationCoverOrientation I M) h0m)
      (hodgeDirichlet_apply (orientationCoverOrientation I M) h0m)
      (hodgeDirichlet_comm (orientationCoverOrientation I M) h0m)
      (deckHodgeH1 I M h0m) (deckHodgeH1_involutive h0m)
      (deckHodgeL2 I M h0m) (deckHodgeL2_involutive h0m)
      (fun w ↦ (hodgeInc_deckHodgeH1 h0m w).symm)
      (oddHodgeH1Submodule I M h0m) (oddHodgeH1Submodule_def h0m)
      (evenHodgeL2Submodule I M h0m) (oddHodgeL2Submodule I M h0m)
      (evenHodgeL2Submodule_def I M h0m) (oddHodgeL2Submodule_def h0m)
      (not_finiteDimensional_evenHodgeL2Submodule hdim h0m) hinfNeg
  have _ : CompleteSpace (evenHodgeL2Submodule I M h0m) :=
    completeSpace_evenHodgeL2Submodule I M h0m
  obtain ⟨αPos, hαPos_ex⟩ := Classical.axiomOfChoice fun k ↦
    exists_even_descended_eigenfunction h0m (bPos k) (uPos k) (lamPos k)
      (huPos_J k) (hbPos_deck k) (hD_uPos k)
  obtain ⟨φM, hφM_spec⟩ := Classical.axiomOfChoice hαPos_ex
  obtain ⟨αNeg, hαNeg_spec⟩ := Classical.axiomOfChoice fun k ↦
    exists_odd_smooth_eigenfunction h0m (bOdd k) (uNeg k) (lamNeg k)
      (huNeg_J k) (hbOdd_deck k) (hD_uNeg k)
  obtain ⟨bM, hbM⟩ := hilbertBasis_nat_of_isometryEquiv bPos (Equiv.refl ℕ)
    (evenHodgeL2ToLpEquiv I M h0m)
  have hbOdd_ae : ∀ k,
      hodgeL2ZeroEquivLp (orientationCoverOrientation I M) h0m (bOdd k).val =ᵐ[riemannianVolume I
        (OrientationCoverWithMetric I M)] fun y ↦ (αNeg k).val y 0 := fun k ↦ by
    rw [← (hαNeg_spec k).1]
    exact hodgeL2ZeroEquivLp_ae_eq (orientationCoverOrientation I M) h0m (αNeg k)
  have hbM_ae : ∀ k, bM k =ᵐ[riemannianVolume I M] φM k := fun k ↦ by
    rw [hbM k, Equiv.refl_apply]
    exact (hφM_spec k).2.2.2.1
  have heigM_eq : ∀ k, lamPos k = laplaceEigenvalue I M k :=
    laplaceEigenvalue_eq_of_hilbertBasis bM lamPos φM hlamPos_mono
      (fun k ↦ (hφM_spec k).2.2.1) hbM_ae (fun k ↦ (hφM_spec k).2.2.2.2)
  have heigOdd_eq : ∀ k, lamNeg k = oddLaplaceEigenvalue I M k := fun k ↦ by
    rw [oddLaplaceEigenvalue_def]
    exact hcourantNeg k
  have heigW_eq : ∀ k,
      (Sum.elim lamPos lamNeg ∘ eAll) k =
        laplaceEigenvalue I (OrientationCoverWithMetric I M) k :=
    sum_eigenvalues_eq_laplaceEigenvalue_orientationCover h0m bAll eAll lamPos lamNeg αPos αNeg
      heAll_mono
      (fun k ↦ by
        rw [hbAll_eq k]
        rcases eAll k with i | j
        · exact (hφM_spec i).1
        · exact (hαNeg_spec j).1)
      (fun i ↦ (hφM_spec i).2.1)
      (fun j ↦ (hαNeg_spec j).2.1)
  have hcount_le : ∀ Λ : ℝ, laplaceEigenvalueCounting I (OrientationCoverWithMetric I M) Λ =
      laplaceEigenvalueCounting I M Λ + oddLaplaceEigenvalueCounting I M Λ := fun Λ ↦ by
    rw [laplaceEigenvalueCounting_def, laplaceEigenvalueCounting_def,
      oddLaplaceEigenvalueCounting_def]
    have hW_congr : Nat.card {k : ℕ |
          laplaceEigenvalue I (OrientationCoverWithMetric I M) k ≤ Λ} =
        Nat.card {z : ℕ ⊕ ℕ | Sum.elim lamPos lamNeg z ≤ Λ} :=
      Nat.card_congr ⟨fun ⟨k, hk⟩ ↦ ⟨eAll k, by
          change Sum.elim lamPos lamNeg (eAll k) ≤ Λ
          have hk' : laplaceEigenvalue I (OrientationCoverWithMetric I M) k ≤ Λ := hk
          rwa [← heigW_eq k] at hk'⟩,
        fun ⟨z, hz⟩ ↦ ⟨eAll.symm z, by
          change laplaceEigenvalue I (OrientationCoverWithMetric I M) (eAll.symm z) ≤ Λ
          have h1 := heigW_eq (eAll.symm z)
          simp only [Function.comp_apply, eAll.apply_symm_apply] at h1
          rwa [← h1]⟩,
        fun ⟨k, _⟩ ↦ Subtype.ext (eAll.symm_apply_apply k),
        fun ⟨z, _⟩ ↦ Subtype.ext (eAll.apply_symm_apply z)⟩
    simp_rw [← heigM_eq, ← heigOdd_eq]
    rw [hW_congr]
    exact eigenvalueCounting_sum_eq lamPos lamNeg Λ (hfinPos Λ) (hfinNeg Λ)
  have hcount_lt : ∀ Λ : ℝ, laplaceEigenvalueStrictCounting I (OrientationCoverWithMetric I M) Λ =
      laplaceEigenvalueStrictCounting I M Λ + oddLaplaceEigenvalueStrictCounting I M Λ := fun Λ ↦ by
    rw [laplaceEigenvalueStrictCounting_def, laplaceEigenvalueStrictCounting_def,
      oddLaplaceEigenvalueStrictCounting_def]
    have hW_congr : Nat.card {k : ℕ |
          laplaceEigenvalue I (OrientationCoverWithMetric I M) k < Λ} =
        Nat.card {z : ℕ ⊕ ℕ | Sum.elim lamPos lamNeg z < Λ} :=
      Nat.card_congr ⟨fun ⟨k, hk⟩ ↦ ⟨eAll k, by
          change Sum.elim lamPos lamNeg (eAll k) < Λ
          have hk' : laplaceEigenvalue I (OrientationCoverWithMetric I M) k < Λ := hk
          rwa [← heigW_eq k] at hk'⟩,
        fun ⟨z, hz⟩ ↦ ⟨eAll.symm z, by
          change laplaceEigenvalue I (OrientationCoverWithMetric I M) (eAll.symm z) < Λ
          have h1 := heigW_eq (eAll.symm z)
          simp only [Function.comp_apply, eAll.apply_symm_apply] at h1
          rwa [← h1]⟩,
        fun ⟨k, _⟩ ↦ Subtype.ext (eAll.symm_apply_apply k),
        fun ⟨z, _⟩ ↦ Subtype.ext (eAll.apply_symm_apply z)⟩
    simp_rw [← heigM_eq, ← heigOdd_eq]
    rw [hW_congr]
    exact eigenvalueStrictCounting_sum_eq lamPos lamNeg Λ
      ((hfinPos Λ).subset fun _ (h : _ < Λ) ↦ le_of_lt h)
      ((hfinNeg Λ).subset fun _ (h : _ < Λ) ↦ le_of_lt h)
  have heigM_nn0 : 0 ≤ laplaceEigenvalue I M 0 := heigM_eq 0 ▸ hlamPos_nn0
  have heigOdd_nn0 : 0 ≤ oddLaplaceEigenvalue I M 0 := heigOdd_eq 0 ▸ hlamNeg_nn0
  have hmonoM : Monotone (laplaceEigenvalue I M) := by
    intro j k hjk; rw [← heigM_eq j, ← heigM_eq k]; exact hlamPos_mono hjk
  have htendM : Tendsto (laplaceEigenvalue I M) atTop atTop :=
    funext heigM_eq ▸ hlamPos_tend
  have hmonoOdd : Monotone (oddLaplaceEigenvalue I M) := by
    intro j k hjk; rw [← heigOdd_eq j, ← heigOdd_eq k]; exact hlamNeg_mono hjk
  have htendOdd : Tendsto (oddLaplaceEigenvalue I M) atTop atTop :=
    funext heigOdd_eq ▸ hlamNeg_tend
  refine ⟨bM, φM, bOdd, fun k y ↦ (αNeg k).val y 0,
    hmonoM, heigM_nn0, htendM, fun k ↦ (hφM_spec k).2.2.1, hbM_ae,
    fun k x ↦ by rw [← heigM_eq k]; exact (hφM_spec k).2.2.2.2 x,
    hmonoOdd, heigOdd_nn0, htendOdd,
    fun k ↦ (hαNeg_spec k).2.2.1,
    hbOdd_ae,
    fun k y ↦ (hαNeg_spec k).2.2.2.1 y,
    fun k y ↦ by rw [← heigOdd_eq k]; exact (hαNeg_spec k).2.2.2.2 y,
    hcount_le, hcount_lt⟩

/-- **Unoriented closed manifold Laplace–Beltrami eigenbasis**: on any nonempty compact boundaryless
Hausdorff smooth Riemannian manifold `(M, g)` of positive dimension `0 < Module.finrank ℝ E`
(without assuming orientability), `Lp ℝ 2 (riemannianVolume I M)` admits a `ℕ`-indexed orthonormal
basis `b` of smooth Laplace–Beltrami eigenfunctions `φ k` solving
`Δ_g (φ k) = -(laplaceEigenvalue I M k) (φ k)` with `Monotone (laplaceEigenvalue I M)`,
`0 ≤ laplaceEigenvalue I M 0`, and `Tendsto (laplaceEigenvalue I M) atTop atTop`. -/
theorem exists_hilbertBasis_laplaceBeltrami [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
      (φ : ℕ → M → ℝ),
      Monotone (laplaceEigenvalue I M) ∧
      0 ≤ laplaceEigenvalue I M 0 ∧
      Tendsto (laplaceEigenvalue I M) atTop atTop ∧
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k)) ∧
      (∀ k, b k =ᵐ[riemannianVolume I M] φ k) ∧
      (∀ k x, laplaceBeltrami I (φ k) x = -(laplaceEigenvalue I M k) * φ k x) := by
  obtain ⟨bM, φM, _, _, hmono, h0, htend, hsm, hae, heig, _⟩ :=
    exists_orientationCover_even_odd_eigenbasis (I := I) (M := M) hdim
  exact ⟨bM, φM, hmono, h0, htend, hsm, hae, heig⟩

/-- **Basis-independence of Weyl eigenvalue multiplicities and counting functions**: for any
`ℕ`-indexed orthonormal basis `b` of `Lp ℝ 2 (riemannianVolume I M)` represented by smooth
Laplace–Beltrami eigenfunctions `φ k` with `Δ_g (φ k) = -(eig k) (φ k)` and
`Tendsto eig atTop atTop`, `eigenvalueCounting eig Λ = laplaceEigenvalueCounting I M Λ` and
`eigenvalueStrictCounting eig Λ = laplaceEigenvalueStrictCounting I M Λ` for every `Λ : ℝ`. -/
theorem eigenvalueCounting_eq_laplaceEigenvalueCounting
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
    (eig : ℕ → ℝ) (φ : ℕ → M → ℝ)
    (heig_tend : Tendsto eig atTop atTop)
    (hφ_sm : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k))
    (hb_ae : ∀ k, b k =ᵐ[riemannianVolume I M] φ k)
    (hφ_eig : ∀ k x, laplaceBeltrami I (φ k) x = -(eig k) * φ k x) (Λ : ℝ) :
    eigenvalueCounting eig Λ = laplaceEigenvalueCounting I M Λ ∧
      eigenvalueStrictCounting eig Λ = laplaceEigenvalueStrictCounting I M Λ := by
  let weakSpace : ℝ → Submodule ℝ (Lp ℝ 2 (riemannianVolume I M)) := fun μ ↦
    { carrier := {u | ∀ ψ : C^∞⟮I, M; ℝ⟯,
        ⟪u, ContinuousMap.toLp 2 (riemannianVolume I M) ℝ
          ⟨fun x ↦ -laplaceBeltrami I (ψ : M → ℝ) x,
            (continuous_laplaceBeltrami (ψ.contMDiff.of_le (by simp))).neg⟩⟫_ℝ =
          μ * ⟪u, ContinuousMap.toLp 2 (riemannianVolume I M) ℝ ψ.toContinuousMap⟫_ℝ}
      add_mem' := fun {u v} hu hv ψ ↦ by
        rw [inner_add_left, inner_add_left, hu ψ, hv ψ]; ring
      zero_mem' := fun ψ ↦ by simp
      smul_mem' := fun c {u} hu ψ ↦ by
        rw [inner_smul_left, inner_smul_left, conj_trivial, hu ψ]; ring }
  have hmult_of : ∀ (b' : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
      (eig' : ℕ → ℝ) (φ' : ℕ → M → ℝ),
      Tendsto eig' atTop atTop →
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ' k)) →
      (∀ k, b' k =ᵐ[riemannianVolume I M] φ' k) →
      (∀ k x, laplaceBeltrami I (φ' k) x = -(eig' k) * φ' k x) →
      ∀ μ : ℝ, {k : ℕ | eig' k = μ}.Finite ∧
        Nat.card {k : ℕ | eig' k = μ} = Module.finrank ℝ (weakSpace μ) := by
    intro b' eig' φ' htend' hsm' hae' heig' μ
    let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
    have hfin : {k : ℕ | eig' k = μ}.Finite :=
      (finite_setOf_le_of_tendsto_atTop htend' μ).subset fun _ hk ↦ le_of_eq hk
    refine ⟨hfin, ?_⟩
    have hspan : weakSpace μ =
        Submodule.span ℝ (Set.range fun k : {k : ℕ | eig' k = μ} ↦ b' k.val) := by
      apply le_antisymm
      · intro u hu
        have hsum : HasSum (fun k : ℕ ↦ ⟪b' k, u⟫_ℝ • b' k) u := by
          simpa only [← b'.repr_apply_apply] using b'.hasSum_repr u
        have hzero : ∀ k : ℕ, k ∉ {k : ℕ | eig' k = μ} → ⟪b' k, u⟫_ℝ • b' k = 0 := by
          intro k hk
          rw [mem_ofPred_eq] at hk
          let ψ : C^∞⟮I, M; ℝ⟯ := ⟨φ' k, hsm' k⟩
          let Δψ_cont : C(M, ℝ) := ⟨fun x ↦ -laplaceBeltrami I (ψ : M → ℝ) x,
            (continuous_laplaceBeltrami (ψ.contMDiff.of_le (by simp))).neg⟩
          have huψ := hu ψ
          have hL : ContinuousMap.toLp 2 (riemannianVolume I M) ℝ Δψ_cont =
              eig' k • ContinuousMap.toLp 2 (riemannianVolume I M) ℝ ψ.toContinuousMap := by
            apply Lp.ext
            filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M)
                Δψ_cont,
              Lp.coeFn_smul (eig' k)
                (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ ψ.toContinuousMap),
              ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M)
                ψ.toContinuousMap] with x hx1 hx2 hx3
            rw [hx1, hx2, Pi.smul_apply, hx3]
            change -laplaceBeltrami I (φ' k) x = eig' k * φ' k x
            rw [heig' k x]
            ring
          have hbk_eq : b' k = ContinuousMap.toLp 2 (riemannianVolume I M) ℝ ψ.toContinuousMap := by
            apply Lp.ext
            filter_upwards [hae' k, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
              (riemannianVolume I M) ψ.toContinuousMap] with x hx1 hx2
            exact hx1.trans hx2.symm
          rw [hL, real_inner_smul_right, ← hbk_eq] at huψ
          have hsub : (μ - eig' k) * ⟪u, b' k⟫_ℝ = 0 := by linarith
          have horth_k : ⟪b' k, u⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hk))
          rw [horth_k, zero_smul]
        let _ : Fintype {k : ℕ | eig' k = μ} := hfin.fintype
        have hfin_sum : u = ∑ k : {k : ℕ | eig' k = μ}, ⟪b' k.val, u⟫_ℝ • b' k.val := by
          have hsub := hasSum_subtype_iff_of_support_subset (a := u) (s := {k : ℕ | eig' k = μ})
            (f := fun k : ℕ ↦ ⟪b' k, u⟫_ℝ • b' k)
            fun k hk ↦ by
              by_contra hk_not
              exact (Function.mem_support.mp hk) (hzero k hk_not)
          exact (hsub.mpr hsum).tsum_eq.symm.trans (tsum_fintype _)
        rw [hfin_sum]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨⟨k, rfl⟩, rfl⟩ ψ
        rw [L2.inner_toLp_continuousMap, L2.inner_toLp_continuousMap]
        simp only [ContinuousMap.coe_mk, ContMDiffMap.coe_toContinuousMap, conj_trivial]
        have hL : ∫ x, -laplaceBeltrami I (ψ : M → ℝ) x * b' k x ∂riemannianVolume I M =
            ∫ x, φ' k x * -laplaceBeltrami I (ψ : M → ℝ) x ∂riemannianVolume I M := by
          refine integral_congr_ae ?_
          filter_upwards [hae' k] with x hx
          rw [hx, mul_comm]
        have hR : ∫ x, ψ x * b' k x ∂riemannianVolume I M =
            ∫ x, φ' k x * ψ x ∂riemannianVolume I M := by
          refine integral_congr_ae ?_
          filter_upwards [hae' k] with x hx
          rw [hx, mul_comm]
        have hneg : (fun x ↦ φ' k x * -laplaceBeltrami I (ψ : M → ℝ) x) =
            fun x ↦ -(φ' k x * laplaceBeltrami I (ψ : M → ℝ) x) := funext fun x ↦ by ring
        rw [hL, hR, hneg, integral_neg,
          integral_mul_laplaceBeltrami_right_eq_left ((hsm' k).of_le (by simp))
            (HasCompactSupport.of_compactSpace _) (ψ.contMDiff.of_le (by simp))]
        have hpt : ∀ x, laplaceBeltrami I (φ' k) x * ψ x = -(eig' k) * (φ' k x * ψ x) :=
          fun x ↦ by rw [heig' k x]; ring
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
        ring
    let _ : Fintype {k : ℕ | eig' k = μ} := hfin.fintype
    have hli : LinearIndependent ℝ (fun k : {k : ℕ | eig' k = μ} ↦ b' k.val) :=
      Orthonormal.linearIndependent (b'.orthonormal.comp Subtype.val Subtype.val_injective)
    rw [hspan, finrank_span_eq_card hli, Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty M with hEM | hNEM
  · exfalso
    exact (b.orthonormal.ne_zero 0)
      (Lp.ext <| Filter.Eventually.of_forall fun x ↦ (hEM.false x).elim)
  let _ : Nonempty M := hNEM
  have hdim : 0 < Module.finrank ℝ E := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    have _ : Subsingleton E := Module.finrank_zero_iff.mp h0
    have _ : Subsingleton H := ⟨fun a b ↦ I.injective (Subsingleton.elim _ _)⟩
    have _ : DiscreteTopology M := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have hsrc : (chartAt H x).source = {x} := by
        ext y
        exact ⟨fun hy ↦ (chartAt H x).injOn hy (mem_chart_source H x)
          (Subsingleton.elim _ _), fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ mem_chart_source H x⟩
      exact hsrc ▸ (chartAt H x).open_source
    have _ : Finite M := finite_of_compact_of_discrete
    have hae_eq : ∀ {f g : M → ℝ}, f =ᵐ[riemannianVolume I M] g → f = g :=
      fun {f g} hfg ↦ funext fun x ↦ by
        by_contra hne
        have hopen : IsOpen {y : M | f y ≠ g y} := isOpen_discrete _
        have hpos : 0 < riemannianVolume I M {y : M | f y ≠ g y} :=
          hopen.measure_pos (riemannianVolume I M) ⟨x, hne⟩
        exact hpos.ne' (MeasureTheory.ae_iff.mp hfg)
    have _ : FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M)) := by
      let eval : Lp ℝ 2 (riemannianVolume I M) →ₗ[ℝ] (M → ℝ) :=
        { toFun := fun u x ↦ u x
          map_add' := fun u v ↦ hae_eq (Lp.coeFn_add u v)
          map_smul' := fun c u ↦ hae_eq (Lp.coeFn_smul c u) }
      refine Module.Finite.of_injective eval fun u v huv ↦ Lp.ext <|
        Filter.Eventually.of_forall fun x ↦ congrFun huv x
    have _ : Finite ℕ := b.orthonormal.linearIndependent.finite
    exact not_finite ℕ
  obtain ⟨bM, φM, _, _, htendM, hsmM, haeM, heigM⟩ :=
    exists_hilbertBasis_laplaceBeltrami (I := I) (M := M) hdim
  have hmult1 := hmult_of b eig φ heig_tend hφ_sm hb_ae hφ_eig
  have hmult2 := hmult_of bM (laplaceEigenvalue I M) φM htendM hsmM haeM heigM
  have hfin1 := finite_setOf_le_of_tendsto_atTop heig_tend Λ
  have hfin2 := finite_setOf_le_of_tendsto_atTop htendM Λ
  let _ : Fintype {k : ℕ | eig k ≤ Λ} := hfin1.fintype
  let _ : Fintype {k : ℕ | laplaceEigenvalue I M k ≤ Λ} := hfin2.fintype
  let S_vals : Finset ℝ :=
    (Finset.univ.image (fun k : {k : ℕ | eig k ≤ Λ} ↦ eig k.val)) ∪
      (Finset.univ.image (fun k : {k : ℕ | laplaceEigenvalue I M k ≤ Λ} ↦
        laplaceEigenvalue I M k.val))
  have hcard_eq_sum : ∀ (eig' : ℕ → ℝ) (hfin' : {k : ℕ | eig' k ≤ Λ}.Finite)
      (hS : ∀ k, eig' k ≤ Λ → eig' k ∈ S_vals)
      (hfin_μ : ∀ μ, {k : ℕ | eig' k = μ}.Finite),
      Nat.card {k : ℕ | eig' k ≤ Λ} =
        ∑ μ ∈ S_vals, Nat.card {k : ℕ | eig' k = μ} := by
    intro eig' hfin' hS hfin_μ
    have hbi : hfin'.toFinset = S_vals.biUnion (fun μ ↦ (hfin_μ μ).toFinset) := by
      ext k
      simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_biUnion]
      refine ⟨fun hk ↦ ⟨eig' k, hS k hk, rfl⟩, fun ⟨μ, hμ, hEq⟩ ↦ ?_⟩
      subst hEq
      rcases Finset.mem_union.mp hμ with h | h <;>
        obtain ⟨⟨k', hk'⟩, _, hk'eq⟩ := Finset.mem_image.mp h
      · exact hk'eq ▸ hk'
      · exact hk'eq ▸ hk'
    have hdisj : Set.PairwiseDisjoint (S_vals : Set ℝ) (fun μ ↦ (hfin_μ μ).toFinset) := by
      intro μ₁ _ μ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hk₁ hk₂
      exact hne (hk₁.symm.trans hk₂)
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin', hbi,
      Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (hfin_μ μ)]
  have h1 := hcard_eq_sum eig hfin1
    (fun k hk ↦ Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : {k : ℕ | eig k ≤ Λ}))))
    (fun μ ↦ (hmult1 μ).1)
  have h2 := hcard_eq_sum (laplaceEigenvalue I M) hfin2
    (fun k hk ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ (⟨k, hk⟩ : {k : ℕ | laplaceEigenvalue I M k ≤ Λ}))))
    (fun μ ↦ (hmult2 μ).1)
  have hsum_le : eigenvalueCounting eig Λ = laplaceEigenvalueCounting I M Λ := by
    rw [eigenvalueCounting_def, laplaceEigenvalueCounting_def, h1, h2]
    refine Finset.sum_congr rfl fun μ _ ↦ (hmult1 μ).2.trans (hmult2 μ).2.symm
  refine ⟨hsum_le, ?_⟩
  have hfin1_lt := finite_setOf_lt_of_tendsto_atTop heig_tend Λ
  have hfin2_lt := finite_setOf_lt_of_tendsto_atTop htendM Λ
  let _ : Fintype {k : ℕ | eig k < Λ} := hfin1_lt.fintype
  let _ : Fintype {k : ℕ | laplaceEigenvalue I M k < Λ} := hfin2_lt.fintype
  let S_lt : Finset ℝ :=
    (Finset.univ.image (fun k : {k : ℕ | eig k < Λ} ↦ eig k.val)) ∪
      (Finset.univ.image (fun k : {k : ℕ | laplaceEigenvalue I M k < Λ} ↦
        laplaceEigenvalue I M k.val))
  have hcard_lt : ∀ (eig' : ℕ → ℝ) (hfin' : {k : ℕ | eig' k < Λ}.Finite)
      (hS : ∀ k, eig' k < Λ → eig' k ∈ S_lt)
      (hfin_μ : ∀ μ, {k : ℕ | eig' k = μ}.Finite),
      Nat.card {k : ℕ | eig' k < Λ} =
        ∑ μ ∈ S_lt, Nat.card {k : ℕ | eig' k = μ} := by
    intro eig' hfin' hS hfin_μ
    have hbi : hfin'.toFinset = S_lt.biUnion (fun μ ↦ (hfin_μ μ).toFinset) := by
      ext k
      simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_biUnion]
      refine ⟨fun hk ↦ ⟨eig' k, hS k hk, rfl⟩, fun ⟨μ, hμ, hEq⟩ ↦ ?_⟩
      subst hEq
      rcases Finset.mem_union.mp hμ with h | h <;>
        obtain ⟨⟨k', hk'⟩, _, hk'eq⟩ := Finset.mem_image.mp h
      · exact hk'eq ▸ hk'
      · exact hk'eq ▸ hk'
    have hdisj : Set.PairwiseDisjoint (S_lt : Set ℝ) (fun μ ↦ (hfin_μ μ).toFinset) := by
      intro μ₁ _ μ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hk₁ hk₂
      exact hne (hk₁.symm.trans hk₂)
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin', hbi,
      Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (hfin_μ μ)]
  rw [eigenvalueStrictCounting_def, laplaceEigenvalueStrictCounting_def,
    hcard_lt eig hfin1_lt
      (fun k hk ↦ Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : {k : ℕ | eig k < Λ}))))
      (fun μ ↦ (hmult1 μ).1),
    hcard_lt (laplaceEigenvalue I M) hfin2_lt
      (fun k hk ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_univ (⟨k, hk⟩ : {k : ℕ | laplaceEigenvalue I M k < Λ}))))
      (fun μ ↦ (hmult2 μ).1)]
  refine Finset.sum_congr rfl fun μ _ ↦ (hmult1 μ).2.trans (hmult2 μ).2.symm

/-- **Exact Weyl counting-function identity on the orientation double cover**:
`N_W(Λ) = N_M(Λ) + N_odd(Λ)` for every `Λ : ℝ` (without assuming orientability of `M`). -/
theorem laplaceEigenvalueCounting_orientationCover_eq [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) (Λ : ℝ) :
    let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
    laplaceEigenvalueCounting I (OrientationCoverWithMetric I M) Λ =
      laplaceEigenvalueCounting I M Λ + oddLaplaceEigenvalueCounting I M Λ := by
  intro _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcount_le, _⟩ :=
    exists_orientationCover_even_odd_eigenbasis (I := I) (M := M) hdim
  exact hcount_le Λ

/-- **Weyl counting-function monotonicity under passing to the orientation double cover**:
`N_M(Λ) ≤ N_W(Λ)` for every `Λ : ℝ` (without assuming orientability of `M`). -/
theorem laplaceEigenvalueCounting_le_orientationCover [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) (Λ : ℝ) :
    laplaceEigenvalueCounting I M Λ ≤
      laplaceEigenvalueCounting I (OrientationCoverWithMetric I M) Λ := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
  rw [laplaceEigenvalueCounting_orientationCover_eq (I := I) (M := M) hdim Λ]
  exact Nat.le_add_right _ _

/-- Strict-inequality Weyl counting relation `N_W^{<}(Λ) = N_M^{<}(Λ) + N_odd^{<}(Λ)`. -/
theorem laplaceEigenvalueStrictCounting_orientationCover_eq [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) (Λ : ℝ) :
    let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
    laplaceEigenvalueStrictCounting I (OrientationCoverWithMetric I M) Λ =
      laplaceEigenvalueStrictCounting I M Λ + oddLaplaceEigenvalueStrictCounting I M Λ := by
  intro _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcount_lt⟩ :=
    exists_orientationCover_even_odd_eigenbasis (I := I) (M := M) hdim
  exact hcount_lt Λ

/-- Strict-inequality Weyl counting monotonicity `N_M^{<}(Λ) ≤ N_W^{<}(Λ)`. -/
theorem laplaceEigenvalueStrictCounting_le_orientationCover [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) (Λ : ℝ) :
    laplaceEigenvalueStrictCounting I M Λ ≤
      laplaceEigenvalueStrictCounting I (OrientationCoverWithMetric I M) Λ := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
  rw [laplaceEigenvalueStrictCounting_orientationCover_eq (I := I) (M := M) hdim Λ]
  exact Nat.le_add_right _ _

end UnorientedEigenbasis

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Concrete closed-manifold eigenbasis witness on the flat unit circle**:
`WithMetric (flatAddCircleMetric (1 : ℝ))` admits an orthonormal `ℕ`-indexed smooth
Laplace–Beltrami eigenbasis, `laplaceEigenvalue 𝓘(ℝ) _ 0 = 0`,
`laplaceEigenvalueCounting 𝓘(ℝ) _ (-1) = 0`, and
`1 ≤ laplaceEigenvalueCounting 𝓘(ℝ) _ 0`. -/
theorem witness_closedEigenbasis_unitAddCircle :
    let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let _ : CompactSpace (WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))) :=
      (WithMetric.homeomorph _).symm.compactSpace
    let C₁ := WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))
    (∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume 𝓘(ℝ) C₁)))
      (φ : ℕ → C₁ → ℝ),
      Monotone (laplaceEigenvalue 𝓘(ℝ) C₁) ∧
      Tendsto (laplaceEigenvalue 𝓘(ℝ) C₁) atTop atTop ∧
      (∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (φ k)) ∧
      (∀ k, b k =ᵐ[riemannianVolume 𝓘(ℝ) C₁] φ k) ∧
      (∀ k x, laplaceBeltrami 𝓘(ℝ) (φ k) x =
        -(laplaceEigenvalue 𝓘(ℝ) C₁ k) * φ k x)) ∧
    laplaceEigenvalue 𝓘(ℝ) C₁ 0 = 0 ∧
    laplaceEigenvalueCounting 𝓘(ℝ) C₁ (-1) = 0 ∧
    1 ≤ laplaceEigenvalueCounting 𝓘(ℝ) C₁ 0 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let _ : CompactSpace (WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))) :=
    (WithMetric.homeomorph _).symm.compactSpace
  let C₁ := WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))
  have hdim : 0 < Module.finrank ℝ ℝ := by simp
  obtain ⟨b, φ, hmono, _, htend, hsm, hae, heig⟩ :=
    exists_hilbertBasis_laplaceBeltrami (I := 𝓘(ℝ)) (M := C₁) hdim
  have hzero : laplaceEigenvalue 𝓘(ℝ) C₁ 0 = 0 := laplaceEigenvalue_zero
  have hneg : laplaceEigenvalueCounting 𝓘(ℝ) C₁ (-1) = 0 := by
    rw [laplaceEigenvalueCounting_def]
    have hempty : {k : ℕ | laplaceEigenvalue 𝓘(ℝ) C₁ k ≤ -1} = ∅ := by
      ext k
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      linarith [laplaceEigenvalue_nonneg (I := 𝓘(ℝ)) (M := C₁) k]
    rw [hempty, Nat.card_coe_set_eq, Set.ncard_empty]
  have hpos : 1 ≤ laplaceEigenvalueCounting 𝓘(ℝ) C₁ 0 := by
    rw [laplaceEigenvalueCounting_def]
    have hfin := finite_setOf_le_of_tendsto_atTop htend 0
    have hne : {k : ℕ | laplaceEigenvalue 𝓘(ℝ) C₁ k ≤ 0}.Nonempty :=
      ⟨0, by rw [mem_ofPred_eq, hzero]⟩
    rw [Nat.card_coe_set_eq]
    exact hne.ncard_pos hfin
  exact ⟨⟨b, φ, hmono, htend, hsm, hae, heig⟩, hzero, hneg, hpos⟩

/-- **Concrete unoriented and orientation-cover Weyl counting witness on `UnitSphereTwo`**:
`UnitSphereTwo` admits an unoriented smooth orthonormal Laplace–Beltrami eigenbasis, and its Weyl
counting function satisfies `N_{S²}(Λ) ≤ N_{\widetilde{S²}}(Λ)` for all `Λ : ℝ` with
`1 ≤ N_{S²}(0)`. -/
theorem witness_closedEigenbasis_unitSphereTwo :
    (∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume (𝓡 2) UnitSphereTwo)))
      (φ : ℕ → UnitSphereTwo → ℝ),
      Monotone (laplaceEigenvalue (𝓡 2) UnitSphereTwo) ∧
      Tendsto (laplaceEigenvalue (𝓡 2) UnitSphereTwo) atTop atTop ∧
      (∀ k, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (φ k)) ∧
      (∀ k, b k =ᵐ[riemannianVolume (𝓡 2) UnitSphereTwo] φ k) ∧
      (∀ k x, laplaceBeltrami (𝓡 2) (φ k) x =
        -(laplaceEigenvalue (𝓡 2) UnitSphereTwo k) * φ k x)) ∧
    (∀ Λ : ℝ, laplaceEigenvalueCounting (𝓡 2) UnitSphereTwo Λ ≤
      laplaceEigenvalueCounting (𝓡 2) (OrientationCoverWithMetric (𝓡 2) UnitSphereTwo) Λ) ∧
    1 ≤ laplaceEigenvalueCounting (𝓡 2) UnitSphereTwo 0 := by
  let _ : ConnectedSpace UnitSphereTwo := TauCeti.connectedSpace_sphere (n := 2)
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨b, φ, hmono, _, htend, hsm, hae, heig⟩ :=
    exists_hilbertBasis_laplaceBeltrami (I := 𝓡 2) (M := UnitSphereTwo) hdim
  have hpos : 1 ≤ laplaceEigenvalueCounting (𝓡 2) UnitSphereTwo 0 := by
    rw [laplaceEigenvalueCounting_def]
    have hfin := finite_setOf_le_of_tendsto_atTop htend 0
    have hne : {k : ℕ | laplaceEigenvalue (𝓡 2) UnitSphereTwo k ≤ 0}.Nonempty :=
      ⟨0, by rw [mem_ofPred_eq, laplaceEigenvalue_zero]⟩
    rw [Nat.card_coe_set_eq]
    exact hne.ncard_pos hfin
  exact ⟨⟨b, φ, hmono, htend, hsm, hae, heig⟩,
    fun Λ ↦ laplaceEigenvalueCounting_le_orientationCover (I := 𝓡 2) (M := UnitSphereTwo) hdim Λ,
    hpos⟩

end Witnesses

end TauCeti.Manifold
