/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Intrinsic Bases, Geodesic Exponentials, and Retractions on $\mathrm{St}_S$ and $\mathrm{Gr}_S$

Companion module to `PaperLib.Geometry.Riemannian.WeightedStiefel` developing intrinsic
dimensions and $S$-orthonormal bases for $T_C \mathrm{Gr}_S(N, d)$, $\mathcal{V}_C$, and
$T_C \mathrm{St}_S(d, N)$, the Stiefel matrix-exponential geodesic and polar retraction, the
Grassmannian thin-SVD geodesic, horizontal trajectory and quotient agreement, right
$\mathrm{O}(N)$-invariant descent, and `[Nontrivial]` witnesses.

## Main declarations

* Dimensions and bases (`namespace WeightedStiefel`): `WeightedStiefel.grassmannDim`,
  `WeightedStiefel.stiefelDim`, `WeightedStiefel.stiefelDim_eq_add_grassmannDim`,
  `WeightedStiefel.isInWeightedGrassmannTangent_iff_exists_mul_orth_compl`,
  `WeightedStiefel.grassmannBasisElem`, `WeightedStiefel.sum_smul_grassmannBasisElem`,
  `WeightedStiefel.weightedFrobInner_grassmannBasisElem`, `WeightedStiefel.stiefelVertBasisElem`,
  `WeightedStiefel.stiefelVertBasisElem_eq_inv_sqrt_two_smul_sub`,
  `WeightedStiefel.weightedFrobInner_stiefelVertBasisElem_of_lt`,
  `WeightedStiefel.stiefelIntrinsicBasis`,
  `WeightedStiefel.isInWeightedStiefelTangent_stiefelIntrinsicBasis`,
  `WeightedStiefel.weightedFrobInner_stiefelIntrinsicBasis`.
* Stiefel geodesic exponential and polar retraction:
  `WeightedStiefel.transpose_exp_smul_mul_exp_smul_of_skew`, `WeightedStiefel.stiefelExpBlock`,
  `WeightedStiefel.stiefelExpCurve`, `WeightedStiefel.weightedStiefelExp`,
  `WeightedStiefel.hasDerivAt_stiefelExpCurve_zero`,
  `WeightedStiefel.isWeightedStiefel_stiefelExpCurve`,
  `WeightedStiefel.stiefelExpCurve_of_isInWeightedGrassmannTangent`,
  `WeightedStiefel.stiefelPolarRetraction`,
  `WeightedStiefel.isWeightedStiefel_stiefelPolarRetraction`.
* Grassmannian thin-SVD geodesic and quotient compatibility:
  `WeightedStiefel.weightedGrassmannExpCurve`, `WeightedStiefel.weightedGrassmannExp`,
  `WeightedStiefel.hasDerivAt_weightedGrassmannExpCurve_zero`,
  `WeightedStiefel.isWeightedStiefel_weightedGrassmannExpCurve`,
  `WeightedStiefel.isInWeightedGrassmannTangent_svd_velocity`,
  `WeightedStiefel.stiefelExpCurve_eq_weightedGrassmannExpCurve`,
  `WeightedStiefel.IsRightOrthogonalInvariant`, `WeightedStiefel.descendToWeightedGrassmannian`,
  `WeightedStiefel.weightedGrassmannianMk_weightedStiefelExp_eq_weightedGrassmannExp`.
* Explicit `[Nontrivial]` witnesses on `Fin 3 × Fin 2` ($2 N > d$) and `Fin 2`.
-/

@[expose] public section

open scoped Matrix
namespace WeightedStiefel

/-! ### 1. Intrinsic dimensions and $S$-orthonormal tangent bases -/
section Dimensions
/-- Dimension $\dim \mathrm{Gr}_S(N, d) = (d - N) N$ of the generalized Grassmannian. -/
def grassmannDim (d N : ℕ) : ℕ := (d - N) * N

/-- Dimension $\dim \mathrm{St}_S(d, N) = d N - N (N + 1) / 2$ of the generalized Stiefel
manifold. -/
def stiefelDim (d N : ℕ) : ℕ := d * N - N * (N + 1) / 2

@[simp, grind =] theorem grassmannDim_apply (d N : ℕ) : grassmannDim d N = (d - N) * N := rfl

@[simp, grind =] theorem stiefelDim_apply (d N : ℕ) :
    stiefelDim d N = d * N - N * (N + 1) / 2 := rfl

/-- Dimension splitting $\dim \mathrm{St}_S(d, N) = \frac{N(N-1)}{2} + \dim \mathrm{Gr}_S(N, d)$
for $N \le d$ (guarding against natural-number subtraction truncation). -/
theorem stiefelDim_eq_add_grassmannDim {d N : ℕ} (hNd : N ≤ d) :
    stiefelDim d N = N * (N - 1) / 2 + grassmannDim d N := by
  have hev1 : 2 ∣ N * (N + 1) := (Nat.even_mul_succ_self N).two_dvd
  have hev2 : 2 ∣ N * (N - 1) := (Nat.even_mul_pred_self N).two_dvd
  have hsum : N * (N - 1) + N * (N + 1) = 2 * (N * N) := by
    cases N with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [stiefelDim_apply, grassmannDim_apply]
  have hmul : 2 * ((d - N) * N) + 2 * (N * N) = 2 * (d * N) := by
    have := Nat.sub_add_cancel hNd; nlinarith
  have := Nat.mul_div_cancel' hev1; have := Nat.mul_div_cancel' hev2; omega
end Dimensions

section IntrinsicBases

variable {d N k : Type*}

section MatrixSingleInner
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma frobenius_inner_single_one [Fintype k] [Fintype N] [DecidableEq k] [DecidableEq N]
    (a a' : k) (b b' : N) :
    ⟪Matrix.single a b (1 : ℝ), Matrix.single a' b' (1 : ℝ)⟫_ℝ =
      if a = a' ∧ b = b' then 1 else 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_eq_single a (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦ by
      simp [Matrix.single_apply, hr.symm]) (fun h ↦ (h (Finset.mem_univ a)).elim),
    Finset.sum_eq_single b (fun c _ hc ↦ by simp [Matrix.single_apply, hc.symm])
      (fun h ↦ (h (Finset.mem_univ b)).elim)]
  by_cases h : a = a' ∧ b = b'
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(a' = a ∧ b' = b) := fun ⟨ha, hb⟩ ↦ h ⟨ha.symm, hb.symm⟩
    simp [h, h']

end MatrixSingleInner

/-- Horizontal coordinate recovery: if $C C^\top S + C_\perp C_\perp^\top S = I_d$, then every
$\eta \in T_C \mathrm{Gr}_S(N, d)$ satisfies $\eta = C_\perp (C_\perp^\top S \eta)$. -/
theorem eq_mul_orth_compl_of_isInWeightedGrassmannTangent [Fintype d] [DecidableEq d] [Fintype N]
    [Fintype k] {S : Matrix d d ℝ} {C : Matrix d N ℝ} {C_perp : Matrix d k ℝ} {η : Matrix d N ℝ}
    (hcomp : C * Cᵀ * S + C_perp * C_perpᵀ * S = 1) (hη : IsInWeightedGrassmannTangent S C η) :
    η = C_perp * (C_perpᵀ * S * η) := by
  rw [isInWeightedGrassmannTangent_iff] at hη
  calc η = (C * Cᵀ * S + C_perp * C_perpᵀ * S) * η := by rw [hcomp, Matrix.one_mul]
    _ = C * (Cᵀ * S * η) + C_perp * (C_perpᵀ * S * η) := by
        rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
    _ = C_perp * (C_perpᵀ * S * η) := by rw [hη, Matrix.mul_zero, zero_add]

/-- Characterization of $T_C \mathrm{Gr}_S(N, d)$ via an $S$-orthogonal complement $C_\perp$:
$\eta \in T_C \mathrm{Gr}_S(N, d) \iff \exists \xi, \eta = C_\perp \xi$. -/
theorem isInWeightedGrassmannTangent_iff_exists_mul_orth_compl [Fintype d] [DecidableEq d]
    [Fintype N] [Fintype k] {S : Matrix d d ℝ} {C : Matrix d N ℝ} {C_perp : Matrix d k ℝ}
    (horth : Cᵀ * S * C_perp = 0) (hcomp : C * Cᵀ * S + C_perp * C_perpᵀ * S = 1)
    (η : Matrix d N ℝ) :
    IsInWeightedGrassmannTangent S C η ↔ ∃ ξ : Matrix k N ℝ, η = C_perp * ξ := by
  refine ⟨fun hη ↦ ⟨C_perpᵀ * S * η,
    eq_mul_orth_compl_of_isInWeightedGrassmannTangent hcomp hη⟩, ?_⟩
  rintro ⟨ξ, rfl⟩
  rw [isInWeightedGrassmannTangent_iff, ← Matrix.mul_assoc (Cᵀ * S) C_perp ξ, horth,
    Matrix.zero_mul]

/-- Horizontal Grassmannian tangent basis element $E_{a, b}^{\mathrm{Gr}} = C_\perp E_{a, b}$. -/
def grassmannBasisElem [Fintype k] [DecidableEq k] [DecidableEq N]
    (C_perp : Matrix d k ℝ) (a : k) (b : N) : Matrix d N ℝ :=
  C_perp * Matrix.single a b (1 : ℝ)

theorem grassmannBasisElem_def [Fintype k] [DecidableEq k] [DecidableEq N]
    (C_perp : Matrix d k ℝ) (a : k) (b : N) :
    grassmannBasisElem C_perp a b = C_perp * Matrix.single a b (1 : ℝ) := rfl

/-- Every horizontal basis element $C_\perp E_{a, b}$ lies in $T_C \mathrm{Gr}_S(N, d)$. -/
theorem isInWeightedGrassmannTangent_grassmannBasisElem [Fintype d] [Fintype k] [DecidableEq k]
    [DecidableEq N] {S : Matrix d d ℝ} {C : Matrix d N ℝ} {C_perp : Matrix d k ℝ}
    (horth : Cᵀ * S * C_perp = 0) (a : k) (b : N) :
    IsInWeightedGrassmannTangent S C (grassmannBasisElem C_perp a b) := by
  rw [isInWeightedGrassmannTangent_iff, grassmannBasisElem_def,
    ← Matrix.mul_assoc (Cᵀ * S) C_perp, horth, Matrix.zero_mul]

/-- Basis expansion $\sum_{a, b} \xi_{a, b}\,C_\perp E_{a, b} = C_\perp \xi$. -/
theorem sum_smul_grassmannBasisElem [Fintype k] [Fintype N] [DecidableEq k] [DecidableEq N]
    (C_perp : Matrix d k ℝ) (ξ : Matrix k N ℝ) :
    ∑ a : k, ∑ b : N, ξ a b • grassmannBasisElem C_perp a b = C_perp * ξ := by
  have hsingle : ∑ a : k, ∑ b : N, ξ a b • Matrix.single a b (1 : ℝ) = ξ := by
    simp_rw [Matrix.smul_single, smul_eq_mul, mul_one]; exact (Matrix.matrix_eq_sum_single ξ).symm
  calc ∑ a : k, ∑ b : N, ξ a b • grassmannBasisElem C_perp a b
      = C_perp * ∑ a : k, ∑ b : N, ξ a b • Matrix.single a b (1 : ℝ) := by
        simp only [grassmannBasisElem_def, Matrix.mul_smul, Matrix.mul_sum]
    _ = C_perp * ξ := by rw [hsingle]

/-- $S$-orthonormality of the horizontal Grassmannian tangent basis elements. -/
theorem weightedFrobInner_grassmannBasisElem [Fintype d] [Fintype k] [Fintype N] [DecidableEq k]
    [DecidableEq N] {S : Matrix d d ℝ} {C_perp : Matrix d k ℝ} (hCp : IsWeightedStiefel S C_perp)
    (a a' : k) (b b' : N) :
    weightedFrobInner S (grassmannBasisElem C_perp a b) (grassmannBasisElem C_perp a' b') =
      if a = a' ∧ b = b' then 1 else 0 := by
  rw [grassmannBasisElem_def, grassmannBasisElem_def, weightedFrobInner_mul_left hCp,
    frobenius_inner_single_one]

/-- Vertical Stiefel tangent basis element
$E_{i, j}^{\mathrm{V}} = C\,\mathrm{skew}(\sqrt{2}\,E_{i, j})$. -/
noncomputable def stiefelVertBasisElem [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (i j : N) : Matrix d N ℝ :=
  C * Matrix.skewPart (Real.sqrt 2 • Matrix.single i j (1 : ℝ))

theorem stiefelVertBasisElem_def [Fintype N] [DecidableEq N] (C : Matrix d N ℝ) (i j : N) :
    stiefelVertBasisElem C i j = C * Matrix.skewPart (Real.sqrt 2 • Matrix.single i j (1 : ℝ)) :=
  rfl

/-- Explicit antisymmetric difference form
$E_{i, j}^{\mathrm{V}} = (\sqrt{2})^{-1} (C (E_{i, j} - E_{j, i}))$. -/
theorem stiefelVertBasisElem_eq_inv_sqrt_two_smul_sub [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (i j : N) :
    stiefelVertBasisElem C i j =
      (Real.sqrt 2)⁻¹ • (C * (Matrix.single i j (1 : ℝ) - Matrix.single j i (1 : ℝ))) := by
  have hcoef : (2 : ℝ)⁻¹ * Real.sqrt 2 = (Real.sqrt 2)⁻¹ := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; linarith
  rw [stiefelVertBasisElem_def, Matrix.skewPart_smul, Matrix.skewPart_def,
    Matrix.transpose_single, smul_smul, mul_comm (Real.sqrt 2), hcoef, Matrix.mul_smul]

/-- Every vertical basis element belongs to the vertical space $\mathcal{V}_C$. -/
theorem isInWeightedStiefelVertical_stiefelVertBasisElem [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (i j : N) : IsInWeightedStiefelVertical C (stiefelVertBasisElem C i j) :=
  ⟨Matrix.skewPart (Real.sqrt 2 • Matrix.single i j (1 : ℝ)), Matrix.transpose_skewPart _, rfl⟩

/-- Every vertical basis element lies in $T_C \mathrm{St}_S(d, N)$ for
$C \in \mathrm{St}_S(d, N)$. -/
theorem isInWeightedStiefelTangent_stiefelVertBasisElem [Fintype d] [Fintype N] [DecidableEq N]
    {S : Matrix d d ℝ} {C : Matrix d N ℝ} (hC : IsWeightedStiefel S C) (i j : N) :
    IsInWeightedStiefelTangent S C (stiefelVertBasisElem C i j) :=
  (isInWeightedStiefelVertical_stiefelVertBasisElem C i j).isInWeightedStiefelTangent hC

/-- Every vertical basis element is $S$-orthogonal to every horizontal tangent vector. -/
theorem weightedFrobInner_stiefelVertBasisElem_grassmannTangent [Fintype d] [Fintype N]
    [DecidableEq N] {S : Matrix d d ℝ} {C η : Matrix d N ℝ}
    (hη : IsInWeightedGrassmannTangent S C η) (i j : N) :
    weightedFrobInner S (stiefelVertBasisElem C i j) η = 0 :=
  weightedFrobInner_vertical_grassmannTangent_eq_zero
    (isInWeightedStiefelVertical_stiefelVertBasisElem C i j) hη

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- $S$-orthonormality of the vertical basis elements $\{E_{i, j}^{\mathrm{V}} \mid j < i\}$. -/
theorem weightedFrobInner_stiefelVertBasisElem_of_lt [Fintype d] [Fintype N] [LinearOrder N]
    {S : Matrix d d ℝ} {C : Matrix d N ℝ} (hC : IsWeightedStiefel S C)
    {i j i' j' : N} (hj : j < i) (hj' : j' < i') :
    weightedFrobInner S (stiefelVertBasisElem C i j) (stiefelVertBasisElem C i' j') =
      if i = i' ∧ j = j' then 1 else 0 := by
  rw [stiefelVertBasisElem_eq_inv_sqrt_two_smul_sub, stiefelVertBasisElem_eq_inv_sqrt_two_smul_sub,
    weightedFrobInner_smul_left, weightedFrobInner_smul_right, weightedFrobInner_mul_left hC]
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have h1 : ¬(i = j' ∧ j = i') := fun ⟨h1, h2⟩ ↦ lt_asymm (h1 ▸ hj) (h2 ▸ hj')
  have h2 : ¬(j = i' ∧ i = j') := fun ⟨h1, h2⟩ ↦ lt_asymm (h2 ▸ hj) (h1 ▸ hj')
  rw [← mul_assoc, hinv, inner_sub_left, inner_sub_right, inner_sub_right,
    frobenius_inner_single_one, frobenius_inner_single_one, frobenius_inner_single_one,
    frobenius_inner_single_one, ite_eq_right h1, ite_eq_right h2, sub_zero, zero_sub,
    sub_neg_eq_add]
  by_cases h : i = i' ∧ j = j'
  · rcases h with ⟨rfl, rfl⟩; simp; ring
  · have hswap : ¬(j = j' ∧ i = i') := fun ⟨hb, ha⟩ ↦ h ⟨ha, hb⟩; simp [h, hswap]

/-- Combined $S$-orthonormal intrinsic basis of $T_C \mathrm{St}_S(d, N)$ indexed by
$\{(i, j) \mid j < i\} \sqcup (k \times N)$. -/
noncomputable def stiefelIntrinsicBasis [Fintype N] [LinearOrder N] [Fintype k] [DecidableEq k]
    (C : Matrix d N ℝ) (C_perp : Matrix d k ℝ) :
    {p : N × N // p.2 < p.1} ⊕ (k × N) → Matrix d N ℝ
  | Sum.inl p => stiefelVertBasisElem C p.val.1 p.val.2
  | Sum.inr q => grassmannBasisElem C_perp q.1 q.2

@[simp] theorem stiefelIntrinsicBasis_inl [Fintype N] [LinearOrder N] [Fintype k] [DecidableEq k]
    (C : Matrix d N ℝ) (C_perp : Matrix d k ℝ) (p : {p : N × N // p.2 < p.1}) :
    stiefelIntrinsicBasis C C_perp (Sum.inl p) = stiefelVertBasisElem C p.val.1 p.val.2 := rfl

@[simp] theorem stiefelIntrinsicBasis_inr [Fintype N] [LinearOrder N] [Fintype k] [DecidableEq k]
    (C : Matrix d N ℝ) (C_perp : Matrix d k ℝ) (q : k × N) :
    stiefelIntrinsicBasis C C_perp (Sum.inr q) = grassmannBasisElem C_perp q.1 q.2 := rfl

/-- Every element of `stiefelIntrinsicBasis` belongs to $T_C \mathrm{St}_S(d, N)$. -/
theorem isInWeightedStiefelTangent_stiefelIntrinsicBasis [Fintype d] [Fintype N] [LinearOrder N]
    [Fintype k] [DecidableEq k] {S : Matrix d d ℝ} (hS : S.IsSymm) {C : Matrix d N ℝ}
    {C_perp : Matrix d k ℝ} (hC : IsWeightedStiefel S C) (horth : Cᵀ * S * C_perp = 0)
    (α : {p : N × N // p.2 < p.1} ⊕ (k × N)) :
    IsInWeightedStiefelTangent S C (stiefelIntrinsicBasis C C_perp α) := by
  cases α with
  | inl p => exact isInWeightedStiefelTangent_stiefelVertBasisElem hC p.val.1 p.val.2
  | inr q => exact (isInWeightedGrassmannTangent_grassmannBasisElem horth q.1 q.2)
      |>.isInWeightedStiefelTangent hS

/-- Full Kronecker-delta $S$-orthonormality of `stiefelIntrinsicBasis`. -/
theorem weightedFrobInner_stiefelIntrinsicBasis [Fintype d] [Fintype N] [LinearOrder N]
    [Fintype k] [DecidableEq k] {S : Matrix d d ℝ} (hS : S.IsSymm) {C : Matrix d N ℝ}
    {C_perp : Matrix d k ℝ} (hC : IsWeightedStiefel S C) (hCp : IsWeightedStiefel S C_perp)
    (horth : Cᵀ * S * C_perp = 0) (α β : {p : N × N // p.2 < p.1} ⊕ (k × N)) :
    weightedFrobInner S (stiefelIntrinsicBasis C C_perp α) (stiefelIntrinsicBasis C C_perp β) =
      if α = β then 1 else 0 := by
  cases α with
  | inl p =>
    cases β with
    | inl p' =>
      rw [stiefelIntrinsicBasis_inl, stiefelIntrinsicBasis_inl,
        weightedFrobInner_stiefelVertBasisElem_of_lt hC p.property p'.property]
      have heq : (p.val.1 = p'.val.1 ∧ p.val.2 = p'.val.2) ↔
          (Sum.inl p : _ ⊕ k × N) = Sum.inl p' := by
        simp [Subtype.ext_iff, Prod.ext_iff]
      simp [heq]
    | inr q =>
      rw [stiefelIntrinsicBasis_inl, stiefelIntrinsicBasis_inr,
        weightedFrobInner_stiefelVertBasisElem_grassmannTangent
          (isInWeightedGrassmannTangent_grassmannBasisElem horth q.1 q.2)]; simp
  | inr q =>
    cases β with
    | inl p =>
      rw [stiefelIntrinsicBasis_inr, stiefelIntrinsicBasis_inl, weightedFrobInner_comm hS,
        weightedFrobInner_stiefelVertBasisElem_grassmannTangent
          (isInWeightedGrassmannTangent_grassmannBasisElem horth q.1 q.2)]; simp
    | inr q' =>
      rw [stiefelIntrinsicBasis_inr, stiefelIntrinsicBasis_inr,
        weightedFrobInner_grassmannBasisElem hCp]
      have heq : (q.1 = q'.1 ∧ q.2 = q'.2) ↔ (Sum.inr q : {p : N × N // p.2 < p.1} ⊕ _) =
          Sum.inr q' := by simp [Prod.ext_iff]
      simp [heq]

end IntrinsicBases

/-! ### 2. Stiefel matrix-exponential geodesic and polar retraction -/

section MatrixDerivHelpers

open scoped Matrix.Norms.Frobenius

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {f' : Matrix l m ℝ} {g' : Matrix m n ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  cases nonempty_fintype l; cases nonempty_fintype n
  let B : Matrix l m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
    (mulLinearMap ℝ (l := l) (m := m) (n := n) (A := ℝ)).mkContinuous₂ 1 fun X Y ↦ by
      rw [one_mul]; exact Matrix.frobenius_norm_mul X Y
  exact (B.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)).congr_deriv (add_comm _ _)

private lemma hasDerivAt_matrix_transpose {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t := by
  cases nonempty_fintype m; cases nonempty_fintype n
  let L : Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
    (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap.mkContinuous 1 fun X ↦ by
      rw [one_mul]; exact (Matrix.frobenius_norm_transpose X).le
  exact L.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_matrix_fromCols {m n₁ n₂ : Type*} [Finite m] [Finite n₁] [Finite n₂]
    {f : ℝ → Matrix m n₁ ℝ} {g : ℝ → Matrix m n₂ ℝ} {f' : Matrix m n₁ ℝ} {g' : Matrix m n₂ ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ Matrix.fromCols (f s) (g s)) (Matrix.fromCols f' g') t := by
  cases nonempty_fintype m; cases nonempty_fintype n₁; cases nonempty_fintype n₂; classical
  have h1 := hasDerivAt_matrix_mul hf
    (hasDerivAt_const t (Matrix.fromCols (1 : Matrix n₁ n₁ ℝ) (0 : Matrix n₁ n₂ ℝ)))
  have h2 := hasDerivAt_matrix_mul hg
    (hasDerivAt_const t (Matrix.fromCols (0 : Matrix n₂ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ)))
  refine (h1.fun_add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    |>.congr_deriv ?_
  · ext i (j | j) <;> simp [Matrix.mul_fromCols]
  · ext i (j | j) <;> simp [Matrix.mul_fromCols]

private lemma hasDerivAt_matrix_diagonal {n : Type*} [Finite n] [DecidableEq n]
    {f : n → ℝ → ℝ} {f' : n → ℝ} {t : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ Matrix.diagonal fun i ↦ f i s) (Matrix.diagonal f') t := by
  cases nonempty_fintype n
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hf i).smul_const (Matrix.single i i (1 : ℝ))
  have hdiag (g : n → ℝ) : ∑ i : n, g i • Matrix.single i i (1 : ℝ) = Matrix.diagonal g := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_boole, Matrix.single_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
    by_cases hij : i = j; · subst hij; simp
    · simp [hij]
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hdiag _).symm)
    |>.congr_deriv (hdiag _)

end MatrixDerivHelpers

section StiefelExponential

variable {d N : Type*}

/-- Orthogonality of the exponential of a real skew-symmetric matrix: if $A^\top = -A$, then
$\exp(t A)^\top \exp(t A) = I_N$. -/
theorem transpose_exp_smul_mul_exp_smul_of_skew [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : Aᵀ = -A) (t : ℝ) :
    (NormedSpace.exp (t • A))ᵀ * NormedSpace.exp (t • A) = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hA, smul_neg,
    ← Matrix.exp_add_of_commute (-(t • A)) (t • A) (Commute.refl (t • A)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

/-- Right orthogonality of the exponential of a real skew-symmetric matrix: if $A^\top = -A$,
then $\exp(t A) \exp(t A)^\top = I_N$. -/
theorem exp_smul_mul_transpose_exp_smul_of_skew [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : Aᵀ = -A) (t : ℝ) :
    NormedSpace.exp (t • A) * (NormedSpace.exp (t • A))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hA, smul_neg,
    ← Matrix.exp_add_of_commute (t • A) (-(t • A)) (Commute.refl (t • A)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

/-- Right multiplication by $\exp(t A)$ for skew-symmetric $A$ preserves `IsWeightedStiefel`. -/
theorem isWeightedStiefel_mul_exp_of_skew [Fintype d] [Fintype N] [DecidableEq N]
    {S : Matrix d d ℝ} {C : Matrix d N ℝ} {A : Matrix N N ℝ}
    (hC : IsWeightedStiefel S C) (hA : Aᵀ = -A) (t : ℝ) :
    IsWeightedStiefel S (C * NormedSpace.exp (t • A)) :=
  isWeightedStiefel_mul_orthogonal hC (transpose_exp_smul_mul_exp_smul_of_skew hA t)

/-- Right multiplication by $\exp(t A)$ for skew-symmetric $A$ stays in the same
`WeightedGrassmannRel` equivalence class. -/
theorem weightedGrassmannRel_mul_exp_of_skew [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) {A : Matrix N N ℝ} (hA : Aᵀ = -A) (t : ℝ) :
    WeightedGrassmannRel C (C * NormedSpace.exp (t • A)) :=
  ⟨NormedSpace.exp (t • A), transpose_exp_smul_mul_exp_smul_of_skew hA t,
    exp_smul_mul_transpose_exp_smul_of_skew hA t, rfl⟩

/-- The $2N \times 2N$ block generator matrix
$B(C, \mu) = \begin{bmatrix} C^\top S \mu & -\mu^\top S \mu \\ I_N & C^\top S \mu \end{bmatrix}$
for the generalized Stiefel geodesic exponential. -/
def stiefelExpBlock [Fintype d] [DecidableEq N]
    (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) : Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  Matrix.fromBlocks (Cᵀ * S * μ) (-(μᵀ * S * μ)) 1 (Cᵀ * S * μ)

theorem stiefelExpBlock_def [Fintype d] [DecidableEq N]
    (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) :
    stiefelExpBlock S C μ = Matrix.fromBlocks (Cᵀ * S * μ) (-(μᵀ * S * μ)) 1 (Cᵀ * S * μ) := rfl

/-- The generalized Stiefel geodesic curve
$\gamma_C^{\mathrm{St}}(\mu, t) = \begin{bmatrix} C & \mu \end{bmatrix} \exp(t B(C, \mu))
\begin{bmatrix} I_N \\ 0 \end{bmatrix} \exp(-t C^\top S \mu)$. -/
noncomputable def stiefelExpCurve [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) (t : ℝ) : Matrix d N ℝ :=
  Matrix.fromCols C μ * NormedSpace.exp (t • stiefelExpBlock S C μ) *
    Matrix.fromRows (1 : Matrix N N ℝ) 0 * NormedSpace.exp (-(t • (Cᵀ * S * μ)))

theorem stiefelExpCurve_def [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) (t : ℝ) :
    stiefelExpCurve S C μ t =
      Matrix.fromCols C μ * NormedSpace.exp (t • stiefelExpBlock S C μ) *
        Matrix.fromRows (1 : Matrix N N ℝ) 0 * NormedSpace.exp (-(t • (Cᵀ * S * μ))) := rfl

/-- The generalized Stiefel Riemannian exponential map
$\exp_C^{\mathrm{St}}(\mu) = \gamma_C^{\mathrm{St}}(\mu, 1)$. -/
noncomputable def weightedStiefelExp [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) : Matrix d N ℝ :=
  stiefelExpCurve S C μ 1

theorem weightedStiefelExp_def [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) :
    weightedStiefelExp S C μ = stiefelExpCurve S C μ 1 := rfl

/-- At $t = 0$, the Stiefel geodesic curve starts at the basepoint $C$. -/
@[simp] theorem stiefelExpCurve_zero [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) : stiefelExpCurve S C μ 0 = C := by
  rw [stiefelExpCurve_def, zero_smul, zero_smul, neg_zero, NormedSpace.exp_zero,
    NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one, Matrix.fromCols_mul_fromRows,
    Matrix.mul_one, Matrix.mul_zero, add_zero]

/-- For zero initial velocity $\mu = 0$, the Stiefel geodesic curve stays identically at $C$. -/
theorem stiefelExpCurve_zero_tangent [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (C : Matrix d N ℝ) (t : ℝ) : stiefelExpCurve S C 0 t = C := by
  open scoped Matrix.Norms.Frobenius in
  have hconst : ∀ s : ℝ, HasDerivAt (stiefelExpCurve S C 0) 0 s := fun s ↦ by
    have hmul0 : Matrix.fromCols C (0 : Matrix d N ℝ) * stiefelExpBlock S C 0 = 0 := by
      rw [stiefelExpBlock_def]; simp [Matrix.fromCols_mul_fromBlocks]
    have h1 := hasDerivAt_matrix_mul (hasDerivAt_const s (Matrix.fromCols C (0 : Matrix d N ℝ)))
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (stiefelExpBlock S C 0) s)
    have h2 := hasDerivAt_matrix_mul h1 (hasDerivAt_const s (Matrix.fromRows (1 : Matrix N N ℝ) 0))
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp only
      rw [stiefelExpCurve_def, Matrix.mul_zero, smul_zero, neg_zero, NormedSpace.exp_zero,
        Matrix.mul_one]; rfl
    · rw [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero,
        ← Matrix.mul_assoc (Matrix.fromCols C 0), hmul0, Matrix.zero_mul, Matrix.zero_mul]
  open scoped Matrix.Norms.Frobenius in
  rw [is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
    (fun s ↦ (hconst s).deriv) t 0, stiefelExpCurve_zero]

/-- At $\mu = 0$, the Stiefel exponential returns $C$: $\exp_C^{\mathrm{St}}(0) = C$. -/
@[simp] theorem weightedStiefelExp_zero [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (C : Matrix d N ℝ) : weightedStiefelExp S C 0 = C :=
  stiefelExpCurve_zero_tangent S C 1

open scoped Matrix.Norms.Frobenius in
/-- Initial velocity of the Stiefel geodesic:
$\left.\frac{d}{dt}\right|_{t=0} \gamma_C^{\mathrm{St}}(\mu, t) = \mu$. -/
theorem hasDerivAt_stiefelExpCurve_zero [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) : HasDerivAt (stiefelExpCurve S C μ) μ 0 := by
  have hB : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • stiefelExpBlock S C μ))
      (stiefelExpBlock S C μ) 0 :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (stiefelExpBlock S C μ) (0 : ℝ)).congr_deriv <| by
      rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  have hA : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-(u • (Cᵀ * S * μ)))) (-(Cᵀ * S * μ)) 0 :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Cᵀ * S * μ)) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ congrArg NormedSpace.exp (smul_neg u _).symm)
      |>.congr_deriv <| by rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  have h1 := hasDerivAt_matrix_mul (hasDerivAt_const 0 (Matrix.fromCols C μ)) hB
  have h2 := hasDerivAt_matrix_mul h1 (hasDerivAt_const 0 (Matrix.fromRows (1 : Matrix N N ℝ) 0))
  refine (hasDerivAt_matrix_mul h2 hA).congr_deriv ?_
  rw [zero_smul, zero_smul, neg_zero, NormedSpace.exp_zero, NormedSpace.exp_zero, Matrix.zero_mul,
    zero_add, Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.mul_one, stiefelExpBlock_def,
    Matrix.mul_assoc (Matrix.fromCols C μ), Matrix.fromBlocks_mul_fromRows,
    Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_one,
    Matrix.mul_zero, add_zero, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero,
    add_zero, Matrix.mul_one, Matrix.mul_neg]; abel

/-- **Global $\mathrm{St}_S(d, N)$ feasibility of the Stiefel geodesic**: for symmetric $S$,
$C \in \mathrm{St}_S(d, N)$, and $\mu \in T_C \mathrm{St}_S(d, N)$,
$\gamma_C^{\mathrm{St}}(\mu, t) \in \mathrm{St}_S(d, N)$ for all $t \in \mathbb{R}$. -/
theorem isWeightedStiefel_stiefelExpCurve [Fintype d] [Fintype N] [DecidableEq N]
    {S : Matrix d d ℝ} (hS : S.IsSymm) {C μ : Matrix d N ℝ}
    (hC : IsWeightedStiefel S C) (hμ : IsInWeightedStiefelTangent S C μ) (t : ℝ) :
    IsWeightedStiefel S (stiefelExpCurve S C μ t) := by
  have hC' : Cᵀ * S * C = 1 := by rwa [isWeightedStiefel_iff] at hC
  let A : Matrix N N ℝ := Cᵀ * S * μ; let G : Matrix N N ℝ := μᵀ * S * μ
  let B : Matrix (N ⊕ N) (N ⊕ N) ℝ := stiefelExpBlock S C μ
  let K : Matrix (N ⊕ N) (N ⊕ N) ℝ := Matrix.fromBlocks (1 : Matrix N N ℝ) A (-A) G
  have hAskew : Aᵀ = -A := (isInWeightedStiefelTangent_iff_transpose_eq_neg hS).mp hμ
  have hGsymm : Gᵀ = G := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]
  have hGram : (Matrix.fromCols C μ)ᵀ * S * Matrix.fromCols C μ = K := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    have htr : (Cᵀ * S * μ)ᵀ = μᵀ * S * C := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]
    simp only [K, A, G, hC', htr.symm.trans hAskew]
  have hskewK : Bᵀ * K + K * B = 0 := by
    have hBt : Bᵀ = Matrix.fromBlocks (-A) 1 (-G) (-A) := by
      change (Matrix.fromBlocks A (-G) 1 A)ᵀ = _
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg, hAskew, hGsymm]
    change Bᵀ * K + K * Matrix.fromBlocks A (-G) 1 A = 0
    rw [hBt]; simp only [K, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    ext (i | i) (j | j) <;> simp
  have hinv : ∀ s : ℝ, (NormedSpace.exp (s • B))ᵀ * K * NormedSpace.exp (s • B) = K := fun s ↦ by
    open scoped Matrix.Norms.Frobenius in
    have hderiv : ∀ u : ℝ, HasDerivAt
        (fun r ↦ (NormedSpace.exp (r • B))ᵀ * K * NormedSpace.exp (r • B)) 0 u := fun u ↦ by
      have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B u
      have h1 := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hE) (hasDerivAt_const u K)
      refine (hasDerivAt_matrix_mul h1 hE).congr_deriv ?_
      rw [Matrix.mul_zero, add_zero, Matrix.transpose_mul]
      calc (NormedSpace.exp (u • B))ᵀ * Bᵀ * K * NormedSpace.exp (u • B) +
            (NormedSpace.exp (u • B))ᵀ * K * (B * NormedSpace.exp (u • B))
          = (NormedSpace.exp (u • B))ᵀ * (Bᵀ * K + K * B) * NormedSpace.exp (u • B) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hskewK, Matrix.mul_zero, Matrix.zero_mul]
    open scoped Matrix.Norms.Frobenius in
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one] using is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
        (fun u ↦ (hderiv u).deriv) s 0
  rw [isWeightedStiefel_iff, stiefelExpCurve_def]
  have hQ : (NormedSpace.exp (-(t • A)))ᵀ * NormedSpace.exp (-(t • A)) = 1 := by
    rw [← smul_neg]
    exact transpose_exp_smul_mul_exp_smul_of_skew (by rw [Matrix.transpose_neg, hAskew]) t
  let M := Matrix.fromCols C μ * NormedSpace.exp (t • B) * Matrix.fromRows (1 : Matrix N N ℝ) 0
  have hMS : Mᵀ * S * M = 1 := by
    have hassoc : Mᵀ * S * M = (Matrix.fromRows (1 : Matrix N N ℝ) 0)ᵀ *
        ((NormedSpace.exp (t • B))ᵀ * ((Matrix.fromCols C μ)ᵀ * S * Matrix.fromCols C μ) *
          NormedSpace.exp (t • B)) * Matrix.fromRows (1 : Matrix N N ℝ) 0 := by
      simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc, hGram, hinv t, Matrix.transpose_fromRows, Matrix.transpose_one,
      Matrix.transpose_zero]
    simp only [K, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
      Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_zero]
  change (M * NormedSpace.exp (-(t • A)))ᵀ * S * (M * NormedSpace.exp (-(t • A))) = 1
  calc (M * NormedSpace.exp (-(t • A)))ᵀ * S * (M * NormedSpace.exp (-(t • A)))
      = (NormedSpace.exp (-(t • A)))ᵀ * (Mᵀ * S * M) * NormedSpace.exp (-(t • A)) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hMS, Matrix.mul_one, hQ]

/-- **Feasibility of `weightedStiefelExp`**: $\exp_C^{\mathrm{St}}(\mu) \in \mathrm{St}_S(d, N)$
for symmetric $S$, $C \in \mathrm{St}_S(d, N)$, and $\mu \in T_C \mathrm{St}_S(d, N)$. -/
theorem isWeightedStiefel_weightedStiefelExp [Fintype d] [Fintype N] [DecidableEq N]
    {S : Matrix d d ℝ} (hS : S.IsSymm) {C μ : Matrix d N ℝ}
    (hC : IsWeightedStiefel S C) (hμ : IsInWeightedStiefelTangent S C μ) :
    IsWeightedStiefel S (weightedStiefelExp S C μ) :=
  isWeightedStiefel_stiefelExpCurve hS hC hμ 1

/-- Horizontal simplification of `stiefelExpCurve`: when $\eta \in T_C \mathrm{Gr}_S(N, d)$
($C^\top S \eta = 0$), the outer rotation $\exp(-t C^\top S \eta)$ drops out. -/
theorem stiefelExpCurve_of_isInWeightedGrassmannTangent [Fintype d] [Fintype N] [DecidableEq N]
    {S : Matrix d d ℝ} {C η : Matrix d N ℝ} (hη : IsInWeightedGrassmannTangent S C η) (t : ℝ) :
    stiefelExpCurve S C η t =
      Matrix.fromCols C η *
        NormedSpace.exp (t • Matrix.fromBlocks (0 : Matrix N N ℝ) (-(ηᵀ * S * η)) 1 0) *
        Matrix.fromRows (1 : Matrix N N ℝ) 0 := by
  rw [isInWeightedGrassmannTangent_iff] at hη
  rw [stiefelExpCurve_def, stiefelExpBlock_def, hη, smul_zero, neg_zero, NormedSpace.exp_zero,
    Matrix.mul_one]

/-- Polar decomposition retraction $R_C(\Delta) = (C + \Delta) Q$ on $\mathrm{St}_S(d, N)$. -/
def stiefelPolarRetraction [Fintype N] (C Δ : Matrix d N ℝ) (Q : Matrix N N ℝ) : Matrix d N ℝ :=
  (C + Δ) * Q

@[simp, grind =] theorem stiefelPolarRetraction_apply [Fintype N]
    (C Δ : Matrix d N ℝ) (Q : Matrix N N ℝ) : stiefelPolarRetraction C Δ Q = (C + Δ) * Q := rfl

/-- At $\Delta = 0$ with $Q = I_N$, the polar retraction returns $C$. -/
theorem stiefelPolarRetraction_zero [Fintype N] [DecidableEq N] (C : Matrix d N ℝ) :
    stiefelPolarRetraction C 0 1 = C := by simp [stiefelPolarRetraction]

/-- **Feasibility of `stiefelPolarRetraction`**: for $C \in \mathrm{St}_S(d, N)$,
$\Delta \in T_C \mathrm{St}_S(d, N)$, and $Q^\top (I_N + \Delta^\top S \Delta) Q = I_N$,
$R_C(\Delta) = (C + \Delta) Q \in \mathrm{St}_S(d, N)$. -/
theorem isWeightedStiefel_stiefelPolarRetraction [Fintype d] [Fintype N] [DecidableEq N]
    {S : Matrix d d ℝ} {C Δ : Matrix d N ℝ} {Q : Matrix N N ℝ}
    (hC : IsWeightedStiefel S C) (hΔ : IsInWeightedStiefelTangent S C Δ)
    (hQ : Qᵀ * (1 + Δᵀ * S * Δ) * Q = 1) :
    IsWeightedStiefel S (stiefelPolarRetraction C Δ Q) := by
  rw [isWeightedStiefel_iff] at hC ⊢; rw [isInWeightedStiefelTangent_iff] at hΔ
  rw [stiefelPolarRetraction_apply]
  have hgram : (C + Δ)ᵀ * S * (C + Δ) = 1 + Δᵀ * S * Δ := by
    calc (C + Δ)ᵀ * S * (C + Δ) = Cᵀ * S * C + (Cᵀ * S * Δ + Δᵀ * S * C) + Δᵀ * S * Δ := by
          simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      _ = 1 + Δᵀ * S * Δ := by rw [hC, hΔ, add_zero]
  calc ((C + Δ) * Q)ᵀ * S * ((C + Δ) * Q)
      = Qᵀ * ((C + Δ)ᵀ * S * (C + Δ)) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hgram, hQ]

end StiefelExponential

/-! ### 3. Grassmannian thin-SVD geodesic exponential and quotient compatibility -/

section GrassmannExponential

variable {d N : Type*}

/-- The generalized Grassmannian thin-SVD geodesic curve
$\gamma_C^{\mathrm{Gr}}(t) = (C V^\top \cos(t D) + O U \sin(t D)) V$ for
$D = \mathrm{diag}(\sigma)$. -/
noncomputable def weightedGrassmannExpCurve [Fintype d] [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (O : Matrix d d ℝ) (U : Matrix d N ℝ) (V : Matrix N N ℝ)
    (σ : N → ℝ) (t : ℝ) : Matrix d N ℝ :=
  (C * Vᵀ * Matrix.diagonal (fun i ↦ Real.cos (t * σ i)) +
    O * U * Matrix.diagonal (fun i ↦ Real.sin (t * σ i))) * V

theorem weightedGrassmannExpCurve_def [Fintype d] [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (O : Matrix d d ℝ) (U : Matrix d N ℝ) (V : Matrix N N ℝ)
    (σ : N → ℝ) (t : ℝ) :
    weightedGrassmannExpCurve C O U V σ t =
      (C * Vᵀ * Matrix.diagonal (fun i ↦ Real.cos (t * σ i)) +
        O * U * Matrix.diagonal (fun i ↦ Real.sin (t * σ i))) * V := rfl

/-- The generalized Grassmannian thin-SVD Riemannian exponential map at $t = 1$. -/
noncomputable def weightedGrassmannExp [Fintype d] [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (O : Matrix d d ℝ) (U : Matrix d N ℝ) (V : Matrix N N ℝ)
    (σ : N → ℝ) : Matrix d N ℝ :=
  weightedGrassmannExpCurve C O U V σ 1

theorem weightedGrassmannExp_def [Fintype d] [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (O : Matrix d d ℝ) (U : Matrix d N ℝ) (V : Matrix N N ℝ)
    (σ : N → ℝ) : weightedGrassmannExp C O U V σ = weightedGrassmannExpCurve C O U V σ 1 := rfl

/-- At $t = 0$, `weightedGrassmannExpCurve` recovers $C$ when $V^\top V = I_N$. -/
theorem weightedGrassmannExpCurve_zero [Fintype d] [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (O : Matrix d d ℝ) (U : Matrix d N ℝ) {V : Matrix N N ℝ}
    (hV : Vᵀ * V = 1) (σ : N → ℝ) : weightedGrassmannExpCurve C O U V σ 0 = C := by
  simp [weightedGrassmannExpCurve_def, Matrix.mul_assoc, hV]

/-- At $\sigma = 0$, `weightedGrassmannExp` recovers $C$ when $V^\top V = I_N$. -/
theorem weightedGrassmannExp_zero [Fintype d] [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (O : Matrix d d ℝ) (U : Matrix d N ℝ) {V : Matrix N N ℝ}
    (hV : Vᵀ * V = 1) : weightedGrassmannExp C O U V 0 = C := by
  simp [weightedGrassmannExp_def, weightedGrassmannExpCurve_def, Matrix.mul_assoc, hV]

open scoped Matrix.Norms.Frobenius in
private lemma hasDerivAt_weightedGrassmannExpCurve [Fintype d] [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (O : Matrix d d ℝ) (U : Matrix d N ℝ) (V : Matrix N N ℝ)
    (σ : N → ℝ) (t : ℝ) :
    HasDerivAt (weightedGrassmannExpCurve C O U V σ)
      ((-(C * Vᵀ * Matrix.diagonal (fun i ↦ σ i * Real.sin (t * σ i))) +
        O * U * Matrix.diagonal (fun i ↦ σ i * Real.cos (t * σ i))) * V) t := by
  have hcos : HasDerivAt (fun u ↦ Matrix.diagonal fun i ↦ Real.cos (u * σ i))
      (Matrix.diagonal fun i ↦ -(σ i * Real.sin (t * σ i))) t :=
    hasDerivAt_matrix_diagonal fun i ↦
      (((hasDerivAt_id' t).mul_const (σ i)).cos).congr_deriv (by ring)
  have hsin : HasDerivAt (fun u ↦ Matrix.diagonal fun i ↦ Real.sin (u * σ i))
      (Matrix.diagonal fun i ↦ σ i * Real.cos (t * σ i)) t :=
    hasDerivAt_matrix_diagonal fun i ↦
      (((hasDerivAt_id' t).mul_const (σ i)).sin).congr_deriv (by ring)
  have h1 := hasDerivAt_matrix_mul (hasDerivAt_const t (C * Vᵀ)) hcos
  have h2 := hasDerivAt_matrix_mul (hasDerivAt_const t (O * U)) hsin
  refine (hasDerivAt_matrix_mul (h1.fun_add h2) (hasDerivAt_const t V)).congr_deriv ?_
  have hneg := (Matrix.diagonal_neg (fun i ↦ σ i * Real.sin (t * σ i))).symm
  simp only [hneg, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_neg]

open scoped Matrix.Norms.Frobenius in
/-- Initial velocity of `weightedGrassmannExpCurve`:
$\left.\frac{d}{dt}\right|_{t=0} \gamma_C^{\mathrm{Gr}}(t) = O U\,\mathrm{diag}(\sigma)\,V$. -/
theorem hasDerivAt_weightedGrassmannExpCurve_zero [Fintype d] [Fintype N] [DecidableEq N]
    (C : Matrix d N ℝ) (O : Matrix d d ℝ) (U : Matrix d N ℝ) (V : Matrix N N ℝ) (σ : N → ℝ) :
    HasDerivAt (weightedGrassmannExpCurve C O U V σ) (O * U * Matrix.diagonal σ * V) 0 :=
  (hasDerivAt_weightedGrassmannExpCurve C O U V σ 0).congr_deriv (by simp)

/-- The thin-SVD velocity $O U\,\mathrm{diag}(\sigma)\,V$ lies in $T_C \mathrm{Gr}_S(N, d)$
whenever $C^\top S (O U) = 0$. -/
theorem isInWeightedGrassmannTangent_svd_velocity [Fintype d] [Fintype N] [DecidableEq N]
    {S : Matrix d d ℝ} {C : Matrix d N ℝ} {O : Matrix d d ℝ} {U : Matrix d N ℝ}
    (horth : Cᵀ * S * (O * U) = 0) (V : Matrix N N ℝ) (σ : N → ℝ) :
    IsInWeightedGrassmannTangent S C (O * U * Matrix.diagonal σ * V) := by
  rw [isInWeightedGrassmannTangent_iff]
  calc Cᵀ * S * (O * U * Matrix.diagonal σ * V)
      = (Cᵀ * S * (O * U)) * Matrix.diagonal σ * V := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [horth, Matrix.zero_mul, Matrix.zero_mul]

/-- **Global $\mathrm{St}_S(d, N)$ feasibility of `weightedGrassmannExpCurve`**: requires only
$\eta = O U\,\mathrm{diag}(\sigma)\,V \in T_C \mathrm{Gr}_S(N, d)$ (valid for all $N \le d$,
including $d / 2 < N \le d$ and rank-deficient $\eta$). -/
theorem isWeightedStiefel_weightedGrassmannExpCurve [Fintype d] [DecidableEq d] [Fintype N]
    [DecidableEq N] {S : Matrix d d ℝ} (hS : S.IsSymm) {C : Matrix d N ℝ} {O : Matrix d d ℝ}
    {U : Matrix d N ℝ} {V : Matrix N N ℝ} (hC : IsWeightedStiefel S C) (hO : Oᵀ * S * O = 1)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hVV : V * Vᵀ = 1) {σ : N → ℝ}
    (hη : IsInWeightedGrassmannTangent S C (O * U * Matrix.diagonal σ * V)) (t : ℝ) :
    IsWeightedStiefel S (weightedGrassmannExpCurve C O U V σ t) := by
  rw [isWeightedStiefel_iff] at hC ⊢
  let Dc : Matrix N N ℝ := Matrix.diagonal fun i ↦ Real.cos (t * σ i)
  let Ds : Matrix N N ℝ := Matrix.diagonal fun i ↦ Real.sin (t * σ i)
  have hMσ : Cᵀ * S * (O * U) * Matrix.diagonal σ = 0 := by
    have h0 : Cᵀ * S * (O * U * Matrix.diagonal σ * V) = 0 :=
      (isInWeightedGrassmannTangent_iff _ _ _).mp hη
    calc Cᵀ * S * (O * U) * Matrix.diagonal σ
        = (Cᵀ * S * (O * U * Matrix.diagonal σ * V)) * Vᵀ := by
          simp only [Matrix.mul_assoc, hVV, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have hMDs : Cᵀ * S * (O * U) * Ds = 0 := by
    ext i j
    have hij : (Cᵀ * S * (O * U)) i j * σ j = 0 := by
      simpa [Matrix.mul_diagonal] using congrFun (congrFun hMσ i) j
    rcases mul_eq_zero.mp hij with hzero | hσ
    · simp [Ds, Matrix.mul_diagonal, hzero]
    · simp [Ds, Matrix.mul_diagonal, hσ]
  have hOU : (O * U)ᵀ * S * (O * U) = 1 := by
    calc (O * U)ᵀ * S * (O * U) = Uᵀ * (Oᵀ * S * O) * U := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hO, Matrix.mul_one, hU]
  have hpyth : Dc * Dc + Ds * Ds = 1 := by
    change Matrix.diagonal _ * Matrix.diagonal _ + Matrix.diagonal _ * Matrix.diagonal _ = 1
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simpa [Matrix.diagonal_apply_eq, sq] using Real.cos_sq_add_sin_sq (t * σ i)
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have h1 : (C * Vᵀ * Dc)ᵀ * S * (C * Vᵀ * Dc) = Dc * Dc := by
    calc (C * Vᵀ * Dc)ᵀ * S * (C * Vᵀ * Dc) = Dc * V * (Cᵀ * S * C) * Vᵀ * Dc := by
          simp only [Dc, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Dc * (V * Vᵀ) * Dc := by rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Dc * Dc := by rw [hVV, Matrix.mul_one]
  have h2 : (C * Vᵀ * Dc)ᵀ * S * (O * U * Ds) = 0 := by
    calc (C * Vᵀ * Dc)ᵀ * S * (O * U * Ds) = Dc * V * (Cᵀ * S * (O * U) * Ds) := by
          simp only [Dc, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [hMDs, Matrix.mul_zero]
  have h3 : (O * U * Ds)ᵀ * S * (C * Vᵀ * Dc) = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero, hS.eq,
      Matrix.mul_assoc] using congrArg Matrix.transpose h2
  have h4 : (O * U * Ds)ᵀ * S * (O * U * Ds) = Ds * Ds := by
    calc (O * U * Ds)ᵀ * S * (O * U * Ds) = Ds * ((O * U)ᵀ * S * (O * U)) * Ds := by
          simp only [Ds, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Ds * Ds := by rw [hOU, Matrix.mul_one]
  have hinner : (C * Vᵀ * Dc + O * U * Ds)ᵀ * S * (C * Vᵀ * Dc + O * U * Ds) = 1 := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      h1, h2, h3, h4, add_zero, zero_add, hpyth]
  rw [weightedGrassmannExpCurve_def]
  change ((C * Vᵀ * Dc + O * U * Ds) * V)ᵀ * S * ((C * Vᵀ * Dc + O * U * Ds) * V) = 1
  calc ((C * Vᵀ * Dc + O * U * Ds) * V)ᵀ * S * ((C * Vᵀ * Dc + O * U * Ds) * V)
      = Vᵀ * ((C * Vᵀ * Dc + O * U * Ds)ᵀ * S * (C * Vᵀ * Dc + O * U * Ds)) * V := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hinner, Matrix.mul_one, hV]

/-- **Feasibility of `weightedGrassmannExp`**:
$\exp_C^{\mathrm{Gr}}(\eta) \in \mathrm{St}_S(d, N)$. -/
theorem isWeightedStiefel_weightedGrassmannExp [Fintype d] [DecidableEq d] [Fintype N]
    [DecidableEq N] {S : Matrix d d ℝ} (hS : S.IsSymm) {C : Matrix d N ℝ} {O : Matrix d d ℝ}
    {U : Matrix d N ℝ} {V : Matrix N N ℝ} (hC : IsWeightedStiefel S C) (hO : Oᵀ * S * O = 1)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hVV : V * Vᵀ = 1) {σ : N → ℝ}
    (hη : IsInWeightedGrassmannTangent S C (O * U * Matrix.diagonal σ * V)) :
    IsWeightedStiefel S (weightedGrassmannExp C O U V σ) :=
  isWeightedStiefel_weightedGrassmannExpCurve hS hC hO hU hV hVV hη 1

/-- **Horizontal geodesic agreement**: for a horizontal tangent vector
$\eta = O U\,\mathrm{diag}(\sigma)\,V \in T_C \mathrm{Gr}_S(N, d)$, the Stiefel geodesic curve
$\gamma_C^{\mathrm{St}}(\eta, t)$ coincides identically with `weightedGrassmannExpCurve` for all
$t \in \mathbb{R}$ (with no division by $\sigma_i$). -/
theorem stiefelExpCurve_eq_weightedGrassmannExpCurve [Fintype d] [DecidableEq d] [Fintype N]
    [DecidableEq N] {S : Matrix d d ℝ} {C : Matrix d N ℝ} {O : Matrix d d ℝ} {U : Matrix d N ℝ}
    {V : Matrix N N ℝ} (hO : Oᵀ * S * O = 1) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hVV : V * Vᵀ = 1) {σ : N → ℝ}
    (hη : IsInWeightedGrassmannTangent S C (O * U * Matrix.diagonal σ * V)) (t : ℝ) :
    stiefelExpCurve S C (O * U * Matrix.diagonal σ * V) t =
      weightedGrassmannExpCurve C O U V σ t := by
  let η : Matrix d N ℝ := O * U * Matrix.diagonal σ * V
  let G : Matrix N N ℝ := Vᵀ * Matrix.diagonal (fun i ↦ σ i * σ i) * V
  let B : Matrix (N ⊕ N) (N ⊕ N) ℝ := Matrix.fromBlocks (0 : Matrix N N ℝ) (-G) 1 0
  have hηG : ηᵀ * S * η = G := by
    calc ηᵀ * S * η = Vᵀ * Matrix.diagonal σ * (Uᵀ * (Oᵀ * S * O) * U) * Matrix.diagonal σ * V := by
          simp only [η, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = G := by rw [hO, Matrix.mul_one, hU, Matrix.mul_one, Matrix.mul_assoc Vᵀ,
            Matrix.diagonal_mul_diagonal]
  let Y₁ : ℝ → Matrix d N ℝ := weightedGrassmannExpCurve C O U V σ
  let Y₂ : ℝ → Matrix d N ℝ := fun s ↦
    (-(C * Vᵀ * Matrix.diagonal (fun i ↦ σ i * Real.sin (s * σ i))) +
      O * U * Matrix.diagonal (fun i ↦ σ i * Real.cos (s * σ i))) * V
  let W : ℝ → Matrix d (N ⊕ N) ℝ := fun s ↦ Matrix.fromCols (Y₁ s) (Y₂ s)
  have hW0 : W 0 = Matrix.fromCols C η := by
    simp only [W, Y₁, weightedGrassmannExpCurve_zero C O U hV σ, Y₂, zero_mul, Real.sin_zero,
      mul_zero, Matrix.diagonal_zero, Matrix.mul_zero, neg_zero, zero_add, Real.cos_zero, mul_one,
      η]
  have hWB : ∀ s : ℝ, W s * B = Matrix.fromCols (Y₂ s) (-(Y₁ s * G)) := fun s ↦ by
    simp only [W, B, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, zero_add, Matrix.mul_one,
      Matrix.mul_neg, add_zero]
  have hY₁G : ∀ s : ℝ, -(Y₁ s * G) =
      (-(C * Vᵀ * Matrix.diagonal (fun i ↦ σ i * σ i * Real.cos (s * σ i))) +
        -(O * U * Matrix.diagonal (fun i ↦ σ i * σ i * Real.sin (s * σ i)))) * V := fun s ↦ by
    have hmc : Matrix.diagonal (fun i ↦ Real.cos (s * σ i)) * Matrix.diagonal (fun i ↦ σ i * σ i) =
        Matrix.diagonal (fun i ↦ σ i * σ i * Real.cos (s * σ i)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    have hms : Matrix.diagonal (fun i ↦ Real.sin (s * σ i)) * Matrix.diagonal (fun i ↦ σ i * σ i) =
        Matrix.diagonal (fun i ↦ σ i * σ i * Real.sin (s * σ i)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    calc -(Y₁ s * G) = -((C * Vᵀ * Matrix.diagonal (fun i ↦ Real.cos (s * σ i)) +
            O * U * Matrix.diagonal (fun i ↦ Real.sin (s * σ i))) * (V * Vᵀ) *
            Matrix.diagonal (fun i ↦ σ i * σ i) * V) := by
          simp only [Y₁, weightedGrassmannExpCurve_def, G, Matrix.mul_assoc]
      _ = _ := by rw [hVV, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc (C * Vᵀ), hmc,
          Matrix.mul_assoc (O * U), hms, ← Matrix.neg_mul, neg_add]
  open scoped Matrix.Norms.Frobenius in
  have hWderiv : ∀ s : ℝ, HasDerivAt W (W s * B) s := fun s ↦ by
    have hdY₂ : HasDerivAt Y₂ (-(Y₁ s * G)) s := by
      have hsin : HasDerivAt (fun u ↦ Matrix.diagonal fun i ↦ σ i * Real.sin (u * σ i))
          (Matrix.diagonal fun i ↦ σ i * σ i * Real.cos (s * σ i)) s :=
        hasDerivAt_matrix_diagonal fun i ↦
          ((((hasDerivAt_id' s).mul_const (σ i)).sin).const_mul (σ i)).congr_deriv (by ring)
      have hcos : HasDerivAt (fun u ↦ Matrix.diagonal fun i ↦ σ i * Real.cos (u * σ i))
          (Matrix.diagonal fun i ↦ -(σ i * σ i * Real.sin (s * σ i))) s :=
        hasDerivAt_matrix_diagonal fun i ↦
          ((((hasDerivAt_id' s).mul_const (σ i)).cos).const_mul (σ i)).congr_deriv (by ring)
      have h1 := (hasDerivAt_matrix_mul (hasDerivAt_const s (C * Vᵀ)) hsin).fun_neg
      have h2 := hasDerivAt_matrix_mul (hasDerivAt_const s (O * U)) hcos
      rw [hY₁G s]
      refine (hasDerivAt_matrix_mul (h1.fun_add h2) (hasDerivAt_const s V)).congr_deriv ?_
      have hneg := (Matrix.diagonal_neg (fun i ↦ σ i * σ i * Real.sin (s * σ i))).symm
      simp only [hneg, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_neg]
    rw [hWB s]
    exact hasDerivAt_matrix_fromCols (hasDerivAt_weightedGrassmannExpCurve C O U V σ s) hdY₂
  open scoped Matrix.Norms.Frobenius in
  have hZ : W t * NormedSpace.exp (t • (-B)) = Matrix.fromCols C η := by
    have hZderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ W u * NormedSpace.exp (u • (-B))) 0 s := fun s ↦
      (hasDerivAt_matrix_mul (hWderiv s)
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-B) s)).congr_deriv (by
          rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel])
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, hW0] using
      is_const_of_deriv_eq_zero (fun s ↦ (hZderiv s).differentiableAt)
        (fun s ↦ (hZderiv s).deriv) t 0
  have hWt : W t = Matrix.fromCols C η * NormedSpace.exp (t • B) := by
    have hcancel : NormedSpace.exp (t • (-B)) * NormedSpace.exp (t • B) = 1 := by
      rw [smul_neg, ← Matrix.exp_add_of_commute (-(t • B)) (t • B) (Commute.refl _).neg_left,
        neg_add_cancel, NormedSpace.exp_zero]
    calc W t = W t * (NormedSpace.exp (t • (-B)) * NormedSpace.exp (t • B)) := by
          rw [hcancel, Matrix.mul_one]
      _ = Matrix.fromCols C η * NormedSpace.exp (t • B) := by rw [← Matrix.mul_assoc, hZ]
  change stiefelExpCurve S C η t = Y₁ t
  rw [stiefelExpCurve_of_isInWeightedGrassmannTangent hη, hηG]
  change Matrix.fromCols C η * NormedSpace.exp (t • B) * Matrix.fromRows (1 : Matrix N N ℝ) 0 = Y₁ t
  rw [← hWt]; simp only [W, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]

/-- Time-$1$ horizontal agreement:
$\exp_C^{\mathrm{St}}(O U\,\mathrm{diag}(\sigma)\,V) =
\exp_C^{\mathrm{Gr}}(O U\,\mathrm{diag}(\sigma)\,V)$. -/
theorem weightedStiefelExp_eq_weightedGrassmannExp [Fintype d] [DecidableEq d] [Fintype N]
    [DecidableEq N] {S : Matrix d d ℝ} {C : Matrix d N ℝ} {O : Matrix d d ℝ} {U : Matrix d N ℝ}
    {V : Matrix N N ℝ} (hO : Oᵀ * S * O = 1) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hVV : V * Vᵀ = 1) {σ : N → ℝ}
    (hη : IsInWeightedGrassmannTangent S C (O * U * Matrix.diagonal σ * V)) :
    weightedStiefelExp S C (O * U * Matrix.diagonal σ * V) =
      weightedGrassmannExp C O U V σ :=
  stiefelExpCurve_eq_weightedGrassmannExpCurve hO hU hV hVV hη 1

/-- Right $\mathrm{O}(N)$-invariance of a real-valued function on $\mathbb{R}^{d \times N}$. -/
def IsRightOrthogonalInvariant [Fintype N] [DecidableEq N] (f : Matrix d N ℝ → ℝ) : Prop :=
  ∀ (C : Matrix d N ℝ) (Q : Matrix N N ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → f (C * Q) = f C

@[simp, grind =] theorem isRightOrthogonalInvariant_iff [Fintype N] [DecidableEq N]
    (f : Matrix d N ℝ → ℝ) :
    IsRightOrthogonalInvariant f ↔
      ∀ (C : Matrix d N ℝ) (Q : Matrix N N ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → f (C * Q) = f C :=
  Iff.rfl

/-- A right $\mathrm{O}(N)$-invariant function takes equal values on `WeightedGrassmannRel`-related
matrices. -/
theorem IsRightOrthogonalInvariant.eq_of_weightedGrassmannRel [Fintype N] [DecidableEq N]
    {f : Matrix d N ℝ → ℝ} (hf : IsRightOrthogonalInvariant f) {C C' : Matrix d N ℝ}
    (hrel : WeightedGrassmannRel C C') : f C = f C' := by
  rcases hrel with ⟨Q, hQ1, hQ2, rfl⟩; exact (hf C Q hQ1 hQ2).symm

/-- Descent of a right $\mathrm{O}(N)$-invariant function to $\mathrm{Gr}_S(N, d)$. -/
def descendToWeightedGrassmannian [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (f : Matrix d N ℝ → ℝ) (hf : IsRightOrthogonalInvariant f) :
    WeightedGrassmannian N S → ℝ :=
  Quotient.lift (fun C : {C : Matrix d N ℝ // IsWeightedStiefel S C} ↦ f C.val)
    (fun _ _ hrel ↦ hf.eq_of_weightedGrassmannRel hrel)

@[simp, grind =] theorem descendToWeightedGrassmannian_mk [Fintype d] [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) (f : Matrix d N ℝ → ℝ) (hf : IsRightOrthogonalInvariant f)
    (C : {C : Matrix d N ℝ // IsWeightedStiefel S C}) :
    descendToWeightedGrassmannian S f hf (Quotient.mk (weightedGrassmannSetoid S) C) =
        f C.val := rfl

/-- **Quotient compatibility of the Stiefel and Grassmannian exponentials**: for
$\eta = O U\,\mathrm{diag}(\sigma)\,V \in T_C \mathrm{Gr}_S(N, d)$,
$[\exp_C^{\mathrm{St}}(\eta)] = [\exp_C^{\mathrm{Gr}}(\eta)]$ in `WeightedGrassmannian N S`. -/
theorem weightedGrassmannianMk_weightedStiefelExp_eq_weightedGrassmannExp
    [Fintype d] [DecidableEq d] [Fintype N] [DecidableEq N] {S : Matrix d d ℝ} (hS : S.IsSymm)
    {C : Matrix d N ℝ} {O : Matrix d d ℝ} {U : Matrix d N ℝ} {V : Matrix N N ℝ}
    (hC : IsWeightedStiefel S C) (hO : Oᵀ * S * O = 1) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hVV : V * Vᵀ = 1) {σ : N → ℝ}
    (hη : IsInWeightedGrassmannTangent S C (O * U * Matrix.diagonal σ * V)) :
    (Quotient.mk (weightedGrassmannSetoid S)
        ⟨weightedStiefelExp S C (O * U * Matrix.diagonal σ * V),
          isWeightedStiefel_weightedStiefelExp hS hC (hη.isInWeightedStiefelTangent hS)⟩ :
        WeightedGrassmannian N S) =
      Quotient.mk (weightedGrassmannSetoid S)
        ⟨weightedGrassmannExp C O U V σ,
          isWeightedStiefel_weightedGrassmannExp hS hC hO hU hV hVV hη⟩ :=
  congrArg (Quotient.mk (weightedGrassmannSetoid S))
    (Subtype.ext (weightedStiefelExp_eq_weightedGrassmannExp hO hU hV hVV hη))

end GrassmannExponential

/-! ### 4. Explicit `[Nontrivial]` witnesses on `Fin 3 × Fin 2` ($2 N > d$) -/

section ExpWitnesses

/-- Positive witness exercising `stiefelIntrinsicBasis`, `weightedStiefelExp`, and
`stiefelPolarRetraction` on `Fin 3 × Fin 2` with nontrivial weight $\mathrm{diag}(1, 4, 9)$. -/
theorem witnesses_stiefel_basis_exp_retraction_fin32 :
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i : Fin 3 ↦ ((i.val : ℝ) + 1) ^ 2
    let C : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.val = j.val then ((j.val : ℝ) + 1)⁻¹ else 0
    let Cp : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 2 then (3 : ℝ)⁻¹ else 0
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let H : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then 1 else 0
    (∀ α β, weightedFrobInner S (stiefelIntrinsicBasis C Cp α) (stiefelIntrinsicBasis C Cp β) =
        if α = β then 1 else 0) ∧
      IsWeightedStiefel S (weightedStiefelExp S C (C * J + H)) ∧
      IsWeightedStiefel S (stiefelPolarRetraction C H
        (Matrix.diagonal fun j : Fin 2 ↦ if j = 0 then (Real.sqrt 10)⁻¹ else 1)) := by
  intro S C Cp J H
  have hS : S.IsSymm := Matrix.isSymm_diagonal _
  have hC : IsWeightedStiefel S C := by
    rw [isWeightedStiefel_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [S, C, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hCp : IsWeightedStiefel S Cp := by
    rw [isWeightedStiefel_iff]; ext i j
    fin_cases i; fin_cases j; simp [S, Cp, Matrix.mul_apply]; norm_num
  have horth : Cᵀ * S * Cp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, C, Cp, Matrix.mul_apply, Fin.sum_univ_three]
  have hJ : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hH : IsInWeightedGrassmannTangent S C H := by
    rw [isInWeightedGrassmannTangent_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [S, C, H, Matrix.mul_apply, Fin.sum_univ_three]
  have hμ : IsInWeightedStiefelTangent S C (C * J + H) :=
    (weightedStiefelTangentSubmodule S C).add_mem
      (isInWeightedStiefelTangent_mul_of_transpose_eq_neg hC hJ)
      (hH.isInWeightedStiefelTangent hS)
  refine ⟨weightedFrobInner_stiefelIntrinsicBasis hS hC hCp horth,
    isWeightedStiefel_weightedStiefelExp hS hC hμ,
    isWeightedStiefel_stiefelPolarRetraction hC (hH.isInWeightedStiefelTangent hS) ?_⟩
  have h10 : (Real.sqrt 10)⁻¹ * (1 + (2 + 1) ^ 2) * (Real.sqrt 10)⁻¹ = 1 := by
    have hne : Real.sqrt 10 ≠ 0 := by positivity
    have hsq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne]; linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [S, H, Matrix.mul_apply, Fin.sum_univ_three, h10]

/-- Non-vacuous witness in the $d / 2 < N \le d$ regime (`Fin 3 × Fin 2`, $2 N = 4 > 3 = d$) with
$\sigma = (1, 0)$: `Cᵀ * S * (O * U) ≠ 0`, yet `weightedGrassmannExp` stays on $\mathrm{St}_S(3, 2)$
and agrees with `weightedStiefelExp`. -/
theorem witnesses_weightedGrassmannExp_fin32 :
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i : Fin 3 ↦ ((i.val : ℝ) + 1) ^ 2
    let C : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.val = j.val then ((j.val : ℝ) + 1)⁻¹ else 0
    let O : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i : Fin 3 ↦ ((i.val : ℝ) + 1)⁻¹
    let U : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then 1 else 0
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    Cᵀ * S * (O * U) ≠ 0 ∧ IsWeightedStiefel S (weightedGrassmannExp C O U V σ) ∧
      weightedStiefelExp S C (O * U * Matrix.diagonal σ * V) =
        weightedGrassmannExp C O U V σ := by
  intro S C O U V σ
  have hS : S.IsSymm := Matrix.isSymm_diagonal _
  have hC : IsWeightedStiefel S C := by
    rw [isWeightedStiefel_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [S, C, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hO : Oᵀ * S * O = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, O, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply]
  have hη : IsInWeightedGrassmannTangent S C (O * U * Matrix.diagonal σ * V) := by
    rw [isInWeightedGrassmannTangent_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, C, O, U, V, σ, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨fun h0 ↦ ?_, isWeightedStiefel_weightedGrassmannExp hS hC hO hU (by simp [V])
      (by simp [V]) hη, weightedStiefelExp_eq_weightedGrassmannExp hO hU (by simp [V])
      (by simp [V]) hη⟩
  have h01 := congrFun (congrFun h0 0) 1
  simp [S, C, O, U, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Positive and negative `[Nontrivial]` witnesses for `IsRightOrthogonalInvariant` on `Fin 2`. -/
theorem exists_isRightOrthogonalInvariant_and_not :
    ∃ f g : Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      IsRightOrthogonalInvariant f ∧ ¬ IsRightOrthogonalInvariant g := by
  refine ⟨fun C ↦ (C * Cᵀ).trace, fun C ↦ C 0 0, fun C Q _ hQ2 ↦ ?_, fun hg ↦ ?_⟩
  · calc (C * Q * (C * Q)ᵀ).trace = (C * (Q * Qᵀ) * Cᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (C * Cᵀ).trace := by rw [hQ2, Matrix.mul_one]
  · have hQ1 : (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (-1) = 1 := by simp
    have hQ2 : (-1 : Matrix (Fin 2) (Fin 2) ℝ) * (-1)ᵀ = 1 := by simp
    have h := hg 1 (-1) hQ1 hQ2; simp at h; norm_num at h
end ExpWitnesses
end WeightedStiefel
