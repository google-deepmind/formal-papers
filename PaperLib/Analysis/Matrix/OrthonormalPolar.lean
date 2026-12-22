/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.UnitaryStiefel
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite

import PaperLib.LinearAlgebra.TensorProduct.Rank
import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
import TauCeti.Analysis.InnerProductSpace.Polar.Unitary
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Von Neumann's Trace Inequality and Rectangular Orthonormal Polar Decomposition

This module develops von Neumann's rectangular trace inequality, domain-minimum singular value
rank criteria, and the existence, uniqueness, and variational nuclear-norm trace characterization
of rectangular orthonormal polar decompositions over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Von Neumann's trace inequality over `[RCLike 𝕜]`**: real-part and norm forms
   `RCLike.re (Bᴴ * C).trace ≤ ∑ i, σᵢ(B) * σᵢ(C)` and
   `‖(Bᴴ * C).trace‖ ≤ ∑ i, σᵢ(B) * σᵢ(C)` on rectangular matrices via Ky Fan's maximum
   principle, Abel summation, and unit-phase rotation.
2. **Domain-minimum singular value (`Matrix.minSingularValue`)**: `Fin`-indexed formulas,
   full column rank equivalence `0 < B.minSingularValue ↔ B.rank = |n|`, unitary invariance,
   and smallest-eigenvalue identification for positive-semidefinite matrices.
3. **Rectangular orthonormal polar decomposition**: `Matrix.IsOrthonormalPolarDecomp` and
   `Matrix.IsOrthonormalPolarFactor`, positive-factor uniqueness `Λ = CFC.sqrt (Bᴴ * B)`,
   existence for `|n| ≤ |m|`, uniqueness iff `B.rank = |n|` with canonical polar factor
   `Matrix.polarFactor` (`B * (CFC.sqrt (Bᴴ * B))⁻¹`), and variational nuclear-norm trace
   maximization over `{P | P.IsUnitaryCols}`.
4. **Complex `2 × 2` witnesses**: non-real invertible uniqueness and rank-one non-uniqueness.

## Main declarations

- `Matrix.re_trace_conjTranspose_mul_le_sum_mul_singularValues`,
  `Matrix.norm_trace_conjTranspose_mul_le_sum_mul_singularValues`.
- `Matrix.minSingularValue_eq_dite`, `Matrix.minSingularValue_of_nonempty`,
  `Matrix.minSingularValue_pos_iff_rank_eq_card`, `Matrix.minSingularValue_unitary_mul`,
  `Matrix.minSingularValue_mul_unitary`, `Matrix.PosSemidef.minSingularValue_eq_eigenvalues₀_last`.
- `Matrix.IsOrthonormalPolarDecomp`, `Matrix.isOrthonormalPolarDecomp_def`,
  `Matrix.isOrthonormalPolarDecomp_iff`, `Matrix.IsOrthonormalPolarFactor`,
  `Matrix.isOrthonormalPolarFactor_def`, `Matrix.isOrthonormalPolarFactor_iff`,
  `Matrix.IsOrthonormalPolarDecomp.eq_cfc_sqrt`,
  `Matrix.IsOrthonormalPolarDecomp.singularValues_eq`,
  `Matrix.IsOrthonormalPolarDecomp.matrixNuclearNorm_eq`,
  `Matrix.IsOrthonormalPolarDecomp.l2_opNorm_eq`,
  `Matrix.IsOrthonormalPolarDecomp.minSingularValue_eq`,
  `Matrix.IsOrthonormalPolarDecomp.re_trace_eq_matrixNuclearNorm`,
  `Matrix.range_toEuclideanLin_polarFactor`,
  `Matrix.exists_isOrthonormalPolarFactor_of_card_le`,
  `Matrix.posDef_conjTranspose_mul_self_of_rank_eq_card`,
  `Matrix.posDef_sqrt_conjTranspose_mul_self_of_minSingularValue_pos`,
  `Matrix.isOrthonormalPolarDecomp_polarFactor`,
  `Matrix.isOrthonormalPolarFactor_polarFactor`,
  `Matrix.isOrthonormalPolarFactor_iff_eq_polarFactor`,
  `Matrix.polarFactor_eq_mul_inv_sqrt`,
  `Matrix.existsUnique_isOrthonormalPolarFactor_iff`,
  `Matrix.re_trace_conjTranspose_mul_le_matrixNuclearNorm`,
  `Matrix.re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor`,
  `Matrix.isGreatest_re_trace_isUnitaryCols`.
- `Matrix.exists_unique_orthonormalPolarDecomp_complex_fin_two`,
  `Matrix.exists_distinct_isOrthonormalPolarFactor_complex_fin_two`.

## References

* Ren-Cang Li, *Approximations of extremal eigenspace and orthonormal polar factor*,
  arXiv:2601.04479 (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

open PaperLib.Matrix (polarFactor toEuclideanLin_polarFactor
  toEuclideanLin_sqrt_conjTranspose_mul_self polarFactor_mul_sqrt_conjTranspose_mul_self)

private theorem isUnitaryCols_iff_inner_toEuclideanLin {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {P : Matrix m n 𝕜} :
    P.IsUnitaryCols ↔
      ∀ x y : EuclideanSpace 𝕜 n, ⟪P.toEuclideanLin x, P.toEuclideanLin y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  refine ⟨IsUnitaryCols.inner_toEuclideanLin, fun h ↦ ?_⟩
  rw [isUnitaryCols_iff]
  apply toEuclideanLin.injective
  refine LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ ?_
  classical
  rw [toLpLin_mul (p := 2) (q := 2) (r := 2) Pᴴ P, LinearMap.comp_apply,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, h]
  simp

/-! ### 1. Von Neumann's Rectangular Trace Inequality over `[RCLike 𝕜]` -/

section VonNeumannTrace

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Von Neumann's trace inequality (real-part form)** for rectangular matrices over
`[RCLike 𝕜]`. -/
theorem re_trace_conjTranspose_mul_le_sum_mul_singularValues (B C : Matrix m n 𝕜) :
    RCLike.re (Bᴴ * C).trace ≤
      ∑ i : Fin (Fintype.card n),
        (toEuclideanLin B).singularValues i * (toEuclideanLin C).singularValues i := by
  classical
  let d := Module.finrank 𝕜 (EuclideanSpace 𝕜 n)
  let TB := B.toEuclideanLin
  let TC := C.toEuclideanLin
  let v := TB.rightSingularBasis
  have htr : (Bᴴ * C).trace =
      LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) (LinearMap.adjoint TB ∘ₗ TC) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toLpLin_mul (p := 2) (q := 2) (r := 2) Bᴴ C]
    change (Bᴴ * C).trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) (Bᴴ * C).toEuclideanLin
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.trace_toLin_eq (Bᴴ * C) (EuclideanSpace.basisFun n 𝕜).toBasis).symm
  rw [htr, LinearMap.trace_eq_sum_inner _ v, map_sum]
  have hterm (i : Fin d) :
      RCLike.re ⟪v i, (LinearMap.adjoint TB ∘ₗ TC) (v i)⟫_𝕜 =
        TB.singularValues i * RCLike.re ⟪TB.leftSingularVector i, TC (v i)⟫_𝕜 := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, TB.apply_rightSingularBasis,
      inner_smul_left, RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
  simp_rw [hterm]
  let r := Module.finrank 𝕜 (LinearMap.range TB)
  have hrd : r ≤ d := by
    change Module.finrank 𝕜 (LinearMap.range B.toEuclideanLin) ≤ d
    rw [← B.rank_eq_finrank_range_toEuclideanLin]
    simpa [d, finrank_euclideanSpace] using B.rank_le_card_width
  have htrunc : ∑ i : Fin d, TB.singularValues i * RCLike.re ⟪TB.leftSingularVector i, TC (v i)⟫_𝕜 =
      ∑ i : Fin r, TB.singularValues (Fin.castLE hrd i) *
        RCLike.re ⟪TB.leftSingularVector (Fin.castLE hrd i), TC (v (Fin.castLE hrd i))⟫_𝕜 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hrd)))]
    · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hrd h
    · intro k _ hk
      have hge : r ≤ k.val := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr
          ⟨⟨k.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [TB.singularValues_eq_zero_iff_le_finrank_range.mpr hge, zero_mul]
  rw [htrunc]
  have hne (i : Fin r) : TB.singularValues (Fin.castLE hrd i) ≠ 0 :=
    (TB.singularValues_pos_iff_lt_finrank_range.mpr i.isLt).ne'
  let emb : Fin r ↪ {k : Fin d // TB.singularValues k ≠ 0} :=
    ⟨fun i ↦ ⟨Fin.castLE hrd i, hne i⟩,
      fun i₁ i₂ h ↦ Fin.castLE_injective hrd (congrArg Subtype.val h)⟩
  have hu : Orthonormal 𝕜 (fun i : Fin r ↦ TB.leftSingularVector (Fin.castLE hrd i)) :=
    (LinearMap.orthonormal_leftSingularVector TB).comp emb emb.injective
  have hv : Orthonormal 𝕜 (fun i : Fin r ↦ v (Fin.castLE hrd i)) :=
    v.orthonormal.comp _ (Fin.castLE_injective hrd)
  refine (TC.sum_antitone_mul_re_inner_le_sum_mul_singularValues _ _ hu hv
    (w := fun i ↦ TB.singularValues i) (fun i _ ↦ TB.singularValues_antitone (Nat.le_succ i))
    (TB.singularValues_nonneg (r - 1))).trans ?_
  have hrn : r ≤ Fintype.card n := by simpa [d, finrank_euclideanSpace] using hrd
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ TB.singularValues i * TC.singularValues i) r,
    Fin.sum_univ_eq_sum_range
      (fun i ↦ (toEuclideanLin B).singularValues i * (toEuclideanLin C).singularValues i)
      (Fintype.card n)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hrn)
    fun i _ _ ↦ mul_nonneg (TB.singularValues_nonneg i) (TC.singularValues_nonneg i)

/-- **Von Neumann's trace inequality (norm form)** for rectangular matrices over `[RCLike 𝕜]`. -/
theorem norm_trace_conjTranspose_mul_le_sum_mul_singularValues (B C : Matrix m n 𝕜) :
    ‖(Bᴴ * C).trace‖ ≤
      ∑ i : Fin (Fintype.card n),
        (toEuclideanLin B).singularValues i * (toEuclideanLin C).singularValues i := by
  set z : 𝕜 := (Bᴴ * C).trace
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((toEuclideanLin B).singularValues_nonneg i)
        ((toEuclideanLin C).singularValues_nonneg i)
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let α : 𝕜 := star z / (‖z‖ : 𝕜)
    have hα_norm : ‖α‖ = 1 := by simp [α, norm_div, div_self hnorm_pos.ne']
    have hαz : α * z = (‖z‖ : 𝕜) := by
      rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, sq,
        mul_div_cancel_right₀ _ (by exact_mod_cast hnorm_pos.ne')]
    have htr : RCLike.re (Bᴴ * (α • C)).trace = ‖z‖ := by
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul, hαz, RCLike.ofReal_re]
    have hsv : (toEuclideanLin (α • C)).singularValues = (toEuclideanLin C).singularValues := by
      refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ ?_
      rw [map_smul, LinearMap.smul_apply, norm_smul, hα_norm, one_mul]
    rw [← htr]
    simpa only [hsv] using re_trace_conjTranspose_mul_le_sum_mul_singularValues B (α • C)

end VonNeumannTrace

/-! ### 2. Minimum Singular Value and Rectangular Orthonormal Polar Decomposition -/

section MinSingularValueAndPolar

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] [DecidableEq n]

/-- Conditional `Fin`-indexed expansion of `Matrix.minSingularValue`. -/
theorem minSingularValue_eq_dite (B : Matrix m n 𝕜) :
    B.minSingularValue =
      if h : 0 < Fintype.card n then
        (toEuclideanLin B).singularValues
          (⟨Fintype.card n - 1, Nat.sub_lt h Nat.one_pos⟩ : Fin (Fintype.card n))
      else 0 := by
  split_ifs with h
  · rw [minSingularValue_def]
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    exact B.minSingularValue_of_isEmpty

/-- On nonempty `n`, `B.minSingularValue` is the `(Fintype.card n - 1)`-th singular value. -/
theorem minSingularValue_of_nonempty [Nonempty n] (B : Matrix m n 𝕜) :
    B.minSingularValue =
      (toEuclideanLin B).singularValues
        (⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card n)) := by
  rw [minSingularValue_def]

omit [Fintype l] [Fintype m] in
private lemma injective_toEuclideanLin_iff_rank_eq_card (B : Matrix m n 𝕜) :
    Function.Injective B.toEuclideanLin ↔ B.rank = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
  rw [← B.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at h
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- On nonempty `n`, `0 < B.minSingularValue` holds iff `B.rank = Fintype.card n`. -/
theorem minSingularValue_pos_iff_rank_eq_card [Nonempty n] {B : Matrix m n 𝕜} :
    0 < B.minSingularValue ↔ B.rank = Fintype.card n := by
  rw [B.minSingularValue_pos_iff, iff_true_intro ‹Nonempty n›, true_and,
    injective_toEuclideanLin_iff_rank_eq_card]

/-- Left multiplication by a unitary matrix preserves `Matrix.minSingularValue`. -/
theorem minSingularValue_unitary_mul [DecidableEq m] (U : unitaryGroup m 𝕜) (B : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * B).minSingularValue = B.minSingularValue :=
  (IsUnitaryCols.of_mem_unitaryGroup U.property).minSingularValue_mul B

/-- Right multiplication by a unitary matrix preserves `Matrix.minSingularValue`. -/
theorem minSingularValue_mul_unitary (B : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    (B * (V : Matrix n n 𝕜)).minSingularValue = B.minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def, singularValues_toEuclideanLin_mul_unitary]

/-- For positive-semidefinite `S` on nonempty `n`, `S.minSingularValue` is its smallest
eigenvalue. -/
theorem PosSemidef.minSingularValue_eq_eigenvalues₀_last [Nonempty n] {S : Matrix n n 𝕜}
    (hS : S.PosSemidef) :
    S.minSingularValue =
      hS.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [minSingularValue_def, ← singularValues_toEuclideanLin_of_posSemidef hS]

/-- Predicate asserting that `(P, Λ)` is an orthonormal polar decomposition of `B : Matrix m n 𝕜`:
`P.IsUnitaryCols`, `Λ.PosSemidef`, and `B = P * Λ`. -/
@[expose] def IsOrthonormalPolarDecomp (B P : Matrix m n 𝕜) (Λ : Matrix n n 𝕜) : Prop :=
  P.IsUnitaryCols ∧ Λ.PosSemidef ∧ B = P * Λ

/-- Definitional expansion of `Matrix.IsOrthonormalPolarDecomp`. -/
theorem isOrthonormalPolarDecomp_def (B P : Matrix m n 𝕜) (Λ : Matrix n n 𝕜) :
    IsOrthonormalPolarDecomp B P Λ =
      (P.IsUnitaryCols ∧ Λ.PosSemidef ∧ B = P * Λ) := rfl

/-- Characterization of `Matrix.IsOrthonormalPolarDecomp`. -/
@[simp, grind =]
theorem isOrthonormalPolarDecomp_iff {B P : Matrix m n 𝕜} {Λ : Matrix n n 𝕜} :
    IsOrthonormalPolarDecomp B P Λ ↔
      P.IsUnitaryCols ∧ Λ.PosSemidef ∧ B = P * Λ := Iff.rfl

/-- Predicate asserting that `P : Matrix m n 𝕜` is an orthonormal polar factor of `B`. -/
@[expose] def IsOrthonormalPolarFactor (B P : Matrix m n 𝕜) : Prop :=
  ∃ Λ : Matrix n n 𝕜, IsOrthonormalPolarDecomp B P Λ

/-- Definitional expansion of `Matrix.IsOrthonormalPolarFactor`. -/
theorem isOrthonormalPolarFactor_def (B P : Matrix m n 𝕜) :
    IsOrthonormalPolarFactor B P = ∃ Λ : Matrix n n 𝕜, IsOrthonormalPolarDecomp B P Λ := rfl

/-- Characterization of `Matrix.IsOrthonormalPolarFactor`. -/
@[simp, grind =]
theorem isOrthonormalPolarFactor_iff {B P : Matrix m n 𝕜} :
    IsOrthonormalPolarFactor B P ↔ ∃ Λ : Matrix n n 𝕜, IsOrthonormalPolarDecomp B P Λ := Iff.rfl

/-- **Uniqueness of the positive-semidefinite factor**: `Λ = CFC.sqrt (Bᴴ * B)`. -/
theorem IsOrthonormalPolarDecomp.eq_cfc_sqrt {B P : Matrix m n 𝕜} {Λ : Matrix n n 𝕜}
    (h : IsOrthonormalPolarDecomp B P Λ) : Λ = CFC.sqrt (Bᴴ * B) := by
  rcases h with ⟨hP, hΛ, hB⟩
  apply toEuclideanLin.injective
  rw [toEuclideanLin_sqrt_conjTranspose_mul_self]
  refine (isPositive_toEuclideanLin_iff.mpr hΛ).eq_operatorAbs ?_
  have hBB : Bᴴ * B = Λ * Λ := by
    rw [hB, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ,
      isUnitaryCols_iff.mp hP, Matrix.one_mul, hΛ.isHermitian.eq]
  classical
  rw [← toLpLin_mul (p := 2) (q := 2) (r := 2) Λ Λ, ← hBB,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul (p := 2) (q := 2) (r := 2) Bᴴ B]

/-- In any orthonormal polar decomposition `(P, Λ)` of `B`, `Λ` and `B` share singular values. -/
theorem IsOrthonormalPolarDecomp.singularValues_eq {B P : Matrix m n 𝕜} {Λ : Matrix n n 𝕜}
    (h : IsOrthonormalPolarDecomp B P Λ) :
    (toEuclideanLin Λ).singularValues = (toEuclideanLin B).singularValues := by
  rcases h with ⟨hP, _, rfl⟩
  exact (hP.singularValues_mul Λ).symm

/-- In any orthonormal polar decomposition `(P, Λ)` of `B`, `Λ` and `B` share nuclear norms. -/
theorem IsOrthonormalPolarDecomp.matrixNuclearNorm_eq {B P : Matrix m n 𝕜} {Λ : Matrix n n 𝕜}
    (h : IsOrthonormalPolarDecomp B P Λ) : Λ.matrixNuclearNorm = B.matrixNuclearNorm := by
  rw [matrixNuclearNorm_def, matrixNuclearNorm_def, h.singularValues_eq]

/-- In any orthonormal polar decomposition `(P, Λ)` of `B`, `‖Λ‖ = ‖B‖`. -/
theorem IsOrthonormalPolarDecomp.l2_opNorm_eq {B P : Matrix m n 𝕜} {Λ : Matrix n n 𝕜}
    (h : IsOrthonormalPolarDecomp B P Λ) : ‖Λ‖ = ‖B‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero, h.singularValues_eq]

/-- In any orthonormal polar decomposition `(P, Λ)` of `B`, `Λ` and `B` share `minSingularValue`. -/
theorem IsOrthonormalPolarDecomp.minSingularValue_eq {B P : Matrix m n 𝕜} {Λ : Matrix n n 𝕜}
    (h : IsOrthonormalPolarDecomp B P Λ) : Λ.minSingularValue = B.minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def, h.singularValues_eq]

private lemma re_trace_of_posSemidef {S : Matrix n n 𝕜} (hS : S.PosSemidef) :
    RCLike.re S.trace = S.matrixNuclearNorm := by
  rw [hS.isHermitian.trace_eq_sum_eigenvalues, map_sum, matrixNuclearNorm_def]
  simp only [RCLike.ofReal_re, singularValues_toEuclideanLin_of_posSemidef hS]
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  exact Fintype.sum_equiv e.symm (fun i : n ↦ hS.isHermitian.eigenvalues i)
    (fun k : Fin (Fintype.card n) ↦ hS.isHermitian.eigenvalues₀ k) fun _ ↦ rfl

/-- In any orthonormal polar decomposition `(P, Λ)` of `B`, `re Λ.trace = B.matrixNuclearNorm`. -/
theorem IsOrthonormalPolarDecomp.re_trace_eq_matrixNuclearNorm {B P : Matrix m n 𝕜}
    {Λ : Matrix n n 𝕜} (h : IsOrthonormalPolarDecomp B P Λ) :
    RCLike.re Λ.trace = B.matrixNuclearNorm :=
  (re_trace_of_posSemidef h.2.1).trans h.matrixNuclearNorm_eq

/-- The canonical polar factor `polarFactor B` has the same Euclidean column space as `B`. -/
theorem range_toEuclideanLin_polarFactor (B : Matrix m n 𝕜) :
    LinearMap.range (polarFactor B).toEuclideanLin = LinearMap.range B.toEuclideanLin := by
  rw [toEuclideanLin_polarFactor, LinearMap.range_polarFactor]

/-- **Existence of an orthonormal polar factor**: when `Fintype.card n ≤ Fintype.card m`, every `B`
admits `P` with `P.IsUnitaryCols` and `IsOrthonormalPolarFactor B P`. -/
theorem exists_isOrthonormalPolarFactor_of_card_le (hcard : Fintype.card n ≤ Fintype.card m)
    (B : Matrix m n 𝕜) : ∃ P, IsOrthonormalPolarFactor B P := by
  obtain ⟨J, hJ⟩ := exists_isUnitaryCols_iff_card_le (𝕜 := 𝕜).mpr hcard
  let jIso : EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 m :=
    { toLinearMap := J.toEuclideanLin, norm_map' := hJ.norm_toEuclideanLin }
  let S : Matrix n n 𝕜 := CFC.sqrt (Bᴴ * B)
  have hS : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))
  have hSop : S.toEuclideanLin = B.toEuclideanLin.operatorAbs :=
    toEuclideanLin_sqrt_conjTranspose_mul_self B
  have hinner (x y : EuclideanSpace 𝕜 n) :
      ⟪jIso (S.toEuclideanLin x), jIso (S.toEuclideanLin y)⟫_𝕜 =
        ⟪B.toEuclideanLin x, B.toEuclideanLin y⟫_𝕜 := by
    rw [LinearIsometry.inner_map_map, hSop, ← B.toEuclideanLin.isSymmetric_operatorAbs,
      ← LinearMap.comp_apply, LinearMap.operatorAbs_sq, LinearMap.comp_apply,
      LinearMap.adjoint_inner_left]
  obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq hinner
  let W : EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 m := e.toLinearIsometry.comp jIso
  let P : Matrix m n 𝕜 := toEuclideanLin.symm W.toLinearMap
  have hPW : P.toEuclideanLin = W.toLinearMap := toEuclideanLin.apply_symm_apply _
  have hP : P.IsUnitaryCols :=
    isUnitaryCols_iff_inner_toEuclideanLin.mpr fun x y ↦ by
      rw [hPW]; exact W.inner_map_map x y
  refine ⟨P, S, hP, hS, toEuclideanLin.injective <| LinearMap.ext fun x ↦ ?_⟩
  rw [toLpLin_mul (p := 2) (q := 2) (r := 2) P S, LinearMap.comp_apply, hPW]
  exact (he x).symm

omit [Fintype l] [DecidableEq n] in
/-- When `B.rank = Fintype.card n`, the Gram matrix `Bᴴ * B` is positive definite. -/
theorem posDef_conjTranspose_mul_self_of_rank_eq_card {B : Matrix m n 𝕜}
    (hrank : B.rank = Fintype.card n) : (Bᴴ * B).PosDef := by
  classical
  have hinj : Function.Injective B.mulVec := fun x y hxy ↦ by
    have hlin := (injective_toEuclideanLin_iff_rank_eq_card B).mpr hrank
    exact congrArg WithLp.ofLp
      (hlin (WithLp.ofLp_injective 2 (by simpa [toEuclideanLin, toLpLin_apply] using hxy)))
  exact posDef_conjTranspose_mul_self_of_mulVec_injective hinj

/-- When `0 < B.minSingularValue`, the positive-semidefinite modulus `CFC.sqrt (Bᴴ * B)` is
positive definite. -/
theorem posDef_sqrt_conjTranspose_mul_self_of_minSingularValue_pos {B : Matrix m n 𝕜}
    (hmin : 0 < B.minSingularValue) : (CFC.sqrt (Bᴴ * B)).PosDef := by
  have ⟨hn, _⟩ := B.minSingularValue_pos_iff.mp hmin
  have hBB : (Bᴴ * B).PosDef :=
    posDef_conjTranspose_mul_self_of_rank_eq_card (minSingularValue_pos_iff_rank_eq_card.mp hmin)
  have hS : (CFC.sqrt (Bᴴ * B)).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))
  exact hS.posDef_iff_det_ne_zero.mpr
    ((isUnit_iff_isUnit_det _).mp (hBB.isStrictlyPositive.isUnit_cfcSqrt (Bᴴ * B))).ne_zero

/-- When `B.rank = Fintype.card n`, `(polarFactor B, CFC.sqrt (Bᴴ * B))` is an orthonormal polar
decomposition of `B`. -/
theorem isOrthonormalPolarDecomp_polarFactor {B : Matrix m n 𝕜}
    (hrank : B.rank = Fintype.card n) :
    IsOrthonormalPolarDecomp B (polarFactor B) (CFC.sqrt (Bᴴ * B)) := by
  have hinj : Function.Injective B.toEuclideanLin :=
    (injective_toEuclideanLin_iff_rank_eq_card B).mpr hrank
  have hP : (polarFactor B).IsUnitaryCols :=
    isUnitaryCols_iff_inner_toEuclideanLin.mpr fun x y ↦ by
      rw [toEuclideanLin_polarFactor,
        ← LinearMap.polarIsometry_toLinearMap B.toEuclideanLin hinj]
      exact (B.toEuclideanLin.polarIsometry hinj).inner_map_map x y
  exact ⟨hP, nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B)),
    (polarFactor_mul_sqrt_conjTranspose_mul_self B).symm⟩

/-- When `B.rank = Fintype.card n`, `polarFactor B` is an orthonormal polar factor of `B`. -/
theorem isOrthonormalPolarFactor_polarFactor {B : Matrix m n 𝕜}
    (hrank : B.rank = Fintype.card n) : IsOrthonormalPolarFactor B (polarFactor B) :=
  ⟨CFC.sqrt (Bᴴ * B), isOrthonormalPolarDecomp_polarFactor hrank⟩

/-- When `B.rank = Fintype.card n`, `P` is an orthonormal polar factor of `B` iff
`P = polarFactor B`. -/
theorem isOrthonormalPolarFactor_iff_eq_polarFactor {B P : Matrix m n 𝕜}
    (hrank : B.rank = Fintype.card n) :
    IsOrthonormalPolarFactor B P ↔ P = polarFactor B := by
  refine ⟨fun ⟨Λ, hdecomp⟩ ↦ ?_, fun h ↦ h ▸ isOrthonormalPolarFactor_polarFactor hrank⟩
  have hΛeq : Λ = CFC.sqrt (Bᴴ * B) := hdecomp.eq_cfc_sqrt
  subst hΛeq
  have heq : P * CFC.sqrt (Bᴴ * B) = polarFactor B * CFC.sqrt (Bᴴ * B) :=
    hdecomp.2.2.symm.trans (polarFactor_mul_sqrt_conjTranspose_mul_self B).symm
  have hdet : IsUnit (CFC.sqrt (Bᴴ * B)).det :=
    (isUnit_iff_isUnit_det _).mp <|
      (posDef_conjTranspose_mul_self_of_rank_eq_card hrank).isStrictlyPositive.isUnit_cfcSqrt
        (Bᴴ * B)
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one] using
    congrArg (· * (CFC.sqrt (Bᴴ * B))⁻¹) heq

/-- When `B.rank = Fintype.card n`, `polarFactor B = B * (CFC.sqrt (Bᴴ * B))⁻¹`. -/
theorem polarFactor_eq_mul_inv_sqrt {B : Matrix m n 𝕜} (hrank : B.rank = Fintype.card n) :
    polarFactor B = B * (CFC.sqrt (Bᴴ * B))⁻¹ := by
  have hdet : IsUnit (CFC.sqrt (Bᴴ * B)).det :=
    (isUnit_iff_isUnit_det _).mp <|
      (posDef_conjTranspose_mul_self_of_rank_eq_card hrank).isStrictlyPositive.isUnit_cfcSqrt
        (Bᴴ * B)
  calc
    polarFactor B = polarFactor B * (CFC.sqrt (Bᴴ * B) * (CFC.sqrt (Bᴴ * B))⁻¹) := by
      rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = B * (CFC.sqrt (Bᴴ * B))⁻¹ := by
      rw [← Matrix.mul_assoc, polarFactor_mul_sqrt_conjTranspose_mul_self]

/-- **Uniqueness criterion**: when `|n| ≤ |m|`, `(∃! P, IsOrthonormalPolarFactor B P)` holds iff
`B.rank = Fintype.card n`. -/
theorem existsUnique_isOrthonormalPolarFactor_iff (hcard : Fintype.card n ≤ Fintype.card m)
    (B : Matrix m n 𝕜) :
    (∃! P, IsOrthonormalPolarFactor B P) ↔ B.rank = Fintype.card n := by
  refine ⟨fun ⟨_, _, huniq⟩ ↦ ?_, fun hrank ↦ ?_⟩
  · by_contra hne
    have hnot_inj : ¬ Function.Injective B.toEuclideanLin :=
      mt (injective_toEuclideanLin_iff_rank_eq_card B).mp hne
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
    push Not at hnot_inj
    obtain ⟨vraw, hvraw_ker, hvraw_ne⟩ := hnot_inj
    let v₀ : EuclideanSpace 𝕜 n := ((‖vraw‖ : 𝕜)⁻¹) • vraw
    have hv₀_ker : v₀ ∈ LinearMap.ker B.toEuclideanLin := Submodule.smul_mem _ _ hvraw_ker
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvraw_ne)]
    obtain ⟨P₁, S, hP₁, hS, hB₁⟩ := exists_isOrthonormalPolarFactor_of_card_le hcard B
    have hv₀_S : S.toEuclideanLin v₀ = 0 := by
      rw [IsOrthonormalPolarDecomp.eq_cfc_sqrt ⟨hP₁, hS, hB₁⟩,
        toEuclideanLin_sqrt_conjTranspose_mul_self, ← LinearMap.mem_ker, LinearMap.ker_operatorAbs]
      exact hv₀_ker
    let u₀ : EuclideanSpace 𝕜 m := P₁.toEuclideanLin v₀
    have hu₀_norm : ‖u₀‖ = 1 := (hP₁.norm_toEuclideanLin v₀).trans hv₀_norm
    have hu₀_inner : ⟪u₀, u₀⟫_𝕜 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu₀_norm]
      norm_num
    let Rlin : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m :=
      { toFun := fun y ↦ y - ((2 : 𝕜) * ⟪u₀, y⟫_𝕜) • u₀
        map_add' := fun y₁ y₂ ↦ by simp [inner_add_right, mul_add, add_smul]; abel
        map_smul' := fun c y ↦ by
          simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; congr 1; ring_nf }
    have hR_inner (y₁ y₂ : EuclideanSpace 𝕜 m) : ⟪Rlin y₁, Rlin y₂⟫_𝕜 = ⟪y₁, y₂⟫_𝕜 := by
      simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, hu₀_inner, mul_one, map_mul, map_ofNat]
      rw [inner_conj_symm y₁ u₀]; ring
    let P₂ : Matrix m n 𝕜 := toEuclideanLin.symm (Rlin ∘ₗ P₁.toEuclideanLin)
    have hP₂_lin : P₂.toEuclideanLin = Rlin ∘ₗ P₁.toEuclideanLin :=
      toEuclideanLin.apply_symm_apply _
    have hP₂ : P₂.IsUnitaryCols :=
      isUnitaryCols_iff_inner_toEuclideanLin.mpr fun x y ↦ by
        rw [hP₂_lin, LinearMap.comp_apply, LinearMap.comp_apply, hR_inner,
          hP₁.inner_toEuclideanLin]
    have hB₂ : B = P₂ * S := by
      apply toEuclideanLin.injective
      refine LinearMap.ext fun x ↦ ?_
      have horth : ⟪u₀, P₁.toEuclideanLin (S.toEuclideanLin x)⟫_𝕜 = 0 := by
        rw [hP₁.inner_toEuclideanLin, ← (isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian) v₀ x,
          hv₀_S, inner_zero_left]
      rw [toLpLin_mul (p := 2) (q := 2) (r := 2) P₂ S, LinearMap.comp_apply, hP₂_lin,
        LinearMap.comp_apply]
      simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk, horth, mul_zero, zero_smul, sub_zero]
      rw [hB₁, toLpLin_mul (p := 2) (q := 2) (r := 2) P₁ S, LinearMap.comp_apply]
    have hP_eq : P₂ = P₁ :=
      (huniq P₂ ⟨S, hP₂, hS, hB₂⟩).trans (huniq P₁ ⟨S, hP₁, hS, hB₁⟩).symm
    have happ := congrArg (fun M : Matrix m n 𝕜 ↦ M.toEuclideanLin v₀) hP_eq
    rw [hP₂_lin, LinearMap.comp_apply] at happ
    have hneg : Rlin u₀ = -u₀ := by
      simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk, hu₀_inner, mul_one]; rw [two_smul]; abel
    rw [hneg] at happ
    have h2 : (2 : 𝕜) • u₀ = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (by exact happ.symm)
    have hu₀_zero : u₀ = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hu₀_zero, norm_zero] at hu₀_norm
    exact zero_ne_one hu₀_norm
  · exact ⟨polarFactor B, isOrthonormalPolarFactor_polarFactor hrank,
      fun P hP ↦ (isOrthonormalPolarFactor_iff_eq_polarFactor hrank).mp hP⟩

private lemma frobenius_sq_polar_diff {B P P₀ : Matrix m n 𝕜} {S : Matrix n n 𝕜}
    (hP : P.IsUnitaryCols) (hP₀ : IsOrthonormalPolarDecomp B P₀ S) :
    matrixFrobNorm ((P - P₀) * CFC.sqrt S) ^ 2 =
      2 * (B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace) := by
  rcases hP₀ with ⟨hP₀_st, hS, hB⟩
  set R : Matrix n n 𝕜 := CFC.sqrt S
  have hR_herm : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  have hexp : ((P - P₀) * R)ᴴ * ((P - P₀) * R) =
      R * R + R * R - R * (Pᴴ * P₀) * R - (R * (Pᴴ * P₀) * R)ᴴ := by
    calc
      ((P - P₀) * R)ᴴ * ((P - P₀) * R) =
          Rᴴ * (Pᴴ * P) * R + Rᴴ * (P₀ᴴ * P₀) * R -
            Rᴴ * (Pᴴ * P₀) * R - Rᴴ * (P₀ᴴ * P) * R := by
        simp only [conjTranspose_mul, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_assoc]
        abel
      _ = R * R + R * R - R * (Pᴴ * P₀) * R - (R * (Pᴴ * P₀) * R)ᴴ := by
        rw [hR_herm, isUnitaryCols_iff.mp hP, isUnitaryCols_iff.mp hP₀_st, Matrix.mul_one]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, hR_herm, Matrix.mul_assoc]
  have htr_cross : (R * (Pᴴ * P₀) * R).trace = (Pᴴ * B).trace := by
    rw [trace_mul_cycle, hRR, trace_mul_comm S (Pᴴ * P₀), Matrix.mul_assoc, ← hB]
  have htr_conj : RCLike.re ((R * (Pᴴ * P₀) * R)ᴴ).trace = RCLike.re (Pᴴ * B).trace := by
    rw [trace_conjTranspose, RCLike.star_def, RCLike.conj_re, htr_cross]
  have hS_tr : RCLike.re S.trace = B.matrixNuclearNorm :=
    IsOrthonormalPolarDecomp.re_trace_eq_matrixNuclearNorm ⟨hP₀_st, hS, hB⟩
  rw [hexp, hRR, trace_sub, trace_sub, trace_add, map_sub, map_sub, map_add, htr_cross,
    htr_conj, hS_tr]
  ring

/-- For `P.IsUnitaryCols` and `B`, `RCLike.re (Pᴴ * B).trace ≤ B.matrixNuclearNorm`. -/
theorem re_trace_conjTranspose_mul_le_matrixNuclearNorm {P : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) (B : Matrix m n 𝕜) :
    RCLike.re (Pᴴ * B).trace ≤ B.matrixNuclearNorm := by
  obtain ⟨P₀, S, hdecomp⟩ := exists_isOrthonormalPolarFactor_of_card_le hP.card_le B
  linarith [frobenius_sq_polar_diff hP hdecomp, sq_nonneg (matrixFrobNorm ((P - P₀) * CFC.sqrt S))]

/-- **Variational nuclear-norm trace characterization** of orthonormal polar factors. -/
theorem re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor
    {P : Matrix m n 𝕜} (hP : P.IsUnitaryCols) (B : Matrix m n 𝕜) :
    RCLike.re (Pᴴ * B).trace = B.matrixNuclearNorm ↔ IsOrthonormalPolarFactor B P := by
  refine ⟨fun htr ↦ ?_, fun ⟨Λ, hdecomp⟩ ↦ ?_⟩
  · obtain ⟨P₀, S, hdecomp⟩ := exists_isOrthonormalPolarFactor_of_card_le hP.card_le B
    have hid := frobenius_sq_polar_diff hP hdecomp
    rw [htr, sub_self, mul_zero] at hid
    have hzero : (P - P₀) * CFC.sqrt S = 0 :=
      matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hid)
    have hPS : P * S = B := by
      have hmul := congrArg (· * CFC.sqrt S) hzero
      rw [Matrix.zero_mul, Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hdecomp.2.1.nonneg,
        Matrix.sub_mul, sub_eq_zero] at hmul
      exact hmul.trans hdecomp.2.2.symm
    exact ⟨S, hP, hdecomp.2.1, hPS.symm⟩
  · have hPB : Pᴴ * B = Λ := by
      rw [hdecomp.2.2, ← Matrix.mul_assoc, isUnitaryCols_iff.mp hP, Matrix.one_mul]
    rw [hPB]
    exact hdecomp.re_trace_eq_matrixNuclearNorm

/-- When `|n| ≤ |m|`, `B.matrixNuclearNorm` is the maximum of `re tr(Pᴴ * B)` over
`{P : Matrix m n 𝕜 | P.IsUnitaryCols}`. -/
theorem isGreatest_re_trace_isUnitaryCols (hcard : Fintype.card n ≤ Fintype.card m)
    (B : Matrix m n 𝕜) :
    IsGreatest
      ((fun P : Matrix m n 𝕜 ↦ RCLike.re (Pᴴ * B).trace) ''
        {P : Matrix m n 𝕜 | P.IsUnitaryCols})
      B.matrixNuclearNorm := by
  obtain ⟨P₀, hP₀⟩ := exists_isOrthonormalPolarFactor_of_card_le hcard B
  have hP₀_mem : P₀.IsUnitaryCols := by rcases hP₀ with ⟨_, hst, _, _⟩; exact hst
  refine ⟨⟨P₀, hP₀_mem,
      (re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor hP₀_mem B).mpr
        hP₀⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact re_trace_conjTranspose_mul_le_matrixNuclearNorm hP B

end MinSingularValueAndPolar

/-! ### 3. Concrete Complex `2 × 2` Attainment and Non-Uniqueness Witnesses -/

section ComplexFinTwoWitnesses

/-- **Complex `2 × 2` full-rank polar uniqueness and nuclear-norm attainment witness**. -/
theorem exists_unique_orthonormalPolarDecomp_complex_fin_two :
    ∃ B₀ P₀ Λ₀ : Matrix (Fin 2) (Fin 2) ℂ,
      (B₀ 0 1).im ≠ 0 ∧ IsOrthonormalPolarDecomp B₀ P₀ Λ₀ ∧
      (∃! P, IsOrthonormalPolarFactor B₀ P) ∧ polarFactor B₀ = P₀ ∧
      CFC.sqrt (B₀ᴴ * B₀) = Λ₀ ∧ B₀.minSingularValue = 2 ∧ ‖B₀‖ = 3 ∧
      B₀.matrixNuclearNorm = 5 ∧ RCLike.re (P₀ᴴ * B₀).trace = 5 := by
  let P₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then Complex.I else if i = 1 ∧ j = 0 then 1 else 0
  let d₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 2
  let Λ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (d₀ i : ℂ)
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ := P₀ * Λ₀
  have hP₀ : P₀.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.mul_apply]
  have hΛ₀_pd : Λ₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [d₀]
  have hdecomp : IsOrthonormalPolarDecomp B₀ P₀ Λ₀ := ⟨hP₀, hΛ₀_pd.posSemidef, rfl⟩
  have hanti : Antitone d₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d₀]; norm_num
  have hd_nn (i : Fin 2) : 0 ≤ d₀ i := by fin_cases i <;> simp [d₀]
  have hsv_Λ (i : Fin 2) : (toEuclideanLin Λ₀).singularValues i = d₀ i :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary Λ₀ d₀ hd_nn hanti 1 1
      (by simp [Λ₀]) i
  have hmin : B₀.minSingularValue = 2 := by
    rw [← hdecomp.minSingularValue_eq, minSingularValue_def, Fintype.card_fin]
    simpa [d₀] using hsv_Λ 1
  have hrank : B₀.rank = Fintype.card (Fin 2) :=
    minSingularValue_pos_iff_rank_eq_card.mp (by linarith [hmin])
  have hop : ‖B₀‖ = 3 := by
    rw [← hdecomp.l2_opNorm_eq, l2_opNorm_eq_singularValues_zero]; simpa [d₀] using hsv_Λ 0
  have hnuc : B₀.matrixNuclearNorm = 5 := by
    rw [← hdecomp.matrixNuclearNorm_eq, matrixNuclearNorm_def]
    change (∑ i : Fin 2, (toEuclideanLin Λ₀).singularValues i) = 5
    rw [Fin.sum_univ_two, hsv_Λ 0, hsv_Λ 1]
    norm_num [d₀]
  have htr : RCLike.re (P₀ᴴ * B₀).trace = 5 := by
    rw [(re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor hP₀ B₀).mpr
      ⟨Λ₀, hdecomp⟩, hnuc]
  refine ⟨B₀, P₀, Λ₀, ?_, hdecomp,
    (existsUnique_isOrthonormalPolarFactor_iff le_rfl B₀).mpr hrank,
    ((isOrthonormalPolarFactor_iff_eq_polarFactor hrank).mp ⟨Λ₀, hdecomp⟩).symm,
    hdecomp.eq_cfc_sqrt.symm, hmin, hop, hnuc, htr⟩
  change ((P₀ * Λ₀) 0 1).im ≠ 0
  rw [Matrix.mul_diagonal]
  simp [P₀, d₀]

/-- **Complex `2 × 2` rank-one polar non-uniqueness witness** (`P₁ ≠ P₂`). -/
theorem exists_distinct_isOrthonormalPolarFactor_complex_fin_two :
    ∃ B₁ P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ,
      (B₁ 0 0).im ≠ 0 ∧ P₁ ≠ P₂ ∧ IsOrthonormalPolarFactor B₁ P₁ ∧
      IsOrthonormalPolarFactor B₁ P₂ ∧ ¬ (∃! P, IsOrthonormalPolarFactor B₁ P) ∧
      B₁.minSingularValue = 0 ∧ B₁.matrixNuclearNorm = 2 ∧
      RCLike.re (P₁ᴴ * B₁).trace = 2 ∧ RCLike.re (P₂ᴴ * B₁).trace = 2 := by
  let d₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  let Λ₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (d₁ i : ℂ)
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then Complex.I else 1
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then Complex.I else -Complex.I
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ := P₁ * Λ₁
  have hP₁ : P₁.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [P₁]
  have hP₂ : P₂.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [P₂]
  have hP_ne : P₁ ≠ P₂ := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1; simp [P₁, P₂, Complex.ext_iff] at h11
  have hΛ₁_psd : Λ₁.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [d₁]
  have hB₁_eq : B₁ = P₂ * Λ₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, P₁, P₂, Λ₁, d₁]
  have hdecomp₁ : IsOrthonormalPolarDecomp B₁ P₁ Λ₁ := ⟨hP₁, hΛ₁_psd, rfl⟩
  have hdecomp₂ : IsOrthonormalPolarDecomp B₁ P₂ Λ₁ := ⟨hP₂, hΛ₁_psd, hB₁_eq⟩
  have hanti : Antitone d₁ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d₁]
  have hd_nn (i : Fin 2) : 0 ≤ d₁ i := by fin_cases i <;> simp [d₁]
  have hsv_Λ (i : Fin 2) : (toEuclideanLin Λ₁).singularValues i = d₁ i :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary Λ₁ d₁ hd_nn hanti 1 1
      (by simp [Λ₁]) i
  have hmin : B₁.minSingularValue = 0 := by
    rw [← hdecomp₁.minSingularValue_eq, minSingularValue_def, Fintype.card_fin]
    simpa [d₁] using hsv_Λ 1
  have hnuc : B₁.matrixNuclearNorm = 2 := by
    rw [← hdecomp₁.matrixNuclearNorm_eq, matrixNuclearNorm_def]
    change (∑ i : Fin 2, (toEuclideanLin Λ₁).singularValues i) = 2
    rw [Fin.sum_univ_two, hsv_Λ 0, hsv_Λ 1]
    norm_num [d₁]
  refine ⟨B₁, P₁, P₂, ?_, hP_ne, ⟨Λ₁, hdecomp₁⟩, ⟨Λ₁, hdecomp₂⟩, ?_, hmin, hnuc, ?_, ?_⟩
  · simp [B₁, P₁, Λ₁, d₁]
  · rintro ⟨P, _, huniq⟩
    exact hP_ne ((huniq P₁ ⟨Λ₁, hdecomp₁⟩).trans (huniq P₂ ⟨Λ₁, hdecomp₂⟩).symm)
  · rw [(re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor hP₁ B₁).mpr
      ⟨Λ₁, hdecomp₁⟩, hnuc]
  · rw [(re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor hP₂ B₁).mpr
      ⟨Λ₁, hdecomp₂⟩, hnuc]

end ComplexFinTwoWitnesses

end Matrix
