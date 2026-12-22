/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Rpow

import PaperLib.Analysis.Matrix.SchattenNorm
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Connected
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Continuity

/-!
# General Polar Decomposition and Thompson's Matrix Triangle Inequality

For finite square matrices over `[RCLike 𝕜]` ($\mathbb{R}$ or $\mathbb{C}$), this module
establishes under standard Lean axioms:

1. **General polar decomposition and unitary modulus identities**: left and right polar
   decompositions `Matrix.exists_unitary_mul_abs_eq` ($C = U |C|$) and
   `Matrix.exists_unitary_mul_eq_abs` ($W C = |C|$) for arbitrary (possibly singular) square
   matrices, together with `Matrix.abs_unitary_mul`, `Matrix.abs_mul_unitary`, and
   `Matrix.rpow_conj_unitary`.
2. **Hermitian real part and Thompson's matrix triangle inequality**: the Hermitian real part
   `Matrix.realPart`, Courant–Fischer spectral domination
   `Matrix.eigenvalues₀_half_add_conjTranspose_le_singularValues`, unitary Loewner majorization
   `Matrix.exists_unitary_realPart_le_conj_abs`, and Thompson's matrix triangle inequality
   `Matrix.exists_unitary_abs_add_le` ($|A + B| \le U |A| U^* + V |B| V^*$).

## Main declarations

* `Matrix.exists_unitary_mul_abs_eq`, `Matrix.exists_unitary_mul_eq_abs`: left and right polar
  decompositions for arbitrary finite square matrices.
* `Matrix.abs_unitary_mul`, `Matrix.abs_mul_unitary`, `Matrix.rpow_conj_unitary`: unitary
  covariance identities for `CFC.abs` and real matrix powers.
* `Matrix.realPart`, `Matrix.realPart_def`, `Matrix.realPart_apply`, `Matrix.realPart_add`,
  `Matrix.realPart_smul`, `Matrix.realPart_zero`, `Matrix.realPart_conj_unitary`,
  `Matrix.isHermitian_realPart`, `Matrix.isHermitian_half_add_conjTranspose`,
  `Matrix.IsHermitian.realPart_eq`: API for the Hermitian real part $\frac{1}{2}(A + A^*)$.
* `Matrix.eigenvalues₀_half_add_conjTranspose_le_singularValues`,
  `Matrix.exists_unitary_realPart_le_conj_abs`, `Matrix.exists_unitary_abs_add_le`: spectral
  domination of the Hermitian real part and Thompson's matrix triangle inequality.


; see also
R. C. Thompson, *Convex and concave functions of singular values of matrix sums*, Pacific J.
Math. 66 (1976), 285–290, and R. Bhatia, *Matrix Analysis*, Springer, 1997, Section III.5.

## References

* H. A. Issa, B. Mourad, H. Abbas, *New applications to combinatorics and invariant matrix norms
  of an integral representation of natural powers of the numerical values*, arXiv:2106.03810
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Function Module InnerProductSpace
open scoped BigOperators MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. General Polar Decomposition and Unitary Modulus Identities -/

section PolarAndModulus

private lemma unitary_mul_conjTranspose_coe {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (U : unitaryGroup m 𝕜) : (U : Matrix m m 𝕜) * (U : Matrix m m 𝕜)ᴴ = 1 :=
  Unitary.coe_mul_star_self U

private lemma conjTranspose_mul_unitary_coe {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (U : unitaryGroup m 𝕜) : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 :=
  Unitary.coe_star_mul_self U

/-- **Left polar decomposition for general square matrices**: every `C : Matrix (Fin n) (Fin n) 𝕜`
(singular or invertible) factors as `C = U * CFC.abs C` for some unitary `U`. -/
private theorem exists_unitary_mul_abs_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ U : unitaryGroup (Fin n) 𝕜, (U : Matrix (Fin n) (Fin n) 𝕜) * CFC.abs C = C := by
  obtain ⟨U₀, V₀, hC⟩ := exists_unitary_mul_diagonal_mul_unitary C
  let D : Matrix (Fin n) (Fin n) 𝕜 :=
    diagonal (fun i ↦ ((toEuclideanLin C).singularValues i : 𝕜))
  have hD_herm : D.IsHermitian := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [D]
    · simp [D, hij, hij.symm]
  have hD_psd : D.PosSemidef := PosSemidef.diagonal fun i ↦
    RCLike.ofReal_nonneg.mpr ((toEuclideanLin C).singularValues_nonneg i)
  have habs_C :
      CFC.abs C = (V₀ : Matrix (Fin n) (Fin n) 𝕜)ᴴ * D * (V₀ : Matrix (Fin n) (Fin n) 𝕜) := by
    have hstarC : star C * C =
        ((star V₀ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * (D * D) *
          star (((star V₀ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)) := by
      rw [star_eq_conjTranspose, hC]
      simp only [conjTranspose_mul, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U₀ : Matrix (Fin n) (Fin n) 𝕜)ᴴ, conjTranspose_mul_unitary_coe U₀,
        Matrix.one_mul, hD_herm.eq]
    rw [CFC.abs, hstarC, CFC.sqrt_unitary_mul_mul_star (star V₀) (D * D),
      CFC.sqrt_mul_self D hD_psd.nonneg]
    simp [star_eq_conjTranspose]
  refine ⟨U₀ * V₀, ?_⟩
  rw [Submonoid.coe_mul, habs_C]
  calc (U₀ : Matrix (Fin n) (Fin n) 𝕜) * (V₀ : Matrix (Fin n) (Fin n) 𝕜) *
        ((V₀ : Matrix (Fin n) (Fin n) 𝕜)ᴴ * D * (V₀ : Matrix (Fin n) (Fin n) 𝕜))
      = (U₀ : Matrix (Fin n) (Fin n) 𝕜) *
          ((V₀ : Matrix (Fin n) (Fin n) 𝕜) * (V₀ : Matrix (Fin n) (Fin n) 𝕜)ᴴ) * D *
          (V₀ : Matrix (Fin n) (Fin n) 𝕜) := by simp only [Matrix.mul_assoc]
    _ = C := by rw [unitary_mul_conjTranspose_coe V₀, Matrix.mul_one, ← hC]

/-- **Right polar decomposition for general square matrices**: for every
`C : Matrix (Fin n) (Fin n) 𝕜`, there exists a unitary `W` with `W * C = CFC.abs C`. -/
theorem exists_unitary_mul_eq_abs {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ W : unitaryGroup (Fin n) 𝕜, (W : Matrix (Fin n) (Fin n) 𝕜) * C = CFC.abs C := by
  obtain ⟨U, hU⟩ := exists_unitary_mul_abs_eq C
  refine ⟨star U, ?_⟩
  calc ((star U : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * C
      = (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * ((U : Matrix (Fin n) (Fin n) 𝕜) * CFC.abs C) := by
          rw [Unitary.coe_star, star_eq_conjTranspose, hU]
    _ = CFC.abs C := by rw [← Matrix.mul_assoc, conjTranspose_mul_unitary_coe U, Matrix.one_mul]

/-- Left multiplication by a unitary matrix preserves `CFC.abs`. -/
theorem abs_unitary_mul {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (U : unitaryGroup m 𝕜) (A : Matrix m m 𝕜) :
    CFC.abs ((U : Matrix m m 𝕜) * A) = CFC.abs A := by
  have hgram : star ((U : Matrix m m 𝕜) * A) * ((U : Matrix m m 𝕜) * A) = star A * A := by
    simp only [star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix m m 𝕜)ᴴ, conjTranspose_mul_unitary_coe U, Matrix.one_mul]
  rw [CFC.abs, CFC.abs, hgram]

/-- Right multiplication by a unitary matrix conjugates `CFC.abs`:
`CFC.abs (A * V) = Vᴴ * CFC.abs A * V`. -/
theorem abs_mul_unitary {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (A : Matrix m m 𝕜) (V : unitaryGroup m 𝕜) :
    CFC.abs (A * (V : Matrix m m 𝕜)) =
      (V : Matrix m m 𝕜)ᴴ * CFC.abs A * (V : Matrix m m 𝕜) := by
  have hgram : star (A * (V : Matrix m m 𝕜)) * (A * (V : Matrix m m 𝕜)) =
      ((star V : unitaryGroup m 𝕜) : Matrix m m 𝕜) * (star A * A) *
        star (((star V : unitaryGroup m 𝕜) : Matrix m m 𝕜)) := by
    simp only [star_eq_conjTranspose, conjTranspose_mul, Unitary.coe_star,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [CFC.abs, hgram, CFC.sqrt_unitary_mul_mul_star (star V) (star A * A), ← CFC.abs]
  simp [star_eq_conjTranspose]

/-- Real powers commute with unitary conjugation: `(Vᴴ * B * V) ^ p = Vᴴ * B ^ p * V`. -/
theorem rpow_conj_unitary {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (V : unitaryGroup m 𝕜) (B : Matrix m m 𝕜) (p : ℝ) :
    ((V : Matrix m m 𝕜)ᴴ * B * (V : Matrix m m 𝕜)) ^ p =
      (V : Matrix m m 𝕜)ᴴ * B ^ p * (V : Matrix m m 𝕜) := by
  have hconj : (V : Matrix m m 𝕜)ᴴ * B * (V : Matrix m m 𝕜) =
      ((star V : unitaryGroup m 𝕜) : Matrix m m 𝕜) * B *
        star (((star V : unitaryGroup m 𝕜) : Matrix m m 𝕜)) := by simp [star_eq_conjTranspose]
  rw [hconj, CFC.rpow_unitary_mul_mul_star (star V) B p]; simp [star_eq_conjTranspose]

end PolarAndModulus

/-! ### 2. Hermitian Real Part and Thompson's Matrix Triangle Inequality -/

section ThompsonTriangular

/-- The Hermitian real part `(1 / 2 : ℝ) • (A + Aᴴ)` of a square matrix `A`. -/
@[expose]
def realPart {𝕜 m : Type*} [RCLike 𝕜] (A : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  (1 / 2 : ℝ) • (A + Aᴴ)

/-- Definitional expansion of `Matrix.realPart`. -/
theorem realPart_def {𝕜 m : Type*} [RCLike 𝕜] (A : Matrix m m 𝕜) :
    realPart A = (1 / 2 : ℝ) • (A + Aᴴ) := rfl

/-- Entrywise evaluation of `Matrix.realPart`. -/
@[simp, grind =]
theorem realPart_apply {𝕜 m : Type*} [RCLike 𝕜] (A : Matrix m m 𝕜) (i j : m) :
    realPart A i j = (1 / 2 : ℝ) • (A i j + star (A j i)) := rfl

/-- Additivity of `Matrix.realPart`. -/
@[simp, grind =]
theorem realPart_add {𝕜 m : Type*} [RCLike 𝕜] (A B : Matrix m m 𝕜) :
    realPart (A + B) = realPart A + realPart B := by
  simp only [realPart_def, conjTranspose_add, smul_add]; abel

/-- Real-scalar homogeneity of `Matrix.realPart`. -/
@[simp, grind =]
theorem realPart_smul {𝕜 m : Type*} [RCLike 𝕜] (c : ℝ) (A : Matrix m m 𝕜) :
    realPart (c • A) = c • realPart A := by
  simp only [realPart_def, conjTranspose_smul, star_trivial, smul_add, smul_comm c (1 / 2 : ℝ)]

/-- `Matrix.realPart` maps the zero matrix to zero. -/
@[simp, grind =]
theorem realPart_zero {𝕜 m : Type*} [RCLike 𝕜] :
    realPart (0 : Matrix m m 𝕜) = 0 := by simp [realPart_def]

/-- `Matrix.realPart` commutes with unitary conjugation. -/
@[simp, grind =]
theorem realPart_conj_unitary {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (U : unitaryGroup m 𝕜) (A : Matrix m m 𝕜) :
    realPart ((U : Matrix m m 𝕜) * A * (U : Matrix m m 𝕜)ᴴ) =
      (U : Matrix m m 𝕜) * realPart A * (U : Matrix m m 𝕜)ᴴ := by
  simp only [realPart_def, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_add, ← Matrix.add_mul, smul_mul_assoc, mul_smul_comm]

/-- The Hermitian real part `(1 / 2 : ℝ) • (A + Aᴴ)` is Hermitian. -/
theorem isHermitian_half_add_conjTranspose {𝕜 m : Type*} [RCLike 𝕜]
    (A : Matrix m m 𝕜) : ((1 / 2 : ℝ) • (A + Aᴴ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_conjTranspose,
    add_comm]

/-- `Matrix.realPart A` is Hermitian for every square matrix `A`. -/
theorem isHermitian_realPart {𝕜 m : Type*} [RCLike 𝕜] (A : Matrix m m 𝕜) :
    (realPart A).IsHermitian :=
  isHermitian_half_add_conjTranspose A

/-- The Hermitian real part of a Hermitian matrix `A` equals `A`. -/
theorem IsHermitian.realPart_eq {𝕜 m : Type*} [RCLike 𝕜] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) : realPart A = A := by
  rw [realPart_def, hA.eq, ← two_smul ℝ A, smul_smul]; norm_num

/-- **Ky Fan / Courant–Fischer real-part eigenvalue domination**: the `k`-th largest eigenvalue of
`(1 / 2 : ℝ) • (A + Aᴴ)` is at most the `k`-th largest singular value of `A`. -/
theorem eigenvalues₀_half_add_conjTranspose_le_singularValues {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (k : Fin n) :
    (isHermitian_half_add_conjTranspose A).eigenvalues₀ (finCongr (Fintype.card_fin n).symm k) ≤
      A.toEuclideanLin.singularValues k := by
  set H : Matrix (Fin n) (Fin n) 𝕜 := (1 / 2 : ℝ) • (A + Aᴴ)
  set hH : H.IsHermitian := isHermitian_half_add_conjTranspose A
  set k' : Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm k
  rcases le_total (hH.eigenvalues₀ k') 0 with hle | hnonneg
  · exact hle.trans (A.toEuclideanLin.singularValues_nonneg k)
  · set T_H := H.toEuclideanLin
    set T_G := LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin
    have hn : finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) :=
      finrank_euclideanSpace
    obtain ⟨V, hV, hBV⟩ :=
      (isSymmetric_toEuclideanLin_iff.mpr hH).exists_submodule_forall_unit_eigenvalue_le_re_inner
        hn k'
    obtain ⟨x, hxV, hx1, hAx⟩ :=
      A.toEuclideanLin.isSymmetric_adjoint_comp_self.exists_unit_vector_re_inner_le_eigenvalue
        hn k' V hV
    have hre_TH : RCLike.re ⟪T_H x, x⟫_𝕜 = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 := by
      have hTH_x : T_H x = ((1 / 2 : ℝ) : 𝕜) • (A.toEuclideanLin x + Aᴴ.toEuclideanLin x) := by
        apply WithLp.ofLp_injective 2; ext i
        change (H *ᵥ x.ofLp) i = (((1 / 2 : ℝ) : 𝕜) • (A *ᵥ x.ofLp + Aᴴ *ᵥ x.ofLp)) i
        dsimp only [H]
        rw [smul_mulVec, add_mulVec, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]; rfl
      have hadj : ⟪Aᴴ.toEuclideanLin x, x⟫_𝕜 = star ⟪A.toEuclideanLin x, x⟫_𝕜 := by
        rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
          ← inner_conj_symm]; rfl
      rw [hTH_x, inner_smul_left, RCLike.conj_ofReal, ← Algebra.smul_def (1 / 2 : ℝ)
        ⟪A.toEuclideanLin x + Aᴴ.toEuclideanLin x, x⟫_𝕜, RCLike.smul_re, inner_add_left, hadj,
        map_add, RCLike.star_def, RCLike.conj_re]; ring
    have hre_le_norm : RCLike.re ⟪T_H x, x⟫_𝕜 ≤ ‖A.toEuclideanLin x‖ :=
      hre_TH ▸ (RCLike.re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans_eq (by rw [hx1, mul_one]))
    have hTG_x : RCLike.re ⟪T_G x, x⟫_𝕜 = ‖A.toEuclideanLin x‖ ^ 2 := by
      have h1 : ⟪T_G x, x⟫_𝕜 = ((‖A.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) := by
        simp only [T_G, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
          inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      rw [h1, RCLike.ofReal_re]
    have hsq : hH.eigenvalues₀ k' ^ 2 ≤ A.toEuclideanLin.singularValues k ^ 2 := by
      have hk_val : (k' : ℕ) = (k : ℕ) := rfl
      calc hH.eigenvalues₀ k' ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 :=
            pow_le_pow_left₀ hnonneg ((hBV x hxV hx1).trans hre_le_norm) 2
        _ = RCLike.re ⟪T_G x, x⟫_𝕜 := hTG_x.symm
        _ ≤ A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues hn k' := hAx
        _ = A.toEuclideanLin.singularValues k' ^ 2 :=
            (A.toEuclideanLin.sq_singularValues_fin hn k').symm
        _ = A.toEuclideanLin.singularValues k ^ 2 := by rw [hk_val]
    exact (sq_le_sq₀ hnonneg (A.toEuclideanLin.singularValues_nonneg k)).mp hsq

/-- **Unitary Loewner majorization of the real part**: for every `A : Matrix (Fin n) (Fin n) 𝕜`,
there exists a unitary `U` such that `(1 / 2 : ℝ) • (A + Aᴴ) ≤ U * CFC.abs A * Uᴴ`. -/
theorem exists_unitary_realPart_le_conj_abs {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ U : unitaryGroup (Fin n) 𝕜,
      (1 / 2 : ℝ) • (A + Aᴴ) ≤
        (U : Matrix (Fin n) (Fin n) 𝕜) * CFC.abs A * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  set H : Matrix (Fin n) (Fin n) 𝕜 := (1 / 2 : ℝ) • (A + Aᴴ)
  set hH : H.IsHermitian := isHermitian_half_add_conjTranspose A
  set hAbs : (CFC.abs A).IsHermitian := isHermitian_abs A
  have heig_le : ∀ i : Fin n, hH.eigenvalues i ≤ hAbs.eigenvalues i := fun i ↦ by
    let j : Fin (Fintype.card (Fin n)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) :
        Fin (Fintype.card (Fin n)) ≃ Fin n).symm i
    let k : Fin n := (finCongr (Fintype.card_fin n).symm).symm j
    have hk' : finCongr (Fintype.card_fin n).symm k = j := Equiv.apply_symm_apply _ j
    rw [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues]
    change hH.eigenvalues₀ j ≤ hAbs.eigenvalues₀ j
    rw [← singularValues_toEuclideanLin_eq_eigenvalues₀_abs A j, ← hk']
    exact eigenvalues₀_half_add_conjTranspose_le_singularValues A k
  have hdiag_le :
      diagonal (fun i : Fin n ↦ (hH.eigenvalues i : 𝕜)) ≤
        diagonal (fun i : Fin n ↦ (hAbs.eigenvalues i : 𝕜)) := by
    rw [Matrix.le_iff]
    have hsub :
        diagonal (fun i : Fin n ↦ (hAbs.eigenvalues i : 𝕜)) -
          diagonal (fun i : Fin n ↦ (hH.eigenvalues i : 𝕜)) =
          diagonal (fun i : Fin n ↦ ((hAbs.eigenvalues i - hH.eigenvalues i : ℝ) : 𝕜)) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    rw [hsub]
    exact PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (heig_le i))
  set U_H := hH.eigenvectorUnitary
  set U_A := hAbs.eigenvectorUnitary
  have hH_spec : H = (U_H : Matrix (Fin n) (Fin n) 𝕜) *
      diagonal (fun i : Fin n ↦ (hH.eigenvalues i : 𝕜)) *
      (U_H : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    simpa [U_H, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hAbs_spec : CFC.abs A = (U_A : Matrix (Fin n) (Fin n) 𝕜) *
      diagonal (fun i : Fin n ↦ (hAbs.eigenvalues i : 𝕜)) *
      (U_A : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    simpa [U_A, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hAbs.spectral_theorem
  have hdiag_Abs :
      diagonal (fun i : Fin n ↦ (hAbs.eigenvalues i : 𝕜)) =
        (U_A : Matrix (Fin n) (Fin n) 𝕜)ᴴ * CFC.abs A * (U_A : Matrix (Fin n) (Fin n) 𝕜) := by
    conv_rhs => rw [hAbs_spec]
    calc diagonal (fun i : Fin n ↦ (hAbs.eigenvalues i : 𝕜))
        = ((U_A : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U_A : Matrix (Fin n) (Fin n) 𝕜)) *
            diagonal (fun i : Fin n ↦ (hAbs.eigenvalues i : 𝕜)) *
            ((U_A : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U_A : Matrix (Fin n) (Fin n) 𝕜)) := by
          rw [conjTranspose_mul_unitary_coe U_A, Matrix.one_mul, Matrix.mul_one]
      _ = (U_A : Matrix (Fin n) (Fin n) 𝕜)ᴴ * ((U_A : Matrix (Fin n) (Fin n) 𝕜) *
            diagonal (fun i : Fin n ↦ (hAbs.eigenvalues i : 𝕜)) *
            (U_A : Matrix (Fin n) (Fin n) 𝕜)ᴴ) * (U_A : Matrix (Fin n) (Fin n) 𝕜) := by
          simp only [Matrix.mul_assoc]
  refine ⟨U_H * star U_A, ?_⟩; rw [Matrix.le_iff] at hdiag_le ⊢
  have hconj := hdiag_le.mul_mul_conjTranspose_same (U_H : Matrix (Fin n) (Fin n) 𝕜)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← hH_spec, hdiag_Abs] at hconj
  have hrhs : (U_H : Matrix (Fin n) (Fin n) 𝕜) *
      ((U_A : Matrix (Fin n) (Fin n) 𝕜)ᴴ * CFC.abs A * (U_A : Matrix (Fin n) (Fin n) 𝕜)) *
      (U_H : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
      ((U_H * star U_A : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * CFC.abs A *
        ((U_H * star U_A : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  rwa [hrhs] at hconj

/-- **Thompson's matrix triangle inequality**: for all `A, B : Matrix (Fin n) (Fin n) 𝕜`, there
exist unitary matrices `U, V` such that
`CFC.abs (A + B) ≤ U * CFC.abs A * Uᴴ + V * CFC.abs B * Vᴴ`. -/
theorem exists_unitary_abs_add_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ U V : unitaryGroup (Fin n) 𝕜,
      CFC.abs (A + B) ≤
        (U : Matrix (Fin n) (Fin n) 𝕜) * CFC.abs A * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ +
        (V : Matrix (Fin n) (Fin n) 𝕜) * CFC.abs B * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  obtain ⟨W, hW⟩ := exists_unitary_mul_eq_abs (A + B)
  obtain ⟨U, hU⟩ := exists_unitary_realPart_le_conj_abs ((W : Matrix (Fin n) (Fin n) 𝕜) * A)
  obtain ⟨V, hV⟩ := exists_unitary_realPart_le_conj_abs ((W : Matrix (Fin n) (Fin n) 𝕜) * B)
  rw [abs_unitary_mul] at hU hV; refine ⟨U, V, ?_⟩
  have hsplit : CFC.abs (A + B) =
      (1 / 2 : ℝ) • ((W : Matrix (Fin n) (Fin n) 𝕜) * A +
        ((W : Matrix (Fin n) (Fin n) 𝕜) * A)ᴴ) +
      (1 / 2 : ℝ) • ((W : Matrix (Fin n) (Fin n) 𝕜) * B +
        ((W : Matrix (Fin n) (Fin n) 𝕜) * B)ᴴ) := by
    have habs_herm : CFC.abs (A + B) = (1 / 2 : ℝ) • (CFC.abs (A + B) + (CFC.abs (A + B))ᴴ) :=
      (isHermitian_abs (A + B)).realPart_eq.symm
    rw [habs_herm, ← hW, Matrix.mul_add, conjTranspose_add, smul_add]
    simp only [smul_add]; abel
  rw [hsplit]; exact add_le_add hU hV

end ThompsonTriangular

end Matrix
