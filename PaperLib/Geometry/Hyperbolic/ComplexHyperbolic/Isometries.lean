/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.MetricSpace.IsometricSMul

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Indefinite Unitary Group `U(2, 1)`, Projective Actions, and Heisenberg Isometries

This module formalizes the indefinite unitary group $\mathrm{U}(2, 1)$ and projective unitary group
$\mathrm{PU}(2, 1)$ preserving the signature-$(2, 1)$ Hermitian form $J_{2,1}$, their faithful
projective actions on $\mathbb{P}(\mathbb{C}^3)$, $\mathbf{H}^2_{\mathbb{C}}$, and
$\partial \mathbf{H}^2_{\mathbb{C}}$, and the Heisenberg isometry subgroup
$\mathrm{Isom}(\mathfrak{N})$ together with its exact projection sequence onto
$\mathrm{Isom}^+(\mathbb{C})$ and unique dilation-isometry factorization of the stabilizer of
$q_\infty$.

## Main definitions

- `PaperLib.ComplexHyperbolic.U21`, `PaperLib.ComplexHyperbolic.U21.mat`,
  `PaperLib.ComplexHyperbolic.U21.ofMatrix`, `PaperLib.ComplexHyperbolic.U21.scalar`,
  `PaperLib.ComplexHyperbolic.PU21`, `PaperLib.ComplexHyperbolic.PU21.mk`: indefinite unitary and
  projective unitary groups and their canonical projective `MulAction` instances.
- `PaperLib.ComplexHyperbolic.heisenbergTrans`, `PaperLib.ComplexHyperbolic.heisenbergRot`,
  `PaperLib.ComplexHyperbolic.heisenbergDil`, `PaperLib.ComplexHyperbolic.isomHeisMat`,
  `PaperLib.ComplexHyperbolic.IsomHeisenberg`, `PaperLib.ComplexHyperbolic.IsomC`,
  `PaperLib.ComplexHyperbolic.piStar`: Heisenberg translations, rotations, dilations, Heisenberg
  and Euclidean isometry groups, and the horizontal projection homomorphism.

## Main results

- `PaperLib.ComplexHyperbolic.U21.inv_val_eq`,
  `PaperLib.ComplexHyperbolic.U21.mul_J21_conjTranspose`,
  `PaperLib.ComplexHyperbolic.U21.hermForm_mulVec`,
  `PaperLib.ComplexHyperbolic.U21.mem_center_iff`,
  `PaperLib.ComplexHyperbolic.PU21.mk_eq_mk_iff`: unitary identities, center classification, and
  quotient equality criterion.
- `PaperLib.ComplexHyperbolic.instFaithfulSMulPU21Boundary`,
  `PaperLib.ComplexHyperbolic.instFaithfulSMulPU21Plane`,
  `PaperLib.ComplexHyperbolic.instFaithfulSMulPU21Proj`: faithfulness of the projective actions.
- `PaperLib.ComplexHyperbolic.cyganDist_smul`, `PaperLib.ComplexHyperbolic.piStar_surjective`,
  `PaperLib.ComplexHyperbolic.mem_ker_piStar_iff`,
  `PaperLib.ComplexHyperbolic.stabInfPU_factorization`: Cygan isometry property, exact projection
  sequence of $\mathrm{Isom}(\mathfrak{N})$, and unique dilation-isometry factorization of the
  cusp stabilizer.

## References

- W. M. Goldman (1999), *Complex Hyperbolic Geometry*, Oxford University Press,
  ISBN `0-19-853793-X`.
- G. D. Mostow (1980), "On a remarkable class of polyhedra in complex hyperbolic space",
  *Pacific J. Math.* 86(1), 171–276, DOI `10.2140/pjm.1980.86.171`.
* Tiehong Zhao, *Generators for the Euclidean Picard Modular Groups*, arXiv:1006.3331 (2010)
  (source licensed under CC-PDDC).

## Tags

indefinite unitary group, projective unitary group, Heisenberg isometries, cusp stabilizer
-/

public section

open scoped ComplexConjugate LinearAlgebra.Projectivization Matrix

namespace PaperLib.ComplexHyperbolic

private lemma star_coe_mul_coe (u : Circle) : star (u : ℂ) * (u : ℂ) = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

private lemma conj_coe_mul_coe (u : Circle) : (starRingEnd ℂ) (u : ℂ) * (u : ℂ) = 1 :=
  star_coe_mul_coe u

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-! ### Indefinite Unitary Group `U(2, 1)` and Projective Unitary Group `PU(2, 1)` -/

section UnitaryGroup

/-- The indefinite unitary group $U(2, 1) \le GL_3(\mathbb{C})$ preserving the signature-$(2, 1)$
Hermitian matrix $J_{2,1}$: $M^* J_{2,1} M = J_{2,1}$. -/
@[expose] def U21 : Subgroup (GL (Fin 3) ℂ) where
  carrier :=
    { M : GL (Fin 3) ℂ |
      (M : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * J21 * (M : Matrix (Fin 3) (Fin 3) ℂ) = J21 }
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change ((A * B : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * J21 *
        ((A * B : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = J21
    rw [Units.val_mul, Matrix.conjTranspose_mul]
    calc (B : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * (A : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * J21 *
            ((A : Matrix (Fin 3) (Fin 3) ℂ) * (B : Matrix (Fin 3) (Fin 3) ℂ))
        = (B : Matrix (Fin 3) (Fin 3) ℂ)ᴴ *
            ((A : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * J21 * (A : Matrix (Fin 3) (Fin 3) ℂ)) *
            (B : Matrix (Fin 3) (Fin 3) ℂ) := by simp only [Matrix.mul_assoc]
      _ = J21 := by rw [hA, hB]
  inv_mem' {A} hA := by
    let M : Matrix (Fin 3) (Fin 3) ℂ := (A : GL (Fin 3) ℂ)
    let Mi : Matrix (Fin 3) (Fin 3) ℂ := (A⁻¹ : GL (Fin 3) ℂ)
    change Miᴴ * J21 * Mi = J21
    have hmul : M * Mi = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hconj : Miᴴ * Mᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hmul, Matrix.conjTranspose_one]
    calc Miᴴ * J21 * Mi = Miᴴ * (Mᴴ * J21 * M) * Mi := by rw [hA]
      _ = (Miᴴ * Mᴴ) * J21 * (M * Mi) := by simp only [Matrix.mul_assoc]
      _ = J21 := by rw [hconj, hmul, Matrix.one_mul, Matrix.mul_one]

theorem U21_def :
    (U21 : Set (GL (Fin 3) ℂ)) =
      { M : GL (Fin 3) ℂ |
        (M : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * J21 * (M : Matrix (Fin 3) (Fin 3) ℂ) = J21 } := rfl

/-- Membership characterization for `U21`: $M \in U(2, 1) \iff M^* J_{2,1} M = J_{2,1}$. -/
@[simp, grind =] theorem mem_U21_iff {M : GL (Fin 3) ℂ} :
    M ∈ U21 ↔
      (M : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * J21 * (M : Matrix (Fin 3) (Fin 3) ℂ) = J21 := Iff.rfl

namespace U21

/-- Underlying $3 \times 3$ complex matrix of an element of `U21`. -/
abbrev mat (M : U21) : Matrix (Fin 3) (Fin 3) ℂ := ((M : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)

theorem mat_one : mat (1 : U21) = 1 := rfl

theorem mat_mul (A B : U21) : mat (A * B) = mat A * mat B := rfl

/-- Left unitary relation $M^* J_{2,1} M = J_{2,1}$ for $M \in U(2, 1)$. -/
theorem conjTranspose_mul_J21_mul (M : U21) : (mat M)ᴴ * J21 * mat M = J21 := M.property

/-- Explicit inverse formula in `U21`: $M^{-1} = J_{2,1} M^* J_{2,1}$. -/
theorem inv_val_eq (M : U21) : mat M⁻¹ = J21 * (mat M)ᴴ * J21 := by
  have h1 : (J21 * (mat M)ᴴ * J21) * mat M = 1 := by
    calc (J21 * (mat M)ᴴ * J21) * mat M = J21 * ((mat M)ᴴ * J21 * mat M) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [conjTranspose_mul_J21_mul, J21_mul_J21]
  have h2 : mat M * mat M⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel, mat_one]
  calc mat M⁻¹ = ((J21 * (mat M)ᴴ * J21) * mat M) * mat M⁻¹ := by rw [h1, Matrix.one_mul]
    _ = J21 * (mat M)ᴴ * J21 := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

/-- Construct an element of `U21` from a $3 \times 3$ complex matrix satisfying
$M^* J_{2,1} M = J_{2,1}$. -/
@[expose] def ofMatrix (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : Mᴴ * J21 * M = J21) : U21 :=
  have hleft : (J21 * Mᴴ * J21) * M = 1 := by
    calc (J21 * Mᴴ * J21) * M = J21 * (Mᴴ * J21 * M) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM, J21_mul_J21]
  ⟨⟨M, J21 * Mᴴ * J21, mul_eq_one_comm.mp hleft, hleft⟩, hM⟩

@[simp, grind =] theorem ofMatrix_val (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : Mᴴ * J21 * M = J21) :
    ((ofMatrix M hM : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = M := rfl

/-- Right-sided unitary identity: $M J_{2,1} M^* = J_{2,1}$ for every $M \in U(2, 1)$. -/
theorem mul_J21_conjTranspose (M : U21) :
    ((M : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * J21 *
      ((M : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = J21 := by
  have hinv : mat M * (J21 * (mat M)ᴴ * J21) = 1 := by
    rw [← inv_val_eq, ← mat_mul, mul_inv_cancel, mat_one]
  calc mat M * J21 * (mat M)ᴴ = (mat M * (J21 * (mat M)ᴴ * J21)) * J21 := by
        simp only [Matrix.mul_assoc, J21_mul_J21, Matrix.mul_one]
    _ = J21 := by rw [hinv, Matrix.one_mul]

/-- Every $M \in U(2, 1)$ preserves `hermForm`:
$\langle M z, M w \rangle_{2,1} = \langle z, w \rangle_{2,1}$. -/
@[simp] theorem hermForm_mulVec (M : U21) (z w : Fin 3 → ℂ) :
    hermForm (mat M *ᵥ z) (mat M *ᵥ w) = hermForm z w := by
  have hstar : star (mat M *ᵥ w) = (mat M)ᴴᵀ *ᵥ star w := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hMJ : (mat M)ᵀ * J21 * (mat M)ᴴᵀ = J21 := by
    have h := congrArg Matrix.transpose (conjTranspose_mul_J21_mul M)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, J21_transpose] at h
    simpa only [Matrix.mul_assoc] using h
  rw [hermForm_def, hermForm_def, hstar, Matrix.mulVec_mulVec]
  calc
    (mat M *ᵥ z) ⬝ᵥ ((J21 * (mat M)ᴴᵀ) *ᵥ star w)
      = ((z ᵥ* (mat M)ᵀ) ᵥ* (J21 * (mat M)ᴴᵀ)) ⬝ᵥ star w := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = z ⬝ᵥ (J21 *ᵥ star w) := by
        rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hMJ, Matrix.dotProduct_mulVec]

/-- Every $M \in U(2, 1)$ preserves `hermQuad`: $Q(M z) = Q(z)$. -/
@[simp] theorem hermQuad_mulVec (M : U21) (z : Fin 3 → ℂ) :
    hermQuad (mat M *ᵥ z) = hermQuad z := by
  rw [hermQuad_def, hermQuad_def, hermForm_mulVec]

/-- Adjoint identity for `hermForm` and `U21`:
$\langle M z, w \rangle = \langle z, M^{-1} w \rangle$. -/
theorem hermForm_mulVec_left (M : U21) (z w : Fin 3 → ℂ) :
    hermForm (mat M *ᵥ z) w = hermForm z (mat M⁻¹ *ᵥ w) := by
  have h := hermForm_mulVec M z (mat M⁻¹ *ᵥ w)
  rw [Matrix.mulVec_mulVec, ← mat_mul, mul_inv_cancel, mat_one, Matrix.one_mulVec] at h
  exact h

/-- Scalar embedding `Circle →* U21` sending $u \mapsto u I_3$. -/
@[expose] def scalar : Circle →* U21 where
  toFun u := ofMatrix ((u : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm, star_coe_mul_coe, one_smul])
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change ((1 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1; simp
  map_mul' u v := by
    apply Subtype.ext; apply Units.ext
    change (((u * v : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      ((u : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * ((v : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    rw [Circle.coe_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]

theorem scalar_def (u : Circle) :
    mat (scalar u) = (u : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := rfl

@[simp, grind =] theorem scalar_apply (u : Circle) (i j : Fin 3) :
    mat (scalar u) i j = if i = j then (u : ℂ) else 0 := by
  rw [scalar_def, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Injectivity of the scalar embedding `U21.scalar`. -/
theorem scalar_injective : Function.Injective scalar := fun u v huv ↦ by
  have h00 := congrArg (fun M : U21 ↦ mat M 0 0) huv
  simp only [scalar_apply, ↓reduceIte] at h00
  exact Circle.coe_injective h00

/-- Diagonal matrix $\mathrm{diag}(r, 1, r^{-1})$ preserves $J_{2,1}$ for $r \ne 0$. -/
theorem diag_mem_U21 {r : ℝ} (hr : r ≠ 0) :
    let D : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦
        if i = j then (if i = 0 then (r : ℂ) else if i = 1 then 1 else ((r⁻¹ : ℝ) : ℂ)) else 0
    Dᴴ * J21 * D = J21 := by
  intro D; have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply, hrC]

/-- The center of `U21` consists precisely of unit-modulus scalar matrices `U21.scalar u`. -/
theorem mem_center_iff {M : U21} :
    M ∈ Subgroup.center U21 ↔ ∃ u : Circle, M = scalar u := by
  constructor
  · intro hM
    have hcomm : ∀ N : U21, mat N * mat M = mat M * mat N := fun N ↦
      congrArg mat (Subgroup.mem_center_iff.mp hM N)
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
      if i = j then (if i = 0 then (2 : ℂ) else if i = 1 then 1 else ((2⁻¹ : ℝ) : ℂ)) else 0
    have hD : Dᴴ * J21 * D = J21 := by simpa [D] using diag_mem_U21 (r := 2) (by norm_num)
    have hMD := hcomm (ofMatrix D hD)
    have hzero : ∀ {a x : ℂ}, a ≠ 0 → a * x = 0 → x = 0 :=
      fun ha hx ↦ (mul_eq_zero.mp hx).resolve_left ha
    have h01 : mat M 0 1 = 0 := by
      have h : 2 * mat M 0 1 = mat M 0 1 := by
        simpa [D, Matrix.mul_apply] using congrFun (congrFun hMD 0) 1
      linear_combination h
    have h02 : mat M 0 2 = 0 := hzero (a := (2 : ℂ) - 2⁻¹) (by norm_num) <| by
      have h : 2 * mat M 0 2 = mat M 0 2 * (2 : ℂ)⁻¹ := by
        simpa [D, Matrix.mul_apply] using congrFun (congrFun hMD 0) 2
      linear_combination h
    have h10 : mat M 1 0 = 0 := by
      have h : mat M 1 0 = mat M 1 0 * 2 := by
        simpa [D, Matrix.mul_apply] using congrFun (congrFun hMD 1) 0
      linear_combination -h
    have h12 : mat M 1 2 = 0 := hzero (a := (1 : ℂ) - 2⁻¹) (by norm_num) <| by
      have h : mat M 1 2 = mat M 1 2 * (2 : ℂ)⁻¹ := by
        simpa [D, Matrix.mul_apply] using congrFun (congrFun hMD 1) 2
      linear_combination h
    have h20 : mat M 2 0 = 0 := hzero (a := (2 : ℂ)⁻¹ - 2) (by norm_num) <| by
      have h : (2 : ℂ)⁻¹ * mat M 2 0 = mat M 2 0 * 2 := by
        simpa [D, Matrix.mul_apply] using congrFun (congrFun hMD 2) 0
      linear_combination h
    have h21 : mat M 2 1 = 0 := hzero (a := (2 : ℂ)⁻¹ - 1) (by norm_num) <| by
      have h : (2 : ℂ)⁻¹ * mat M 2 1 = mat M 2 1 := by
        simpa [D, Matrix.mul_apply] using congrFun (congrFun hMD 2) 1
      linear_combination h
    let T : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -((2⁻¹ : ℝ) : ℂ)
      | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 1
    have hT : Tᴴ * J21 * T = J21 := by
      ext i j; fin_cases i <;> fin_cases j
      all_goals first
        | (simp [T, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
            J21_apply]; done)
        | (suffices -(2 : ℂ)⁻¹ + 1 + -(2 : ℂ)⁻¹ = 0 by
            simpa [T, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
              J21_apply, map_ofNat] using this
           norm_num)
    have hMT := hcomm (ofMatrix T hT)
    have hd01 : mat M 0 0 = mat M 1 1 := by
      have h : -mat M 1 1 = -mat M 0 0 := by
        simpa [T, Matrix.mul_apply, Fin.sum_univ_three, h01, h02, h21] using
          congrFun (congrFun hMT 0) 1
      exact neg_inj.mp h.symm
    have hd12 : mat M 1 1 = mat M 2 2 := by
      have h : mat M 2 2 = mat M 1 1 := by
        simpa [T, Matrix.mul_apply, Fin.sum_univ_three, h10, h12] using
          congrFun (congrFun hMT 1) 2
      exact h.symm
    have hunit : (starRingEnd ℂ) (mat M 1 1) * mat M 1 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply, h01, h21]
        using congrFun (congrFun (conjTranspose_mul_J21_mul M) 1) 1
    have hnorm : ‖mat M 1 1‖ = 1 := by
      have hre := congrArg Complex.re hunit
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re]
        at hre
      nlinarith [norm_nonneg (mat M 1 1)]
    let u : Circle := ⟨mat M 1 1, mem_sphere_zero_iff_norm.mpr hnorm⟩
    refine ⟨u, ?_⟩
    apply Subtype.ext; apply Units.ext
    change mat M = (u : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u, h01, h02, h10, h12, h20, h21, hd01, hd12]
  · rintro ⟨u, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun N ↦ ?_
    apply Subtype.ext; apply Units.ext
    change mat (N * scalar u) = mat (scalar u * N)
    rw [mat_mul, mat_mul, scalar_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]

end U21

/-- The projective indefinite unitary group $PU(2, 1) = U(2, 1) / Z(U(2, 1))$. -/
abbrev PU21 : Type := U21 ⧸ Subgroup.center U21

namespace PU21

/-- Canonical quotient homomorphism $U(2, 1) \to PU(2, 1)$. -/
@[expose] def mk : U21 →* PU21 := QuotientGroup.mk' (Subgroup.center U21)

theorem mk_def (M : U21) : mk M = QuotientGroup.mk' (Subgroup.center U21) M := rfl

/-- Surjectivity of the quotient map `PU21.mk`. -/
theorem mk_surjective : Function.Surjective mk := QuotientGroup.mk'_surjective _

/-- Equality criterion in `PU21`: $[M_1] = [M_2] \iff \exists u \in S^1,\; M_2 = M_1 \cdot u I_3$.
-/
theorem mk_eq_mk_iff {M₁ M₂ : U21} :
    mk M₁ = mk M₂ ↔ ∃ u : Circle, M₂ = M₁ * U21.scalar u := by
  change (M₁ : PU21) = (M₂ : PU21) ↔ _
  rw [QuotientGroup.eq, U21.mem_center_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rw [← hu, mul_inv_cancel_left]⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, by rw [hu, inv_mul_cancel_left]⟩⟩

end PU21

/-! ### Projective Actions of `U(2, 1)` and `PU(2, 1)` -/

/-- $\mathbb{C}$-linear action of `M : U21` on $\mathbb{C}^3$ via `Matrix.toLin'`. -/
@[expose] def U21.toLin (M : U21) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := Matrix.toLin' (U21.mat M)

/-- Injectivity of the linear action of `M : U21` on $\mathbb{C}^3$. -/
theorem U21.toLin_injective (M : U21) : Function.Injective (U21.toLin M) := fun x y h ↦ by
  have := congrArg (U21.mat M⁻¹ *ᵥ ·) (show U21.mat M *ᵥ x = U21.mat M *ᵥ y from h)
  simpa only [Matrix.mulVec_mulVec, ← U21.mat_mul, inv_mul_cancel, U21.mat_one,
    Matrix.one_mulVec] using this

/-- Every `M : U21` maps nonzero vectors in $\mathbb{C}^3$ to nonzero vectors. -/
theorem U21.mulVec_ne_zero (M : U21) {z : Fin 3 → ℂ} (hz : z ≠ 0) : U21.mat M *ᵥ z ≠ 0 :=
  fun h ↦ hz (U21.toLin_injective M (by simpa [U21.toLin] using h))

/-- Canonical projective action of `U21` on $\mathbb{P}(\mathbb{C}^3)$. -/
noncomputable instance instMulActionU21Proj : MulAction U21 (ℙ ℂ (Fin 3 → ℂ)) where
  smul M p := Projectivization.map (U21.toLin M) (U21.toLin_injective M) p
  one_smul p := by
    induction p using Projectivization.ind with
    | h z hz =>
      change Projectivization.mk ℂ (U21.mat 1 *ᵥ z) _ = Projectivization.mk ℂ z hz
      simp [U21.mat_one]
  mul_smul A B p := by
    induction p using Projectivization.ind with
    | h z hz =>
      change Projectivization.mk ℂ (U21.mat (A * B) *ᵥ z) _ =
        Projectivization.mk ℂ (U21.mat A *ᵥ (U21.mat B *ᵥ z)) _
      simp [U21.mat_mul, Matrix.mulVec_mulVec]

@[simp] theorem U21_smul_mk (M : U21) (z : Fin 3 → ℂ) (hz : z ≠ 0) :
    M • Projectivization.mk ℂ z hz =
      Projectivization.mk ℂ (U21.mat M *ᵥ z) (U21.mulVec_ne_zero M hz) := rfl

/-- Elements of `U21` preserve `IsNegativeLine`. -/
theorem U21_smul_isNegativeLine (M : U21) {p : ℙ ℂ (Fin 3 → ℂ)}
    (hp : IsNegativeLine p) : IsNegativeLine (M • p) := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [U21_smul_mk, isNegativeLine_mk_iff, U21.hermQuad_mulVec]
    exact (isNegativeLine_mk_iff z hz).mp hp

/-- Elements of `U21` preserve `IsNullLine`. -/
theorem U21_smul_isNullLine (M : U21) {p : ℙ ℂ (Fin 3 → ℂ)}
    (hp : IsNullLine p) : IsNullLine (M • p) := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [U21_smul_mk, isNullLine_mk_iff, U21.hermQuad_mulVec]
    exact (isNullLine_mk_iff z hz).mp hp

/-- Canonical action of `U21` on the complex hyperbolic plane `Plane`. -/
noncomputable instance instMulActionU21Plane : MulAction U21 Plane where
  smul M p := ⟨M • p.val, U21_smul_isNegativeLine M p.property⟩
  one_smul p := Subtype.ext (one_smul U21 p.val)
  mul_smul A B p := Subtype.ext (mul_smul A B p.val)

/-- Canonical action of `U21` on the ideal boundary `Boundary`. -/
noncomputable instance instMulActionU21Boundary : MulAction U21 Boundary where
  smul M p := ⟨M • p.val, U21_smul_isNullLine M p.property⟩
  one_smul p := Subtype.ext (one_smul U21 p.val)
  mul_smul A B p := Subtype.ext (mul_smul A B p.val)

@[simp] theorem U21_smul_plane_val (M : U21) (p : Plane) : (M • p).val = M • p.val := rfl

@[simp] theorem U21_smul_boundary_val (M : U21) (p : Boundary) : (M • p).val = M • p.val := rfl

/-- Scalar matrices act trivially on $\mathbb{P}(\mathbb{C}^3)$. -/
theorem scalar_smul_proj (u : Circle) (p : ℙ ℂ (Fin 3 → ℂ)) : U21.scalar u • p = p := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [U21_smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨(u : ℂ), by rw [U21.scalar_def, Matrix.smul_mulVec, Matrix.one_mulVec]⟩

/-- Canonical projective action of `PU21` on $\mathbb{P}(\mathbb{C}^3)$, descending from `U21`. -/
noncomputable instance instMulActionPU21Proj : MulAction PU21 (ℙ ℂ (Fin 3 → ℂ)) where
  smul G p := Quotient.liftOn' G (fun M ↦ M • p) fun A B hAB ↦ by
    obtain ⟨u, rfl⟩ := PU21.mk_eq_mk_iff.mp (Quotient.sound' hAB : PU21.mk A = PU21.mk B)
    rw [mul_smul, scalar_smul_proj]
  one_smul p := one_smul U21 p
  mul_smul G₁ G₂ p := by
    obtain ⟨A, rfl⟩ := PU21.mk_surjective G₁
    obtain ⟨B, rfl⟩ := PU21.mk_surjective G₂
    exact mul_smul A B p

theorem PU21_mk_smul_proj (M : U21) (p : ℙ ℂ (Fin 3 → ℂ)) : PU21.mk M • p = M • p := rfl

@[simp] theorem PU21_mk_smul_mk (M : U21) (z : Fin 3 → ℂ) (hz : z ≠ 0) :
    PU21.mk M • Projectivization.mk ℂ z hz =
      Projectivization.mk ℂ (U21.mat M *ᵥ z) (U21.mulVec_ne_zero M hz) := rfl

/-- Elements of `PU21` preserve `IsNegativeLine`. -/
theorem PU21_smul_isNegativeLine (G : PU21) {p : ℙ ℂ (Fin 3 → ℂ)}
    (hp : IsNegativeLine p) : IsNegativeLine (G • p) := by
  obtain ⟨M, rfl⟩ := PU21.mk_surjective G; exact U21_smul_isNegativeLine M hp

/-- Elements of `PU21` preserve `IsNullLine`. -/
theorem PU21_smul_isNullLine (G : PU21) {p : ℙ ℂ (Fin 3 → ℂ)}
    (hp : IsNullLine p) : IsNullLine (G • p) := by
  obtain ⟨M, rfl⟩ := PU21.mk_surjective G; exact U21_smul_isNullLine M hp

/-- Canonical action of `PU21` on the complex hyperbolic plane `Plane`. -/
noncomputable instance instMulActionPU21Plane : MulAction PU21 Plane where
  smul G p := ⟨G • p.val, PU21_smul_isNegativeLine G p.property⟩
  one_smul p := Subtype.ext (one_smul PU21 p.val)
  mul_smul G₁ G₂ p := Subtype.ext (mul_smul G₁ G₂ p.val)

/-- Canonical action of `PU21` on the ideal boundary `Boundary`. -/
noncomputable instance instMulActionPU21Boundary : MulAction PU21 Boundary where
  smul G p := ⟨G • p.val, PU21_smul_isNullLine G p.property⟩
  one_smul p := Subtype.ext (one_smul PU21 p.val)
  mul_smul G₁ G₂ p := Subtype.ext (mul_smul G₁ G₂ p.val)

@[simp] theorem PU21_smul_plane_val (G : PU21) (p : Plane) : (G • p).val = G • p.val := rfl

@[simp] theorem PU21_smul_boundary_val (G : PU21) (p : Boundary) : (G • p).val = G • p.val := rfl

theorem PU21_mk_smul_plane (M : U21) (p : Plane) : PU21.mk M • p = M • p := rfl

theorem PU21_mk_smul_boundary (M : U21) (p : Boundary) : PU21.mk M • p = M • p := rfl

private lemma mat_eq_smul_one_of_five_lines {M : Matrix (Fin 3) (Fin 3) ℂ} {x₀ y₀ : ℂ}
    (hx₀ : x₀ ≠ 0)
    (h1 : ∃ a : ℂ, a • ![x₀, 0, 1] = M *ᵥ ![x₀, 0, 1])
    (h2 : ∃ a : ℂ, a • ![2 * x₀, 0, 1] = M *ᵥ ![2 * x₀, 0, 1])
    (h4 : ∃ a : ℂ, a • ![4 * x₀, 0, 1] = M *ᵥ ![4 * x₀, 0, 1])
    (hp : ∃ b : ℂ, b • ![y₀, 1, 1] = M *ᵥ ![y₀, 1, 1])
    (hm : ∃ b : ℂ, b • ![y₀, -1, 1] = M *ᵥ ![y₀, -1, 1]) :
    M = M 2 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have vec_eq : ∀ {a x y : ℂ}, a • ![x, y, 1] = M *ᵥ ![x, y, 1] →
      a * x = M 0 0 * x + M 0 1 * y + M 0 2 ∧
      a * y = M 1 0 * x + M 1 1 * y + M 1 2 ∧
      a = M 2 0 * x + M 2 1 * y + M 2 2 := fun {a x y} heq ↦
    ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun heq 0,
     by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun heq 1,
     by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun heq 2⟩
  obtain ⟨a₁, ha₁⟩ := h1; obtain ⟨e10, e11, e12⟩ := vec_eq ha₁
  obtain ⟨a₂, ha₂⟩ := h2; obtain ⟨e20, e21, e22⟩ := vec_eq ha₂
  obtain ⟨a₄, ha₄⟩ := h4; obtain ⟨e40, _, e42⟩ := vec_eq ha₄
  have h10_zero : M 1 0 = 0 := by
    have hmul : M 1 0 * x₀ = 0 := by linear_combination e11 - e21
    exact (mul_eq_zero.mp hmul).resolve_right hx₀
  have h12_zero : M 1 2 = 0 := by linear_combination -e11 - x₀ * h10_zero
  have h20_zero : M 2 0 = 0 := by
    have hmul : M 2 0 * (6 * x₀ ^ 2) = 0 := by
      linear_combination (2 * e10 - 2 * x₀ * e12) - 3 * (e20 - 2 * x₀ * e22) +
        (e40 - 4 * x₀ * e42)
    have h6 : (6 : ℂ) * x₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₀)
    exact (mul_eq_zero.mp hmul).resolve_right h6
  have h00_eq : M 0 0 = M 2 2 := by
    have hmul : (M 2 2 - M 0 0) * x₀ = 0 := by
      linear_combination (e20 - 2 * x₀ * e22) - (e10 - x₀ * e12) - 3 * x₀ ^ 2 * h20_zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx₀)).symm
  have h02_zero : M 0 2 = 0 := by
    linear_combination -e10 + x₀ * e12 + x₀ ^ 2 * h20_zero - x₀ * h00_eq
  obtain ⟨b₁, hb₁⟩ := hp; obtain ⟨ep0, ep1, ep2⟩ := vec_eq hb₁
  obtain ⟨b₂, hb₂⟩ := hm; obtain ⟨_, em1, em2⟩ := vec_eq hb₂
  simp only [h10_zero, h12_zero, h20_zero, h02_zero, h00_eq, zero_mul, add_zero,
    zero_add] at ep0 ep1 ep2 em1 em2
  have h21_zero : M 2 1 = 0 := by linear_combination (-ep2 + em2 + ep1 + em1) / 2
  have h11_eq : M 1 1 = M 2 2 := by linear_combination -ep1 + ep2 + h21_zero
  have h01_zero : M 0 1 = 0 := by linear_combination -ep0 + y₀ * ep2 + y₀ * h21_zero
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [h00_eq, h01_zero, h02_zero, h10_zero, h11_eq, h12_zero, h20_zero, h21_zero]

private lemma mk_eq_one_of_mat_eq_smul_one {M : U21} {c : ℂ}
    (hM : U21.mat M = c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) : PU21.mk M = 1 := by
  have h11 := congrFun (congrFun (U21.conjTranspose_mul_J21_mul M) 1) 1
  rw [hM] at h11
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, J21_apply, smul_eq_mul, mul_one] at h11
  have hnorm_sq : ‖c‖ ^ 2 = 1 := by
    have hmul : c * star c = 1 := by simpa [mul_comm] using h11
    have hre := congrArg Complex.re hmul
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at hre
    exact hre
  have hnorm : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hMu : M = 1 * U21.scalar u := by
    apply Subtype.ext; apply Units.ext
    simpa [U21.mat_mul, U21.mat_one, U21.scalar_def] using hM
  exact (PU21.mk_eq_mk_iff.mpr ⟨u, hMu⟩).symm.trans (map_one PU21.mk)

/-- `PU21` acts faithfully on the ideal boundary `Boundary` of the complex hyperbolic plane. -/
instance instFaithfulSMulPU21Boundary : FaithfulSMul PU21 Boundary where
  eq_of_smul_eq_smul {G₁ G₂} h := by
    obtain ⟨M, hM⟩ := PU21.mk_surjective (G₂⁻¹ * G₁)
    have hfix : ∀ p : Boundary, PU21.mk M • p = p := fun p ↦ by
      rw [hM, mul_smul, inv_smul_eq_iff, h p]
    have hhoro : ∀ (ζ : ℂ) (t : ℝ),
        ∃ a : ℂ, a • horoLift ζ t 0 = U21.mat M *ᵥ horoLift ζ t 0 := fun ζ t ↦ by
      let p : Boundary := ⟨Projectivization.mk ℂ (horoLift ζ t 0) (horoLift_ne_zero ζ t 0), by
        rw [isNullLine_mk_iff, hermQuad_horoLift, neg_zero]⟩
      have hp := congrArg Subtype.val (hfix p)
      rw [PU21_smul_boundary_val, PU21_mk_smul_mk, Projectivization.mk_eq_mk_iff'] at hp
      exact hp
    have hv : ∀ {ζ : ℂ} {t : ℝ} {x y : ℂ}, horoLift ζ t 0 = ![x, y, 1] →
        ∃ a : ℂ, a • ![x, y, 1] = U21.mat M *ᵥ ![x, y, 1] := fun {ζ t x y} heq ↦ by
      simpa [heq] using hhoro ζ t
    have hl : ∀ (ζ : ℂ) (t : ℝ) (x : ℂ),
        (-((‖ζ‖ ^ 2 + (0 : ℝ) : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2 = x →
        horoLift ζ t 0 = ![x, ζ, 1] := fun ζ t x hx ↦ by
      ext i; fin_cases i <;> [exact hx; rfl; rfl]
    have hscalar := mat_eq_smul_one_of_five_lines Complex.I_ne_zero
      (hv (hl 0 2 Complex.I (by norm_num)))
      (hv (hl 0 4 (2 * Complex.I) (by norm_num; ring)))
      (hv (hl 0 8 (4 * Complex.I) (by norm_num; ring)))
      (hv (hl 1 0 (-1 / 2) (by norm_num)))
      (hv (hl (-1) 0 (-1 / 2) (by norm_num)))
    have hone : G₂⁻¹ * G₁ = 1 := hM ▸ mk_eq_one_of_mat_eq_smul_one hscalar
    exact (inv_mul_eq_one.mp hone).symm

/-- `PU21` acts faithfully on the complex hyperbolic plane `Plane`. -/
instance instFaithfulSMulPU21Plane : FaithfulSMul PU21 Plane where
  eq_of_smul_eq_smul {G₁ G₂} h := by
    obtain ⟨M, hM⟩ := PU21.mk_surjective (G₂⁻¹ * G₁)
    have hfix : ∀ p : Plane, PU21.mk M • p = p := fun p ↦ by
      rw [hM, mul_smul, inv_smul_eq_iff, h p]
    have hhoro : ∀ (ζ : ℂ) {u : ℝ}, 0 < u →
        ∃ a : ℂ, a • horoLift ζ 0 u = U21.mat M *ᵥ horoLift ζ 0 u := fun ζ {u} hu ↦ by
      have hp := congrArg Subtype.val (hfix (horoPlane ζ 0 hu))
      rw [PU21_smul_plane_val, horoPlane_def, PU21_mk_smul_mk, Projectivization.mk_eq_mk_iff'] at hp
      exact hp
    have hv : ∀ {ζ : ℂ} {u : ℝ}, 0 < u → ∀ {x y : ℂ}, horoLift ζ 0 u = ![x, y, 1] →
        ∃ a : ℂ, a • ![x, y, 1] = U21.mat M *ᵥ ![x, y, 1] := fun {ζ u} hu {x y} heq ↦ by
      simpa [heq] using hhoro ζ hu
    have hl : ∀ (ζ : ℂ) (u : ℝ) (x : ℂ),
        (-((‖ζ‖ ^ 2 + u : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) / 2 = x →
        horoLift ζ 0 u = ![x, ζ, 1] := fun ζ u x hx ↦ by
      ext i; fin_cases i <;> [exact hx; rfl; rfl]
    have hscalar := mat_eq_smul_one_of_five_lines (show (-1 : ℂ) ≠ 0 by norm_num)
      (hv (by norm_num : (0 : ℝ) < 2) (hl 0 2 (-1) (by norm_num)))
      (hv (by norm_num : (0 : ℝ) < 4) (hl 0 4 (2 * (-1)) (by norm_num)))
      (hv (by norm_num : (0 : ℝ) < 8) (hl 0 8 (4 * (-1)) (by norm_num)))
      (hv (by norm_num : (0 : ℝ) < 1) (hl 1 1 (-1) (by norm_num)))
      (hv (by norm_num : (0 : ℝ) < 1) (hl (-1) 1 (-1) (by norm_num)))
    have hone : G₂⁻¹ * G₁ = 1 := hM ▸ mk_eq_one_of_mat_eq_smul_one hscalar
    exact (inv_mul_eq_one.mp hone).symm

/-- `PU21` acts faithfully on $\mathbb{P}(\mathbb{C}^3)$. -/
instance instFaithfulSMulPU21Proj : FaithfulSMul PU21 (ℙ ℂ (Fin 3 → ℂ)) where
  eq_of_smul_eq_smul h :=
    eq_of_smul_eq_smul (α := Boundary) fun p ↦ Subtype.ext (h p.val)

end UnitaryGroup

/-! ### Heisenberg Translations, Rotations, Dilations, `Isom(Heisenberg)`, and `Isom(ℂ)` -/

section HeisenbergIsometries

/-- Underlying $3 \times 3$ unipotent matrix of a left Heisenberg translation $T_{(\zeta, t)}$. -/
@[expose] noncomputable def heisenbergTransMat (h : Heisenberg) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -star h.zeta
    | 0, 2 => (-((‖h.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h.t : ℂ)) / 2
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => h.zeta
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

/-- Every left Heisenberg translation matrix preserves $J_{2,1}$. -/
theorem heisenbergTransMat_mem_U21 (h : Heisenberg) :
    (heisenbergTransMat h)ᴴ * J21 * heisenbergTransMat h = J21 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals first
    | (simp [heisenbergTransMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        J21_apply]; done)
    | (suffices (-((‖h.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h.t : ℂ)) / 2 +
          (starRingEnd ℂ) h.zeta * h.zeta +
          (-((‖h.zeta‖ ^ 2 : ℝ) : ℂ) + -(Complex.I * (h.t : ℂ))) / 2 = 0 by
        simpa [heisenbergTransMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          J21_apply, map_ofNat] using this
       rw [mul_comm ((starRingEnd ℂ) h.zeta) h.zeta, Complex.mul_conj, Complex.normSq_eq_norm_sq]
       ring)

private lemma horo_add_entry_eq (z₁ z₂ : ℂ) (t₁ t₂ u : ℝ) :
    (-((‖z₁‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t₁ : ℂ)) / 2 + -star z₁ * z₂ +
      (-((‖z₂‖ ^ 2 + u : ℝ) : ℂ) + Complex.I * (t₂ : ℂ)) / 2 =
      (-((‖z₁ + z₂‖ ^ 2 + u : ℝ) : ℂ) +
        Complex.I * ((t₁ + t₂ + 2 * (z₁ * star z₂).im : ℝ) : ℂ)) / 2 := by
  rw [norm_sq_eq_re_sq_add_im_sq z₁, norm_sq_eq_re_sq_add_im_sq z₂,
    norm_sq_eq_re_sq_add_im_sq (z₁ + z₂)]
  apply Complex.ext <;>
  · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im]; ring

/-- Left Heisenberg translation $T_{(\zeta, t)} \in U(2, 1)$ as a group homomorphism
`Heisenberg →* U21`. -/
@[expose] noncomputable def heisenbergTrans : Heisenberg →* U21 where
  toFun h := U21.ofMatrix (heisenbergTransMat h) (heisenbergTransMat_mem_U21 h)
  map_one' := by
    apply Subtype.ext; apply Units.ext; change heisenbergTransMat 1 = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [heisenbergTransMat]
  map_mul' h₁ h₂ := by
    apply Subtype.ext; apply Units.ext
    change heisenbergTransMat (h₁ * h₂) = heisenbergTransMat h₁ * heisenbergTransMat h₂
    ext i j; fin_cases i <;> fin_cases j
    · simp [heisenbergTransMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [heisenbergTransMat, Matrix.mul_apply, Fin.sum_univ_three]
    · have hkey := horo_add_entry_eq h₁.zeta h₂.zeta h₁.t h₂.t 0
      simp only [add_zero] at hkey
      simp only [heisenbergTransMat, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Heisenberg.zeta_mul, Heisenberg.t_mul, one_mul, mul_one]
      linear_combination -hkey
    all_goals first
      | (simp [heisenbergTransMat, Matrix.mul_apply, Fin.sum_univ_three]; done)
      | simp [heisenbergTransMat, Matrix.mul_apply, Fin.sum_univ_three, add_comm]

theorem heisenbergTrans_mat (h : Heisenberg) :
    U21.mat (heisenbergTrans h) = heisenbergTransMat h := rfl

@[simp, grind =] theorem heisenbergTrans_apply (h : Heisenberg) (i j : Fin 3) :
    U21.mat (heisenbergTrans h) i j = heisenbergTransMat h i j := rfl

/-- Action of `heisenbergTrans` on horospherical lifts:
$T_h \psi(\zeta, t, u) = \psi(h \cdot (\zeta, t), u)$. -/
@[simp] theorem heisenbergTrans_horoLift (h : Heisenberg) (ζ : ℂ) (t u : ℝ) :
    U21.mat (heisenbergTrans h) *ᵥ horoLift ζ t u =
      horoLift (h * ⟨ζ, t⟩).zeta (h * ⟨ζ, t⟩).t u := by
  ext i; fin_cases i
  · change (U21.mat (heisenbergTrans h) *ᵥ horoLift ζ t u) 0 =
      horoLift (h * ⟨ζ, t⟩).zeta (h * ⟨ζ, t⟩).t u 0
    have hkey := horo_add_entry_eq h.zeta ζ h.t t u
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, heisenbergTrans_apply,
      heisenbergTransMat, Matrix.of_apply, horoLift_zero, horoLift_one, horoLift_two,
      Heisenberg.zeta_mul, Heisenberg.t_mul, one_mul, mul_one]
    linear_combination hkey
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, heisenbergTransMat, add_comm]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, heisenbergTransMat]

/-- Heisenberg rotation $R_u = \mathrm{diag}(1, u, 1) \in U(2, 1)$ as a group homomorphism
`Circle →* U21`. -/
@[expose] def heisenbergRot : Circle →* U21 where
  toFun u := U21.ofMatrix
    (Matrix.of fun i j ↦ if i = j then (if i = 1 then (u : ℂ) else 1) else 0) (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply,
        conj_coe_mul_coe])
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change (Matrix.of fun i j : Fin 3 ↦
      if i = j then (if i = 1 then ((1 : Circle) : ℂ) else 1) else 0) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    apply Subtype.ext; apply Units.ext
    change (Matrix.of fun i j : Fin 3 ↦
      if i = j then (if i = 1 then ((u * v : Circle) : ℂ) else 1) else 0) =
      (Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 1 then (u : ℂ) else 1) else 0) *
      (Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 1 then (v : ℂ) else 1) else 0)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp, grind =] theorem heisenbergRot_apply (u : Circle) (i j : Fin 3) :
    U21.mat (heisenbergRot u) i j = if i = j then (if i = 1 then (u : ℂ) else 1) else 0 := rfl

/-- Action of `heisenbergRot` on horospherical lifts:
$R_u \psi(\zeta, t, s) = \psi(u \zeta, t, s)$. -/
@[simp] theorem heisenbergRot_horoLift (u : Circle) (ζ : ℂ) (t s : ℝ) :
    U21.mat (heisenbergRot u) *ᵥ horoLift ζ t s = horoLift ((u : ℂ) * ζ) t s := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, horoLift_zero, horoLift_one, horoLift_two]

/-- Heisenberg dilation $D_r = \mathrm{diag}(r, 1, r^{-1}) \in U(2, 1)$ for $r > 0$. -/
@[expose] noncomputable def heisenbergDil (r : ℝ) (hr : 0 < r) : U21 :=
  U21.ofMatrix
    (Matrix.of fun i j ↦
      if i = j then (if i = 0 then (r : ℂ) else if i = 1 then 1 else ((r⁻¹ : ℝ) : ℂ)) else 0)
    (U21.diag_mem_U21 hr.ne')

@[simp, grind =] theorem heisenbergDil_apply (r : ℝ) (hr : 0 < r) (i j : Fin 3) :
    U21.mat (heisenbergDil r hr) i j =
      if i = j then (if i = 0 then (r : ℂ) else if i = 1 then 1 else ((r⁻¹ : ℝ) : ℂ)) else 0 := rfl

/-- Action of `heisenbergDil` on horospherical lifts:
$D_r \psi(\zeta, t, u) = r^{-1} \cdot \psi(r \zeta, r^2 t, r^2 u)$. -/
theorem heisenbergDil_horoLift (r : ℝ) (hr : 0 < r) (ζ : ℂ) (t u : ℝ) :
    U21.mat (heisenbergDil r hr) *ᵥ horoLift ζ t u =
      (r⁻¹ : ℂ) • horoLift ((r : ℂ) * ζ) (r ^ 2 * t) (r ^ 2 * u) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext i; fin_cases i
  · change (U21.mat (heisenbergDil r hr) *ᵥ horoLift ζ t u) 0 =
      ((r⁻¹ : ℂ) • horoLift ((r : ℂ) * ζ) (r ^ 2 * t) (r ^ 2 * u)) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, heisenbergDil_apply, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, horoLift_zero,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    push_cast; field_simp [hrC]
  · simp [Matrix.mulVec, dotProduct, horoLift_one, hrC]
  · simp [Matrix.mulVec, dotProduct, horoLift_two]

/-- Semidirect product matrix $T_h R_u \in U(2, 1)$ representing a Heisenberg isometry. -/
@[expose] noncomputable def isomHeisMat (u : Circle) (h : Heisenberg) : U21 :=
  heisenbergTrans h * heisenbergRot u

theorem isomHeisMat_def (u : Circle) (h : Heisenberg) :
    isomHeisMat u h = heisenbergTrans h * heisenbergRot u := rfl

/-- Conjugation relation between rotations and translations:
$R_u T_{(\zeta, t)} = T_{(u \zeta, t)} R_u$. -/
theorem heisenbergRot_mul_heisenbergTrans (u : Circle) (h : Heisenberg) :
    heisenbergRot u * heisenbergTrans h =
      heisenbergTrans ⟨(u : ℂ) * h.zeta, h.t⟩ * heisenbergRot u := by
  apply Subtype.ext; apply Units.ext
  change U21.mat (heisenbergRot u * heisenbergTrans h) =
    U21.mat (heisenbergTrans ⟨(u : ℂ) * h.zeta, h.t⟩ * heisenbergRot u)
  ext i j; fin_cases i <;> fin_cases j
  · simp [U21.mat_mul, Matrix.mul_apply, heisenbergTransMat]
  · suffices (starRingEnd ℂ) h.zeta = (starRingEnd ℂ) (u : ℂ) * (starRingEnd ℂ) h.zeta * (u : ℂ) by
      simpa [U21.mat_mul, Matrix.mul_apply, heisenbergTransMat] using this
    calc (starRingEnd ℂ) h.zeta
        = ((starRingEnd ℂ) (u : ℂ) * (u : ℂ)) * (starRingEnd ℂ) h.zeta := by
          rw [conj_coe_mul_coe, one_mul]
      _ = (starRingEnd ℂ) (u : ℂ) * (starRingEnd ℂ) h.zeta * (u : ℂ) := by ring
  all_goals simp [U21.mat_mul, Matrix.mul_apply, heisenbergTransMat]

/-- Multiplication rule for `isomHeisMat`:
$(T_{h_1} R_{u_1})(T_{h_2} R_{u_2}) = T_{h_1 \cdot (u_1 \zeta_2, t_2)} R_{u_1 u_2}$. -/
theorem isomHeisMat_mul (u₁ u₂ : Circle) (h₁ h₂ : Heisenberg) :
    isomHeisMat u₁ h₁ * isomHeisMat u₂ h₂ =
      isomHeisMat (u₁ * u₂) (h₁ * ⟨(u₁ : ℂ) * h₂.zeta, h₂.t⟩) := by
  rw [isomHeisMat_def, isomHeisMat_def, isomHeisMat_def, mul_assoc, ← mul_assoc (heisenbergRot u₁),
    heisenbergRot_mul_heisenbergTrans, mul_assoc, ← mul_assoc (heisenbergTrans h₁),
    ← map_mul heisenbergTrans, ← map_mul heisenbergRot]

/-- Inversion rule for `isomHeisMat`:
$(T_h R_u)^{-1} = T_{(u^{-1} (-\zeta), -t)} R_{u^{-1}}$. -/
theorem isomHeisMat_inv (u : Circle) (h : Heisenberg) :
    (isomHeisMat u h)⁻¹ = isomHeisMat u⁻¹ ⟨((u⁻¹ : Circle) : ℂ) * (-h.zeta), -h.t⟩ := by
  apply inv_eq_of_mul_eq_one_right
  rw [isomHeisMat_mul, mul_inv_cancel]
  have hz : (u : ℂ) * (((u⁻¹ : Circle) : ℂ) * -h.zeta) = -h.zeta := by
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  have h1 : h * ⟨(u : ℂ) * (((u⁻¹ : Circle) : ℂ) * -h.zeta), -h.t⟩ = 1 := by
    rw [hz]; exact mul_inv_cancel h
  rw [h1, isomHeisMat_def, map_one, map_one, mul_one]

/-- Explicit matrix entries of `isomHeisMat u h` matching the standard upper-triangular block form.
-/
theorem isomHeisMat_mat (u : Circle) (h : Heisenberg) :
    U21.mat (isomHeisMat u h) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -(u : ℂ) * star h.zeta
      | 0, 2 => (-((‖h.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h.t : ℂ)) / 2
      | 1, 0 => 0 | 1, 1 => (u : ℂ) | 1, 2 => h.zeta
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  change U21.mat (heisenbergTrans h) * U21.mat (heisenbergRot u) = _
  rw [heisenbergTrans_mat]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, heisenbergTransMat]
  ring

@[simp] theorem isomHeisMat_horoLift (u : Circle) (h : Heisenberg) (ζ : ℂ) (t s : ℝ) :
    U21.mat (isomHeisMat u h) *ᵥ horoLift ζ t s =
      horoLift (h * ⟨(u : ℂ) * ζ, t⟩).zeta (h * ⟨(u : ℂ) * ζ, t⟩).t s := by
  rw [isomHeisMat_def, U21.mat_mul, ← Matrix.mulVec_mulVec, heisenbergRot_horoLift,
    heisenbergTrans_horoLift]

/-- Uniqueness of parameters `(u, h)` for `PU21.mk (isomHeisMat u h)`. -/
theorem mk_isomHeisMat_inj {u₁ u₂ : Circle} {h₁ h₂ : Heisenberg}
    (heq : PU21.mk (isomHeisMat u₁ h₁) = PU21.mk (isomHeisMat u₂ h₂)) :
    u₁ = u₂ ∧ h₁ = h₂ := by
  obtain ⟨c, hc⟩ := PU21.mk_eq_mk_iff.mp heq
  have hc_one : c = 1 := by
    apply Circle.coe_injective
    have h00 := congrArg (fun M : U21 ↦ U21.mat M 0 0) hc
    rw [U21.mat_mul, isomHeisMat_mat, isomHeisMat_mat, U21.scalar_def, Matrix.mul_smul,
      Matrix.mul_one] at h00
    simpa using h00.symm
  rw [hc_one, map_one, mul_one] at hc
  have hu : (u₁ : ℂ) = (u₂ : ℂ) := by
    have h11 := congrArg (fun M : U21 ↦ U21.mat M 1 1) hc
    rw [isomHeisMat_mat, isomHeisMat_mat] at h11; simpa using h11.symm
  have hzeta : h₁.zeta = h₂.zeta := by
    have h12 := congrArg (fun M : U21 ↦ U21.mat M 1 2) hc
    rw [isomHeisMat_mat, isomHeisMat_mat] at h12; simpa using h12.symm
  have ht : h₁.t = h₂.t := by
    have h02 := congrArg (fun M : U21 ↦ U21.mat M 0 2) hc
    rw [isomHeisMat_mat, isomHeisMat_mat] at h02
    have him := congrArg Complex.im h02
    simp only [Matrix.of_apply, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im,
      Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re] at him
    linarith
  exact ⟨Circle.coe_injective hu, Heisenberg.ext hzeta ht⟩

/-- The subgroup $\mathrm{Isom}(\mathcal{N}) \le PU(2, 1)$ of Heisenberg isometries generated by
left translations and rotations. -/
@[expose] noncomputable def IsomHeisenberg : Subgroup PU21 where
  carrier := { G | ∃ (u : Circle) (h : Heisenberg), G = PU21.mk (isomHeisMat u h) }
  one_mem' := ⟨1, 1, by rw [isomHeisMat_def, map_one, map_one, mul_one, map_one]⟩
  mul_mem' {G₁ G₂} h₁ h₂ := by
    rcases h₁ with ⟨u₁, a₁, rfl⟩; rcases h₂ with ⟨u₂, a₂, rfl⟩
    exact ⟨u₁ * u₂, a₁ * ⟨(u₁ : ℂ) * a₂.zeta, a₂.t⟩, by rw [← map_mul, isomHeisMat_mul]⟩
  inv_mem' {G} hG := by
    rcases hG with ⟨u, a, rfl⟩
    exact ⟨u⁻¹, ⟨((u⁻¹ : Circle) : ℂ) * (-a.zeta), -a.t⟩, by rw [← map_inv, isomHeisMat_inv]⟩

theorem IsomHeisenberg_def :
    (IsomHeisenberg : Set PU21) =
      { G | ∃ (u : Circle) (h : Heisenberg), G = PU21.mk (isomHeisMat u h) } := rfl

@[grind =] theorem mem_IsomHeisenberg_iff {G : PU21} :
    G ∈ IsomHeisenberg ↔ ∃ (u : Circle) (h : Heisenberg), G = PU21.mk (isomHeisMat u h) := Iff.rfl

/-- Constructor for elements of `IsomHeisenberg` from `(u, h)`. -/
@[expose] noncomputable def IsomHeisenberg.mk (u : Circle) (h : Heisenberg) : IsomHeisenberg :=
  ⟨PU21.mk (isomHeisMat u h), ⟨u, h, rfl⟩⟩

@[simp, grind =] theorem IsomHeisenberg.mk_coe (u : Circle) (h : Heisenberg) :
    ((IsomHeisenberg.mk u h : IsomHeisenberg) : PU21) = PU21.mk (isomHeisMat u h) := rfl

/-- Multiplication formula in `IsomHeisenberg`. -/
theorem IsomHeisenberg_mul (u₁ u₂ : Circle) (h₁ h₂ : Heisenberg) :
    IsomHeisenberg.mk u₁ h₁ * IsomHeisenberg.mk u₂ h₂ =
      IsomHeisenberg.mk (u₁ * u₂) (h₁ * ⟨(u₁ : ℂ) * h₂.zeta, h₂.t⟩) := by
  apply Subtype.ext
  change PU21.mk (isomHeisMat u₁ h₁) * PU21.mk (isomHeisMat u₂ h₂) =
    PU21.mk (isomHeisMat (u₁ * u₂) (h₁ * ⟨(u₁ : ℂ) * h₂.zeta, h₂.t⟩))
  rw [← map_mul, isomHeisMat_mul]

/-- Extract the unique rotation parameter $u \in S^1$ of an element of `IsomHeisenberg`. -/
@[expose] noncomputable def IsomHeisenberg.rotParam (S : IsomHeisenberg) : Circle :=
    S.property.choose

/-- Extract the unique translation parameter $h \in \mathcal{N}$ of an element of `IsomHeisenberg`.
-/
@[expose] noncomputable def IsomHeisenberg.transParam (S : IsomHeisenberg) : Heisenberg :=
  S.property.choose_spec.choose

/-- Representation of `S : IsomHeisenberg` in `PU21` via its rotation and translation parameters.
-/
theorem IsomHeisenberg.coe_eq_mk (S : IsomHeisenberg) :
    (S : PU21) = PU21.mk (isomHeisMat (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S)) :=
  S.property.choose_spec.choose_spec

@[simp] theorem IsomHeisenberg.rotParam_mk (u : Circle) (h : Heisenberg) :
    IsomHeisenberg.rotParam (IsomHeisenberg.mk u h) = u :=
  (mk_isomHeisMat_inj (IsomHeisenberg.coe_eq_mk (IsomHeisenberg.mk u h)).symm).1

@[simp] theorem IsomHeisenberg.transParam_mk (u : Circle) (h : Heisenberg) :
    IsomHeisenberg.transParam (IsomHeisenberg.mk u h) = h :=
  (mk_isomHeisMat_inj (IsomHeisenberg.coe_eq_mk (IsomHeisenberg.mk u h)).symm).2

@[simp] theorem IsomHeisenberg.mk_rotParam_transParam (S : IsomHeisenberg) :
    IsomHeisenberg.mk (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S) = S :=
  Subtype.ext (IsomHeisenberg.coe_eq_mk S).symm

/-- Every Heisenberg isometry fixes $q_\infty$. -/
@[simp] theorem IsomHeisenberg_smul_qInf (S : IsomHeisenberg) : (S : PU21) • qInf = qInf := by
  rw [IsomHeisenberg.coe_eq_mk S]; apply Subtype.ext
  rw [PU21_smul_boundary_val, qInf_def, PU21_mk_smul_mk, Projectivization.mk_eq_mk_iff']
  have hv : U21.mat (isomHeisMat (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S)) *ᵥ
      qInfVec = qInfVec := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, isomHeisMat_mat, qInfVec_def]
  exact ⟨1, by simp [hv]⟩

/-- Canonical action of `IsomHeisenberg` on `Heisenberg`, matching the projective action on
`Boundary` via `horoBoundaryEquiv`. -/
noncomputable instance instMulActionIsomHeisenberg :
    MulAction IsomHeisenberg Heisenberg where
  smul S x := IsomHeisenberg.transParam S * ⟨(IsomHeisenberg.rotParam S : ℂ) * x.zeta, x.t⟩
  one_smul x := by
    have h1 : (1 : IsomHeisenberg) = IsomHeisenberg.mk 1 1 := Subtype.ext <| by
      change (1 : PU21) = PU21.mk (isomHeisMat 1 1)
      rw [isomHeisMat_def, map_one, map_one, mul_one, map_one]
    change IsomHeisenberg.transParam 1 * ⟨(IsomHeisenberg.rotParam 1 : ℂ) * x.zeta, x.t⟩ = x
    rw [h1, IsomHeisenberg.rotParam_mk, IsomHeisenberg.transParam_mk]; simp
  mul_smul S₁ S₂ x := by
    let u₁ := IsomHeisenberg.rotParam S₁; let h₁ := IsomHeisenberg.transParam S₁
    let u₂ := IsomHeisenberg.rotParam S₂; let h₂ := IsomHeisenberg.transParam S₂
    have hmul : S₁ * S₂ = IsomHeisenberg.mk (u₁ * u₂) (h₁ * ⟨(u₁ : ℂ) * h₂.zeta, h₂.t⟩) := by
      conv_lhs =>
        rw [← IsomHeisenberg.mk_rotParam_transParam S₁, ← IsomHeisenberg.mk_rotParam_transParam S₂]
      exact IsomHeisenberg_mul u₁ u₂ h₁ h₂
    change IsomHeisenberg.transParam (S₁ * S₂) *
        ⟨(IsomHeisenberg.rotParam (S₁ * S₂) : ℂ) * x.zeta, x.t⟩ =
      h₁ * ⟨(u₁ : ℂ) * (h₂ * ⟨(u₂ : ℂ) * x.zeta, x.t⟩).zeta,
        (h₂ * ⟨(u₂ : ℂ) * x.zeta, x.t⟩).t⟩
    rw [hmul, IsomHeisenberg.rotParam_mk, IsomHeisenberg.transParam_mk, mul_assoc]
    congr 1; apply Heisenberg.ext
    · simp [mul_add, mul_assoc]
    · simp only [Heisenberg.t_mul]
      have hprod : ((u₁ : ℂ) * h₂.zeta) * star ((u₁ : ℂ) * ((u₂ : ℂ) * x.zeta)) =
          h₂.zeta * star ((u₂ : ℂ) * x.zeta) := by
        calc ((u₁ : ℂ) * h₂.zeta) * star ((u₁ : ℂ) * ((u₂ : ℂ) * x.zeta))
            = (star (u₁ : ℂ) * (u₁ : ℂ)) * (h₂.zeta * star ((u₂ : ℂ) * x.zeta)) := by
              rw [star_mul]; ring
          _ = h₂.zeta * star ((u₂ : ℂ) * x.zeta) := by rw [star_coe_mul_coe, one_mul]
      rw [show (((u₁ * u₂ : Circle) : ℂ) * x.zeta) = (u₁ : ℂ) * ((u₂ : ℂ) * x.zeta) by
        rw [Circle.coe_mul, mul_assoc], hprod]

@[simp] theorem IsomHeisenberg_mk_smul (u : Circle) (h x : Heisenberg) :
    IsomHeisenberg.mk u h • x = h * ⟨(u : ℂ) * x.zeta, x.t⟩ := by
  change IsomHeisenberg.transParam (IsomHeisenberg.mk u h) *
    ⟨(IsomHeisenberg.rotParam (IsomHeisenberg.mk u h) : ℂ) * x.zeta, x.t⟩ = _
  rw [IsomHeisenberg.rotParam_mk, IsomHeisenberg.transParam_mk]

/-- Compatibility of the `IsomHeisenberg` action on `Heisenberg` with the projective `PU21` action
on `Boundary` via `horoBoundary`. -/
@[simp] theorem horoBoundary_smul (S : IsomHeisenberg) (x : Heisenberg) :
    horoBoundary (S • x) = (S : PU21) • horoBoundary x := by
  conv_lhs => rw [← IsomHeisenberg.mk_rotParam_transParam S]
  conv_rhs => rw [← IsomHeisenberg.mk_rotParam_transParam S]
  rw [IsomHeisenberg_mk_smul, IsomHeisenberg.mk_coe]; apply Subtype.ext
  rw [PU21_smul_boundary_val, horoBoundary_def, horoBoundary_def, PU21_mk_smul_mk]
  simp [isomHeisMat_horoLift]

/-- Every element of `IsomHeisenberg` acts by an isometry of `cyganDist`. -/
@[simp] theorem cyganDist_smul (S : IsomHeisenberg) (x y : Heisenberg) :
    cyganDist (S • x) (S • y) = cyganDist x y := by
  conv_lhs => rw [← IsomHeisenberg.mk_rotParam_transParam S]
  rw [IsomHeisenberg_mk_smul, IsomHeisenberg_mk_smul, cyganDist_mul_left, cyganDist_def,
    cyganDist_def, cyganSqDist_eq, cyganSqDist_eq]
  let u := IsomHeisenberg.rotParam S
  have h1 : ‖(u : ℂ) * y.zeta - (u : ℂ) * x.zeta‖ = ‖y.zeta - x.zeta‖ := by
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]
  have h2 : (u : ℂ) * x.zeta * star ((u : ℂ) * y.zeta) = x.zeta * star y.zeta := by
    calc (u : ℂ) * x.zeta * star ((u : ℂ) * y.zeta)
        = (star (u : ℂ) * (u : ℂ)) * (x.zeta * star y.zeta) := by rw [star_mul]; ring
      _ = x.zeta * star y.zeta := by rw [star_coe_mul_coe, one_mul]
  rw [h1, h2]

/-- The group of orientation-preserving Euclidean isometries of $\mathbb{C}$, realized as the
subgroup of upper-triangular affine matrices in $GL_2(\mathbb{C})$ with unit-modulus $(0, 0)$
entry. -/
@[expose] def IsomC : Subgroup (GL (Fin 2) ℂ) where
  carrier := { A : GL (Fin 2) ℂ | A.val 1 0 = 0 ∧ A.val 1 1 = 1 ∧ ‖A.val 0 0‖ = 1 }
  one_mem' := by simp
  mul_mem' {A B} hA hB := ⟨by
    change (A.val * B.val) 1 0 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1, hB.1],
    by change (A.val * B.val) 1 1 = 1
       simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1, hB.2.1],
    by change ‖(A.val * B.val) 0 0‖ = 1
       simp [Matrix.mul_apply, Fin.sum_univ_two, hB.1, hA.2.2, hB.2.2]⟩
  inv_mem' {A} hA := by
    have hmul : A.val * (A⁻¹ : GL (Fin 2) ℂ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h10 : (A⁻¹ : GL (Fin 2) ℂ).val 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1] using congrFun (congrFun hmul 1) 0
    have h11 : (A⁻¹ : GL (Fin 2) ℂ).val 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1] using congrFun (congrFun hmul 1) 1
    have h00 : ‖(A⁻¹ : GL (Fin 2) ℂ).val 0 0‖ = 1 := by
      have h := congrFun (congrFun hmul 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
      rw [h10, mul_zero, add_zero] at h
      have hn := congrArg norm h
      rw [norm_mul, hA.2.2, one_mul, norm_one] at hn; exact hn
    exact ⟨h10, h11, h00⟩

theorem IsomC_def :
    (IsomC : Set (GL (Fin 2) ℂ)) =
      { A : GL (Fin 2) ℂ | A.val 1 0 = 0 ∧ A.val 1 1 = 1 ∧ ‖A.val 0 0‖ = 1 } := rfl

@[grind =] theorem mem_IsomC_iff {A : GL (Fin 2) ℂ} :
    A ∈ IsomC ↔ A.val 1 0 = 0 ∧ A.val 1 1 = 1 ∧ ‖A.val 0 0‖ = 1 := Iff.rfl

/-- Canonical affine action of `IsomC` on $\mathbb{C}$: $A \cdot \zeta = A_{00} \zeta + A_{01}$.
-/
instance instMulActionIsomC : MulAction IsomC ℂ where
  smul A ζ := A.val.val 0 0 * ζ + A.val.val 0 1
  one_smul ζ := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * ζ + (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = ζ; simp
  mul_smul A B ζ := by
    change (A.val.val * B.val.val) 0 0 * ζ + (A.val.val * B.val.val) 0 1 =
      A.val.val 0 0 * (B.val.val 0 0 * ζ + B.val.val 0 1) + A.val.val 0 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, B.property.1, B.property.2.1, mul_zero,
        add_zero, mul_one]
    ring

theorem IsomC_smul_def (A : IsomC) (ζ : ℂ) : A • ζ = A.val.val 0 0 * ζ + A.val.val 0 1 := rfl

/-- `IsomC` acts on $\mathbb{C}$ by Euclidean isometries. -/
instance instIsIsometricSMulIsomC : IsIsometricSMul IsomC ℂ where
  isometry_smul A := Isometry.of_dist_eq fun z w ↦ by
    rw [dist_eq_norm, dist_eq_norm, IsomC_smul_def, IsomC_smul_def]
    have hsub : (A.val.val 0 0 * z + A.val.val 0 1) - (A.val.val 0 0 * w + A.val.val 0 1) =
        A.val.val 0 0 * (z - w) := by ring
    rw [hsub, norm_mul, A.property.2.2, one_mul]

/-- Construct an element of `IsomC` from a rotation $u \in S^1$ and translation $\zeta \in
\mathbb{C}$. -/
@[expose] noncomputable def IsomC.mk (u : Circle) (ζ : ℂ) : IsomC :=
  ⟨⟨Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (u : ℂ) | 0, 1 => ζ | 1, 0 => 0 | 1, 1 => 1,
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => star (u : ℂ) | 0, 1 => -(star (u : ℂ) * ζ) | 1, 0 => 0 | 1, 1 => 1,
    by
      have hu : (u : ℂ) * (starRingEnd ℂ) (u : ℂ) = 1 := by rw [mul_comm, conj_coe_mul_coe]
      ext i j; fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hu
      · suffices -((u : ℂ) * ((starRingEnd ℂ) (u : ℂ) * ζ)) + ζ = 0 by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        calc -((u : ℂ) * ((starRingEnd ℂ) (u : ℂ) * ζ)) + ζ
            = -(((u : ℂ) * (starRingEnd ℂ) (u : ℂ)) * ζ) + ζ := by ring
          _ = 0 := by rw [hu, one_mul, neg_add_cancel]
      all_goals simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      ext i j; fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using conj_coe_mul_coe u
      all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    ⟨rfl, rfl, Circle.norm_coe u⟩⟩

@[simp] theorem IsomC.mk_apply_zero_zero (u : Circle) (ζ : ℂ) :
    (IsomC.mk u ζ).val.val 0 0 = (u : ℂ) := rfl

@[simp] theorem IsomC.mk_apply_zero_one (u : Circle) (ζ : ℂ) :
    (IsomC.mk u ζ).val.val 0 1 = ζ := rfl

@[simp] theorem IsomC.mk_smul (u : Circle) (ζ w : ℂ) :
    IsomC.mk u ζ • w = (u : ℂ) * w + ζ := rfl

/-- Projection homomorphism $\pi_* : \mathrm{Isom}(\mathcal{N}) \to \mathrm{Isom}(\mathbb{C})$
sending $T_{(\zeta, t)} R_u \mapsto \begin{pmatrix} u & \zeta \\ 0 & 1 \end{pmatrix}$. -/
@[expose] noncomputable def piStar : IsomHeisenberg →* IsomC where
  toFun S := IsomC.mk (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S).zeta
  map_one' := by
    have h1 : (1 : IsomHeisenberg) = IsomHeisenberg.mk 1 1 := Subtype.ext <| by
      change (1 : PU21) = PU21.mk (isomHeisMat 1 1)
      rw [isomHeisMat_def, map_one, map_one, mul_one, map_one]
    rw [h1, IsomHeisenberg.rotParam_mk, IsomHeisenberg.transParam_mk, Heisenberg.zeta_one]
    apply Subtype.ext; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [IsomC.mk]
  map_mul' S₁ S₂ := by
    have hmul : S₁ * S₂ =
        IsomHeisenberg.mk (IsomHeisenberg.rotParam S₁ * IsomHeisenberg.rotParam S₂)
          (IsomHeisenberg.transParam S₁ *
            ⟨(IsomHeisenberg.rotParam S₁ : ℂ) * (IsomHeisenberg.transParam S₂).zeta,
              (IsomHeisenberg.transParam S₂).t⟩) := by
      conv_lhs =>
        rw [← IsomHeisenberg.mk_rotParam_transParam S₁, ← IsomHeisenberg.mk_rotParam_transParam S₂]
      exact IsomHeisenberg_mul _ _ _ _
    rw [hmul, IsomHeisenberg.rotParam_mk, IsomHeisenberg.transParam_mk, Heisenberg.zeta_mul]
    apply Subtype.ext; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [IsomC.mk, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp] theorem piStar_mk (u : Circle) (h : Heisenberg) :
    piStar (IsomHeisenberg.mk u h) = IsomC.mk u h.zeta := by
  change IsomC.mk (IsomHeisenberg.rotParam (IsomHeisenberg.mk u h))
    (IsomHeisenberg.transParam (IsomHeisenberg.mk u h)).zeta = _
  rw [IsomHeisenberg.rotParam_mk, IsomHeisenberg.transParam_mk]

/-- Equivariance of the horizontal coordinate under `piStar`:
$(S \cdot x).\zeta = \pi_*(S) \cdot x.\zeta$. -/
@[simp] theorem smul_zeta_eq_piStar (S : IsomHeisenberg) (x : Heisenberg) :
    (S • x).zeta = piStar S • x.zeta := by
  conv_lhs => rw [← IsomHeisenberg.mk_rotParam_transParam S]
  conv_rhs => rw [← IsomHeisenberg.mk_rotParam_transParam S]
  rw [IsomHeisenberg_mk_smul, piStar_mk, Heisenberg.zeta_mul, IsomC.mk_smul, add_comm]

/-- Surjectivity of $\pi_* : \mathrm{Isom}(\mathcal{N}) \to \mathrm{Isom}(\mathbb{C})$. -/
theorem piStar_surjective : Function.Surjective piStar := fun A ↦ by
  let u : Circle := ⟨A.val.val 0 0, mem_sphere_zero_iff_norm.mpr A.property.2.2⟩
  refine ⟨IsomHeisenberg.mk u ⟨A.val.val 0 1, 0⟩, ?_⟩
  rw [piStar_mk]; apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact A.property.1.symm
  · exact A.property.2.1.symm

/-- Kernel characterization of `piStar`:
$G \in \ker(\pi_*) \iff \exists t \in \mathbb{R},\; G = [T_{(0, t)}]$. -/
theorem mem_ker_piStar_iff {G : IsomHeisenberg} :
    G ∈ piStar.ker ↔ ∃ t : ℝ, (G : PU21) = PU21.mk (heisenbergTrans ⟨0, t⟩) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hker
    have hrot : IsomHeisenberg.rotParam G = 1 := Circle.coe_injective <| by
      simpa [piStar, IsomC.mk] using congrArg (fun A : IsomC ↦ A.val.val 0 0) hker
    have h01 : (IsomHeisenberg.transParam G).zeta = 0 := by
      simpa [piStar, IsomC.mk] using congrArg (fun A : IsomC ↦ A.val.val 0 1) hker
    refine ⟨(IsomHeisenberg.transParam G).t, ?_⟩
    rw [IsomHeisenberg.coe_eq_mk G, hrot, isomHeisMat_def, map_one, mul_one]
    congr 2; exact Heisenberg.ext h01 rfl
  · rintro ⟨t, ht⟩
    have hG : G = IsomHeisenberg.mk 1 ⟨0, t⟩ := Subtype.ext <| by
      rw [ht, IsomHeisenberg.mk_coe, isomHeisMat_def, map_one, mul_one]
    rw [hG, piStar_mk]; apply Subtype.ext; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [IsomC.mk]

private lemma heisenbergDil_inv_apply (r : ℝ) (hr : 0 < r) (i j : Fin 3) :
    U21.mat (heisenbergDil r hr)⁻¹ i j =
      if i = j then (if i = 0 then ((r⁻¹ : ℝ) : ℂ) else if i = 1 then 1 else (r : ℂ)) else 0 := by
  rw [U21.inv_val_eq]; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply]

/-- Unique factorization of the stabilizer of $q_\infty$ in $PU(2, 1)$: every $G \in PU(2, 1)$
fixing $q_\infty$ factors uniquely as $G = [D_r] \cdot H$ with $r > 0$ and
$H \in \mathrm{Isom}(\mathcal{N})$. -/
theorem stabInfPU_factorization {G : PU21} (hG : G • qInf = qInf) :
    ∃! p : { r : ℝ // 0 < r } × IsomHeisenberg,
      G = PU21.mk (heisenbergDil p.1.val p.1.property) * (p.2 : PU21) := by
  obtain ⟨M, rfl⟩ := PU21.mk_surjective G
  have hmk : Projectivization.mk ℂ (U21.mat M *ᵥ qInfVec) (U21.mulVec_ne_zero M qInfVec_ne_zero) =
      Projectivization.mk ℂ qInfVec qInfVec_ne_zero := by
    simpa [qInf_def] using congrArg Subtype.val hG
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
  have hM00 : U21.mat M 0 0 = c := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def] using (congrFun hc 0).symm
  have hM10 : U21.mat M 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def] using (congrFun hc 1).symm
  have hM20 : U21.mat M 2 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def] using (congrFun hc 2).symm
  have hc_ne : c ≠ 0 := fun h0 ↦ U21.mulVec_ne_zero M qInfVec_ne_zero <| by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def, hM00, hM10, hM20, h0]
  let r : ℝ := ‖c‖; have hr : 0 < r := norm_pos_iff.mpr hc_ne
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let phase : Circle := ⟨star c / (r : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne'])⟩
  let N : U21 := M * U21.scalar phase
  have hMN : PU21.mk M = PU21.mk N := PU21.mk_eq_mk_iff.mpr ⟨phase, rfl⟩
  have hN00 : U21.mat N 0 0 = (r : ℂ) := by
    rw [U21.mat_mul, U21.scalar_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      smul_eq_mul, hM00]
    change (star c / (r : ℂ)) * c = (r : ℂ)
    rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
    change (r : ℂ) ^ 2 / (r : ℂ) = (r : ℂ); field_simp [hrC]
  have hN10 : U21.mat N 1 0 = 0 := by simp [N, U21.mat_mul, U21.scalar_def, hM10]
  have hN20 : U21.mat N 2 0 = 0 := by simp [N, U21.mat_mul, U21.scalar_def, hM20]
  let K : U21 := (heisenbergDil r hr)⁻¹ * N
  have hK00 : U21.mat K 0 0 = 1 := by
    simp [K, U21.mat_mul, Matrix.mul_apply, heisenbergDil_inv_apply, hN00, inv_mul_cancel₀ hrC]
  have hK10 : U21.mat K 1 0 = 0 := by
    simp [K, U21.mat_mul, Matrix.mul_apply, heisenbergDil_inv_apply, hN10]
  have hK20 : U21.mat K 2 0 = 0 := by
    simp [K, U21.mat_mul, Matrix.mul_apply, heisenbergDil_inv_apply, hN20]
  have hKunit := U21.conjTranspose_mul_J21_mul K
  have hK21 : U21.mat K 2 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply,
      hK00, hK10, hK20] using congrFun (congrFun hKunit 0) 1
  have hK22 : U21.mat K 2 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply,
      hK00, hK10, hK20] using congrFun (congrFun hKunit 0) 2
  have hK11_norm : ‖U21.mat K 1 1‖ = 1 := by
    have h : (starRingEnd ℂ) (U21.mat K 1 1) * U21.mat K 1 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply, hK21]
        using congrFun (congrFun hKunit 1) 1
    have hre := congrArg Complex.re h
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re]
      at hre
    nlinarith [norm_nonneg (U21.mat K 1 1)]
  let u : Circle := ⟨U21.mat K 1 1, mem_sphere_zero_iff_norm.mpr hK11_norm⟩
  let ζ : ℂ := U21.mat K 1 2; let t : ℝ := 2 * (U21.mat K 0 2).im
  have hK01 : U21.mat K 0 1 = -(u : ℂ) * star ζ := by
    have h : (starRingEnd ℂ) (U21.mat K 1 1) * U21.mat K 1 2 + (starRingEnd ℂ) (U21.mat K 0 1) =
        0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply, hK21,
        hK22] using congrFun (congrFun hKunit 1) 2
    have hstar := congrArg (starRingEnd ℂ) h
    simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at hstar
    change (U21.mat K 1 1) * star ζ + U21.mat K 0 1 = 0 at hstar
    linear_combination hstar
  have hK02_re : (U21.mat K 0 2).re = -(‖ζ‖ ^ 2) / 2 := by
    have h : U21.mat K 0 2 + (starRingEnd ℂ) ζ * ζ + (starRingEnd ℂ) (U21.mat K 0 2) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply, hK22, ζ]
        using congrFun (congrFun hKunit 2) 2
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
    have hnorm : ((starRingEnd ℂ) ζ * ζ).re = ‖ζ‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hnorm] at hre; linarith
  have hK02 : U21.mat K 0 2 = (-((‖ζ‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2 := by
    apply Complex.ext
    · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, hK02_re]; ring
    · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, t]; ring
  have hKeq : K = isomHeisMat u ⟨ζ, t⟩ := by
    apply Subtype.ext; apply Units.ext
    change U21.mat K = U21.mat (isomHeisMat u ⟨ζ, t⟩); rw [isomHeisMat_mat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hK00, hK01, hK02, hK10, hK20, hK21, hK22, u, ζ]
  refine ⟨(⟨r, hr⟩, IsomHeisenberg.mk u ⟨ζ, t⟩), ?_, ?_⟩
  · dsimp only; rw [hMN, IsomHeisenberg.mk_coe, ← hKeq, ← map_mul, mul_inv_cancel_left]
  · rintro ⟨⟨r', hr'⟩, H'⟩ hfact; dsimp only at hfact
    have hfact' : PU21.mk (heisenbergDil r hr * K) =
        PU21.mk (heisenbergDil r' hr' *
          isomHeisMat (IsomHeisenberg.rotParam H') (IsomHeisenberg.transParam H')) := by
      rw [mul_inv_cancel_left, ← hMN, hfact, IsomHeisenberg.coe_eq_mk H', ← map_mul]
    obtain ⟨c', hc'⟩ := PU21.mk_eq_mk_iff.mp hfact'
    have hdiag : ∀ (s : ℝ) (hs : 0 < s) (v : Circle) (a : Heisenberg),
        U21.mat (heisenbergDil s hs * isomHeisMat v a) 0 0 = (s : ℂ) := fun s hs v a ↦ by
      simp [U21.mat_mul, Matrix.mul_apply, isomHeisMat_mat]
    have h00' := congrArg (fun X : U21 ↦ U21.mat X 0 0) hc'
    rw [hKeq, U21.mat_mul (heisenbergDil r hr * isomHeisMat u ⟨ζ, t⟩) (U21.scalar c'),
      U21.scalar_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      hdiag r hr u ⟨ζ, t⟩,
      hdiag r' hr' (IsomHeisenberg.rotParam H') (IsomHeisenberg.transParam H')] at h00'
    have hr_eq : r' = r := by
      have hn := congrArg norm h00'
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr'.le, Real.norm_of_nonneg hr.le] at hn; exact hn
    subst hr_eq
    have hH : PU21.mk (isomHeisMat (IsomHeisenberg.rotParam H') (IsomHeisenberg.transParam H')) =
        PU21.mk (isomHeisMat u ⟨ζ, t⟩) := by
      have := congrArg (fun X : PU21 ↦ (PU21.mk (heisenbergDil r hr'))⁻¹ * X) hfact'
      simpa [map_mul, hKeq] using this.symm
    exact Prod.ext (Subtype.ext rfl)
      (Subtype.ext (by rw [IsomHeisenberg.coe_eq_mk H', hH, IsomHeisenberg.mk_coe]))

end HeisenbergIsometries

end PaperLib.ComplexHyperbolic
