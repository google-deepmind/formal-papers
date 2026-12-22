module

public import PaperLib.NumericalAnalysis.LinearAlgebra.BandedSylvester
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Banded Generalized Splittings, Diagonal-Dominant Contraction, and Generalized Ostrowski–Reich

Reusable convergence theory for banded generalized stationary linear iterations associated with the
three-way banded decomposition `A = T_m - E_m - F_m` (`m : ℕ`), where `T_m = bandedPart m A` is
the symmetric `(m, m)`-band truncation of `A : Matrix (Fin n) (Fin n) R` and `E_m`, `F_m` are
its negated strict off-band lower and upper parts:

1. **Off-band decomposition (`E_m`, `F_m`) and `m = 0` bridge**:
   `Matrix.bandedStrictLowerNegPart`, `Matrix.bandedStrictUpperNegPart`, exact 3-part splitting
   `A = bandedPart m A - bandedStrictLowerNegPart m A - bandedStrictUpperNegPart m A`, conjugate
   transpose symmetries, and specialization to `diagPart`, `strictLowerNegPart`, and
   `strictUpperNegPart` at `m = 0`.
2. **Generalized Jacobi (GJ), Generalized Gauss–Seidel (GGS), and Generalized SOR (GSOR)**:
   `Matrix.gJacobiMatrix`, `Matrix.gGaussSeidelMatrix`, `Matrix.gsorM`, `Matrix.gsorN`, and
   `Matrix.gsorMatrix`, together with `m = 0` / `ω = 1` reductions, `IsMatrixSplitting` proofs,
   real-to-complex `.map Complex.ofReal` compatibility, and real `splittingStep` convergence from
   complex `spectralRadius < 1`.
3. **Strict row diagonal dominance theory**: preservation under band truncation and `gsorM` for
   `‖ω‖ ≤ 1`, unit invertibility, and Levy–Desplanques spectral-radius contraction
   `spectralRadius ℂ < 1` for GJ, GGS, and GSOR (`0 < ω ≤ 1`).
4. **Generalized Ostrowski–Reich & Stein–Lyapunov barrier**: unconditional invertibility of `gsorM`
   when `A.PosDef`, `(bandedPart m A).PosDef`, and `ω ∈ Set.Ioo 0 2`, `P`-regularity of
   `(gsorM, gsorN)`, the equivalence `spectralRadius ℂ (gsorMatrix m A ω) < 1 ↔ A.PosDef`, the
   unconditional SPD forward theorem, real GSOR inner convergence, and the necessary barrier
   `0 < ω < 2` whenever `A.PosDef` and `(bandedPart m A).PosSemidef`.
5. **Sharpness and non-vacuity witnesses (`Fin 3`)**: an SPD matrix with SPD `1`-band, an SPD
   matrix whose `1`-band fails `PosDef` (necessity of `(bandedPart m A).PosDef`), and `ω = 2`
   oscillation on `1 : Matrix (Fin 3) (Fin 3) ℝ`.

## Main declarations

- `Matrix.bandedStrictLowerNegPart`, `Matrix.bandedStrictUpperNegPart`,
  `Matrix.eq_bandedPart_sub_bandedStrictLowerNegPart_sub_bandedStrictUpperNegPart`,
  `Matrix.bandedPart_zero_eq_diagPart`, `Matrix.bandedStrictLowerNegPart_zero_band`,
  `Matrix.bandedStrictUpperNegPart_zero_band`.
- `Matrix.gJacobiMatrix`, `Matrix.gGaussSeidelMatrix`, `Matrix.gsorM`, `Matrix.gsorN`,
  `Matrix.gsorMatrix`, `Matrix.splittingIterMatrix_gsor`, `Matrix.isMatrixSplitting_gsor`,
  `Matrix.forall_tendsto_splittingStep_iterate_of_spectralRadius_map_lt_one`.
- `Matrix.IsStrictlyRowDiagDominant.bandedPart`,
  `Matrix.IsStrictlyRowDiagDominant.isUnit_bandedPart`,
  `Matrix.IsStrictlyRowDiagDominant.spectralRadius_gJacobiMatrix_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.spectralRadius_gGaussSeidelMatrix_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.spectralRadius_gsorMatrix_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.forall_tendsto_gsor_iterate`.
- `Matrix.PosDef.isUnit_gsorM`, `Matrix.IsHermitian.isPRegularSplitting_gsor`,
  `Matrix.IsHermitian.spectralRadius_gsorMatrix_lt_one_iff_posDef`,
  `Matrix.PosDef.spectralRadius_gsorMatrix_lt_one`,
  `Matrix.PosDef.forall_tendsto_gsor_iterate_of_posDef`,
  `Matrix.PosDef.mem_Ioo_zero_two_of_spectralRadius_gsorMatrix_lt_one`.
- `Matrix.exists_posDef_and_bandedPart_posDef_fin_three`,
  `Matrix.exists_posDef_and_not_bandedPart_posDef_fin_three`,
  `Matrix.gsor_omega_two_oscillates_fin_three`.

## References

* Santoshi Subhalaxmi Ray, Manideepa Saha, *Newton-GSOR method for solving large-scale
  unconstrained optimization problems*, arXiv:2311.05311 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator ComplexOrder NNReal ENNReal

namespace Matrix

/-! ### 1. Banded strict off-band parts `E_m` and `F_m` and `m = 0` specialization -/

section BandedStrictParts

variable {n : ℕ}

section NegZero

variable {R : Type*} [Neg R] [Zero R]

/-- The negated strictly lower off-band part `E_m` of `A : Matrix (Fin n) (Fin n) R`, holding
`-A i j` when `j.val + m < i.val` and `0` otherwise. -/
def bandedStrictLowerNegPart (m : ℕ) (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j.val + m < i.val then -A i j else 0

/-- Definitional formula for `Matrix.bandedStrictLowerNegPart`. -/
theorem bandedStrictLowerNegPart_def (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    bandedStrictLowerNegPart m A = Matrix.of fun i j ↦ if j.val + m < i.val then -A i j else 0 :=
  rfl

/-- Entrywise formula for `Matrix.bandedStrictLowerNegPart`. -/
@[simp, grind =] theorem bandedStrictLowerNegPart_apply (m : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    bandedStrictLowerNegPart m A i j = if j.val + m < i.val then -A i j else 0 := rfl

/-- `Matrix.bandedStrictLowerNegPart m A` is lower triangular. -/
theorem isLowerTriangular_bandedStrictLowerNegPart (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (bandedStrictLowerNegPart m A).IsLowerTriangular := fun i j hij ↦ by
  change i < j at hij
  have hnot : ¬ j.val + m < i.val := by
    have : i.val < j.val := hij
    omega
  simp [hnot]

/-- At `m = 0`, `Matrix.bandedStrictLowerNegPart 0 A` equals `A.strictLowerNegPart`. -/
@[simp, grind =] theorem bandedStrictLowerNegPart_zero_band (A : Matrix (Fin n) (Fin n) R) :
    bandedStrictLowerNegPart 0 A = A.strictLowerNegPart := by
  ext i j
  rw [bandedStrictLowerNegPart_apply, strictLowerNegPart_apply]
  simp only [Nat.add_zero]
  by_cases h : j < i
  · simp [h, Fin.lt_def.mp h]
  · simp [h, mt Fin.lt_def.mpr h]

/-- The negated strictly upper off-band part `F_m` of `A : Matrix (Fin n) (Fin n) R`, holding
`-A i j` when `i.val + m < j.val` and `0` otherwise. -/
def bandedStrictUpperNegPart (m : ℕ) (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val + m < j.val then -A i j else 0

/-- Definitional formula for `Matrix.bandedStrictUpperNegPart`. -/
theorem bandedStrictUpperNegPart_def (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    bandedStrictUpperNegPart m A = Matrix.of fun i j ↦ if i.val + m < j.val then -A i j else 0 :=
  rfl

/-- Entrywise formula for `Matrix.bandedStrictUpperNegPart`. -/
@[simp, grind =] theorem bandedStrictUpperNegPart_apply (m : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    bandedStrictUpperNegPart m A i j = if i.val + m < j.val then -A i j else 0 := rfl

/-- `Matrix.bandedStrictUpperNegPart m A` is upper triangular. -/
theorem isUpperTriangular_bandedStrictUpperNegPart (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (bandedStrictUpperNegPart m A).IsUpperTriangular := fun i j hji ↦ by
  change j < i at hji
  have hnot : ¬ i.val + m < j.val := by
    have : j.val < i.val := hji
    omega
  simp [hnot]

/-- At `m = 0`, `Matrix.bandedStrictUpperNegPart 0 A` equals `A.strictUpperNegPart`. -/
@[simp, grind =] theorem bandedStrictUpperNegPart_zero_band (A : Matrix (Fin n) (Fin n) R) :
    bandedStrictUpperNegPart 0 A = A.strictUpperNegPart := by
  ext i j
  rw [bandedStrictUpperNegPart_apply, strictUpperNegPart_apply]
  simp only [Nat.add_zero]
  by_cases h : i < j
  · simp [h, Fin.lt_def.mp h]
  · simp [h, mt Fin.lt_def.mpr h]

end NegZero

/-- At `m = 0`, `Matrix.bandedPart 0 A` equals `A.diagPart`. -/
@[simp, grind =] theorem bandedPart_zero_eq_diagPart {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) : bandedPart 0 A = A.diagPart := by
  ext i j
  rw [bandedPart_apply]
  by_cases hij : i = j
  · subst hij; simp [Nat.dist_self]
  · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hgt : ¬ Nat.dist i.val j.val ≤ 0 := by rw [Nat.dist_eq_max_sub_min]; omega
    simp [hij, hgt]

/-- `Matrix.bandedPart m 0 = 0`. -/
@[simp, grind =] theorem bandedPart_zero {R : Type*} [Zero R] (m : ℕ) :
    bandedPart m (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j; simp

/-- `Matrix.bandedStrictLowerNegPart m 0 = 0`. -/
@[simp, grind =] theorem bandedStrictLowerNegPart_zero {R : Type*} [AddGroup R] (m : ℕ) :
    bandedStrictLowerNegPart m (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j; simp

/-- `Matrix.bandedStrictUpperNegPart m 0 = 0`. -/
@[simp, grind =] theorem bandedStrictUpperNegPart_zero {R : Type*} [AddGroup R] (m : ℕ) :
    bandedStrictUpperNegPart m (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j; simp

/-- Conjugate transpose of `bandedPart m A` is `bandedPart m Aᴴ`. -/
@[simp, grind =] theorem bandedPart_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (m : ℕ) (A : Matrix (Fin n) (Fin n) R) : bandedPart m Aᴴ = (bandedPart m A)ᴴ := by
  ext i j
  simp only [bandedPart_apply, conjTranspose_apply, Nat.dist_comm j.val i.val]
  split_ifs <;> simp

/-- Conjugate transpose of `bandedStrictLowerNegPart m A` is `bandedStrictUpperNegPart m Aᴴ`. -/
@[simp, grind =] theorem bandedStrictLowerNegPart_conjTranspose {R : Type*} [AddGroup R]
    [StarAddMonoid R] (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    bandedStrictLowerNegPart m Aᴴ = (bandedStrictUpperNegPart m A)ᴴ := by
  ext i j
  simp only [bandedStrictLowerNegPart_apply, conjTranspose_apply, bandedStrictUpperNegPart_apply]
  split_ifs <;> simp

/-- Conjugate transpose of `bandedStrictUpperNegPart m A` is `bandedStrictLowerNegPart m Aᴴ`. -/
@[simp, grind =] theorem bandedStrictUpperNegPart_conjTranspose {R : Type*} [AddGroup R]
    [StarAddMonoid R] (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    bandedStrictUpperNegPart m Aᴴ = (bandedStrictLowerNegPart m A)ᴴ := by
  ext i j
  simp only [bandedStrictUpperNegPart_apply, conjTranspose_apply, bandedStrictLowerNegPart_apply]
  split_ifs <;> simp

/-- Three-way banded decomposition `A = T_m - E_m - F_m` for every `m : ℕ`. -/
theorem eq_bandedPart_sub_bandedStrictLowerNegPart_sub_bandedStrictUpperNegPart {R : Type*}
    [AddCommGroup R] (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    A = bandedPart m A - bandedStrictLowerNegPart m A - bandedStrictUpperNegPart m A := by
  ext i j
  rw [Matrix.sub_apply, Matrix.sub_apply, bandedPart_apply, bandedStrictLowerNegPart_apply,
    bandedStrictUpperNegPart_apply]
  by_cases hband : Nat.dist i.val j.val ≤ m
  · have h1 : ¬ j.val + m < i.val := by
      rw [Nat.dist_eq_max_sub_min] at hband; omega
    have h2 : ¬ i.val + m < j.val := by
      rw [Nat.dist_eq_max_sub_min] at hband; omega
    simp [hband, h1, h2]
  · rw [Nat.dist_eq_max_sub_min] at hband
    rcases lt_or_gt_of_ne (show i.val ≠ j.val by omega) with hij | hji
    · have h1 : ¬ j.val + m < i.val := by omega
      have h2 : i.val + m < j.val := by omega
      simp [show ¬ Nat.dist i.val j.val ≤ m by rw [Nat.dist_eq_max_sub_min]; omega, h1, h2]
    · have h1 : j.val + m < i.val := by omega
      have h2 : ¬ i.val + m < j.val := by omega
      simp [show ¬ Nat.dist i.val j.val ≤ m by rw [Nat.dist_eq_max_sub_min]; omega, h1, h2]

/-- Off-band remainder `T_m - A = E_m + F_m`. -/
theorem bandedPart_sub_self_eq_add {R : Type*} [AddCommGroup R] (m : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    bandedPart m A - A = bandedStrictLowerNegPart m A + bandedStrictUpperNegPart m A := by
  nth_rw 2 [eq_bandedPart_sub_bandedStrictLowerNegPart_sub_bandedStrictUpperNegPart m A]
  abel

/-- Entrywise real-to-complex coercion commutes with `bandedPart`. -/
@[simp, grind =] theorem bandedPart_map_ofReal (m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (bandedPart m A).map Complex.ofReal = bandedPart m (A.map Complex.ofReal) := by
  ext i j; simp only [map_apply, bandedPart_apply]; split_ifs <;> simp

/-- Entrywise real-to-complex coercion commutes with `bandedStrictLowerNegPart`. -/
@[simp, grind =] theorem bandedStrictLowerNegPart_map_ofReal (m : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (bandedStrictLowerNegPart m A).map Complex.ofReal =
      bandedStrictLowerNegPart m (A.map Complex.ofReal) := by
  ext i j; simp only [map_apply, bandedStrictLowerNegPart_apply]; split_ifs <;> simp

/-- Entrywise real-to-complex coercion commutes with `bandedStrictUpperNegPart`. -/
@[simp, grind =] theorem bandedStrictUpperNegPart_map_ofReal (m : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (bandedStrictUpperNegPart m A).map Complex.ofReal =
      bandedStrictUpperNegPart m (A.map Complex.ofReal) := by
  ext i j; simp only [map_apply, bandedStrictUpperNegPart_apply]; split_ifs <;> simp

end BandedStrictParts

/-! ### 2. Generalized Jacobi, Gauss–Seidel, and SOR splittings -/

section GeneralizedSchemes

variable {n : ℕ}

section CommRing

variable {R : Type*} [CommRing R]

/-- The Generalized Jacobi (GJ) iteration matrix `T_m⁻¹ * (E_m + F_m)`. -/
noncomputable def gJacobiMatrix (m : ℕ) (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (bandedPart m A)⁻¹ * (bandedStrictLowerNegPart m A + bandedStrictUpperNegPart m A)

/-- Definitional formula for `Matrix.gJacobiMatrix`. -/
theorem gJacobiMatrix_def (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    gJacobiMatrix m A =
      (bandedPart m A)⁻¹ * (bandedStrictLowerNegPart m A + bandedStrictUpperNegPart m A) := rfl

/-- At `A = 0`, `gJacobiMatrix m 0 = 0`. -/
@[simp, grind =] theorem gJacobiMatrix_zero (m : ℕ) :
    gJacobiMatrix m (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  simp [gJacobiMatrix_def]

/-- At `m = 0`, `gJacobiMatrix 0 A` equals `A.jacobiMatrix`. -/
@[simp, grind =] theorem gJacobiMatrix_zero_band (A : Matrix (Fin n) (Fin n) R) :
    gJacobiMatrix 0 A = A.jacobiMatrix := by
  rw [gJacobiMatrix_def, bandedPart_zero_eq_diagPart, bandedStrictLowerNegPart_zero_band,
    bandedStrictUpperNegPart_zero_band, ← diagPart_sub_self_eq_add, jacobiMatrix_def]

/-- `gJacobiMatrix m A` is the splitting iteration matrix for `(T_m, E_m + F_m)`. -/
theorem gJacobiMatrix_eq_splittingIterMatrix (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    gJacobiMatrix m A =
      splittingIterMatrix (bandedPart m A)
        (bandedStrictLowerNegPart m A + bandedStrictUpperNegPart m A) := by
  rw [gJacobiMatrix_def, splittingIterMatrix_def]

/-- When `T_m` is a unit, `(T_m, E_m + F_m)` is a nonsingular splitting of `A`. -/
theorem isMatrixSplitting_gJacobi {m : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hT : IsUnit (bandedPart m A)) :
    A.IsMatrixSplitting (bandedPart m A)
      (bandedStrictLowerNegPart m A + bandedStrictUpperNegPart m A) := by
  rw [isMatrixSplitting_iff]
  refine ⟨hT, ?_⟩
  rw [← bandedPart_sub_self_eq_add, sub_sub_cancel]

/-- The Generalized Gauss–Seidel (GGS) iteration matrix `(T_m - E_m)⁻¹ * F_m`. -/
noncomputable def gGaussSeidelMatrix (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  (bandedPart m A - bandedStrictLowerNegPart m A)⁻¹ * bandedStrictUpperNegPart m A

/-- Definitional formula for `Matrix.gGaussSeidelMatrix`. -/
theorem gGaussSeidelMatrix_def (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    gGaussSeidelMatrix m A =
      (bandedPart m A - bandedStrictLowerNegPart m A)⁻¹ * bandedStrictUpperNegPart m A := rfl

/-- At `A = 0`, `gGaussSeidelMatrix m 0 = 0`. -/
@[simp, grind =] theorem gGaussSeidelMatrix_zero (m : ℕ) :
    gGaussSeidelMatrix m (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  simp [gGaussSeidelMatrix_def]

/-- At `m = 0`, `gGaussSeidelMatrix 0 A` equals `A.gaussSeidelMatrix`. -/
@[simp, grind =] theorem gGaussSeidelMatrix_zero_band (A : Matrix (Fin n) (Fin n) R) :
    gGaussSeidelMatrix 0 A = A.gaussSeidelMatrix := by
  rw [gGaussSeidelMatrix_def, bandedPart_zero_eq_diagPart, bandedStrictLowerNegPart_zero_band,
    bandedStrictUpperNegPart_zero_band, gaussSeidelMatrix_def]

/-- `gGaussSeidelMatrix m A` is the splitting iteration matrix for `(T_m - E_m, F_m)`. -/
theorem gGaussSeidelMatrix_eq_splittingIterMatrix (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    gGaussSeidelMatrix m A =
      splittingIterMatrix (bandedPart m A - bandedStrictLowerNegPart m A)
        (bandedStrictUpperNegPart m A) := by
  rw [gGaussSeidelMatrix_def, splittingIterMatrix_def]

/-- When `T_m - E_m` is a unit, `(T_m - E_m, F_m)` is a nonsingular splitting of `A`. -/
theorem isMatrixSplitting_gGaussSeidel {m : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hTE : IsUnit (bandedPart m A - bandedStrictLowerNegPart m A)) :
    A.IsMatrixSplitting (bandedPart m A - bandedStrictLowerNegPart m A)
      (bandedStrictUpperNegPart m A) :=
  isMatrixSplitting_iff.mpr
    ⟨hTE, eq_bandedPart_sub_bandedStrictLowerNegPart_sub_bandedStrictUpperNegPart m A⟩

/-- The Generalized SOR (GSOR) iteration matrix
`(T_m - ω • E_m)⁻¹ * ((1 - ω) • T_m + ω • F_m)`. -/
noncomputable def gsorMatrix (m : ℕ) (A : Matrix (Fin n) (Fin n) R) (ω : R) :
    Matrix (Fin n) (Fin n) R :=
  (bandedPart m A - ω • bandedStrictLowerNegPart m A)⁻¹ *
    ((1 - ω) • bandedPart m A + ω • bandedStrictUpperNegPart m A)

/-- Definitional formula for `Matrix.gsorMatrix`. -/
theorem gsorMatrix_def (m : ℕ) (A : Matrix (Fin n) (Fin n) R) (ω : R) :
    gsorMatrix m A ω =
      (bandedPart m A - ω • bandedStrictLowerNegPart m A)⁻¹ *
        ((1 - ω) • bandedPart m A + ω • bandedStrictUpperNegPart m A) := rfl

/-- At `A = 0`, `gsorMatrix m 0 ω = 0`. -/
@[simp, grind =] theorem gsorMatrix_zero (m : ℕ) (ω : R) :
    gsorMatrix m (0 : Matrix (Fin n) (Fin n) R) ω = 0 := by
  simp [gsorMatrix_def]

/-- At `ω = 1`, `gsorMatrix m A 1` reduces to `gGaussSeidelMatrix m A`. -/
@[simp, grind =] theorem gsorMatrix_one (m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    gsorMatrix m A 1 = gGaussSeidelMatrix m A := by
  simp [gsorMatrix_def, gGaussSeidelMatrix_def]

/-- At `m = 0`, `gsorMatrix 0 A ω` reduces to `A.sorMatrix ω`. -/
@[simp, grind =] theorem gsorMatrix_zero_band (A : Matrix (Fin n) (Fin n) R) (ω : R) :
    gsorMatrix 0 A ω = A.sorMatrix ω := by
  rw [gsorMatrix_def, bandedPart_zero_eq_diagPart, bandedStrictLowerNegPart_zero_band,
    bandedStrictUpperNegPart_zero_band, sorMatrix_def]

end CommRing

section Field

variable {K : Type*} [Field K]

private lemma map_nonsing_inv_of_ringHom {m' : Type*} [Fintype m'] [DecidableEq m']
    {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂) (X : Matrix m' m' K₁)
    (hX : IsUnit X) : (X⁻¹).map f = (X.map f)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX), map_one]

/-- The Generalized SOR preconditioner `M_ω = ω⁻¹ • T_m - E_m`. -/
def gsorM (m : ℕ) (A : Matrix (Fin n) (Fin n) K) (ω : K) : Matrix (Fin n) (Fin n) K :=
  ω⁻¹ • bandedPart m A - bandedStrictLowerNegPart m A

/-- Definitional formula for `Matrix.gsorM`. -/
theorem gsorM_def (m : ℕ) (A : Matrix (Fin n) (Fin n) K) (ω : K) :
    gsorM m A ω = ω⁻¹ • bandedPart m A - bandedStrictLowerNegPart m A := rfl

/-- At `ω = 1`, `gsorM m A 1` reduces to `T_m - E_m`. -/
@[simp, grind =] theorem gsorM_one (m : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    gsorM m A 1 = bandedPart m A - bandedStrictLowerNegPart m A := by
  simp [gsorM_def]

/-- At `m = 0`, `gsorM 0 A ω` reduces to `A.sorM ω`. -/
@[simp, grind =] theorem gsorM_zero_band (A : Matrix (Fin n) (Fin n) K) (ω : K) :
    gsorM 0 A ω = A.sorM ω := by
  rw [gsorM_def, bandedPart_zero_eq_diagPart, bandedStrictLowerNegPart_zero_band, sorM_def]

/-- The Generalized SOR remainder `N_ω = (ω⁻¹ - 1) • T_m + F_m`. -/
def gsorN (m : ℕ) (A : Matrix (Fin n) (Fin n) K) (ω : K) : Matrix (Fin n) (Fin n) K :=
  (ω⁻¹ - 1) • bandedPart m A + bandedStrictUpperNegPart m A

/-- Definitional formula for `Matrix.gsorN`. -/
theorem gsorN_def (m : ℕ) (A : Matrix (Fin n) (Fin n) K) (ω : K) :
    gsorN m A ω = (ω⁻¹ - 1) • bandedPart m A + bandedStrictUpperNegPart m A := rfl

/-- At `ω = 1`, `gsorN m A 1` reduces to `F_m`. -/
@[simp, grind =] theorem gsorN_one (m : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    gsorN m A 1 = bandedStrictUpperNegPart m A := by
  simp [gsorN_def]

/-- At `m = 0`, `gsorN 0 A ω` reduces to `A.sorN ω`. -/
@[simp, grind =] theorem gsorN_zero_band (A : Matrix (Fin n) (Fin n) K) (ω : K) :
    gsorN 0 A ω = A.sorN ω := by
  rw [gsorN_def, bandedPart_zero_eq_diagPart, bandedStrictUpperNegPart_zero_band, sorN_def]

/-- Algebraic GSOR splitting identity `gsorM m A ω - gsorN m A ω = A`. -/
theorem gsorM_sub_gsorN (m : ℕ) (A : Matrix (Fin n) (Fin n) K) (ω : K) :
    gsorM m A ω - gsorN m A ω = A := by
  rw [gsorM_def, gsorN_def]
  conv_rhs => rw [eq_bandedPart_sub_bandedStrictLowerNegPart_sub_bandedStrictUpperNegPart m A]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Whenever `gsorM m A ω` is a unit, `(gsorM m A ω, gsorN m A ω)` is a nonsingular matrix
splitting of `A`. -/
theorem isMatrixSplitting_gsor {m : ℕ} {A : Matrix (Fin n) (Fin n) K} {ω : K}
    (hM : IsUnit (gsorM m A ω)) : A.IsMatrixSplitting (gsorM m A ω) (gsorN m A ω) :=
  isMatrixSplitting_iff.mpr ⟨hM, (gsorM_sub_gsorN m A ω).symm⟩

private lemma inv_smul_matrix_gen {c : K} (hc : c ≠ 0) (X : Matrix (Fin n) (Fin n) K) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  by_cases hX : IsUnit X
  · exact Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
      mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX), one_smul])
  · have hnotX : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    have hdet0 : X.det = 0 := by by_contra hne; exact hnotX (Ne.isUnit hne)
    rw [nonsing_inv_apply_not_isUnit X hnotX, nonsing_inv_apply_not_isUnit (c • X)
      (by rw [det_smul, hdet0, mul_zero]; exact not_isUnit_zero), smul_zero]

/-- Relation `gsorM m A ω = ω⁻¹ • (T_m - ω • E_m)` for `ω ≠ 0`. -/
theorem gsorM_eq_inv_smul (m : ℕ) (A : Matrix (Fin n) (Fin n) K) {ω : K} (hω : ω ≠ 0) :
    gsorM m A ω = ω⁻¹ • (bandedPart m A - ω • bandedStrictLowerNegPart m A) := by
  rw [gsorM_def, smul_sub, smul_smul, inv_mul_cancel₀ hω, one_smul]

/-- For `ω ≠ 0`, `gsorM m A ω` is a unit iff `T_m - ω • E_m` is a unit. -/
theorem isUnit_gsorM_iff {m : ℕ} {A : Matrix (Fin n) (Fin n) K} {ω : K} (hω : ω ≠ 0) :
    IsUnit (gsorM m A ω) ↔ IsUnit (bandedPart m A - ω • bandedStrictLowerNegPart m A) := by
  rw [gsorM_eq_inv_smul m A hω]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨X, hX⟩ := h.exists_right_inv
    exact isUnit_iff_exists_inv.mpr ⟨ω⁻¹ • X, by
      rw [Matrix.mul_smul, ← smul_mul_assoc, hX]⟩
  · obtain ⟨X, hX⟩ := h.exists_right_inv
    exact isUnit_iff_exists_inv.mpr ⟨ω • X, by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hω, one_smul, hX]⟩

/-- For `ω ≠ 0`, `splittingIterMatrix (gsorM m A ω) (gsorN m A ω) = gsorMatrix m A ω`. -/
theorem splittingIterMatrix_gsor (m : ℕ) (A : Matrix (Fin n) (Fin n) K) {ω : K} (hω : ω ≠ 0) :
    splittingIterMatrix (gsorM m A ω) (gsorN m A ω) = gsorMatrix m A ω := by
  rw [splittingIterMatrix_def, gsorM_eq_inv_smul m A hω, inv_smul_matrix_gen (inv_ne_zero hω),
    inv_inv, smul_mul_assoc, ← mul_smul_comm,
    show ω • gsorN m A ω = (1 - ω) • bandedPart m A + ω • bandedStrictUpperNegPart m A by
      rw [gsorN_def, smul_add, smul_smul, mul_sub, mul_inv_cancel₀ hω, mul_one],
    gsorMatrix_def]

/-- Exact GSOR step identity when `ω ≠ 0`:
`splittingStep (gsorM m A ω) (gsorN m A ω) b d =
(T_m - ω • E_m)⁻¹ *ᵥ ((1 - ω) • T_m + ω • F_m) *ᵥ d + ω • (T_m - ω • E_m)⁻¹ *ᵥ b`. -/
theorem splittingStep_gsor (m : ℕ) (A : Matrix (Fin n) (Fin n) K) {ω : K} (hω : ω ≠ 0)
    (b d : Fin n → K) :
    splittingStep (gsorM m A ω) (gsorN m A ω) b d =
      gsorMatrix m A ω *ᵥ d +
        (ω • (bandedPart m A - ω • bandedStrictLowerNegPart m A)⁻¹) *ᵥ b := by
  rw [splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_gsor m A hω,
    gsorM_eq_inv_smul m A hω, inv_smul_matrix_gen (inv_ne_zero hω), inv_inv]

end Field

section RealComplexBridge

/-- Real-to-complex entrywise map commutes with `gsorM`. -/
@[simp, grind =] theorem gsorM_map_ofReal (m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    (gsorM m A ω).map Complex.ofReal = gsorM m (A.map Complex.ofReal) (ω : ℂ) := by
  ext i j
  rw [map_apply, gsorM_def, gsorM_def, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, bandedPart_apply, bandedPart_apply,
    bandedStrictLowerNegPart_apply, bandedStrictLowerNegPart_apply]
  split_ifs <;> simp

/-- Real-to-complex entrywise map commutes with `gsorN`. -/
@[simp, grind =] theorem gsorN_map_ofReal (m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    (gsorN m A ω).map Complex.ofReal = gsorN m (A.map Complex.ofReal) (ω : ℂ) := by
  ext i j
  rw [map_apply, gsorN_def, gsorN_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, bandedPart_apply, bandedPart_apply,
    bandedStrictUpperNegPart_apply, bandedStrictUpperNegPart_apply]
  split_ifs <;> simp

private lemma map_inv_mul_ofReal {X Y : Matrix (Fin n) (Fin n) ℝ}
    {X' Y' : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X)
    (hXeq : X.map Complex.ofReal = X') (hYeq : Y.map Complex.ofReal = Y') :
    (X⁻¹ * Y).map Complex.ofReal = X'⁻¹ * Y' := by
  rw [show (Complex.ofReal : ℝ → ℂ) = ⇑Complex.ofRealHom from rfl, ← RingHom.mapMatrix_apply,
    map_mul]
  simp_rw [RingHom.mapMatrix_apply]
  rw [map_nonsing_inv_of_ringHom Complex.ofRealHom X hX,
    show (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal from rfl, hXeq, hYeq]

/-- Real-to-complex entrywise map commutes with `gsorMatrix` when `T_m - ω • E_m` is a unit. -/
theorem gsorMatrix_map_ofReal {m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ω : ℝ}
    (hunit : IsUnit (bandedPart m A - ω • bandedStrictLowerNegPart m A)) :
    (gsorMatrix m A ω).map Complex.ofReal = gsorMatrix m (A.map Complex.ofReal) (ω : ℂ) := by
  rw [gsorMatrix_def, gsorMatrix_def]
  refine map_inv_mul_ofReal hunit ?_ ?_
  · ext i j
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, bandedPart_apply,
      bandedStrictLowerNegPart_apply]
    split_ifs <;> simp
  · ext i j
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, bandedPart_apply,
      bandedStrictUpperNegPart_apply]
    split_ifs <;> simp

/-- Real-to-complex entrywise map commutes with `gJacobiMatrix` when `T_m` is a unit. -/
theorem gJacobiMatrix_map_ofReal {m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hunit : IsUnit (bandedPart m A)) :
    (gJacobiMatrix m A).map Complex.ofReal = gJacobiMatrix m (A.map Complex.ofReal) := by
  rw [gJacobiMatrix_def, gJacobiMatrix_def]
  refine map_inv_mul_ofReal hunit (bandedPart_map_ofReal m A) ?_
  ext i j
  simp only [map_apply, Matrix.add_apply, bandedStrictLowerNegPart_apply,
    bandedStrictUpperNegPart_apply]
  split_ifs <;> simp

/-- Real-to-complex entrywise map commutes with `gGaussSeidelMatrix` when `T_m - E_m` is a unit. -/
theorem gGaussSeidelMatrix_map_ofReal {m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hunit : IsUnit (bandedPart m A - bandedStrictLowerNegPart m A)) :
    (gGaussSeidelMatrix m A).map Complex.ofReal =
      gGaussSeidelMatrix m (A.map Complex.ofReal) := by
  rw [gGaussSeidelMatrix_def, gGaussSeidelMatrix_def]
  refine map_inv_mul_ofReal hunit ?_ (bandedStrictUpperNegPart_map_ofReal m A)
  ext i j
  simp only [map_apply, Matrix.sub_apply, bandedPart_apply, bandedStrictLowerNegPart_apply]
  split_ifs <;> simp

/-- **Real stationary splitting convergence from complex spectral radius `< 1`**: if
`(M, N)` is a real nonsingular splitting of invertible `A : Matrix (Fin n) (Fin n) ℝ` and
`spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal) < 1`, then for every
`b d₀ : Fin n → ℝ`, `(splittingStep M N b)^[k] d₀ → A⁻¹ *ᵥ b` and the consecutive step
differences `(splittingStep M N b)^[k + 1] d₀ - (splittingStep M N b)^[k] d₀` converge to `0`. -/
theorem forall_tendsto_splittingStep_iterate_of_spectralRadius_map_lt_one
    {A M N : Matrix (Fin n) (Fin n) ℝ} (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A)
    (hrho : spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal) < 1)
    (b d₀ : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] d₀) atTop (nhds (A⁻¹ *ᵥ b)) ∧
      Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k + 1] d₀ - (splittingStep M N b)^[k] d₀)
        atTop (nhds 0) := by
  let Mc := M.map Complex.ofReal
  let Nc := N.map Complex.ofReal
  let Ac := A.map Complex.ofReal
  have hsplitC : Ac.IsMatrixSplitting Mc Nc := by
    refine isMatrixSplitting_iff.mpr ⟨hsplit.isUnit.map Complex.ofRealHom.mapMatrix, ?_⟩
    dsimp only [Ac, Mc, Nc]
    simp_rw [show (Complex.ofReal : ℝ → ℂ) = ⇑Complex.ofRealHom from rfl,
      ← RingHom.mapMatrix_apply]
    rw [← map_sub, hsplit.eq_sub]
  have hAc : IsUnit Ac := hA.map Complex.ofRealHom.mapMatrix
  have hrhoC : spectralRadius ℂ (splittingIterMatrix Mc Nc) < 1 := by
    rwa [splittingIterMatrix_def, ← map_inv_mul_ofReal hsplit.isUnit rfl rfl,
      ← splittingIterMatrix_def]
  have hconvC :=
    (forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one hsplitC hAc).mpr hrhoC
      (Complex.ofReal ∘ b) (Complex.ofReal ∘ d₀)
  have hstep_map : ∀ k : ℕ,
      (splittingStep Mc Nc (Complex.ofReal ∘ b))^[k] (Complex.ofReal ∘ d₀) =
        Complex.ofReal ∘ ((splittingStep M N b)^[k] d₀) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, splittingStep_def,
        splittingStep_def]
      have hMinv : Mc⁻¹ = M⁻¹.map Complex.ofReal :=
        (map_nonsing_inv_of_ringHom Complex.ofRealHom M hsplit.isUnit).symm
      ext i
      dsimp only [Nc]
      simp only [Function.comp_apply, mulVec, dotProduct, Pi.add_apply, map_apply, hMinv,
        Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul]
  have hsol_map : Ac⁻¹ *ᵥ (Complex.ofReal ∘ b) = Complex.ofReal ∘ (A⁻¹ *ᵥ b) := by
    have hAinv : Ac⁻¹ = A⁻¹.map Complex.ofReal :=
      (map_nonsing_inv_of_ringHom Complex.ofRealHom A hA).symm
    ext i
    simp [hAinv, mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  have hconv : Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] d₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hci := (tendsto_pi_nhds.mp hconvC) i
    simp only [hstep_map, hsol_map, Function.comp_apply] at hci
    exact ((Complex.continuous_re.tendsto _).comp hci).congr (by simp)
  refine ⟨hconv, ?_⟩
  have hshift : Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k + 1] d₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hconv
  simpa using hshift.sub hconv

/-- Finite-step inner termination under complex spectral radius `< 1`: for every `ε > 0`, there
exists `k : ℕ` with `‖(splittingStep M N b)^[k + 1] d₀ - (splittingStep M N b)^[k] d₀‖ < ε`. -/
theorem exists_norm_splittingStep_succ_sub_lt {A M N : Matrix (Fin n) (Fin n) ℝ}
    (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A)
    (hrho : spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal) < 1)
    (b d₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ‖(splittingStep M N b)^[k + 1] d₀ - (splittingStep M N b)^[k] d₀‖ < ε := by
  have hzero :=
    (forall_tendsto_splittingStep_iterate_of_spectralRadius_map_lt_one hsplit hA hrho b d₀).2
  have hball : ∀ᶠ k in atTop,
      dist ((splittingStep M N b)^[k + 1] d₀ - (splittingStep M N b)^[k] d₀) 0 < ε :=
    hzero.eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨k, hk⟩ := hball.exists
  exact ⟨k, by simpa [dist_zero_right] using hk⟩

end RealComplexBridge

end GeneralizedSchemes

/-! ### 3. Strict row diagonal dominance for generalized splittings -/

section GeneralizedDiagDominance

variable {n : ℕ}

private lemma offDiagRowSum_entrywise_le {K : Type*} [NormedField K]
    {A B : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, ‖A i i‖ ≤ ‖B i i‖)
    (hoff : ∀ i j : Fin n, i ≠ j → ‖B i j‖ ≤ ‖A i j‖)
    (hA : A.IsStrictlyRowDiagDominant) : B.IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_iff] at hA ⊢
  intro i
  have hsum : B.offDiagRowSum i ≤ A.offDiagRowSum i := by
    rw [offDiagRowSum_def, offDiagRowSum_def]
    exact Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.mem_erase.mp hj).1.symm
  exact (hsum.trans_lt (hA i)).trans_le (hdiag i)

/-- Strict row diagonal dominance is inherited by `bandedPart m A`. -/
theorem IsStrictlyRowDiagDominant.bandedPart {K : Type*} [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsStrictlyRowDiagDominant) (m : ℕ) :
    (Matrix.bandedPart m A).IsStrictlyRowDiagDominant :=
  offDiagRowSum_entrywise_le
    (fun i ↦ by simp [Matrix.bandedPart_apply, Nat.dist_self])
    (fun i j _ ↦ by
      rw [Matrix.bandedPart_apply]
      split_ifs
      · exact le_rfl
      · simp [norm_nonneg])
    hA

/-- For strictly row diagonally dominant `A`, `bandedPart m A` is a unit. -/
theorem IsStrictlyRowDiagDominant.isUnit_bandedPart {K : Type*} [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsStrictlyRowDiagDominant) (m : ℕ) :
    IsUnit (Matrix.bandedPart m A) :=
  (hA.bandedPart m).isUnit

/-- For strictly row diagonally dominant `A` and `‖ω‖ ≤ 1`, `T_m - ω • E_m` is strictly row
diagonally dominant. -/
theorem IsStrictlyRowDiagDominant.bandedPart_sub_smul_lower {K : Type*} [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsStrictlyRowDiagDominant) (m : ℕ) {ω : K}
    (hω : ‖ω‖ ≤ 1) :
    (Matrix.bandedPart m A - ω • bandedStrictLowerNegPart m A).IsStrictlyRowDiagDominant :=
  offDiagRowSum_entrywise_le
    (fun i ↦ by
      have hnot : ¬ i.val + m < i.val := by omega
      simp [Matrix.bandedPart_apply, bandedStrictLowerNegPart_apply, Nat.dist_self, hnot])
    (fun i j _ ↦ by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.bandedPart_apply,
        bandedStrictLowerNegPart_apply]
      by_cases hband : Nat.dist i.val j.val ≤ m
      · have hnot : ¬ j.val + m < i.val := by
          rw [Nat.dist_eq_max_sub_min] at hband; omega
        simp [hband, hnot]
      · by_cases hlt : j.val + m < i.val
        · simp only [hband, ↓reduceIte, hlt, zero_sub, norm_neg, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hω
        · simp [hband, hlt, norm_nonneg])
    hA

/-- For strictly row diagonally dominant `A` and `‖ω‖ ≤ 1` with `ω ≠ 0`, `gsorM m A ω` is a unit. -/
theorem IsStrictlyRowDiagDominant.isUnit_gsorM {K : Type*} [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsStrictlyRowDiagDominant) (m : ℕ) {ω : K}
    (hω0 : ω ≠ 0) (hω1 : ‖ω‖ ≤ 1) : IsUnit (gsorM m A ω) :=
  (isUnit_gsorM_iff hω0).mpr (hA.bandedPart_sub_smul_lower m hω1).isUnit

/-- For strictly row diagonally dominant `A` and `‖ω‖ ≤ 1` with `ω ≠ 0`,
`(gsorM m A ω, gsorN m A ω)` is a nonsingular matrix splitting of `A`. -/
theorem IsStrictlyRowDiagDominant.isMatrixSplitting_gsor {K : Type*} [NormedField K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsStrictlyRowDiagDominant) (m : ℕ) {ω : K}
    (hω0 : ω ≠ 0) (hω1 : ‖ω‖ ≤ 1) :
    A.IsMatrixSplitting (gsorM m A ω) (gsorN m A ω) :=
  Matrix.isMatrixSplitting_gsor (hA.isUnit_gsorM m hω0 hω1)

/-- Strict row diagonal dominance is preserved by `A.map Complex.ofReal`. -/
theorem IsStrictlyRowDiagDominant.map_ofReal {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsStrictlyRowDiagDominant) : (A.map Complex.ofReal).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_iff] at hA ⊢
  intro i
  simpa [offDiagRowSum_def, Real.norm_eq_abs, Complex.norm_real] using hA i

private lemma spectrum_lt_one_of_diagDom_pencil {A M N : Matrix (Fin n) (Fin n) ℂ}
    (hsplit : A.IsMatrixSplitting M N)
    (hdom : ∀ μ : ℂ, 1 ≤ ‖μ‖ → (M - μ⁻¹ • N).IsStrictlyRowDiagDominant) :
    spectralRadius ℂ (splittingIterMatrix M N) < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hlt : ∀ μ ∈ spectrum ℂ (splittingIterMatrix M N), ‖μ‖ < 1 := by
      intro μ hμ
      by_contra! hge
      have hμ0 : μ ≠ 0 := by intro h0; subst h0; norm_num at hge
      have hroot : (splittingIterMatrix M N).charpoly.eval μ = 0 :=
        mem_spectrum_iff_isRoot_charpoly.mp hμ
      rw [eval_charpoly, show scalar (Fin n) μ - splittingIterMatrix M N =
          -(splittingIterMatrix M N - μ • 1) by
        ext i j; by_cases hij : i = j <;> simp [hij], det_neg, mul_eq_zero] at hroot
      obtain ⟨v, hv_ne, hv_ker⟩ :=
        exists_mulVec_eq_zero_iff.mpr
          (hroot.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      have hGv : splittingIterMatrix M N *ᵥ v = μ • v :=
        sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)
      have hMNv : (M - μ⁻¹ • N) *ᵥ v = 0 := by
        have hM_mul := congrArg (M *ᵥ ·) hGv
        rw [splittingIterMatrix_def, mulVec_mulVec, ← Matrix.mul_assoc,
          mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hsplit.isUnit),
          Matrix.one_mul, mulVec_smul] at hM_mul
        have hscaled := congrArg (μ⁻¹ • ·) hM_mul
        rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul] at hscaled
        rw [sub_mulVec, smul_mulVec, ← hscaled, sub_self]
      exact hv_ne (mulVec_injective_iff_isUnit.mpr (hdom μ hge).isUnit
        (hMNv.trans (mulVec_zero _).symm))
    have hspec_bdd : ∃ r < (1 : ℝ), 0 ≤ r ∧
        ∀ μ ∈ spectrum ℂ (splittingIterMatrix M N), ‖μ‖ ≤ r := by
      by_cases hne : (spectrum ℂ (splittingIterMatrix M N)).Nonempty
      · obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ :=
          exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hne
        refine ⟨‖μ₀‖, hlt μ₀ hμ₀_mem, norm_nonneg _, fun μ hμ ↦ ?_⟩
        have hle : ‖μ‖ₑ ≤ ‖μ₀‖ₑ := by
          rw [hμ₀_eq, spectralRadius_eq_of_unital]
          exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (splittingIterMatrix M N)) ↦ ‖k‖ₑ) μ hμ
        rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm] at hle
        exact_mod_cast hle
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, zero_lt_one, le_rfl, fun μ hμ ↦ by rw [hne] at hμ; simp at hμ⟩
    obtain ⟨r₀, hr₀_lt, hr₀_nn, hspec⟩ := hspec_bdd
    obtain ⟨S, hS_unit, hS_norm⟩ := exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum
      (splittingIterMatrix M N) hr₀_nn hspec (ε := (1 - r₀) / 2) (by linarith)
    exact (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mp
      ((tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one _).mpr
        ⟨S, hS_unit, by linarith⟩)

/-- **Strict row diagonal dominance implies `spectralRadius ℂ (gJacobiMatrix m A) < 1`** for
every bandwidth `m : ℕ`. -/
theorem IsStrictlyRowDiagDominant.spectralRadius_gJacobiMatrix_lt_one
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsStrictlyRowDiagDominant) (m : ℕ) :
    spectralRadius ℂ (gJacobiMatrix m A) < 1 := by
  rw [gJacobiMatrix_eq_splittingIterMatrix]
  refine spectrum_lt_one_of_diagDom_pencil (isMatrixSplitting_gJacobi (hA.isUnit_bandedPart m)) ?_
  intro μ hμ
  refine offDiagRowSum_entrywise_le
    (fun i ↦ by
      have hnot1 : ¬ i.val + m < i.val := by omega
      simp [Matrix.bandedPart_apply, bandedStrictLowerNegPart_apply, bandedStrictUpperNegPart_apply,
        Nat.dist_self, hnot1])
    (fun i j hij ↦ ?_) hA
  have hinv_le : ‖μ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hμ
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.bandedPart_apply, bandedStrictLowerNegPart_apply, bandedStrictUpperNegPart_apply]
  by_cases hband : Nat.dist i.val j.val ≤ m
  · have h1 : ¬ j.val + m < i.val := by rw [Nat.dist_eq_max_sub_min] at hband; omega
    have h2 : ¬ i.val + m < j.val := by rw [Nat.dist_eq_max_sub_min] at hband; omega
    simp [hband, h1, h2]
  · rw [Nat.dist_eq_max_sub_min] at hband
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : ¬ j.val + m < i.val := by omega
      have h2 : i.val + m < j.val := by omega
      simp only [show ¬ Nat.dist i.val j.val ≤ m by rw [Nat.dist_eq_max_sub_min]; omega,
        ↓reduceIte, h1, h2, zero_add, zero_sub, norm_neg, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hinv_le
    · have h1 : j.val + m < i.val := by omega
      have h2 : ¬ i.val + m < j.val := by omega
      simp only [show ¬ Nat.dist i.val j.val ≤ m by rw [Nat.dist_eq_max_sub_min]; omega,
        ↓reduceIte, h1, h2, add_zero, zero_sub, norm_neg, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hinv_le

/-- **Strict row diagonal dominance implies `spectralRadius ℂ (gsorMatrix m A ω) < 1`** for every
bandwidth `m : ℕ` and real relaxation parameter `ω ∈ Set.Ioc 0 1`. -/
theorem IsStrictlyRowDiagDominant.spectralRadius_gsorMatrix_lt_one
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsStrictlyRowDiagDominant) (m : ℕ)
    {ω : ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    spectralRadius ℂ (gsorMatrix m A (ω : ℂ)) < 1 := by
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.1.ne'
  have hω_norm : ‖(ω : ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_pos hω.1] using hω.2
  rw [← splittingIterMatrix_gsor m A hω_ne]
  refine spectrum_lt_one_of_diagDom_pencil (hA.isMatrixSplitting_gsor m hω_ne hω_norm) ?_
  intro μ hμ
  let c : ℂ := 1 - ((1 - ω : ℝ) : ℂ) * μ⁻¹
  have hinv_le : ‖μ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hμ
  have h1ω_nn : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  have hc_lb : ω ≤ ‖c‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖((1 - ω : ℝ) : ℂ) * μ⁻¹‖ ≤ ‖c‖ := norm_sub_norm_le _ _
    have hterm : ‖((1 - ω : ℝ) : ℂ) * μ⁻¹‖ ≤ 1 - ω := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1ω_nn]
      exact mul_le_of_le_one_right h1ω_nn hinv_le
    simp only [norm_one] at htri
    linarith
  have hc_pos : 0 < ‖c‖ := hω.1.trans_le hc_lb
  rw [isStrictlyRowDiagDominant_iff]
  intro i
  have hdom_i := hA i
  have hc_mul : ‖c‖ * A.offDiagRowSum i < ‖c‖ * ‖A i i‖ :=
    mul_lt_mul_of_pos_left hdom_i hc_pos
  have hdiag_eq : ‖(gsorM m A (ω : ℂ) - μ⁻¹ • gsorN m A (ω : ℂ)) i i‖ =
      ‖(ω : ℂ)⁻¹‖ * (‖c‖ * ‖A i i‖) := by
    have hnot1 : ¬ i.val + m < i.val := by omega
    have hentry : (gsorM m A (ω : ℂ) - μ⁻¹ • gsorN m A (ω : ℂ)) i i =
        (ω : ℂ)⁻¹ * (c * A i i) := by
      rw [Matrix.sub_apply, gsorM_def, gsorN_def, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, Matrix.bandedPart_apply, bandedStrictLowerNegPart_apply,
        bandedStrictUpperNegPart_apply, Nat.dist_self]
      simp only [Nat.zero_le, ↓reduceIte, hnot1, sub_zero, add_zero]
      dsimp only [c]
      push_cast
      field_simp [hω_ne]
    rw [hentry, norm_mul, norm_mul]
  have hoff_le : (gsorM m A (ω : ℂ) - μ⁻¹ • gsorN m A (ω : ℂ)).offDiagRowSum i ≤
      ‖(ω : ℂ)⁻¹‖ * (‖c‖ * A.offDiagRowSum i) := by
    rw [offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hentry_le : ‖(gsorM m A (ω : ℂ) - μ⁻¹ • gsorN m A (ω : ℂ)) i j‖ ≤
        ‖(ω : ℂ)⁻¹‖ * (‖c‖ * ‖A i j‖) := by
      rw [Matrix.sub_apply, gsorM_def, gsorN_def, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, Matrix.bandedPart_apply, bandedStrictLowerNegPart_apply,
        bandedStrictUpperNegPart_apply]
      by_cases hband : Nat.dist i.val j.val ≤ m
      · have h1 : ¬ j.val + m < i.val := by rw [Nat.dist_eq_max_sub_min] at hband; omega
        have h2 : ¬ i.val + m < j.val := by rw [Nat.dist_eq_max_sub_min] at hband; omega
        have hent : (ω : ℂ)⁻¹ * A i j - μ⁻¹ * (((ω : ℂ)⁻¹ - 1) * A i j) =
            (ω : ℂ)⁻¹ * (c * A i j) := by
          dsimp [c]; push_cast; field_simp [hω_ne]
        simp only [hband, ↓reduceIte, h1, h2, sub_zero, add_zero]
        rw [hent, norm_mul, norm_mul]
      · rw [Nat.dist_eq_max_sub_min] at hband
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have h1 : ¬ j.val + m < i.val := by omega
          have h2 : i.val + m < j.val := by omega
          have hnotd : ¬ Nat.dist i.val j.val ≤ m := by rw [Nat.dist_eq_max_sub_min]; omega
          simp only [hnotd, ↓reduceIte, mul_zero, h1, h2, zero_sub, zero_add, sub_zero,
            neg_neg, mul_neg, norm_mul]
          have hle1 : ‖μ⁻¹‖ * ‖A i j‖ ≤ 1 * ‖A i j‖ :=
            mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
          have hle2 : 1 * ‖A i j‖ = ‖(ω : ℂ)⁻¹‖ * (ω * ‖A i j‖) := by
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hω.1.le,
              ← mul_assoc, inv_mul_cancel₀ hω.1.ne', one_mul]
          calc
            ‖μ⁻¹‖ * ‖A i j‖ ≤ ‖(ω : ℂ)⁻¹‖ * (ω * ‖A i j‖) := hle1.trans_eq hle2
            _ ≤ ‖(ω : ℂ)⁻¹‖ * (‖c‖ * ‖A i j‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_lb (norm_nonneg _))
                (norm_nonneg _)
        · have h1 : j.val + m < i.val := by omega
          have h2 : ¬ i.val + m < j.val := by omega
          have hnotd : ¬ Nat.dist i.val j.val ≤ m := by rw [Nat.dist_eq_max_sub_min]; omega
          simp only [hnotd, ↓reduceIte, mul_zero, h1, h2, zero_sub, add_zero, sub_zero,
            norm_neg]
          have hle2 : ‖A i j‖ = ‖(ω : ℂ)⁻¹‖ * (ω * ‖A i j‖) := by
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hω.1.le,
              ← mul_assoc, inv_mul_cancel₀ hω.1.ne', one_mul]
          calc
            ‖A i j‖ = ‖(ω : ℂ)⁻¹‖ * (ω * ‖A i j‖) := hle2
            _ ≤ ‖(ω : ℂ)⁻¹‖ * (‖c‖ * ‖A i j‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_lb (norm_nonneg _))
                (norm_nonneg _)
    simpa [mul_assoc] using hentry_le
  rw [hdiag_eq]
  exact hoff_le.trans_lt (mul_lt_mul_of_pos_left hc_mul (norm_pos_iff.mpr (inv_ne_zero hω_ne)))

/-- **Strict row diagonal dominance implies `spectralRadius ℂ (gGaussSeidelMatrix m A) < 1`**. -/
theorem IsStrictlyRowDiagDominant.spectralRadius_gGaussSeidelMatrix_lt_one
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsStrictlyRowDiagDominant) (m : ℕ) :
    spectralRadius ℂ (gGaussSeidelMatrix m A) < 1 := by
  simpa using hA.spectralRadius_gsorMatrix_lt_one m (ω := 1) ⟨zero_lt_one, le_rfl⟩

/-- Real GSOR global convergence under strict row diagonal dominance and `ω ∈ Set.Ioc 0 1`. -/
theorem IsStrictlyRowDiagDominant.forall_tendsto_gsor_iterate {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsStrictlyRowDiagDominant) (m : ℕ) {ω : ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (b d₀ : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ (splittingStep (gsorM m A ω) (gsorN m A ω) b)^[k] d₀)
      atTop (nhds (A⁻¹ *ᵥ b)) ∧
      Tendsto (fun k : ℕ ↦
        (splittingStep (gsorM m A ω) (gsorN m A ω) b)^[k + 1] d₀ -
          (splittingStep (gsorM m A ω) (gsorN m A ω) b)^[k] d₀) atTop (nhds 0) := by
  have hω_ne : ω ≠ 0 := hω.1.ne'
  have hω_norm : ‖ω‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_pos hω.1] using hω.2
  have hsplit := hA.isMatrixSplitting_gsor m hω_ne hω_norm
  have hrho :
      spectralRadius ℂ ((splittingIterMatrix (gsorM m A ω) (gsorN m A ω)).map Complex.ofReal) <
        1 := by
    rw [splittingIterMatrix_gsor m A hω_ne,
      gsorMatrix_map_ofReal ((isUnit_gsorM_iff hω_ne).mp hsplit.isUnit)]
    exact hA.map_ofReal.spectralRadius_gsorMatrix_lt_one m hω
  exact forall_tendsto_splittingStep_iterate_of_spectralRadius_map_lt_one hsplit hA.isUnit hrho b d₀

end GeneralizedDiagDominance

/-! ### 4. Generalized Ostrowski–Reich theorem and Stein–Lyapunov ω-barrier -/

section GeneralizedOstrowskiReich

variable {n : ℕ}

/-- For Hermitian `A`, `(gsorM m A ω)ᴴ + gsorN m A ω = ((2 - ω) / ω) • T_m`. -/
theorem IsHermitian.gsorM_conjTranspose_add_gsorN {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (m : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    (gsorM m A (RCLike.ofReal ω : 𝕜))ᴴ + gsorN m A (RCLike.ofReal ω : 𝕜) =
      (RCLike.ofReal ((2 - ω) / ω) : 𝕜) • bandedPart m A := by
  have hT_herm : (bandedPart m A)ᴴ = bandedPart m A := by rw [← bandedPart_conjTranspose, hA.eq]
  have hE_herm : (bandedStrictLowerNegPart m A)ᴴ = bandedStrictUpperNegPart m A := by
    rw [← bandedStrictUpperNegPart_conjTranspose, hA.eq]
  have hscalar : (RCLike.ofReal ω⁻¹ : 𝕜) + ((RCLike.ofReal ω⁻¹ : 𝕜) - 1) =
      (RCLike.ofReal ((2 - ω) / ω) : 𝕜) := by
    rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub, ← RCLike.ofReal_add]
    congr 1
    field_simp [hω]
    ring
  rw [gsorM_def, gsorN_def, conjTranspose_sub, conjTranspose_smul, hT_herm, hE_herm,
    ← RCLike.ofReal_inv, show star (RCLike.ofReal ω⁻¹ : 𝕜) = RCLike.ofReal ω⁻¹ by simp]
  rw [show ((RCLike.ofReal ω⁻¹ : 𝕜) • bandedPart m A - bandedStrictUpperNegPart m A) +
      (((RCLike.ofReal ω⁻¹ : 𝕜) - 1) • bandedPart m A + bandedStrictUpperNegPart m A) =
      ((RCLike.ofReal ω⁻¹ : 𝕜) + ((RCLike.ofReal ω⁻¹ : 𝕜) - 1)) • bandedPart m A by
    rw [add_smul]; abel, hscalar]

/-- Symmetric-part identity for Hermitian `A`:
`(gsorM m A ω)ᴴ + gsorM m A ω = ((2 - ω) / ω) • T_m + A`. -/
theorem IsHermitian.gsorM_conjTranspose_add_gsorM {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (m : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    (gsorM m A (RCLike.ofReal ω : 𝕜))ᴴ + gsorM m A (RCLike.ofReal ω : 𝕜) =
      (RCLike.ofReal ((2 - ω) / ω) : 𝕜) • bandedPart m A + A := by
  have h1 := hA.gsorM_conjTranspose_add_gsorN m hω
  have h2 := gsorM_sub_gsorN m A (RCLike.ofReal ω : 𝕜)
  calc
    (gsorM m A (RCLike.ofReal ω : 𝕜))ᴴ + gsorM m A (RCLike.ofReal ω : 𝕜) =
        ((gsorM m A (RCLike.ofReal ω : 𝕜))ᴴ + gsorN m A (RCLike.ofReal ω : 𝕜)) +
          (gsorM m A (RCLike.ofReal ω : 𝕜) - gsorN m A (RCLike.ofReal ω : 𝕜)) := by
      abel
    _ = (RCLike.ofReal ((2 - ω) / ω) : 𝕜) • bandedPart m A + A := by rw [h1, h2]

private lemma isUnit_of_conjTranspose_add_self_posDef {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : (Mᴴ + M).PosDef) : IsUnit M := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  set z : Fin n → 𝕜 := x - y
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
  have hMz : M *ᵥ z = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hquad1 : star z ⬝ᵥ (M *ᵥ z) = 0 := by rw [hMz, dotProduct_zero]
  have hquad2 : star z ⬝ᵥ (Mᴴ *ᵥ z) = 0 := by
    rw [dotProduct_mulVec, vecMul_conjTranspose, star_star, hMz, star_zero, zero_dotProduct]
  have hpos := hM.re_dotProduct_pos hz_ne
  rw [add_mulVec, dotProduct_add, hquad2, hquad1, add_zero, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Unconditional GSOR preconditioner invertibility**: if `A.PosDef`, `(bandedPart m A).PosDef`,
and `ω ∈ Set.Ioo (0 : ℝ) 2`, then both `gsorM m A (RCLike.ofReal ω)` and
`bandedPart m A - (RCLike.ofReal ω) • bandedStrictLowerNegPart m A` are units (for all `m : ℕ`). -/
theorem PosDef.isUnit_gsorM {𝕜 : Type*} [RCLike 𝕜] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) {m : ℕ} (hTm : (bandedPart m A).PosDef) {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2) :
    IsUnit (gsorM m A (RCLike.ofReal ω : 𝕜)) ∧
      IsUnit (bandedPart m A - (RCLike.ofReal ω : 𝕜) • bandedStrictLowerNegPart m A) := by
  have hpos_coef : (0 : 𝕜) < RCLike.ofReal ((2 - ω) / ω) :=
    RCLike.ofReal_pos.mpr (div_pos (by linarith [hω.2]) hω.1)
  have hsum_pd : ((gsorM m A (RCLike.ofReal ω : 𝕜))ᴴ +
      gsorM m A (RCLike.ofReal ω : 𝕜)).PosDef := by
    rw [hA.isHermitian.gsorM_conjTranspose_add_gsorM m hω.1.ne']
    exact (hTm.smul hpos_coef).add hA
  have hunitM : IsUnit (gsorM m A (RCLike.ofReal ω : 𝕜)) :=
    isUnit_of_conjTranspose_add_self_posDef hsum_pd
  exact ⟨hunitM, (isUnit_gsorM_iff (RCLike.ofReal_ne_zero.mpr hω.1.ne')).mp hunitM⟩

/-- **`P`-regularity of Hermitian GSOR splittings**: if `A : Matrix (Fin n) (Fin n) ℂ` is Hermitian,
`(bandedPart m A).PosDef`, `ω ∈ Set.Ioo (0 : ℝ) 2`, and `IsUnit (gsorM m A (ω : ℂ))`, then
`(gsorM m A (ω : ℂ), gsorN m A (ω : ℂ))` is `P`-regular for `A`. -/
theorem IsHermitian.isPRegularSplitting_gsor {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {m : ℕ} (hTm : (bandedPart m A).PosDef) {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2)
    (hM : IsUnit (gsorM m A (ω : ℂ))) :
    A.IsPRegularSplitting (gsorM m A (ω : ℂ)) (gsorN m A (ω : ℂ)) := by
  refine isPRegularSplitting_iff.mpr ⟨isMatrixSplitting_gsor hM, ?_⟩
  have hsum : (gsorM m A (ω : ℂ))ᴴ + gsorN m A (ω : ℂ) =
      (((2 - ω) / ω : ℝ) : ℂ) • bandedPart m A :=
    hA.gsorM_conjTranspose_add_gsorN m hω.1.ne'
  rw [hsum]
  exact hTm.smul (Complex.zero_lt_real.mpr (div_pos (by linarith [hω.2]) hω.1))

/-- **Generalized Ostrowski–Reich theorem (equivalence form)**: if `A : Matrix (Fin n) (Fin n) ℂ`
is Hermitian, `(bandedPart m A).PosDef`, `ω ∈ Set.Ioo (0 : ℝ) 2`, and `IsUnit (gsorM m A (ω : ℂ))`,
then `spectralRadius ℂ (gsorMatrix m A (ω : ℂ)) < 1 ↔ A.PosDef`. -/
theorem IsHermitian.spectralRadius_gsorMatrix_lt_one_iff_posDef {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {m : ℕ} (hTm : (bandedPart m A).PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (hM : IsUnit (gsorM m A (ω : ℂ))) :
    spectralRadius ℂ (gsorMatrix m A (ω : ℂ)) < 1 ↔ A.PosDef := by
  rw [← splittingIterMatrix_gsor m A (Complex.ofReal_ne_zero.mpr hω.1.ne')]
  exact (hA.posDef_iff_spectralRadius_splittingIterMatrix_lt_one
    (hA.isPRegularSplitting_gsor hTm hω hM)).symm

/-- **Generalized Ostrowski–Reich theorem (SPD forward form)**: if `A : Matrix (Fin n) (Fin n) ℂ`
is positive definite, `(bandedPart m A).PosDef`, and `ω ∈ Set.Ioo (0 : ℝ) 2`, then
`gsorM m A (ω : ℂ)` is invertible and `spectralRadius ℂ (gsorMatrix m A (ω : ℂ)) < 1`. -/
theorem PosDef.spectralRadius_gsorMatrix_lt_one {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef)
    {m : ℕ} (hTm : (bandedPart m A).PosDef) {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2) :
    IsUnit (gsorM m A (ω : ℂ)) ∧ spectralRadius ℂ (gsorMatrix m A (ω : ℂ)) < 1 := by
  have hunit := (hA.isUnit_gsorM (𝕜 := ℂ) hTm hω).1
  exact ⟨hunit, (hA.isHermitian.spectralRadius_gsorMatrix_lt_one_iff_posDef hTm hω hunit).mpr hA⟩

/-- **Generalized Ostrowski–Reich real GSOR convergence theorem**: for real SPD `A` whose `m`-band
truncation `bandedPart m A` is SPD, and any `ω ∈ Set.Ioo (0 : ℝ) 2`, `(gsorM m A ω, gsorN m A ω)`
is a nonsingular splitting of `A` and the GSOR iterates converge globally to `A⁻¹ *ᵥ b` with
step increments converging to `0`. -/
theorem PosDef.forall_tendsto_gsor_iterate_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {m : ℕ} (hTm : (bandedPart m A).PosDef) {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2)
    (b d₀ : Fin n → ℝ) :
    A.IsMatrixSplitting (gsorM m A ω) (gsorN m A ω) ∧
      Tendsto (fun k : ℕ ↦ (splittingStep (gsorM m A ω) (gsorN m A ω) b)^[k] d₀)
        atTop (nhds (A⁻¹ *ᵥ b)) ∧
      Tendsto (fun k : ℕ ↦
        (splittingStep (gsorM m A ω) (gsorN m A ω) b)^[k + 1] d₀ -
          (splittingStep (gsorM m A ω) (gsorN m A ω) b)^[k] d₀) atTop (nhds 0) := by
  have hunit : IsUnit (gsorM m A ω) ∧ IsUnit (bandedPart m A - ω • bandedStrictLowerNegPart m A) :=
    by simpa using hA.isUnit_gsorM (𝕜 := ℝ) hTm hω
  have hsplit := isMatrixSplitting_gsor hunit.1
  have hAc : (A.map Complex.ofReal).PosDef := hA.map_ofReal
  have hTmc : (bandedPart m (A.map Complex.ofReal)).PosDef := by
    rw [← bandedPart_map_ofReal]; exact hTm.map_ofReal
  have hrho :
      spectralRadius ℂ ((splittingIterMatrix (gsorM m A ω) (gsorN m A ω)).map Complex.ofReal) <
        1 := by
    rw [splittingIterMatrix_gsor m A hω.1.ne', gsorMatrix_map_ofReal hunit.2]
    exact (hAc.spectralRadius_gsorMatrix_lt_one hTmc hω).2
  have hconv :=
    forall_tendsto_splittingStep_iterate_of_spectralRadius_map_lt_one hsplit hA.isUnit hrho b d₀
  exact ⟨hsplit, hconv.1, hconv.2⟩

private lemma quad_conjTranspose_mul_mul_c (P X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ ((Xᴴ * P * X) *ᵥ x) = star (X *ᵥ x) ⬝ᵥ (P *ᵥ (X *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
    star_star]

/-- **Generalized Kahan / Stein–Lyapunov ω-barrier**: on nonempty index set `[NeZero n]`, if
`A.PosDef`, `(bandedPart m A).PosSemidef`, `ω ≠ 0`, `IsUnit (gsorM m A (ω : ℂ))`, and
`spectralRadius ℂ (gsorMatrix m A (ω : ℂ)) < 1`, then necessarily `0 < ω ∧ ω < 2`. -/
theorem PosDef.mem_Ioo_zero_two_of_spectralRadius_gsorMatrix_lt_one [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) {m : ℕ} (hTm : (bandedPart m A).PosSemidef)
    {ω : ℝ} (hω : ω ≠ 0) (hM : IsUnit (gsorM m A (ω : ℂ)))
    (hrho : spectralRadius ℂ (gsorMatrix m A (ω : ℂ)) < 1) : 0 < ω ∧ ω < 2 := by
  by_contra hnot
  set G := splittingIterMatrix (gsorM m A (ω : ℂ)) (gsorN m A (ω : ℂ))
  have hG_eq : G = gsorMatrix m A (ω : ℂ) :=
    splittingIterMatrix_gsor m A (Complex.ofReal_ne_zero.mpr hω)
  have hrhoG : spectralRadius ℂ G < 1 := hG_eq ▸ hrho
  have hSL : A - Gᴴ * A * G =
      (((2 - ω) / ω : ℝ) : ℂ) • ((1 - G)ᴴ * bandedPart m A * (1 - G)) := by
    have h1 := hA.isHermitian.stein_lyapunov_splittingIterMatrix (isMatrixSplitting_gsor hM)
    have h2 : (gsorM m A (ω : ℂ))ᴴ + gsorN m A (ω : ℂ) =
        (((2 - ω) / ω : ℝ) : ℂ) • bandedPart m A :=
      hA.isHermitian.gsorM_conjTranspose_add_gsorN m hω
    change A - Gᴴ * A * G =
      (1 - G)ᴴ * ((gsorM m A (ω : ℂ))ᴴ + gsorN m A (ω : ℂ)) * (1 - G) at h1
    rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul]
  have hcoef_le : (2 - ω) / ω ≤ 0 := by
    by_cases hneg : ω < 0
    · exact div_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
    · push Not at hneg
      have hpos : 0 < ω := lt_of_le_of_ne hneg hω.symm
      have hge2 : 2 ≤ ω := by
        by_contra hlt2; push Not at hlt2; exact hnot ⟨hpos, hlt2⟩
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  have hQ_psd : (((1 - G)ᴴ * bandedPart m A * (1 - G))).PosSemidef :=
    hTm.conjTranspose_mul_mul_same (1 - G)
  have hstep : ∀ x : Fin n → ℂ,
      Complex.re (star x ⬝ᵥ (A *ᵥ x)) ≤ Complex.re (star (G *ᵥ x) ⬝ᵥ (A *ᵥ (G *ᵥ x))) := by
    intro x
    have hquad_rhs : Complex.re (star x ⬝ᵥ ((A - Gᴴ * A * G) *ᵥ x)) ≤ 0 := by
      rw [hSL, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hcoef_le (hQ_psd.re_dotProduct_nonneg x)
    have hquad_sub : star x ⬝ᵥ ((A - Gᴴ * A * G) *ᵥ x) =
        star x ⬝ᵥ (A *ᵥ x) - star (G *ᵥ x) ⬝ᵥ (A *ᵥ (G *ᵥ x)) := by
      rw [sub_mulVec, dotProduct_sub, quad_conjTranspose_mul_mul_c A G x]
    rw [hquad_sub, Complex.sub_re] at hquad_rhs
    linarith
  have hiter : ∀ k : ℕ, ∀ x : Fin n → ℂ,
      Complex.re (star x ⬝ᵥ (A *ᵥ x)) ≤
        Complex.re (star (G ^ k *ᵥ x) ⬝ᵥ (A *ᵥ (G ^ k *ᵥ x))) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', ← mulVec_mulVec]
      exact (ih x).trans (hstep (G ^ k *ᵥ x))
  let x₀ : Fin n → ℂ := Pi.single 0 1
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [x₀] at h0
  have hpos0 : 0 < Complex.re (star x₀ ⬝ᵥ (A *ᵥ x₀)) := hA.re_dotProduct_pos hx₀
  have hGx_zero : Tendsto (fun k : ℕ ↦ G ^ k *ᵥ x₀) atTop (nhds 0) :=
    (forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one G).mpr hrhoG x₀
  have hquad_cont : Continuous (fun w : Fin n → ℂ ↦ Complex.re (star w ⬝ᵥ (A *ᵥ w))) := by
    simp only [dotProduct, mulVec]; fun_prop
  have hquad_zero :
      Tendsto (fun k : ℕ ↦ Complex.re (star (G ^ k *ᵥ x₀) ⬝ᵥ (A *ᵥ (G ^ k *ᵥ x₀))))
        atTop (nhds 0) := by
    simpa [Function.comp_def] using (hquad_cont.tendsto 0).comp hGx_zero
  have hle0 : Complex.re (star x₀ ⬝ᵥ (A *ᵥ x₀)) ≤ 0 :=
    ge_of_tendsto hquad_zero (Eventually.of_forall fun k ↦ hiter k x₀)
  linarith

end GeneralizedOstrowskiReich

/-! ### 5. Non-vacuity and hypothesis-sharpness witnesses on `Fin 3` -/

section Witnesses

/-- **Positive `Fin 3` witness**: an SPD strictly diagonally dominant real matrix `A` with nonzero
entries outside the `1`-band whose `1`-band truncation `bandedPart 1 A` is also SPD, so GSOR
converges for every `ω ∈ Set.Ioo 0 2`. -/
theorem exists_posDef_and_bandedPart_posDef_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.PosDef ∧ (bandedPart 1 A).PosDef ∧ A.IsStrictlyRowDiagDominant ∧ A 0 2 ≠ 0 ∧
        ∀ ω ∈ Set.Ioo (0 : ℝ) 2,
          spectralRadius ℂ (gsorMatrix 1 (A.map Complex.ofReal) (ω : ℂ)) < 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then 4 else if Nat.dist i.val j.val = 1 then 1 else 1 / 2
  have hsym : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Nat.dist_eq_max_sub_min]
  have hdom : A.IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro i
    fin_cases i <;> simp [offDiagRowSum_def, A, Fin.sum_univ_three] <;>
      norm_num [Nat.dist_eq_max_sub_min]
  have hpos_diag : ∀ i : Fin 3, 0 ≤ A i i := fun i ↦ by fin_cases i <;> norm_num [A]
  have hpd : A.PosDef := (isHermitian_iff_isSymm.mpr hsym).posDef_of_isStrictlyRowDiagDominant
    hpos_diag hdom
  have hTm_pd : (bandedPart 1 A).PosDef := by
    refine (isHermitian_iff_isSymm.mpr (isSymm_bandedPart hsym)).posDef_of_isStrictlyRowDiagDominant
      (fun i ↦ by fin_cases i <;> norm_num [bandedPart_apply, A]) (hdom.bandedPart 1)
  refine ⟨A, hpd, hTm_pd, hdom, by norm_num [A, Nat.dist_eq_max_sub_min], fun ω hω ↦ ?_⟩
  have hAc : (A.map Complex.ofReal).PosDef := hpd.map_ofReal
  have hTmc : (bandedPart 1 (A.map Complex.ofReal)).PosDef := by
    rw [← bandedPart_map_ofReal]; exact hTm_pd.map_ofReal
  exact (hAc.spectralRadius_gsorMatrix_lt_one hTmc hω).2

/-- **Sharpness witness for `(bandedPart m A).PosDef`**: there exists a real `3 × 3` SPD matrix `A`
such that `bandedPart 1 A` is symmetric yet not positive definite (nor even positive
semidefinite). -/
theorem exists_posDef_and_not_bandedPart_posDef_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.PosDef ∧ ¬ (bandedPart 1 A).PosDef := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 11 / 10 else 1
  have hsym : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hpd : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (A *ᵥ x) =
        (x 0 + x 1 + x 2) ^ 2 + (1 / 10 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_three, A]; ring
    have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle
      have h0 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    rw [hq]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]
  refine ⟨A, hpd, fun hTm ↦ ?_⟩
  let v : Fin 3 → ℝ := ![1, -3 / 2, 1]
  have hv : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [v] at h0
  have hpos := hTm.dotProduct_mulVec_pos hv
  have hval : star v ⬝ᵥ (bandedPart 1 A *ᵥ v) = -53 / 40 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three, bandedPart_apply, A, v, Nat.dist_eq_max_sub_min]
    norm_num
  linarith

/-- **Sharpness witness for `ω < 2`**: at `ω = 2` on `A = 1 : Matrix (Fin 3) (Fin 3) ℝ` with
`m = 1`, `gsorMatrix 1 (1 : Matrix (Fin 3) (Fin 3) ℂ) 2` has spectral radius `1`, and starting from
`d₀ = 0` with `b = ![1, 0, 0]`, the GSOR iterates alternate between `0` and `2 • b` with step
difference norm `2` for all `k : ℕ`. -/
theorem gsor_omega_two_oscillates_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b : Fin 3 → ℝ := ![1, 0, 0]
    (1 : ℝ≥0∞) ≤ spectralRadius ℂ (gsorMatrix 1 (A.map Complex.ofReal) (2 : ℂ)) ∧
      ∀ k : ℕ,
        (splittingStep (gsorM 1 A 2) (gsorN 1 A 2) b)^[k + 1] 0 -
          (splittingStep (gsorM 1 A 2) (gsorN 1 A 2) b)^[k] 0 ≠ 0 ∧
          (splittingStep (gsorM 1 A 2) (gsorN 1 A 2) b)^[2 * k] 0 = 0 := by
  intro A b
  have hT : bandedPart 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bandedPart_apply]
  have hE : bandedStrictLowerNegPart 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bandedStrictLowerNegPart_apply]
  have hF : bandedStrictUpperNegPart 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bandedStrictUpperNegPart_apply]
  have hrho : (1 : ℝ≥0∞) ≤ spectralRadius ℂ (gsorMatrix 1 (A.map Complex.ofReal) (2 : ℂ)) := by
    by_contra! hlt
    have hAc : (A.map Complex.ofReal).PosDef := PosDef.one.map_ofReal
    have hTmc : (bandedPart 1 (A.map Complex.ofReal)).PosSemidef := by
      rw [← bandedPart_map_ofReal, hT]
      exact PosSemidef.one.map_ofReal
    have hM : IsUnit (gsorM 1 (A.map Complex.ofReal) (2 : ℂ)) := by
      have hE_c : bandedStrictLowerNegPart 1 (A.map Complex.ofReal) = 0 := by
        rw [← bandedStrictLowerNegPart_map_ofReal, hE]; simp
      have hT_c : bandedPart 1 (A.map Complex.ofReal) = 1 := by
        rw [← bandedPart_map_ofReal, hT]; simp
      rw [gsorM_def, hT_c, hE_c, sub_zero]
      exact isUnit_iff_exists_inv.mpr ⟨(2 : ℂ) • 1, by
        rw [smul_mul_smul_comm]; norm_num⟩
    have hbad := hAc.mem_Ioo_zero_two_of_spectralRadius_gsorMatrix_lt_one hTmc
      (by norm_num) hM hlt
    norm_num at hbad
  have hstep_val : ∀ d : Fin 3 → ℝ, splittingStep (gsorM 1 A 2) (gsorN 1 A 2) b d =
      -d + (2 : ℝ) • b := by
    intro d
    rw [splittingStep_gsor 1 A (by norm_num)]
    have hG_eq : gsorMatrix 1 A 2 = -(1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [gsorMatrix_def, hT, hE, hF]
      simp only [smul_zero, sub_zero, inv_one, add_zero, Matrix.one_mul]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have hMinv : (2 : ℝ) • (bandedPart 1 A - (2 : ℝ) • bandedStrictLowerNegPart 1 A)⁻¹ =
        (2 : ℝ) • 1 := by
      rw [hT, hE]; simp
    rw [hG_eq, hMinv, neg_mulVec, one_mulVec, smul_mulVec, one_mulVec]
  have heven_odd : ∀ k : ℕ,
      (splittingStep (gsorM 1 A 2) (gsorN 1 A 2) b)^[2 * k] 0 = 0 ∧
      (splittingStep (gsorM 1 A 2) (gsorN 1 A 2) b)^[2 * k + 1] 0 = (2 : ℝ) • b := by
    intro k
    induction k with
    | zero => simp [hstep_val]
    | succ k ih =>
      have h2k2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have h2k3 : 2 * (k + 1) + 1 = 2 * (k + 1) + 1 := rfl
      have hev : (splittingStep (gsorM 1 A 2) (gsorN 1 A 2) b)^[2 * (k + 1)] 0 = 0 := by
        rw [h2k2, Function.iterate_succ_apply', ih.2, hstep_val, neg_add_cancel]
      have hod : (splittingStep (gsorM 1 A 2) (gsorN 1 A 2) b)^[2 * (k + 1) + 1] 0 =
          (2 : ℝ) • b := by
        rw [h2k3, Function.iterate_succ_apply', hev, hstep_val, neg_zero, zero_add]
      exact ⟨hev, hod⟩
  refine ⟨hrho, fun k ↦ ⟨?_, (heven_odd k).1⟩⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := by omega
    rw [hm, (heven_odd m).1, (heven_odd m).2, sub_zero]
    intro h0
    have hb0 := congrFun h0 0
    norm_num [b] at hb0
  · rw [(heven_odd m).2, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, (heven_odd (m + 1)).1,
      zero_sub, neg_ne_zero]
    intro h0
    have hb0 := congrFun h0 0
    norm_num [b] at hb0

end Witnesses

end Matrix
