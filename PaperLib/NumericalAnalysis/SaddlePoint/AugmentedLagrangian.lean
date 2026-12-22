module

public import PaperLib.NumericalAnalysis.SaddlePoint.Malkus
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Analysis of Ideal Augmented Lagrangian Saddle-Point Preconditioners

Finite-dimensional spectral analysis of ideal block upper-triangular augmented Lagrangian (AL)
preconditioners for symmetric saddle-point matrices:

1. **AL operators & Rayleigh quotients**: augmented `(1, 1)` block `Ahat + γ • (Cᵀ * W⁻¹ * C)`,
   augmented saddle-point matrix, ideal block upper-triangular preconditioner, generalized Rayleigh
   quotient and its infimum `alLowerBound` over `weightedOrthKer C Ahat`, and `stabQuotient`.
2. **Nonsingularity & Malkus inf–sup bridge**: `PosDef` of `alAugMatrix` for SPSD `Ahat` with
   `ker(Ahat) ∩ ker(C) = {0}`, invertibility of `alSaddleMatrix`, `alPrecond`, and
   `alPrecond⁻¹ * alSaddleMatrix`, and exact formulas for `alLowerBound` via `Malkus.algInfSup`.
3. **Ideal AL preconditioner spectrum**: `n`-dimensional `1`-eigenspace over `ℝ` and `ℂ`,
   algebraic multiplicity `Fintype.card n ≤ charpoly.rootMultiplicity 1`, real `[alLowerBound, 1]`
   enclosure (`{1}` when `IsEmpty m`), attainment in `spectrum ℂ`, and clustering as `γ → +∞`.
4. **Stabilized lower bounds & witnesses**: pointwise, infimum, and uniform lower bounds for
   `alLowerBound (A + (γ * c) • E) C W γ` via `weightedOrthProj C T` and `algInfSup C T W`,
   algebraic specialization (`E = 0`), and `Fin 2` / `Fin 1` `[Nontrivial]` witnesses.

## Main declarations

- `Matrix.alAugMatrix`, `Matrix.alSaddleMatrix`, `Matrix.alPrecond`, `Matrix.alRayleighQuotient`,
  `Matrix.alLowerBound`, `Matrix.stabQuotient`, `Matrix.weightedOrthKer_alAugMatrix`.
- `Matrix.posDef_alAugMatrix`, `Matrix.isUnit_alSaddleMatrix`, `Matrix.isUnit_alPrecond`,
  `Matrix.isUnit_alPrecond_inv_mul_alSaddleMatrix`, `Matrix.alLowerBound_eq_mul_algInfSup_sq`,
  `Matrix.alLowerBound_eq_div_algInfSup_sq`, `Matrix.alLowerBound_pos`,
  `Matrix.alLowerBound_le_one`, `Matrix.alLowerBound_mem_rayleighSet`.
- `Matrix.alPrecond_inv_mul_alSaddleMatrix_mulVec_one`,
  `Matrix.alPrecond_inv_mul_alSaddleMatrix_map_ofReal_mulVec_one`,
  `Matrix.card_le_finrank_eigenspace_one`, `Matrix.card_le_finrank_eigenspace_one_complex`,
  `Matrix.card_le_rootMultiplicity_charpoly_one`,
  `Matrix.mem_spectrum_alPrecond_inv_mul_alSaddleMatrix`,
  `Matrix.mem_spectrum_alPrecond_inv_mul_alSaddleMatrix_Icc`,
  `Matrix.mem_spectrum_alPrecond_inv_mul_alSaddleMatrix_eq_one_of_isEmpty`,
  `Matrix.alLowerBound_mem_spectrum`, `Matrix.tendsto_alLowerBound_atTop`.
- `Matrix.le_alRayleighQuotient_of_mem_weightedOrthKer`, `Matrix.sInf_le_alLowerBound`,
  `Matrix.le_alLowerBound_of_stabQuotient_le`, `Matrix.le_alLowerBound_algebraic`.
- `Matrix.exists_alPrecond_fin_two_witness`,
  `Matrix.exists_posDef_alAugMatrix_not_posDef_fin_two`.

## References

* Michele Benzi, Marco Feder, Luca Heltai, Federica Mugnaioni, *A unified variational framework
  for augmented Lagrangian preconditioning of saddle point systems: applications to
  mixed-dimensional and fictitious domain methods*, arXiv:2610.30357 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace Matrix

/-! ### Private Helpers -/

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma posDef_quad_pos {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hx

private lemma posDef_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit)

private lemma posSemidef_transpose_mul_inv_mul {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    (C : Matrix m n ℝ) {W : Matrix m m ℝ} (hW : W.PosDef) : (Cᵀ * W⁻¹ * C).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hW.inv.posSemidef.conjTranspose_mul_mul_same C

private lemma dotProduct_transpose_mul_inv_mul_mulVec {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (C : Matrix m n ℝ) (W : Matrix m m ℝ) (u v : n → ℝ) :
    u ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v) = (C *ᵥ u) ⬝ᵥ (W⁻¹ *ᵥ (C *ᵥ v)) := by
  rw [show (Cᵀ * W⁻¹ * C) *ᵥ v = Cᵀ *ᵥ (W⁻¹ *ᵥ (C *ᵥ v)) by
    simp only [mulVec_mulVec, Matrix.mul_assoc], dotProduct_mulVec, vecMul_transpose]

private lemma map_ofReal_mulVec_eq {p q : Type*} [Fintype q] (M : Matrix p q ℝ) (x : q → ℝ) :
    (M.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x) = Complex.ofReal ∘ (M *ᵥ x) :=
  funext fun i ↦ (Complex.ofRealHom.map_mulVec M x i).symm

private lemma map_ofReal_mul {p q r : Type*} [Fintype q] (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma isUnit_mulVec_eq_zero_iff {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]
    {M : Matrix I I K} (hM : IsUnit M) {x : I → K} : M *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, mulVec_zero]⟩; obtain ⟨u, rfl⟩ := hM
  calc x = ((↑u⁻¹ : Matrix I I K) * (↑u : Matrix I I K)) *ᵥ x := by rw [Units.inv_mul, one_mulVec]
    _ = (↑u⁻¹ : Matrix I I K) *ᵥ ((↑u : Matrix I I K) *ᵥ x) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hx, mulVec_zero]

private lemma ne_zero_of_mem_spectrum_of_isUnit {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : IsUnit M) {ν : ℂ} (hν : ν ∈ spectrum ℂ M) : ν ≠ 0 := fun h0 ↦ by
  rw [h0, spectrum.mem_iff, map_zero, zero_sub] at hν; exact hν hM.neg

/-! ### 1. Core Augmented Lagrangian Definitions and Basic API -/

section Definitions
variable {m n : Type*}

section ALMatrixDefs
variable [Fintype m] [DecidableEq m]
variable (Ahat : Matrix n n ℝ) (C : Matrix m n ℝ) (W : Matrix m m ℝ) (γ : ℝ)

/-- The augmented `(1, 1)` block `Ahat + γ • (Cᵀ * W⁻¹ * C)`. -/
noncomputable def alAugMatrix : Matrix n n ℝ := Ahat + γ • (Cᵀ * W⁻¹ * C)

/-- Definitional unfolding of `Matrix.alAugMatrix`. -/
theorem alAugMatrix_def : alAugMatrix Ahat C W γ = Ahat + γ • (Cᵀ * W⁻¹ * C) := by rfl

@[simp, grind =] theorem alAugMatrix_apply (i j : n) :
    alAugMatrix Ahat C W γ i j = Ahat i j + γ * (Cᵀ * W⁻¹ * C) i j := by rfl

@[simp, grind =] theorem alAugMatrix_zero_param : alAugMatrix Ahat C W 0 = Ahat := by
  rw [alAugMatrix_def, zero_smul, add_zero]

/-- Transpose of `alAugMatrix Ahat C W γ`. -/
theorem alAugMatrix_transpose : (alAugMatrix Ahat C W γ)ᵀ = alAugMatrix Ahatᵀ C Wᵀ γ := by
  rw [alAugMatrix_def, alAugMatrix_def, transpose_add, transpose_smul, transpose_mul,
    transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

/-- Symmetry of `alAugMatrix Ahat C W γ` when `Ahat` and `W` are symmetric. -/
theorem isSymm_alAugMatrix {Ahat : Matrix n n ℝ} {W : Matrix m m ℝ}
    (hAhat : Ahat.IsSymm) (hW : W.IsSymm) (C : Matrix m n ℝ) (γ : ℝ) :
    (alAugMatrix Ahat C W γ).IsSymm := by rw [Matrix.IsSymm, alAugMatrix_transpose, hAhat.eq, hW.eq]

/-- Bilinear-form expansion of `alAugMatrix Ahat C W γ`. -/
theorem dotProduct_alAugMatrix_mulVec [Fintype n] (u v : n → ℝ) :
    u ⬝ᵥ (alAugMatrix Ahat C W γ *ᵥ v) =
      u ⬝ᵥ (Ahat *ᵥ v) + γ * (u ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) := by
  rw [alAugMatrix_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Augmenting `Ahat` by `γ • (Cᵀ * W⁻¹ * C)` leaves `weightedOrthKer C Ahat` invariant. -/
theorem weightedOrthKer_alAugMatrix [Fintype n] :
    weightedOrthKer C (alAugMatrix Ahat C W γ) = weightedOrthKer C Ahat := by
  ext v; simp only [mem_weightedOrthKer_iff]; refine forall₂_congr fun u hu ↦ ?_
  rw [dotProduct_alAugMatrix_mulVec, dotProduct_transpose_mul_inv_mul_mulVec, hu, zero_dotProduct,
    mul_zero, add_zero]

/-- Augmented symmetric $2 \times 2$ saddle-point matrix `[[alAugMatrix, Cᵀ], [C, 0]]`. -/
noncomputable def alSaddleMatrix : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  stabilizedSaddleMatrix (alAugMatrix Ahat C W γ) C 0

/-- Definitional unfolding of `Matrix.alSaddleMatrix`. -/
theorem alSaddleMatrix_def :
    alSaddleMatrix Ahat C W γ = stabilizedSaddleMatrix (alAugMatrix Ahat C W γ) C 0 := by rfl

@[simp, grind =] theorem alSaddleMatrix_apply₁₁ (i j : n) :
    alSaddleMatrix Ahat C W γ (Sum.inl i) (Sum.inl j) = alAugMatrix Ahat C W γ i j := by
  rw [alSaddleMatrix_def, stabilizedSaddleMatrix_apply₁₁]

@[simp, grind =] theorem alSaddleMatrix_apply₁₂ (i : n) (j : m) :
    alSaddleMatrix Ahat C W γ (Sum.inl i) (Sum.inr j) = C j i := by
  rw [alSaddleMatrix_def, stabilizedSaddleMatrix_apply₁₂]

@[simp, grind =] theorem alSaddleMatrix_apply₂₁ (i : m) (j : n) :
    alSaddleMatrix Ahat C W γ (Sum.inr i) (Sum.inl j) = C i j := by
  rw [alSaddleMatrix_def, stabilizedSaddleMatrix_apply₂₁]

@[simp, grind =] theorem alSaddleMatrix_apply₂₂ (i j : m) :
    alSaddleMatrix Ahat C W γ (Sum.inr i) (Sum.inr j) = 0 := by
  simp only [alSaddleMatrix_def, stabilizedSaddleMatrix_apply₂₂, Matrix.zero_apply, neg_zero]

/-- Symmetry of `alSaddleMatrix Ahat C W γ` when `Ahat` and `W` are symmetric. -/
theorem isSymm_alSaddleMatrix {Ahat : Matrix n n ℝ} {W : Matrix m m ℝ}
    (hAhat : Ahat.IsSymm) (hW : W.IsSymm) (C : Matrix m n ℝ) (γ : ℝ) :
    (alSaddleMatrix Ahat C W γ).IsSymm :=
  isSymm_stabilizedSaddleMatrix (isSymm_alAugMatrix hAhat hW C γ) isSymm_zero C

/-- Block matrix-vector product for `alSaddleMatrix Ahat C W γ`. -/
theorem alSaddleMatrix_mulVec_sumElim [Fintype n] (u : n → ℝ) (p : m → ℝ) :
    alSaddleMatrix Ahat C W γ *ᵥ Sum.elim u p =
      Sum.elim (alAugMatrix Ahat C W γ *ᵥ u + Cᵀ *ᵥ p) (C *ᵥ u) := by
  rw [alSaddleMatrix_def, stabilizedSaddleMatrix_mulVec_sumElim, zero_mulVec, sub_zero]

/-- Ideal block upper-triangular AL preconditioner `[[alAugMatrix, Cᵀ], [0, -(1 / γ) • W]]`. -/
noncomputable def alPrecond : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (alAugMatrix Ahat C W γ) Cᵀ 0 (-(1 / γ) • W)

/-- Definitional unfolding of `Matrix.alPrecond`. -/
theorem alPrecond_def :
    alPrecond Ahat C W γ = fromBlocks (alAugMatrix Ahat C W γ) Cᵀ 0 (-(1 / γ) • W) := by rfl

@[simp, grind =] theorem alPrecond_apply₁₁ (i j : n) :
    alPrecond Ahat C W γ (Sum.inl i) (Sum.inl j) = alAugMatrix Ahat C W γ i j := by rfl

@[simp, grind =] theorem alPrecond_apply₁₂ (i : n) (j : m) :
    alPrecond Ahat C W γ (Sum.inl i) (Sum.inr j) = C j i := by rfl

@[simp, grind =] theorem alPrecond_apply₂₁ (i : m) (j : n) :
    alPrecond Ahat C W γ (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem alPrecond_apply₂₂ (i j : m) :
    alPrecond Ahat C W γ (Sum.inr i) (Sum.inr j) = -(1 / γ) * W i j := by rfl

/-- Block matrix-vector product for `alPrecond Ahat C W γ`. -/
theorem alPrecond_mulVec_sumElim [Fintype n] (u : n → ℝ) (p : m → ℝ) :
    alPrecond Ahat C W γ *ᵥ Sum.elim u p =
      Sum.elim (alAugMatrix Ahat C W γ *ᵥ u + Cᵀ *ᵥ p) (-(1 / γ) • (W *ᵥ p)) := by
  rw [alPrecond_def, fromBlocks_mulVec, zero_mulVec, zero_add, smul_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Augmented Lagrangian generalized Rayleigh quotient. -/
noncomputable def alRayleighQuotient [Fintype n] (v : n → ℝ) : ℝ :=
  (γ * (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v))) / (v ⬝ᵥ (Ahat *ᵥ v) + γ * (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)))

/-- Definitional unfolding of `Matrix.alRayleighQuotient`. -/
theorem alRayleighQuotient_def [Fintype n] (v : n → ℝ) :
    alRayleighQuotient Ahat C W γ v = (γ * (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v))) /
      (v ⬝ᵥ (Ahat *ᵥ v) + γ * (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v))) := by rfl

@[simp, grind =] theorem alRayleighQuotient_zero [Fintype n] :
    alRayleighQuotient Ahat C W γ 0 = 0 := by
  simp only [alRayleighQuotient_def, mulVec_zero, dotProduct_zero, mul_zero, add_zero, div_zero]

/-- Rewriting `alRayleighQuotient` in terms of `alAugMatrix Ahat C W γ`. -/
theorem alRayleighQuotient_eq_mul_div_alAugMatrix [Fintype n] (v : n → ℝ) :
    alRayleighQuotient Ahat C W γ v =
      γ * ((v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) / (v ⬝ᵥ (alAugMatrix Ahat C W γ *ᵥ v))) := by
  rw [alRayleighQuotient_def, dotProduct_alAugMatrix_mulVec, mul_div_assoc]

/-- Rewriting `alRayleighQuotient` as `(γ * r) / (1 + γ * r)` when `v ⬝ᵥ (Ahat *ᵥ v) ≠ 0`. -/
theorem alRayleighQuotient_eq_div_one_add [Fintype n] {v : n → ℝ} (hv : v ⬝ᵥ (Ahat *ᵥ v) ≠ 0) :
    alRayleighQuotient Ahat C W γ v =
      (γ * ((v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) / (v ⬝ᵥ (Ahat *ᵥ v)))) /
        (1 + γ * ((v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) / (v ⬝ᵥ (Ahat *ᵥ v)))) := by
  rw [alRayleighQuotient_def]; field_simp [hv]

/-- Spectral lower bound `η`: infimum of `alRayleighQuotient` on `weightedOrthKer C Ahat \ {0}`. -/
noncomputable def alLowerBound [Fintype n] : ℝ :=
  sInf {r : ℝ | ∃ v : n → ℝ, v ∈ weightedOrthKer C Ahat ∧ v ≠ 0 ∧
    r = alRayleighQuotient Ahat C W γ v}

/-- Definitional unfolding of `Matrix.alLowerBound`. -/
theorem alLowerBound_def [Fintype n] : alLowerBound Ahat C W γ =
    sInf {r : ℝ | ∃ v : n → ℝ, v ∈ weightedOrthKer C Ahat ∧ v ≠ 0 ∧
      r = alRayleighQuotient Ahat C W γ v} := by rfl
end ALMatrixDefs

/-- The scaled stabilization quotient `(c * (v ⬝ᵥ (E *ᵥ v))) / (v ⬝ᵥ (T *ᵥ v))`. -/
noncomputable def stabQuotient [Fintype n] (E T : Matrix n n ℝ) (c : ℝ) (v : n → ℝ) : ℝ :=
  (c * (v ⬝ᵥ (E *ᵥ v))) / (v ⬝ᵥ (T *ᵥ v))

/-- Definitional unfolding of `Matrix.stabQuotient`. -/
theorem stabQuotient_def [Fintype n] (E T : Matrix n n ℝ) (c : ℝ) (v : n → ℝ) :
    stabQuotient E T c v = (c * (v ⬝ᵥ (E *ᵥ v))) / (v ⬝ᵥ (T *ᵥ v)) := by rfl

@[simp, grind =] theorem stabQuotient_zero_left [Fintype n] (T : Matrix n n ℝ) (c : ℝ)
    (v : n → ℝ) : stabQuotient 0 T c v = 0 := by
  simp only [stabQuotient_def, zero_mulVec, dotProduct_zero, mul_zero, zero_div]

@[simp, grind =] theorem stabQuotient_zero_param [Fintype n] (E T : Matrix n n ℝ) (v : n → ℝ) :
    stabQuotient E T 0 v = 0 := by simp only [stabQuotient_def, zero_mul, zero_div]

@[simp, grind =] theorem stabQuotient_zero_vec [Fintype n] (E T : Matrix n n ℝ) (c : ℝ) :
    stabQuotient E T c 0 = 0 := by
  simp only [stabQuotient_def, mulVec_zero, dotProduct_zero, mul_zero, div_zero]
end Definitions

/-! ### 2. Positive Definiteness, Invertibility, and `algInfSup` Bridge -/

section ALBasicProperties
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
variable {Ahat : Matrix n n ℝ} {C : Matrix m n ℝ} {W : Matrix m m ℝ} {γ : ℝ}

/-- **Positive definiteness of `alAugMatrix`**: for SPSD `Ahat` with `ker(Ahat) ∩ ker(C) = {0}`,
SPD `W`, and `γ > 0`, `alAugMatrix Ahat C W γ` is symmetric positive definite. -/
theorem posDef_alAugMatrix (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    (alAugMatrix Ahat C W γ).PosDef := by
  have hPSD : (alAugMatrix Ahat C W γ).PosSemidef := by
    rw [alAugMatrix_def]; exact hAhat.add ((posSemidef_transpose_mul_inv_mul C hW).smul hγ.le)
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hPSD.isHermitian, fun x hx ↦ ?_⟩
  have h1 := posSemidef_quad_nonneg hAhat x
  have h2 := posSemidef_quad_nonneg hW.inv.posSemidef (C *ᵥ x)
  rw [show star x ⬝ᵥ (alAugMatrix Ahat C W γ *ᵥ x) =
      x ⬝ᵥ (Ahat *ᵥ x) + γ * ((C *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (C *ᵥ x))) by
    simpa only [star_trivial] using (dotProduct_alAugMatrix_mulVec Ahat C W γ x x).trans
      (by rw [dotProduct_transpose_mul_inv_mul_mulVec])]
  refine lt_of_le_of_ne (add_nonneg h1 (mul_nonneg hγ.le h2)) fun heq ↦ hx ?_
  exact hker x (hAhat.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using
    (show x ⬝ᵥ (Ahat *ᵥ x) = 0 by nlinarith)))
    (by by_contra hne; have : (C *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (C *ᵥ x)) = 0 := by nlinarith
        linarith [posDef_quad_pos hW.inv hne])

/-- **Nonsingularity of `alSaddleMatrix`** under full row rank of `C`, SPSD `Ahat` with
`ker(Ahat) ∩ ker(C) = {0}`, SPD `W`, and `γ > 0`. -/
theorem isUnit_alSaddleMatrix [DecidableEq n] (hC : C.HasFullRowRank) (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    IsUnit (alSaddleMatrix Ahat C W γ) := by
  rw [alSaddleMatrix_def]
  exact isUnit_stabilizedSaddleMatrix_of_hasFullRowRank
    (posDef_alAugMatrix hAhat hker hW hγ) PosSemidef.zero hC

/-- **Nonsingularity of `alPrecond`** under SPSD `Ahat` with `ker(Ahat) ∩ ker(C) = {0}`, SPD `W`,
and `γ > 0`. -/
theorem isUnit_alPrecond [DecidableEq n] (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    IsUnit (alPrecond Ahat C W γ) := by
  rw [alPrecond_def, isUnit_fromBlocks_zero₂₁]
  refine ⟨(posDef_alAugMatrix hAhat hker hW hγ).isUnit, ?_⟩
  rw [isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (one_div_ne_zero hγ.ne')))
    (isUnit_iff_ne_zero.mp (W.isUnit_iff_isUnit_det.mp hW.isUnit))

/-- **Nonsingularity of `(alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ`**. -/
theorem isUnit_alPrecond_inv_mul_alSaddleMatrix [DecidableEq n] (hC : C.HasFullRowRank)
    (hAhat : Ahat.PosSemidef) (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0)
    (hW : W.PosDef) (hγ : 0 < γ) :
    IsUnit ((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ) :=
  (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_alPrecond hAhat hker hW hγ)).mul
    (isUnit_alSaddleMatrix hC hAhat hker hW hγ)

/-- **Augmented Malkus identity**: on nonempty `m`,
`alLowerBound Ahat C W γ = γ * (algInfSup C (alAugMatrix Ahat C W γ) W) ^ 2`. -/
theorem alLowerBound_eq_mul_algInfSup_sq [Nonempty m] (hC : C.HasFullRowRank)
    (hAhat : Ahat.PosSemidef) (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0)
    (hW : W.PosDef) (hγ : 0 < γ) :
    alLowerBound Ahat C W γ = γ * (algInfSup C (alAugMatrix Ahat C W γ) W) ^ 2 := by
  have hAtilde := posDef_alAugMatrix hAhat hker hW hγ
  set S : Set ℝ := {r | ∃ v ∈ weightedOrthKer C Ahat, v ≠ 0 ∧ r = alRayleighQuotient Ahat C W γ v}
  have hmem : γ * (algInfSup C (alAugMatrix Ahat C W γ) W) ^ 2 ∈ S := by
    obtain ⟨v, hv_orth, hv_ne, hr⟩ :=
      (mem_genInfSupRayleighSet_iff _ _ _).mp (algInfSup_sq_mem_genInfSupRayleighSet hC hAtilde hW)
    exact ⟨v, weightedOrthKer_alAugMatrix Ahat C W γ ▸ hv_orth, hv_ne, by
      rw [alRayleighQuotient_eq_mul_div_alAugMatrix, ← hr]⟩
  have hlb : ∀ r ∈ S, γ * (algInfSup C (alAugMatrix Ahat C W γ) W) ^ 2 ≤ r := by
    rintro _ ⟨v, hv_orth, hv_ne, rfl⟩; rw [alRayleighQuotient_eq_mul_div_alAugMatrix]
    exact mul_le_mul_of_nonneg_left (algInfSup_sq_le_of_mem_genInfSupRayleighSet hC hAtilde hW
      ((mem_genInfSupRayleighSet_iff _ _ _).mpr
        ⟨v, (weightedOrthKer_alAugMatrix Ahat C W γ).symm ▸ hv_orth, hv_ne, rfl⟩)) hγ.le
  rw [alLowerBound_def]; exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- **SPD Malkus formula for `alLowerBound`**: when `Ahat` is SPD,
`alLowerBound Ahat C W γ = (γ * (algInfSup C Ahat W) ^ 2) / (1 + γ * (algInfSup C Ahat W) ^ 2)`. -/
theorem alLowerBound_eq_div_algInfSup_sq [Nonempty m] (hC : C.HasFullRowRank) (hAhat : Ahat.PosDef)
    (hW : W.PosDef) (hγ : 0 < γ) :
    alLowerBound Ahat C W γ =
      (γ * (algInfSup C Ahat W) ^ 2) / (1 + γ * (algInfSup C Ahat W) ^ 2) := by
  set β2 : ℝ := (algInfSup C Ahat W) ^ 2
  set S : Set ℝ := {r | ∃ v ∈ weightedOrthKer C Ahat, v ≠ 0 ∧ r = alRayleighQuotient Ahat C W γ v}
  have hβ2_pos : 0 < β2 := sq_pos_of_pos (algInfSup_pos hC hAhat hW)
  have hmem : (γ * β2) / (1 + γ * β2) ∈ S := by
    obtain ⟨v, hv_orth, hv_ne, hr⟩ :=
      (mem_genInfSupRayleighSet_iff _ _ _).mp (algInfSup_sq_mem_genInfSupRayleighSet hC hAhat hW)
    exact ⟨v, hv_orth, hv_ne, by
      rw [alRayleighQuotient_eq_div_one_add Ahat C W γ (posDef_quad_pos hAhat hv_ne).ne', ← hr]⟩
  have hlb : ∀ r ∈ S, (γ * β2) / (1 + γ * β2) ≤ r := by
    rintro _ ⟨v, hv_orth, hv_ne, rfl⟩
    have hq_ge := algInfSup_sq_le_of_mem_genInfSupRayleighSet hC hAhat hW
      ((mem_genInfSupRayleighSet_iff _ _ _).mpr ⟨v, hv_orth, hv_ne, rfl⟩)
    rw [alRayleighQuotient_eq_div_one_add Ahat C W γ (posDef_quad_pos hAhat hv_ne).ne',
      div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith
  rw [alLowerBound_def]; exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- Strict positivity of `alLowerBound Ahat C W γ` on a nonempty constraint index type `m`. -/
theorem alLowerBound_pos [Nonempty m] (hC : C.HasFullRowRank) (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    0 < alLowerBound Ahat C W γ := by
  rw [alLowerBound_eq_mul_algInfSup_sq hC hAhat hker hW hγ]
  exact mul_pos hγ (sq_pos_of_pos (algInfSup_pos hC (posDef_alAugMatrix hAhat hker hW hγ) hW))

/-- Attainment of `alLowerBound Ahat C W γ` on `weightedOrthKer C Ahat \ {0}`. -/
theorem alLowerBound_mem_rayleighSet [Nonempty m] (hC : C.HasFullRowRank) (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    ∃ v ∈ weightedOrthKer C Ahat, v ≠ 0 ∧
      alRayleighQuotient Ahat C W γ v = alLowerBound Ahat C W γ := by
  have hAtilde := posDef_alAugMatrix hAhat hker hW hγ
  obtain ⟨v, hv_orth, hv_ne, hr⟩ :=
    (mem_genInfSupRayleighSet_iff _ _ _).mp (algInfSup_sq_mem_genInfSupRayleighSet hC hAtilde hW)
  exact ⟨v, weightedOrthKer_alAugMatrix Ahat C W γ ▸ hv_orth, hv_ne, by
    rw [alRayleighQuotient_eq_mul_div_alAugMatrix, ← hr,
      alLowerBound_eq_mul_algInfSup_sq hC hAhat hker hW hγ]⟩

/-- Unit upper bound `alLowerBound Ahat C W γ ≤ 1`. -/
theorem alLowerBound_le_one [Nonempty m] (hC : C.HasFullRowRank) (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    alLowerBound Ahat C W γ ≤ 1 := by
  obtain ⟨v, _, hv_ne, hv_eq⟩ := alLowerBound_mem_rayleighSet hC hAhat hker hW hγ
  rw [← hv_eq, alRayleighQuotient_def, div_le_one (by
    rw [← dotProduct_alAugMatrix_mulVec]
    exact posDef_quad_pos (posDef_alAugMatrix hAhat hker hW hγ) hv_ne)]
  linarith [posSemidef_quad_nonneg hAhat v]
end ALBasicProperties

/-! ### 3. Spectral Analysis of the Ideal AL Preconditioner -/

section ALSpectrum
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

private lemma alPrecond_map_ofReal_mulVec_sumElim (Ahat : Matrix n n ℝ) (C : Matrix m n ℝ)
    (W : Matrix m m ℝ) (γ : ℝ) (x : n → ℂ) (y : m → ℂ) :
    (alPrecond Ahat C W γ).map Complex.ofReal *ᵥ Sum.elim x y =
      Sum.elim ((alAugMatrix Ahat C W γ).map Complex.ofReal *ᵥ x + Cᵀ.map Complex.ofReal *ᵥ y)
        ((-(1 / γ) : ℂ) • (W.map Complex.ofReal *ᵥ y)) := by
  rw [show (alPrecond Ahat C W γ).map Complex.ofReal =
      fromBlocks ((alAugMatrix Ahat C W γ).map Complex.ofReal) (Cᵀ.map Complex.ofReal) 0
        ((-(1 / γ) : ℂ) • W.map Complex.ofReal) by ext (i | i) (j | j) <;> simp [alPrecond_def],
    fromBlocks_mulVec, zero_mulVec, zero_add, smul_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

private lemma alSaddleMatrix_map_ofReal_mulVec_sumElim (Ahat : Matrix n n ℝ) (C : Matrix m n ℝ)
    (W : Matrix m m ℝ) (γ : ℝ) (x : n → ℂ) (y : m → ℂ) :
    (alSaddleMatrix Ahat C W γ).map Complex.ofReal *ᵥ Sum.elim x y =
      Sum.elim ((alAugMatrix Ahat C W γ).map Complex.ofReal *ᵥ x + Cᵀ.map Complex.ofReal *ᵥ y)
        (C.map Complex.ofReal *ᵥ x) := by
  rw [show (alSaddleMatrix Ahat C W γ).map Complex.ofReal =
      fromBlocks ((alAugMatrix Ahat C W γ).map Complex.ofReal) (Cᵀ.map Complex.ofReal)
        (C.map Complex.ofReal) 0 by
      ext (i | i) (j | j) <;> simp [alSaddleMatrix_def, stabilizedSaddleMatrix_def],
    fromBlocks_mulVec, zero_mulVec, add_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

variable [DecidableEq n] {Ahat : Matrix n n ℝ} {C : Matrix m n ℝ} {W : Matrix m m ℝ} {γ : ℝ}

/-- **Explicit real eigenvectors for eigenvalue `1`**: `Sum.elim x (-(γ • (W⁻¹ *ᵥ (C *ᵥ x))))` is
fixed by `(alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ`. -/
theorem alPrecond_inv_mul_alSaddleMatrix_mulVec_one (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ)
    (x : n → ℝ) :
    ((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ) *ᵥ
        Sum.elim x (-(γ • (W⁻¹ *ᵥ (C *ᵥ x)))) = Sum.elim x (-(γ • (W⁻¹ *ᵥ (C *ᵥ x)))) := by
  set y : m → ℝ := -(γ • (W⁻¹ *ᵥ (C *ᵥ x)))
  have heq : alSaddleMatrix Ahat C W γ *ᵥ Sum.elim x y = alPrecond Ahat C W γ *ᵥ Sum.elim x y := by
    rw [alSaddleMatrix_mulVec_sumElim, alPrecond_mulVec_sumElim]; congr 1
    rw [show y = -(γ • (W⁻¹ *ᵥ (C *ᵥ x))) from rfl, mulVec_neg, mulVec_smul, smul_neg, smul_smul,
      neg_mul, one_div_mul_cancel hγ.ne', neg_one_smul, neg_neg, mulVec_mulVec, posDef_mul_inv hW,
      one_mulVec]
  rw [← mulVec_mulVec, heq, mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((alPrecond Ahat C W γ).isUnit_iff_isUnit_det.mp (isUnit_alPrecond hAhat hker hW hγ)),
    one_mulVec]

/-- **Explicit complex eigenvectors for eigenvalue `1`** of the complexified operator. -/
theorem alPrecond_inv_mul_alSaddleMatrix_map_ofReal_mulVec_one (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ)
    (x : n → ℂ) :
    (((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ).map Complex.ofReal) *ᵥ
        Sum.elim x (-((γ : ℂ) • ((W⁻¹.map Complex.ofReal) *ᵥ ((C.map Complex.ofReal) *ᵥ x)))) =
      Sum.elim x (-((γ : ℂ) • ((W⁻¹.map Complex.ofReal) *ᵥ ((C.map Complex.ofReal) *ᵥ x)))) := by
  set y : m → ℂ := -((γ : ℂ) • (W⁻¹.map Complex.ofReal *ᵥ (C.map Complex.ofReal *ᵥ x)))
  have hP := isUnit_alPrecond hAhat hker hW hγ
  have hWmul : W.map Complex.ofReal * W⁻¹.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, posDef_mul_inv hW,
      Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
  have heq : (alSaddleMatrix Ahat C W γ).map Complex.ofReal *ᵥ Sum.elim x y =
      (alPrecond Ahat C W γ).map Complex.ofReal *ᵥ Sum.elim x y := by
    rw [alSaddleMatrix_map_ofReal_mulVec_sumElim, alPrecond_map_ofReal_mulVec_sumElim]; congr 1
    rw [show y = -((γ : ℂ) • (W⁻¹.map Complex.ofReal *ᵥ (C.map Complex.ofReal *ᵥ x))) from rfl,
      mulVec_neg, mulVec_smul, smul_neg, smul_smul, neg_mul,
      one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hγ.ne'), neg_one_smul, neg_neg, mulVec_mulVec,
      hWmul, one_mulVec]
  rw [map_ofReal_mul, ← inv_map_ofReal hP, ← mulVec_mulVec, heq, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (((alPrecond Ahat C W γ).map Complex.ofReal).isUnit_iff_isUnit_det.mp
      (PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff.mpr hP)), one_mulVec]

private lemma card_le_finrank_eigenspace_one_of_lift {K : Type*} [Field K]
    (M : Matrix (n ⊕ m) (n ⊕ m) K) (L : (n → K) →ₗ[K] (m → K))
    (hfix : ∀ x : n → K, M *ᵥ Sum.elim x (L x) = Sum.elim x (L x)) :
    Fintype.card n ≤ Module.finrank K (Module.End.eigenspace (Matrix.toLin' M) 1) := by
  rw [Matrix.toLin'_apply']
  let ι : (n → K) →ₗ[K] Module.End.eigenspace M.mulVecLin 1 :=
    { toFun := fun x ↦ ⟨Sum.elim x (L x), by
        rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.mulVecLin_apply]; exact hfix x⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext (i | j) <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| by ext (i | j) <;> simp }
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective ι from fun _ _ h ↦ by
      ext i; simpa [ι] using congrFun (congrArg Subtype.val h) (Sum.inl i))

/-- **Geometric multiplicity of eigenvalue `1` over `ℝ`**: dimension at least `Fintype.card n`. -/
theorem card_le_finrank_eigenspace_one (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    Fintype.card n ≤ Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' ((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ)) 1) :=
  card_le_finrank_eigenspace_one_of_lift _ (-(γ • (W⁻¹.mulVecLin.comp C.mulVecLin)))
    (alPrecond_inv_mul_alSaddleMatrix_mulVec_one hAhat hker hW hγ)

/-- **Geometric multiplicity of eigenvalue `1` over `ℂ`**: dimension at least `Fintype.card n`. -/
theorem card_le_finrank_eigenspace_one_complex (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    Fintype.card n ≤ Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin'
        (((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ).map Complex.ofReal)) 1) :=
  card_le_finrank_eigenspace_one_of_lift _
    (-((γ : ℂ) • ((W⁻¹.map Complex.ofReal).mulVecLin.comp (C.map Complex.ofReal).mulVecLin)))
    (alPrecond_inv_mul_alSaddleMatrix_map_ofReal_mulVec_one hAhat hker hW hγ)

/-- **Algebraic multiplicity of eigenvalue `1`**: `1` is a root of the characteristic polynomial of
`(alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ` of multiplicity at least `Fintype.card n`. -/
theorem card_le_rootMultiplicity_charpoly_one (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    Fintype.card n ≤
      ((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ).charpoly.rootMultiplicity 1 := by
  refine (card_le_finrank_eigenspace_one hAhat hker hW hγ).trans ?_
  rw [Matrix.toLin'_apply', ← Matrix.charpoly_mulVecLin]; exact LinearMap.finrank_eigenspace_le _ 1

private lemma al_nonunit_eigenvector_eq (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ)
    {ν : ℂ} (hν0 : ν ≠ 0) (hν1 : ν ≠ 1) {z : n ⊕ m → ℂ} (hz : z ≠ 0)
    (heig : (((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ).map Complex.ofReal) *ᵥ z =
      ν • z) :
    let x : n → ℂ := z ∘ Sum.inl
    x ≠ 0 ∧ ν • ((alAugMatrix Ahat C W γ).map Complex.ofReal *ᵥ x) =
      (γ : ℂ) • ((Cᵀ * W⁻¹ * C).map Complex.ofReal *ᵥ x) := by
  set x : n → ℂ := z ∘ Sum.inl; set y : m → ℂ := z ∘ Sum.inr
  have hz_elim : z = Sum.elim x y := by ext (i | j) <;> rfl
  have hP := isUnit_alPrecond hAhat hker hW hγ
  have hgen : (alSaddleMatrix Ahat C W γ).map Complex.ofReal *ᵥ Sum.elim x y =
      ν • ((alPrecond Ahat C W γ).map Complex.ofReal *ᵥ Sum.elim x y) := by
    have hmul := congrArg ((alPrecond Ahat C W γ).map Complex.ofReal *ᵥ ·) heig
    rwa [map_ofReal_mul, ← inv_map_ofReal hP, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (((alPrecond Ahat C W γ).map Complex.ofReal).isUnit_iff_isUnit_det.mp
        (PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff.mpr hP)), Matrix.one_mul,
          mulVec_smul, hz_elim] at hmul
  rw [alSaddleMatrix_map_ofReal_mulVec_sumElim, alPrecond_map_ofReal_mulVec_sumElim] at hgen
  have hrow1 : (alAugMatrix Ahat C W γ).map Complex.ofReal *ᵥ x + Cᵀ.map Complex.ofReal *ᵥ y =
      ν • ((alAugMatrix Ahat C W γ).map Complex.ofReal *ᵥ x + Cᵀ.map Complex.ofReal *ᵥ y) := by
    ext i; simpa using congrFun hgen (Sum.inl i)
  have hrow2 : C.map Complex.ofReal *ᵥ x = (-(ν / (γ : ℂ))) • (W.map Complex.ofReal *ᵥ y) := by
    ext j; have hj := congrFun hgen (Sum.inr j)
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hj ⊢; rw [hj]; ring
  have
    hWC
    : IsUnit
    (W.map Complex.ofReal) := PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff.mpr
    hW.isUnit
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, mulVec_zero] at hrow2
    have hWy := (smul_eq_zero.mp hrow2.symm).resolve_left (neg_ne_zero.mpr (div_ne_zero hν0 hγC))
    exact hz (by rw [hz_elim, hx0, (isUnit_mulVec_eq_zero_iff hWC).mp hWy]; ext (i | j) <;> rfl)
  have h10 : (alAugMatrix Ahat C W γ).map Complex.ofReal *ᵥ x + Cᵀ.map Complex.ofReal *ᵥ y = 0 :=
    (smul_eq_zero.mp (by rw [sub_smul, one_smul, sub_eq_zero]; exact hrow1)).resolve_left
      (sub_ne_zero.mpr hν1.symm)
  have hy_eq : y = (-((γ : ℂ) / ν)) • (W⁻¹.map Complex.ofReal *ᵥ (C.map Complex.ofReal *ᵥ x)) := by
    have hW_id : W⁻¹.map Complex.ofReal *ᵥ (W.map Complex.ofReal *ᵥ y) = y := by
      rw [← inv_map_ofReal hW.isUnit, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((W.map Complex.ofReal).isUnit_iff_isUnit_det.mp hWC), one_mulVec]
    have hmul := congrArg (fun w ↦ (-((γ : ℂ) / ν)) • (W⁻¹.map Complex.ofReal *ᵥ w)) hrow2
    rw [mulVec_smul, smul_smul, hW_id,
      show -((γ : ℂ) / ν) * -(ν / (γ : ℂ)) = 1 by field_simp [hν0, hγC], one_smul] at hmul
    exact hmul.symm
  rw [show Cᵀ.map Complex.ofReal *ᵥ y =
      (-((γ : ℂ) / ν)) • ((Cᵀ * W⁻¹ * C).map Complex.ofReal *ᵥ x) by
    rw [hy_eq, mulVec_smul, map_ofReal_mul, map_ofReal_mul, mulVec_mulVec, mulVec_mulVec]] at h10
  refine ⟨hx_ne, ?_⟩
  have hmulν := congrArg (ν • ·) h10
  rwa [smul_add, smul_smul, smul_zero, show ν * -((γ : ℂ) / ν) = -(γ : ℂ) by field_simp [hν0],
    neg_smul, add_neg_eq_zero] at hmulν

/-- **Spectrum of the ideal AL preconditioner (real positivity and `(0, 1]` enclosure)**:
for any finite constraint index type `m` (possibly empty), every complex eigenvalue `ν` of
`(alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ` is real and satisfies `0 < ν.re ≤ 1`. -/
theorem mem_spectrum_alPrecond_inv_mul_alSaddleMatrix (hC : C.HasFullRowRank)
    (hAhat : Ahat.PosSemidef) (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0)
    (hW : W.PosDef) (hγ : 0 < γ) {ν : ℂ} (hν : ν ∈ spectrum ℂ
      (((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ).map Complex.ofReal)) :
    ν.im = 0 ∧ 0 < ν.re ∧ ν.re ≤ 1 := by
  have
    hν0
    := ne_zero_of_mem_spectrum_of_isUnit
    (PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff.mpr
    (isUnit_alPrecond_inv_mul_alSaddleMatrix hC hAhat hker hW hγ)) hν
  by_cases hν1 : ν = 1
  · subst hν1; exact ⟨by simp, by norm_num, le_rfl⟩
  obtain ⟨z, hz, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hν
  obtain ⟨hx_ne, hxeig⟩ := al_nonunit_eigenvector_eq hAhat hker hW hγ hν0 hν1 hz heig
  set x : n → ℂ := z ∘ Sum.inl
  have hAtilde := posDef_alAugMatrix hAhat hker hW hγ
  have hCWC := posSemidef_transpose_mul_inv_mul C hW
  have hdot := congrArg (star x ⬝ᵥ ·) hxeig
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hAtilde.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal x,
    hCWC.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal x] at hdot
  have hden_pos := hAtilde.complexQuadForm_pos hx_ne
  have hν_eq : ν = ((γ * complexQuadForm (Cᵀ * W⁻¹ * C) x /
      complexQuadForm (alAugMatrix Ahat C W γ) x : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul,
      eq_div_iff (Complex.ofReal_ne_zero.mpr hden_pos.ne')]; exact hdot
  have hden_eq : complexQuadForm (alAugMatrix Ahat C W γ) x =
      complexQuadForm Ahat x + γ * complexQuadForm (Cᵀ * W⁻¹ * C) x := by
    rw [complexQuadForm_def, complexQuadForm_def, complexQuadForm_def,
      show (alAugMatrix Ahat C W γ).map Complex.ofReal =
        Ahat.map Complex.ofReal + (γ : ℂ) • (Cᵀ * W⁻¹ * C).map Complex.ofReal by
        ext i j; simp [alAugMatrix_def],
      add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul]
  have hν_im : ν.im = 0 := by rw [hν_eq, Complex.ofReal_im]
  have hν_re : ν.re =
      γ * complexQuadForm (Cᵀ * W⁻¹ * C) x / complexQuadForm (alAugMatrix Ahat C W γ) x := by
    rw [hν_eq, Complex.ofReal_re]
  have hν_nn : 0 ≤ ν.re := by
    rw [hν_re]; exact div_nonneg (mul_nonneg hγ.le (hCWC.complexQuadForm_nonneg x)) hden_pos.le
  refine ⟨hν_im, lt_of_le_of_ne hν_nn fun h0 ↦ hν0 (Complex.ext h0.symm hν_im), ?_⟩
  rw [hν_re, div_le_one hden_pos, hden_eq]; linarith [hAhat.complexQuadForm_nonneg x]

/-- **Empty-constraint degenerate case**: when `m` is empty, every complex eigenvalue equals `1`. -/
theorem mem_spectrum_alPrecond_inv_mul_alSaddleMatrix_eq_one_of_isEmpty [IsEmpty m]
    (hC : C.HasFullRowRank) (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ)
    {ν : ℂ} (hν : ν ∈ spectrum ℂ
      (((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ).map Complex.ofReal)) : ν = 1 := by
  by_contra hν1
  have
    hν0
    := ne_zero_of_mem_spectrum_of_isUnit
    (PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff.mpr
    (isUnit_alPrecond_inv_mul_alSaddleMatrix hC hAhat hker hW hγ)) hν
  obtain ⟨z, hz, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hν
  obtain ⟨hx_ne, hxeig⟩ := al_nonunit_eigenvector_eq hAhat hker hW hγ hν0 hν1 hz heig
  rw [show (Cᵀ * W⁻¹ * C).map Complex.ofReal = 0 by ext i j; simp [Matrix.mul_apply],
    zero_mulVec, smul_zero] at hxeig
  exact
    hx_ne
    ((isUnit_mulVec_eq_zero_iff (PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff.mpr
    (posDef_alAugMatrix hAhat hker hW hγ).isUnit)).mp ((smul_eq_zero.mp hxeig).resolve_left hν0))

/-- **Spectral enclosure `[alLowerBound, 1]`**: when `m` is nonempty, every complex eigenvalue `ν`
is real and lies in `[alLowerBound Ahat C W γ, 1]`. -/
theorem mem_spectrum_alPrecond_inv_mul_alSaddleMatrix_Icc [Nonempty m]
    (hC : C.HasFullRowRank) (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ)
    {ν : ℂ} (hν : ν ∈ spectrum ℂ
      (((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ).map Complex.ofReal)) :
    ν.im = 0 ∧ alLowerBound Ahat C W γ ≤ ν.re ∧ ν.re ≤ 1 := by
  obtain ⟨hν_im, hν_pos, hν_le⟩ :=
    mem_spectrum_alPrecond_inv_mul_alSaddleMatrix hC hAhat hker hW hγ hν
  refine ⟨hν_im, ?_, hν_le⟩
  by_cases hν1 : ν = 1
  · subst hν1; simpa using alLowerBound_le_one hC hAhat hker hW hγ
  have hν0 : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν_pos
  obtain ⟨z, hz, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hν
  obtain ⟨hx_ne, hxeig⟩ := al_nonunit_eigenvector_eq hAhat hker hW hγ hν0 hν1 hz heig
  set x : n → ℂ := z ∘ Sum.inl
  rw [show ν = (ν.re : ℂ) from Complex.ext rfl hν_im] at hxeig
  have hpart : ∀ (M : Matrix n n ℝ) (w : n → ℂ) (i : n),
      ((M.map Complex.ofReal *ᵥ w) i).re = (M *ᵥ fun j ↦ (w j).re) i ∧
      ((M.map Complex.ofReal *ᵥ w) i).im = (M *ᵥ fun j ↦ (w j).im) i := fun _ _ _ ↦ by
    simp [mulVec, dotProduct]
  have hbound : ∀ v : n → ℝ, v ≠ 0 →
      ν.re • (alAugMatrix Ahat C W γ *ᵥ v) = γ • ((Cᵀ * W⁻¹ * C) *ᵥ v) →
      alLowerBound Ahat C W γ ≤ ν.re := fun v hv hv_eig ↦ by
    have hv_orth : v ∈ weightedOrthKer C Ahat := by
      rw [← weightedOrthKer_alAugMatrix Ahat C W γ, mem_weightedOrthKer_iff]
      intro u hu; have hdot := congrArg (u ⬝ᵥ ·) hv_eig
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_transpose_mul_inv_mul_mulVec, hu, zero_dotProduct, mul_zero] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left hν_pos.ne'
    have hray : ν.re = alRayleighQuotient Ahat C W γ v := by
      have hdot := congrArg (v ⬝ᵥ ·) hv_eig
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
      rw [alRayleighQuotient_eq_mul_div_alAugMatrix, ← mul_div_assoc,
        eq_div_iff (posDef_quad_pos (posDef_alAugMatrix hAhat hker hW hγ) hv).ne']; exact hdot
    rw [alLowerBound_def]; refine csInf_le ⟨0, ?_⟩ ⟨v, hv_orth, hv, hray⟩
    rintro _ ⟨w, _, hw_ne, rfl⟩; rw [alRayleighQuotient_eq_mul_div_alAugMatrix]
    exact mul_nonneg hγ.le (div_nonneg
      (posSemidef_quad_nonneg (posSemidef_transpose_mul_inv_mul C hW) w)
      (posDef_quad_pos (posDef_alAugMatrix hAhat hker hW hγ) hw_ne).le)
  by_cases hxr : (fun i ↦ (x i).re) ≠ 0
  · exact hbound _ hxr <| by
      ext i; have hi := congrArg Complex.re (congrFun hxeig i)
      simp only [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at hi ⊢
      rwa [(hpart _ x i).1, (hpart _ x i).1] at hi
  · refine hbound (fun i ↦ (x i).im) (fun hxi ↦ hx_ne (funext fun i ↦
      Complex.ext (congrFun (not_not.mp hxr) i) (congrFun hxi i))) <| by
      ext i; have hi := congrArg Complex.im (congrFun hxeig i)
      simp only [Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul] at hi ⊢
      rwa [(hpart _ x i).2, (hpart _ x i).2] at hi

/-- **Exact spectral attainment of `alLowerBound`**: on nonempty `m`,
`((alLowerBound Ahat C W γ : ℝ) : ℂ)` lies in the complex spectrum. -/
theorem alLowerBound_mem_spectrum [Nonempty m] (hC : C.HasFullRowRank) (hAhat : Ahat.PosSemidef)
    (hker : ∀ x : n → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) (hγ : 0 < γ) :
    ((alLowerBound Ahat C W γ : ℝ) : ℂ) ∈
      spectrum ℂ (((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ).map Complex.ofReal) := by
  have hAtilde := posDef_alAugMatrix hAhat hker hW hγ; have hβ_pos := algInfSup_pos hC hAtilde hW
  obtain ⟨_, v, hv_ne, hv_eig⟩ :=
    (mem_genInfSupEigSet_iff _ _ _).mp (algInfSup_sq_mem_genInfSupEigSet hC hAtilde hW)
  have hη_eq := alLowerBound_eq_mul_algInfSup_sq hC hAhat hker hW hγ
  have hη_pos := alLowerBound_pos hC hAhat hker hW hγ
  set η : ℝ := alLowerBound Ahat C W γ
  set y : m → ℝ := -(γ / η) • (W⁻¹ *ᵥ (C *ᵥ v)); set z : n ⊕ m → ℝ := Sum.elim v y
  have hrow1 : alAugMatrix Ahat C W γ *ᵥ v + Cᵀ *ᵥ y = 0 := by
    rw [show Cᵀ *ᵥ y = -(γ / η) • ((Cᵀ * W⁻¹ * C) *ᵥ v) by
      simp only [y, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc], hv_eig, smul_smul,
      show -(γ / η) * (algInfSup C (alAugMatrix Ahat C W γ) W) ^ 2 = -1 by
        rw [show η = γ * (algInfSup C (alAugMatrix Ahat C W γ) W) ^ 2 from hη_eq]
        field_simp [hγ.ne', hβ_pos.ne'], neg_one_smul, add_neg_cancel]
  have hgen : alSaddleMatrix Ahat C W γ *ᵥ z = η • (alPrecond Ahat C W γ *ᵥ z) := by
    simp only [z, alSaddleMatrix_mulVec_sumElim, alPrecond_mulVec_sumElim]
    have hW_cancel : (-(1 / γ) • (W *ᵥ y)) = (1 / η) • (C *ᵥ v) := by
      rw [show y = -(γ / η) • (W⁻¹ *ᵥ (C *ᵥ v)) from rfl, mulVec_smul, smul_smul,
        mulVec_mulVec (C *ᵥ v) W W⁻¹, posDef_mul_inv hW, one_mulVec]
      congr 1; field_simp [hγ.ne', hη_pos.ne']
    ext (i | j)
    · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
      rw [congrFun hrow1 i, Pi.zero_apply, mul_zero]
    · have hj := congrFun hW_cancel j; simp only [Pi.smul_apply, smul_eq_mul] at hj
      simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      rw [hj, ← mul_assoc, mul_one_div_cancel hη_pos.ne', one_mul]
  rw [mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨Complex.ofReal ∘ z, fun h0 ↦ hv_ne (funext fun i ↦ Complex.ofReal_injective
    (by simpa [z] using congrFun h0 (Sum.inl i))), ?_⟩
  rw [map_ofReal_mulVec_eq, show ((alPrecond Ahat C W γ)⁻¹ * alSaddleMatrix Ahat C W γ) *ᵥ z =
      η • z by rw [← mulVec_mulVec, hgen, mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _
        ((alPrecond Ahat C W γ).isUnit_iff_isUnit_det.mp (isUnit_alPrecond hAhat hker hW hγ)),
        one_mulVec]]
  ext k; simp
end ALSpectrum

/-! ### 4. Stabilized Lower Bounds and Asymptotic Clustering -/

section ALLowerBound
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

private lemma quad_le_weightedOrthProj_of_mem_weightedOrthKer [DecidableEq n]
    {Ahat T : Matrix n n ℝ} {C : Matrix m n ℝ} (hC : C.HasFullRowRank) (hAhat : Ahat.PosSemidef)
    (hT : T.PosDef) {v : n → ℝ} (hv : v ∈ weightedOrthKer C Ahat) :
    v ⬝ᵥ (Ahat *ᵥ v) ≤ weightedOrthProj C T v ⬝ᵥ (Ahat *ᵥ weightedOrthProj C T v) := by
  set p := weightedOrthProj C T v; set q := weightedKerProj C T v
  have hv_split : v = p + q := (weightedOrthProj_add_weightedKerProj C T v).symm
  have hqv := (mem_weightedOrthKer_iff _ _).mp hv q (weightedKerProj_mem_ker hC hT v)
  have hqp : q ⬝ᵥ (Ahat *ᵥ p) = -(q ⬝ᵥ (Ahat *ᵥ q)) := by
    rw [hv_split, mulVec_add, dotProduct_add] at hqv; linarith
  have hpq : p ⬝ᵥ (Ahat *ᵥ q) = -(q ⬝ᵥ (Ahat *ᵥ q)) := by
    rw [hAhat.isHermitian.isSymm.dotProduct_mulVec_comm, hqp]
  have hexpand : v ⬝ᵥ (Ahat *ᵥ v) = p ⬝ᵥ (Ahat *ᵥ p) - q ⬝ᵥ (Ahat *ᵥ q) := by
    conv_lhs => rw [hv_split]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hpq, hqp]; ring
  linarith [posSemidef_quad_nonneg hAhat q]

variable [Nonempty m] {A E T : Matrix n n ℝ} {C : Matrix m n ℝ} {W : Matrix m m ℝ} {γ c c_a : ℝ}

private lemma stab_denom_nonneg [DecidableEq n] (hC : C.HasFullRowRank)
    (hAhat : (A + (γ * c) • E).PosSemidef)
    (hker : ∀ x : n → ℝ, (A + (γ * c) • E) *ᵥ x = 0 → C *ᵥ x = 0 → x = 0)
    (hT : T.PosDef) (hW : W.PosDef) (hγ : 0 < γ)
    (hca : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ c_a * (v ⬝ᵥ (T *ᵥ v)))
    {v : n → ℝ} (hv_mem : v ∈ weightedOrthKer C (A + (γ * c) • E)) (hv_ne : v ≠ 0) :
    0 ≤ c_a / (γ * (algInfSup C T W) ^ 2) +
      stabQuotient E T c (weightedOrthProj C T v) / (algInfSup C T W) ^ 2 := by
  set p := weightedOrthProj C T v; set β2 := (algInfSup C T W) ^ 2
  have hβ2_pos : 0 < β2 := sq_pos_of_pos (algInfSup_pos hC hT hW)
  have hpT_pos : 0 < p ⬝ᵥ (T *ᵥ p) := posDef_quad_pos hT
    (weightedOrthProj_ne_zero_of_mem_weightedOrthKer hC hT hAhat hker hv_mem hv_ne)
  have hN_nn : 0 ≤ c_a * (p ⬝ᵥ (T *ᵥ p)) + γ * c * (p ⬝ᵥ (E *ᵥ p)) := by
    have h0 := posSemidef_quad_nonneg hAhat p
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at h0
    linarith [hca p]
  rw [show c_a / (γ * β2) + stabQuotient E T c p / β2 =
      (c_a * (p ⬝ᵥ (T *ᵥ p)) + γ * c * (p ⬝ᵥ (E *ᵥ p))) / (γ * β2 * (p ⬝ᵥ (T *ᵥ p))) by
    rw [stabQuotient_def]; field_simp [hγ.ne', hβ2_pos.ne', hpT_pos.ne']]
  exact div_nonneg hN_nn (by positivity)

/-- **Pointwise stabilized lower bound**: for SPSD `Ahat = A + (γ * c) • E` with
`ker(Ahat) ∩ ker(C) = {0}` and `v ⬝ᵥ (A *ᵥ v) ≤ c_a * (v ⬝ᵥ (T *ᵥ v))`, every nonzero
`v ∈ weightedOrthKer C Ahat` satisfies the `algInfSup`-based lower bound. -/
theorem le_alRayleighQuotient_of_mem_weightedOrthKer [DecidableEq n] (hC : C.HasFullRowRank)
    (hAhat : (A + (γ * c) • E).PosSemidef)
    (hker : ∀ x : n → ℝ, (A + (γ * c) • E) *ᵥ x = 0 → C *ᵥ x = 0 → x = 0)
    (hT : T.PosDef) (hW : W.PosDef) (hγ : 0 < γ)
    (hca : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ c_a * (v ⬝ᵥ (T *ᵥ v)))
    {v : n → ℝ} (hv_mem : v ∈ weightedOrthKer C (A + (γ * c) • E)) (hv_ne : v ≠ 0) :
    1 / (1 + c_a / (γ * (algInfSup C T W) ^ 2) +
        stabQuotient E T c (weightedOrthProj C T v) / (algInfSup C T W) ^ 2) ≤
      alRayleighQuotient (A + (γ * c) • E) C W γ v := by
  set Ahat := A + (γ * c) • E; set p := weightedOrthProj C T v; set β2 := (algInfSup C T W) ^ 2
  have hβ2_pos : 0 < β2 := sq_pos_of_pos (algInfSup_pos hC hT hW)
  have hpT_pos : 0 < p ⬝ᵥ (T *ᵥ p) := posDef_quad_pos hT
    (weightedOrthProj_ne_zero_of_mem_weightedOrthKer hC hT hAhat hker hv_mem hv_ne)
  have hCWC_ge : β2 * (p ⬝ᵥ (T *ᵥ p)) ≤ v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v) := by
    rw [dotProduct_transpose_mul_inv_mul_mulVec, ← mulVec_weightedOrthProj_eq hC hT v,
      ← dotProduct_transpose_mul_inv_mul_mulVec]
    exact algInfSup_sq_mul_le_of_mem_weightedOrthKer hC hT hW
      (weightedOrthProj_mem_weightedOrthKer hT v)
  have hAhat_le : v ⬝ᵥ (Ahat *ᵥ v) ≤ c_a * (p ⬝ᵥ (T *ᵥ p)) + γ * c * (p ⬝ᵥ (E *ᵥ p)) :=
    calc v ⬝ᵥ (Ahat *ᵥ v)
        ≤ p ⬝ᵥ (Ahat *ᵥ p) := quad_le_weightedOrthProj_of_mem_weightedOrthKer hC hAhat hT hv_mem
      _ = p ⬝ᵥ (A *ᵥ p) + γ * c * (p ⬝ᵥ (E *ᵥ p)) := by
          simp only [Ahat, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ ≤ c_a * (p ⬝ᵥ (T *ᵥ p)) + γ * c * (p ⬝ᵥ (E *ᵥ p)) := by linarith [hca p]
  have ha_nn := posSemidef_quad_nonneg hAhat v
  have hb_ge : γ * β2 * (p ⬝ᵥ (T *ᵥ p)) ≤ γ * (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) := by
    have := mul_le_mul_of_nonneg_left hCWC_ge hγ.le; linarith
  have hb0_pos : 0 < γ * β2 * (p ⬝ᵥ (T *ᵥ p)) := by positivity
  have hb_pos : 0 < γ * (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) := lt_of_lt_of_le hb0_pos hb_ge
  have hquot_le : v ⬝ᵥ (Ahat *ᵥ v) / (γ * (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v))) ≤
      c_a / (γ * β2) + stabQuotient E T c p / β2 :=
    calc v ⬝ᵥ (Ahat *ᵥ v) / (γ * (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)))
        ≤ v ⬝ᵥ (Ahat *ᵥ v) / (γ * β2 * (p ⬝ᵥ (T *ᵥ p))) :=
          div_le_div_of_nonneg_left ha_nn hb0_pos hb_ge
      _ ≤ (c_a * (p ⬝ᵥ (T *ᵥ p)) + γ * c * (p ⬝ᵥ (E *ᵥ p))) / (γ * β2 * (p ⬝ᵥ (T *ᵥ p))) :=
          div_le_div_of_nonneg_right hAhat_le hb0_pos.le
      _ = c_a / (γ * β2) + stabQuotient E T c p / β2 := by
          rw [stabQuotient_def]; field_simp [hγ.ne', hβ2_pos.ne', hpT_pos.ne']
  rw [show alRayleighQuotient Ahat C W γ v =
      1 / (1 + v ⬝ᵥ (Ahat *ᵥ v) / (γ * (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)))) by
    rw [alRayleighQuotient_def, one_add_div hb_pos.ne', one_div_div, add_comm]]
  exact one_div_le_one_div_of_le (by linarith [div_nonneg ha_nn hb_pos.le]) (by linarith)

/-- **Infimum stabilized lower bound**: the infimum of the stabilized lower-bound expression over
nonzero `v ∈ weightedOrthKer C (A + (γ * c) • E)` bounds `alLowerBound (A + (γ * c) • E) C W γ`. -/
theorem sInf_le_alLowerBound [DecidableEq n] (hC : C.HasFullRowRank)
    (hAhat : (A + (γ * c) • E).PosSemidef)
    (hker : ∀ x : n → ℝ, (A + (γ * c) • E) *ᵥ x = 0 → C *ᵥ x = 0 → x = 0)
    (hT : T.PosDef) (hW : W.PosDef) (hγ : 0 < γ)
    (hca : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ c_a * (v ⬝ᵥ (T *ᵥ v))) :
    sInf {r : ℝ | ∃ v : n → ℝ, v ∈ weightedOrthKer C (A + (γ * c) • E) ∧ v ≠ 0 ∧
      r = 1 / (1 + c_a / (γ * (algInfSup C T W) ^ 2) +
        stabQuotient E T c (weightedOrthProj C T v) / (algInfSup C T W) ^ 2)} ≤
      alLowerBound (A + (γ * c) • E) C W γ := by
  have hS₁_bdd : BddBelow {r : ℝ | ∃ v : n → ℝ, v ∈ weightedOrthKer C (A + (γ * c) • E) ∧ v ≠ 0 ∧
      r = 1 / (1 + c_a / (γ * (algInfSup C T W) ^ 2) +
        stabQuotient E T c (weightedOrthProj C T v) / (algInfSup C T W) ^ 2)} := by
    refine ⟨0, ?_⟩; rintro _ ⟨v, hv_mem, hv_ne, rfl⟩
    exact div_nonneg zero_le_one
      (by linarith [stab_denom_nonneg hC hAhat hker hT hW hγ hca hv_mem hv_ne])
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := exists_ne_zero_mem_weightedOrthKer hC hAhat hker
  rw [alLowerBound_def]; refine le_csInf ⟨_, ⟨v₀, hv₀_mem, hv₀_ne, rfl⟩⟩ ?_
  rintro _ ⟨v, hv_mem, hv_ne, rfl⟩
  exact (csInf_le hS₁_bdd ⟨v, hv_mem, hv_ne, rfl⟩).trans
    (le_alRayleighQuotient_of_mem_weightedOrthKer hC hAhat hker hT hW hγ hca hv_mem hv_ne)

/-- **Uniform stabilized lower bound**: if `stabQuotient E T c v ≤ C_κ` uniformly on nonzero
`v ∈ weightedOrthKer C T`, then
`1 / (1 + c_a / (γ * β²) + C_κ / β²) ≤ alLowerBound (A + (γ * c) • E) C W γ`. -/
theorem le_alLowerBound_of_stabQuotient_le {C_κ : ℝ} (hC : C.HasFullRowRank)
    (hAhat : (A + (γ * c) • E).PosSemidef)
    (hker : ∀ x : n → ℝ, (A + (γ * c) • E) *ᵥ x = 0 → C *ᵥ x = 0 → x = 0)
    (hT : T.PosDef) (hW : W.PosDef) (hγ : 0 < γ)
    (hca : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ c_a * (v ⬝ᵥ (T *ᵥ v)))
    (hκ : ∀ v ∈ weightedOrthKer C T, v ≠ 0 → stabQuotient E T c v ≤ C_κ) :
    1 / (1 + c_a / (γ * (algInfSup C T W) ^ 2) + C_κ / (algInfSup C T W) ^ 2) ≤
      alLowerBound (A + (γ * c) • E) C W γ := by
  classical
  have hβ2_pos : 0 < (algInfSup C T W) ^ 2 := sq_pos_of_pos (algInfSup_pos hC hT hW)
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := exists_ne_zero_mem_weightedOrthKer hC hAhat hker
  refine le_trans ?_ (sInf_le_alLowerBound hC hAhat hker hT hW hγ hca)
  refine le_csInf ⟨_, ⟨v₀, hv₀_mem, hv₀_ne, rfl⟩⟩ ?_; rintro _ ⟨v, hv_mem, hv_ne, rfl⟩
  have hdiv_le := div_le_div_of_nonneg_right (hκ _ (weightedOrthProj_mem_weightedOrthKer hT v)
    (weightedOrthProj_ne_zero_of_mem_weightedOrthKer hC hT hAhat hker hv_mem hv_ne)) hβ2_pos.le
  exact one_div_le_one_div_of_le
    (by linarith [stab_denom_nonneg hC hAhat hker hT hW hγ hca hv_mem hv_ne]) (by linarith)

/-- **Algebraic augmentation lower bound (`E = 0`)**:
`1 / (1 + c_a / (γ * (algInfSup C T W) ^ 2)) ≤ alLowerBound A C W γ`. -/
theorem le_alLowerBound_algebraic (hC : C.HasFullRowRank) (hA : A.PosSemidef)
    (hker : ∀ x : n → ℝ, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0)
    (hT : T.PosDef) (hW : W.PosDef) (hγ : 0 < γ)
    (hca : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ c_a * (v ⬝ᵥ (T *ᵥ v))) :
    1 / (1 + c_a / (γ * (algInfSup C T W) ^ 2)) ≤ alLowerBound A C W γ := by
  simpa using le_alLowerBound_of_stabQuotient_le (A := A) (E := 0) (c := 0) (C_κ := 0) hC
    (by simpa using hA) (by simpa using hker) hT hW hγ hca (fun v _ _ ↦ by simp)

/-- **Asymptotic spectral clustering for algebraic augmentation**: as `γ → +∞`,
`alLowerBound A C W γ → 1`. -/
theorem tendsto_alLowerBound_atTop (hC : C.HasFullRowRank) (hA : A.PosSemidef)
    (hker : ∀ x : n → ℝ, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (hW : W.PosDef) :
    Tendsto (fun γ : ℝ ↦ alLowerBound A C W γ) atTop (nhds 1) := by
  set T : Matrix n n ℝ := alAugMatrix A C W 1; have hT := posDef_alAugMatrix hA hker hW one_pos
  have hca : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ (1 : ℝ) * (v ⬝ᵥ (T *ᵥ v)) := fun v ↦ by
    rw [one_mul, dotProduct_alAugMatrix_mulVec, one_mul]
    linarith [posSemidef_quad_nonneg (posSemidef_transpose_mul_inv_mul C hW) v]
  set β2 : ℝ := (algInfSup C T W) ^ 2
  have hmul : Tendsto (fun γ : ℝ ↦ γ * β2) atTop atTop :=
    Filter.Tendsto.atTop_mul_const (sq_pos_of_pos (algInfSup_pos hC hT hW)) tendsto_id
  have hinv : Tendsto (fun γ : ℝ ↦ 1 / (γ * β2)) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hmul
  have hden : Tendsto (fun γ : ℝ ↦ 1 + 1 / (γ * β2)) atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hlow : Tendsto (fun γ : ℝ ↦ (1 : ℝ) / (1 + 1 / (γ * β2))) atTop (nhds (1 / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact le_alLowerBound_algebraic hC hA hker hT hW hγ hca
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact alLowerBound_le_one hC hA hker hW hγ
end ALLowerBound

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

private lemma hasFullRowRank_proj0 :
    (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0).HasFullRowRank := by
  rw [hasFullRowRank_def]; intro y; refine ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
  ext i; obtain rfl := Fin.eq_zero i
  change ((Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) *ᵥ
    fun j ↦ if j = 0 then y 0 else 0) 0 = y 0; simp [mulVec, dotProduct]

private lemma alLowerBound_diag_fin_two {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) :
    alLowerBound (Matrix.diagonal ![a, b])
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) 1 γ =
      γ / (a + γ) := by
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have hCv : ∀ u : Fin 2 → ℝ, C *ᵥ u = 0 ↔ u 0 = 0 := fun u ↦
    ⟨fun h ↦ by simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0, fun h0 ↦ by
      ext i; obtain rfl := Fin.eq_zero i; simp [C, mulVec, dotProduct, h0]⟩
  have hCTC : ∀ v : Fin 2 → ℝ, (Cᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * C) *ᵥ v = ![v 0, 0] :=
    fun v ↦ by ext i; fin_cases i <;> simp [C, mulVec, dotProduct, Matrix.mul_apply]
  have horth : ∀ v : Fin 2 → ℝ, v ∈ weightedOrthKer C D ↔ v 1 = 0 := fun v ↦ by
    rw [mem_weightedOrthKer_iff]; refine ⟨fun h ↦ ?_, fun hv1 u hu ↦ by
      simp only [D, mulVec_diagonal, dotProduct, Fin.sum_univ_two, (hCv u).mp hu, hv1,
        zero_mul, mul_zero, add_zero]⟩
    have h0 := h ![0, 1] ((hCv ![0, 1]).mpr rfl)
    simp only [D, mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hb.ne'
  rw [alLowerBound_def, show {r : ℝ | ∃ v : Fin 2 → ℝ, v ∈ weightedOrthKer C D ∧ v ≠ 0 ∧
      r = alRayleighQuotient D C 1 γ v} = {γ / (a + γ)} by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ hr ▸ ⟨![1, 0], (horth _).mpr rfl,
      fun h0 ↦ by have := congrFun h0 0; norm_num at this, by
        rw [alRayleighQuotient_def, hCTC ![1, 0]]
        simp [D, mulVec_diagonal, dotProduct, Fin.sum_univ_two]⟩⟩
    rintro ⟨v, hv_orth, hv_ne, rfl⟩; have hv1 := (horth v).mp hv_orth
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (by ext i; fin_cases i <;> assumption)
    rw [alRayleighQuotient_def, hCTC v]
    simp only [D, mulVec_diagonal, dotProduct, Fin.sum_univ_two, hv1, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    field_simp [mul_ne_zero hv0 hv0, (add_pos ha hγ).ne'], csInf_singleton]

/-- **Concrete `Fin 2` / `Fin 1` AL preconditioner and stabilization-separation witness**:
for `C = [1, 0]`, `A = T = I₂`, `W = I₁`, `E = diag(1, 0)`, `γ = 2`, `c = 1`:
`alLowerBound A C W 2 = 2 / 3` is attained in the complex spectrum, `1` has algebraic multiplicity
at least `2`, the spectrum lies in `[2 / 3, 1]`, and
`alLowerBound (A + 2 • E) C W 2 = 2 / 5 < 2 / 3 = alLowerBound A C W 2`. -/
theorem exists_alPrecond_fin_two_witness :
    ∃ (C : Matrix (Fin 1) (Fin 2) ℝ) (A E T : Matrix (Fin 2) (Fin 2) ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ),
      C.HasFullRowRank ∧ A.PosDef ∧ E.PosSemidef ∧ T.PosDef ∧ W.PosDef ∧
      alLowerBound A C W 2 = 2 / 3 ∧
      ((2 / 3 : ℝ) : ℂ) ∈
        spectrum ℂ (((alPrecond A C W 2)⁻¹ * alSaddleMatrix A C W 2).map Complex.ofReal) ∧
      2 ≤ ((alPrecond A C W 2)⁻¹ * alSaddleMatrix A C W 2).charpoly.rootMultiplicity 1 ∧
      (∀ ν ∈ spectrum ℂ (((alPrecond A C W 2)⁻¹ * alSaddleMatrix A C W 2).map Complex.ofReal),
        ν.im = 0 ∧ (2 / 3 : ℝ) ≤ ν.re ∧ ν.re ≤ 1) ∧
      alLowerBound (A + (2 * 1 : ℝ) • E) C W 2 = 2 / 5 ∧
      alLowerBound (A + (2 * 1 : ℝ) • E) C W 2 < alLowerBound A C W 2 := by
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hC := hasFullRowRank_proj0; have hA : A.PosDef := PosDef.one
  have hE : E.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAker : ∀ x : Fin 2 → ℝ, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0 := fun _ hx _ ↦ by
    simpa [A] using hx
  have hlbA : alLowerBound A C 1 2 = 2 / 3 := by
    rw [show A = Matrix.diagonal ![1, 1] by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
      alLowerBound_diag_fin_two one_pos one_pos two_pos]; norm_num
  have hlbAhat : alLowerBound (A + (2 * 1 : ℝ) • E) C 1 2 = 2 / 5 := by
    rw [show A + (2 * 1 : ℝ) • E = Matrix.diagonal ![3, 1] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, E]; norm_num,
      alLowerBound_diag_fin_two (by norm_num) one_pos two_pos]; norm_num
  exact ⟨C, A, E, 1, 1, hC, hA, hE, PosDef.one, PosDef.one, hlbA,
    by rw [← hlbA]; exact alLowerBound_mem_spectrum hC hA.posSemidef hAker PosDef.one two_pos,
    by simpa using card_le_rootMultiplicity_charpoly_one hA.posSemidef hAker PosDef.one two_pos,
    fun ν hν ↦ hlbA ▸ mem_spectrum_alPrecond_inv_mul_alSaddleMatrix_Icc
      hC hA.posSemidef hAker PosDef.one two_pos hν,
    hlbAhat, by rw [hlbAhat, hlbA]; norm_num⟩

/-- **Concrete `Fin 2` / `Fin 1` SPSD (non-SPD) witness for `Matrix.posDef_alAugMatrix`**:
for `Ahat = diag(0, 1)`, `C = [1, 0]`, `W = I₁`, `γ = 1`, `Ahat` is PSD but not SPD while
`alAugMatrix Ahat C W 1` is SPD. -/
theorem exists_posDef_alAugMatrix_not_posDef_fin_two :
    ∃ (C : Matrix (Fin 1) (Fin 2) ℝ) (Ahat : Matrix (Fin 2) (Fin 2) ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ),
      C.HasFullRowRank ∧ Ahat.PosSemidef ∧ ¬ Ahat.PosDef ∧ W.PosDef ∧
      (alAugMatrix Ahat C W 1).PosDef := by
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let Ahat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hAhat : Ahat.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnot_pd : ¬ Ahat.PosDef := fun hpd ↦ by
    have hpos := posDef_quad_pos hpd (x := ![1, 0])
      (fun h0 ↦ by have := congrFun h0 0; norm_num at this)
    simp [Ahat, mulVec, dotProduct, Fin.sum_univ_two] at hpos
  have hker : ∀ x : Fin 2 → ℝ, Ahat *ᵥ x = 0 → C *ᵥ x = 0 → x = 0 := fun x hAx hCx ↦ by
    have hx1 : x 1 = 0 := by simpa [Ahat, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAx 1
    have hx0 : x 0 = 0 := by simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hCx 0
    ext i; fin_cases i <;> assumption
  exact ⟨C, Ahat, 1, hasFullRowRank_proj0, hAhat, hnot_pd, PosDef.one,
    posDef_alAugMatrix hAhat hker PosDef.one one_pos⟩
end Witnesses

end Matrix
