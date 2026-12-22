module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Complex.Basic

/-!
# Isotropic Planar Hooke Constitutive Algebra, Strain Energy, and Compliance Inversion

Constitutive algebraic foundations of planar isotropic linear elasticity on
`Matrix (Fin 2) (Fin 2) ℂ`:
1. Symmetric, skew-symmetric, and trace-free deviatoric parts (`Elasticity.symPart`,
   `Elasticity.skewPart`, `Elasticity.devPart`), Frobenius Hermitian inner product and squared norm
   (`Elasticity.frobeniusInner`, `Elasticity.frobeniusNormSq`), and trace–deviatoric Pythagoras;
2. Planar Hooke constitutive map (`Elasticity.hookeTensor`), elastic moduli
   (`Elasticity.bulkModulusPlanar`, `Elasticity.pWaveModulus`), strain energy
   (`Elasticity.strainEnergySesq`, `Elasticity.strainEnergyDensity`), sharp **iff** coercivity
   (`Elasticity.IsPlanarEnergyCoercive`), strong ellipticity predicate
   (`Elasticity.IsPlanarStronglyElliptic`), Frobenius bounds, and explicit compliance inversion
   (`Elasticity.complianceTensor`).

## Main declarations

- `Elasticity.symPart`, `Elasticity.skewPart`, `Elasticity.devPart`, `Elasticity.frobeniusInner`,
  `Elasticity.frobeniusNormSq`: `2 × 2` symmetric, skew-symmetric, and trace-free deviatoric parts
  and Frobenius Hermitian inner product / squared norm.
- `Elasticity.hookeTensor`, `Elasticity.bulkModulusPlanar`, `Elasticity.pWaveModulus`,
  `Elasticity.strainEnergySesq`, `Elasticity.strainEnergyDensity`, `Elasticity.complianceTensor`,
  `Elasticity.hookeTensorSymmRestrict`: planar Hooke constitutive map, elastic moduli,
  sesquilinear/quadratic strain energy, and explicit compliance inverse.
- `Elasticity.IsPlanarEnergyCoercive`, `Elasticity.IsPlanarStronglyElliptic`,
  `Elasticity.strainEnergyDensity_pos_forall_iff`,
  `Elasticity.bijective_hookeTensor_restrict_isSymm_iff`: constitutive positivity regimes, sharp
  iff coercivity, and iff compliance bijectivity on symmetric `2 × 2` tensors.
-/

@[expose] public section

namespace Elasticity

open Matrix

/-! ### `2 × 2` Symmetric, Skew-Symmetric, and Deviatoric Decompositions -/

section ConstitutiveAlgebra

/-- Symmetric part `2⁻¹ • (G + Gᵀ)` of a `2 × 2` complex matrix `G`. -/
noncomputable def symPart (G : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (G + G.transpose)

/-- Definitional unfolding of `symPart`. -/
lemma symPart_def (G : Matrix (Fin 2) (Fin 2) ℂ) : symPart G = (2 : ℂ)⁻¹ • (G + G.transpose) := rfl

/-- Skew-symmetric part `2⁻¹ • (G - Gᵀ)` of a `2 × 2` complex matrix `G`. -/
noncomputable def skewPart (G : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (G - G.transpose)

/-- Definitional unfolding of `skewPart`. -/
lemma skewPart_def (G : Matrix (Fin 2) (Fin 2) ℂ) :
    skewPart G = (2 : ℂ)⁻¹ • (G - G.transpose) := rfl

/-- Two-dimensional trace-free deviatoric part `G - 2⁻¹ • (tr G) • 1` of a `2 × 2` matrix `G`. -/
noncomputable def devPart (G : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  G - (2 : ℂ)⁻¹ • G.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional unfolding of `devPart`. -/
lemma devPart_def (G : Matrix (Fin 2) (Fin 2) ℂ) :
    devPart G = G - (2 : ℂ)⁻¹ • G.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- Entrywise evaluation `(symPart G) i j = 2⁻¹ * (G i j + G j i)`. -/
@[simp, grind =] lemma symPart_apply (G : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    symPart G i j = (2 : ℂ)⁻¹ * (G i j + G j i) := by simp [symPart]

/-- Entrywise evaluation `(skewPart G) i j = 2⁻¹ * (G i j - G j i)`. -/
@[simp, grind =] lemma skewPart_apply (G : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    skewPart G i j = (2 : ℂ)⁻¹ * (G i j - G j i) := by simp [skewPart]

/-- Entrywise evaluation of the deviatoric part `devPart G`. -/
@[simp, grind =] lemma devPart_apply (G : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    devPart G i j = G i j - (2 : ℂ)⁻¹ * G.trace * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  simp [devPart, mul_assoc]

/-- The symmetric part of `0` is `0`. -/
@[simp, grind =] lemma symPart_zero : symPart 0 = 0 := by ext i j; simp

/-- The skew-symmetric part of `0` is `0`. -/
@[simp, grind =] lemma skewPart_zero : skewPart 0 = 0 := by ext i j; simp

/-- The deviatoric part of `0` is `0`. -/
@[simp, grind =] lemma devPart_zero : devPart 0 = 0 := by ext i j; simp

/-- The symmetric part of the `2 × 2` identity matrix is `1`. -/
@[simp, grind =] lemma symPart_one : symPart 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [symPart_apply]

/-- The skew-symmetric part of the `2 × 2` identity matrix is `0`. -/
@[simp, grind =] lemma skewPart_one : skewPart 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [skewPart]

/-- The deviatoric part of the `2 × 2` identity matrix is `0`. -/
@[simp, grind =] lemma devPart_one : devPart 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [devPart, Matrix.trace_fin_two]

/-- Additivity of `symPart`. -/
lemma symPart_add (G₁ G₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    symPart (G₁ + G₂) = symPart G₁ + symPart G₂ := by ext i j; simp [symPart_apply]; ring

/-- Scalar homogeneity of `symPart`. -/
lemma symPart_smul (c : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    symPart (c • G) = c • symPart G := by ext i j; simp [symPart_apply]; ring

/-- Transpose symmetry `(symPart G)ᵀ = symPart G`. -/
@[simp, grind =] lemma transpose_symPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    (symPart G).transpose = symPart G := by ext i j; simp [symPart_apply, add_comm]

/-- The symmetric part `symPart G` is a symmetric matrix. -/
@[simp] lemma isSymm_symPart (G : Matrix (Fin 2) (Fin 2) ℂ) : (symPart G).IsSymm :=
  transpose_symPart G

/-- Skew-symmetry `(skewPart G)ᵀ = -skewPart G`. -/
@[simp, grind =] lemma transpose_skewPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    (skewPart G).transpose = -skewPart G := by ext i j; simp [skewPart_apply]; ring

/-- A symmetric matrix equals its own symmetric part. -/
lemma symPart_eq_self_of_isSymm {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.IsSymm) :
    symPart G = G := by ext i j; rw [symPart_apply, hG.apply i j]; ring

/-- A skew-symmetric matrix (`Gᵀ = -G`) has zero symmetric part. -/
lemma symPart_eq_zero_of_skew {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.transpose = -G) :
    symPart G = 0 := by rw [symPart, hG, add_neg_cancel, smul_zero]

/-- Idempotence `symPart (symPart G) = symPart G`. -/
@[simp, grind =] lemma symPart_symPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    symPart (symPart G) = symPart G := symPart_eq_self_of_isSymm (isSymm_symPart G)

/-- Mutual annihilation `symPart (skewPart G) = 0`. -/
@[simp, grind =] lemma symPart_skewPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    symPart (skewPart G) = 0 := symPart_eq_zero_of_skew (transpose_skewPart G)

/-- Mutual annihilation `skewPart (symPart G) = 0`. -/
@[simp, grind =] lemma skewPart_symPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    skewPart (symPart G) = 0 := by rw [skewPart, transpose_symPart, sub_self, smul_zero]

/-- Idempotence `skewPart (skewPart G) = skewPart G`. -/
@[simp, grind =] lemma skewPart_skewPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    skewPart (skewPart G) = skewPart G := by ext i j; simp [skewPart_apply]; ring

/-- Additive decomposition `G = symPart G + skewPart G` into symmetric and skew-symmetric parts. -/
@[simp, grind =] lemma symPart_add_skewPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    symPart G + skewPart G = G := by ext i j; simp [symPart_apply, skewPart_apply]; ring

/-- The trace of `symPart G` equals the trace of `G`. -/
@[simp, grind =] lemma trace_symPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    (symPart G).trace = G.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]; simp [symPart_apply]; ring

/-- The trace of `skewPart G` is zero. -/
@[simp, grind =] lemma trace_skewPart (G : Matrix (Fin 2) (Fin 2) ℂ) : (skewPart G).trace = 0 := by
  rw [Matrix.trace_fin_two]; simp [skewPart_apply]

/-- The two-dimensional deviatoric part `devPart G` has trace zero. -/
@[simp, grind =] lemma trace_devPart (G : Matrix (Fin 2) (Fin 2) ℂ) : (devPart G).trace = 0 := by
  rw [Matrix.trace_fin_two]; simp [devPart_apply, Matrix.trace_fin_two]; ring

/-- Idempotence `devPart (devPart G) = devPart G`. -/
@[simp, grind =] lemma devPart_devPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    devPart (devPart G) = devPart G := by
  rw [devPart_def (devPart G), trace_devPart, zero_smul, smul_zero, sub_zero]

/-- The deviatoric part of a symmetric matrix is symmetric. -/
lemma isSymm_devPart {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.IsSymm) : (devPart G).IsSymm := by
  rw [Matrix.IsSymm, devPart, Matrix.transpose_sub, hG.eq, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Entrywise complex conjugation commutes with `symPart`. -/
lemma symPart_map_star (G : Matrix (Fin 2) (Fin 2) ℂ) :
    symPart (G.map star) = (symPart G).map star := by
  ext i j
  simp only [symPart_apply, Matrix.map_apply, star_mul', star_inv₀, star_ofNat, star_add]

/-! ### Frobenius Hermitian Inner Product and Squared Norm -/

/-- Frobenius Hermitian inner product `∑ i j, star (A i j) * B i j` on `2 × 2` complex matrices
(conjugate-linear in the first argument and complex-linear in the second). -/
def frobeniusInner (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, star (A i j) * B i j

/-- Definitional unfolding of `frobeniusInner`. -/
lemma frobeniusInner_def (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner A B = ∑ i : Fin 2, ∑ j : Fin 2, star (A i j) * B i j := rfl

/-- Squared Frobenius norm `∑ i j, ‖A i j‖ ^ 2` of a `2 × 2` complex matrix `A`. -/
noncomputable def frobeniusNormSq (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
lemma frobeniusNormSq_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusNormSq A = ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2 := rfl

/-- Vanishing of `frobeniusInner 0 B`. -/
@[simp, grind =] lemma frobeniusInner_zero_left (B : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner 0 B = 0 := by simp [frobeniusInner]

/-- Vanishing of `frobeniusInner A 0`. -/
@[simp, grind =] lemma frobeniusInner_zero_right (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner A 0 = 0 := by simp [frobeniusInner]

/-- Additivity of `frobeniusInner` in the first argument. -/
lemma frobeniusInner_add_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner, Matrix.add_apply, star_add, add_mul, Finset.sum_add_distrib]

/-- Additivity of `frobeniusInner` in the second argument. -/
lemma frobeniusInner_add_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp only [frobeniusInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Conjugate-linearity of `frobeniusInner` in the first argument. -/
lemma frobeniusInner_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner (c • A) B = star c * frobeniusInner A B := by
  simp only [frobeniusInner, Matrix.smul_apply, smul_eq_mul, star_mul', mul_assoc, Finset.mul_sum]

/-- Complex-linearity of `frobeniusInner` in the second argument. -/
lemma frobeniusInner_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  simp only [frobeniusInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Hermitian symmetry `star (frobeniusInner A B) = frobeniusInner B A`. -/
@[simp, grind =] lemma star_frobeniusInner (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    star (frobeniusInner A B) = frobeniusInner B A := by
  simp only [frobeniusInner, star_sum, star_mul', star_star, mul_comm]

/-- Pairing with the identity on the left recovers the trace: `frobeniusInner 1 B = B.trace`. -/
@[simp, grind =] lemma frobeniusInner_one_left (B : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner 1 B = B.trace := by
  rw [frobeniusInner, Fin.sum_univ_two, Matrix.trace_fin_two]; simp [Fin.sum_univ_two]

/-- Pairing with the identity on the right recovers `star A.trace`. -/
@[simp, grind =] lemma frobeniusInner_one_right (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner A 1 = star A.trace := by rw [← star_frobeniusInner 1 A, frobeniusInner_one_left]

/-- Evaluating `frobeniusInner A A` recovers `(frobeniusNormSq A : ℂ)`. -/
@[simp, grind =] lemma frobeniusInner_self_eq_frobeniusNormSq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner A A = (frobeniusNormSq A : ℂ) := by
  simp only [frobeniusInner, frobeniusNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' (A i j)

/-- Squared Frobenius norm of `0` is `0`. -/
@[simp, grind =] lemma frobeniusNormSq_zero : frobeniusNormSq 0 = 0 := by simp [frobeniusNormSq]

/-- Squared Frobenius norm of the `2 × 2` identity matrix is `2`. -/
@[simp, grind =] lemma frobeniusNormSq_one : frobeniusNormSq 1 = 2 := by
  rw [frobeniusNormSq, Fin.sum_univ_two]; norm_num [Fin.sum_univ_two]

/-- The squared Frobenius norm is nonnegative. -/
lemma frobeniusNormSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Frobenius norm vanishes if and only if the matrix is zero. -/
@[simp, grind =] lemma frobeniusNormSq_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobeniusNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg
      fun _ _ ↦ sq_nonneg _)] at h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl; exact frobeniusNormSq_zero

/-- Positivity `0 < frobeniusNormSq A ↔ A ≠ 0` of the squared Frobenius norm. -/
lemma frobeniusNormSq_pos_iff {A : Matrix (Fin 2) (Fin 2) ℂ} : 0 < frobeniusNormSq A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h ↦ (frobeniusNormSq_eq_zero_iff A).not.mp h.2.symm,
    fun h ↦ ⟨frobeniusNormSq_nonneg A, Ne.symm ((frobeniusNormSq_eq_zero_iff A).not.mpr h)⟩⟩

/-- The `2 × 2` identity matrix is Frobenius-orthogonal to every deviatoric tensor `devPart G`. -/
@[grind =] lemma frobeniusInner_one_devPart (G : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner 1 (devPart G) = 0 := by rw [frobeniusInner_one_left, trace_devPart]

/-- Every symmetric matrix is Frobenius-orthogonal to any skew-symmetric part `skewPart F`. -/
lemma frobeniusInner_isSymm_skewPart {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.IsSymm)
    (F : Matrix (Fin 2) (Fin 2) ℂ) : frobeniusInner S (skewPart F) = 0 := by
  have h10 : S 1 0 = S 0 1 := hS.apply 0 1
  rw [frobeniusInner, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, skewPart_apply, h10]; ring

/-- Symmetric and skew-symmetric parts are Frobenius-orthogonal. -/
@[simp, grind =] lemma frobeniusInner_symPart_skewPart (E F : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner (symPart E) (skewPart F) = 0 :=
  frobeniusInner_isSymm_skewPart (isSymm_symPart E) F

/-- Pairing a symmetric matrix `S` with `F` depends only on `symPart F`. -/
lemma frobeniusInner_isSymm_right {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.IsSymm)
    (F : Matrix (Fin 2) (Fin 2) ℂ) : frobeniusInner S F = frobeniusInner S (symPart F) := by
  conv_lhs => rw [← symPart_add_skewPart F]
  rw [frobeniusInner_add_right, frobeniusInner_isSymm_skewPart hS, add_zero]

/-- Trace–deviatoric Pythagoras identity for `symPart E`:
`‖symPart E‖_F^2 = 2⁻¹ * ‖tr(symPart E)‖^2 + ‖devPart(symPart E)‖_F^2`. -/
theorem frobeniusNormSq_symPart_eq (E : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusNormSq (symPart E) =
      2⁻¹ * ‖(symPart E).trace‖ ^ 2 + frobeniusNormSq (devPart (symPart E)) := by
  set S := symPart E
  have h10 : S 1 0 = S 0 1 := (isSymm_symPart E).apply 0 1
  have hnorm2 : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  have hdiag : ‖S 0 0‖ ^ 2 + ‖S 1 1‖ ^ 2 =
      2⁻¹ * ‖S 0 0 + S 1 1‖ ^ 2 + ‖S 0 0 - (2 : ℂ)⁻¹ * (S 0 0 + S 1 1)‖ ^ 2 +
        ‖S 1 1 - (2 : ℂ)⁻¹ * (S 0 0 + S 1 1)‖ ^ 2 := by
    have hsub1 : S 0 0 - (2 : ℂ)⁻¹ * (S 0 0 + S 1 1) = (2 : ℂ)⁻¹ * (S 0 0 - S 1 1) := by ring
    have hsub2 : S 1 1 - (2 : ℂ)⁻¹ * (S 0 0 + S 1 1) = -((2 : ℂ)⁻¹ * (S 0 0 - S 1 1)) := by ring
    have hp : ‖S 0 0 + S 1 1‖ ^ 2 + ‖S 0 0 - S 1 1‖ ^ 2 =
        2 * (‖S 0 0‖ ^ 2 + ‖S 1 1‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [hsub1, hsub2, norm_neg, norm_mul, hnorm2]; linarith
  rw [frobeniusNormSq, frobeniusNormSq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, devPart_apply, Matrix.trace_fin_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero, h10]
  linarith

/-! ### Hooke Constitutive Operator, Strain Energy, Coercivity, and Compliance Inversion -/

/-- Planar isotropic Hooke constitutive operator `E ↦ (λ tr E) I_2 + 2 μ symPart E` as a
`ℂ`-linear map on `2 × 2` complex matrices. -/
noncomputable def hookeTensor (lam mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun E := ((lam : ℂ) * E.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * mu : ℂ) • symPart E
  map_add' E₁ E₂ := by rw [Matrix.trace_add, mul_add, add_smul, symPart_add, smul_add]; abel
  map_smul' c E := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.trace_smul, symPart_smul,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- Definitional unfolding of `hookeTensor`. -/
lemma hookeTensor_def (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    hookeTensor lam mu E =
      ((lam : ℂ) * E.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * mu : ℂ) • symPart E := rfl

/-- Entrywise evaluation of `hookeTensor lam mu E`. -/
@[simp, grind =] lemma hookeTensor_apply (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) : hookeTensor lam mu E i j =
      (lam : ℂ) * E.trace * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        (2 * mu : ℂ) * symPart E i j := by simp [hookeTensor_def]

/-- Planar two-dimensional bulk (area-compression) modulus `κ_2(λ, μ) = λ + μ`. -/
def bulkModulusPlanar (lam mu : ℝ) : ℝ := lam + mu

/-- Definitional unfolding of `bulkModulusPlanar`. -/
lemma bulkModulusPlanar_def (lam mu : ℝ) : bulkModulusPlanar lam mu = lam + mu := rfl

/-- Longitudinal `P`-wave modulus `M_p(λ, μ) = λ + 2 μ`. -/
def pWaveModulus (lam mu : ℝ) : ℝ := lam + 2 * mu

/-- Definitional unfolding of `pWaveModulus`. -/
lemma pWaveModulus_def (lam mu : ℝ) : pWaveModulus lam mu = lam + 2 * mu := rfl

/-- Transpose symmetry `(hookeTensor lam mu E)ᵀ = hookeTensor lam mu E`. -/
@[simp, grind =] lemma transpose_hookeTensor (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    (hookeTensor lam mu E).transpose = hookeTensor lam mu E := by
  rw [hookeTensor_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_smul, transpose_symPart]

/-- Every value of the Hooke constitutive tensor is a symmetric `2 × 2` matrix. -/
@[simp] lemma isSymm_hookeTensor (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    (hookeTensor lam mu E).IsSymm := transpose_hookeTensor lam mu E

/-- The Hooke constitutive tensor depends on `E` only through its symmetric part `symPart E`. -/
@[simp, grind =] lemma hookeTensor_symPart (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    hookeTensor lam mu (symPart E) = hookeTensor lam mu E := by
  rw [hookeTensor_def, hookeTensor_def, trace_symPart, symPart_symPart]

/-- The Hooke constitutive tensor annihilates skew-symmetric parts `skewPart E`. -/
@[simp, grind =] lemma hookeTensor_skewPart (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    hookeTensor lam mu (skewPart E) = 0 := by
  rw [hookeTensor_def, trace_skewPart, symPart_skewPart, mul_zero, zero_smul, smul_zero, add_zero]

/-- Trace of the Hooke stress tensor: `tr (hookeTensor lam mu E) = 2 (λ + μ) tr E`. -/
@[simp, grind =] lemma trace_hookeTensor (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    (hookeTensor lam mu E).trace = (2 * (lam + mu) : ℂ) * E.trace := by
  rw [hookeTensor_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_symPart,
    Matrix.trace_fin_two (1 : Matrix (Fin 2) (Fin 2) ℂ)]
  simp only [Matrix.one_apply_eq, smul_eq_mul]; ring

/-- Action of `hookeTensor lam mu` on the `2 × 2` identity matrix: `2 (λ + μ) • 1`. -/
@[simp, grind =] lemma hookeTensor_one (lam mu : ℝ) :
    hookeTensor lam mu 1 = (2 * (lam + mu) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hookeTensor_apply] <;> ring

/-- Entrywise complex conjugation commutes with `hookeTensor lam mu` for real `λ, μ`. -/
lemma hookeTensor_map_star (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    hookeTensor lam mu (E.map star) = (hookeTensor lam mu E).map star := by
  have htr : (E.map star).trace = star E.trace := by simp [Matrix.trace_fin_two]
  have hlam : star (lam : ℂ) = (lam : ℂ) := Complex.conj_ofReal lam
  have hmu : star (mu : ℂ) = (mu : ℂ) := Complex.conj_ofReal mu
  ext i j
  rw [Matrix.map_apply, hookeTensor_apply, hookeTensor_apply, htr, symPart_map_star,
    Matrix.map_apply]
  have hone : star ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    fin_cases i <;> fin_cases j <;> simp
  simp only [star_add, star_mul', star_ofNat, hlam, hmu, hone]

/-- Sesquilinear elastic strain-energy form
`frobeniusInner (symPart E) (hookeTensor lam mu (symPart F))` on `2 × 2` complex matrices. -/
noncomputable def strainEnergySesq (lam mu : ℝ) (E F : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  frobeniusInner (symPart E) (hookeTensor lam mu (symPart F))

/-- Definitional unfolding of `strainEnergySesq`. -/
lemma strainEnergySesq_def (lam mu : ℝ) (E F : Matrix (Fin 2) (Fin 2) ℂ) :
    strainEnergySesq lam mu E F = frobeniusInner (symPart E) (hookeTensor lam mu (symPart F)) := rfl

/-- Real-valued quadratic elastic strain-energy density `(strainEnergySesq lam mu E E).re`. -/
noncomputable def strainEnergyDensity (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (strainEnergySesq lam mu E E).re

/-- Definitional unfolding of `strainEnergyDensity`. -/
lemma strainEnergyDensity_def (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    strainEnergyDensity lam mu E = (strainEnergySesq lam mu E E).re := rfl

/-- Expanded trace-plus-Frobenius formula for `strainEnergySesq lam mu E F`. -/
lemma strainEnergySesq_eq (lam mu : ℝ) (E F : Matrix (Fin 2) (Fin 2) ℂ) :
    strainEnergySesq lam mu E F =
      (lam : ℂ) * star (symPart E).trace * (symPart F).trace +
        (2 * mu : ℂ) * frobeniusInner (symPart E) (symPart F) := by
  rw [strainEnergySesq_def, hookeTensor_def, symPart_symPart, frobeniusInner_add_right,
    frobeniusInner_smul_right, frobeniusInner_smul_right, frobeniusInner_one_right]
  ring

/-- Hermitian symmetry of `strainEnergySesq`: `star (strainEnergySesq lam mu F E) =
strainEnergySesq lam mu E F`. -/
@[simp, grind =] theorem star_strainEnergySesq (lam mu : ℝ) (E F : Matrix (Fin 2) (Fin 2) ℂ) :
    star (strainEnergySesq lam mu F E) = strainEnergySesq lam mu E F := by
  have hlam : star (lam : ℂ) = (lam : ℂ) := Complex.conj_ofReal lam
  have hmu : star (mu : ℂ) = (mu : ℂ) := Complex.conj_ofReal mu
  rw [strainEnergySesq_eq, strainEnergySesq_eq]
  simp only [star_add, star_mul', star_star, star_ofNat, star_frobeniusInner, hlam, hmu]; ring

/-- Contracting `hookeTensor lam mu E` against `F` in the Frobenius inner product equals the
sesquilinear strain-energy form `strainEnergySesq lam mu E F`. -/
theorem frobeniusInner_hookeTensor_right (lam mu : ℝ) (E F : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner (hookeTensor lam mu E) F = strainEnergySesq lam mu E F := by
  have hlam : star (lam : ℂ) = (lam : ℂ) := Complex.conj_ofReal lam
  have hmu : star (mu : ℂ) = (mu : ℂ) := Complex.conj_ofReal mu
  rw [frobeniusInner_isSymm_right (isSymm_hookeTensor lam mu E) F, hookeTensor_def,
    frobeniusInner_add_left, frobeniusInner_smul_left, frobeniusInner_smul_left,
    frobeniusInner_one_left, strainEnergySesq_eq, trace_symPart E, trace_symPart F]
  simp only [star_mul', star_ofNat, hlam, hmu]

/-- Contracting `E` against `hookeTensor lam mu F` in the Frobenius inner product equals
`strainEnergySesq lam mu E F`. -/
theorem frobeniusInner_hookeTensor_left (lam mu : ℝ) (E F : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusInner E (hookeTensor lam mu F) = strainEnergySesq lam mu E F := by
  rw [← star_frobeniusInner (hookeTensor lam mu F) E, frobeniusInner_hookeTensor_right,
    star_strainEnergySesq]

/-- Diagonal evaluation of `strainEnergySesq lam mu E E` as a real scalar in `ℂ`. -/
lemma strainEnergySesq_self_eq (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    strainEnergySesq lam mu E E =
      ((lam * ‖(symPart E).trace‖ ^ 2 + 2 * mu * frobeniusNormSq (symPart E) : ℝ) : ℂ) := by
  have htr : star (symPart E).trace * (symPart E).trace = (‖(symPart E).trace‖ ^ 2 : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' (symPart E).trace
  rw [strainEnergySesq_eq, mul_assoc, htr, frobeniusInner_self_eq_frobeniusNormSq]
  push_cast; ring

/-- Quadratic strain-energy formula
`W_{λ,μ}(E) = λ ‖tr(symPart E)‖^2 + 2 μ ‖symPart E‖_F^2`. -/
theorem strainEnergyDensity_eq (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    strainEnergyDensity lam mu E =
      lam * ‖(symPart E).trace‖ ^ 2 + 2 * mu * frobeniusNormSq (symPart E) := by
  rw [strainEnergyDensity_def, strainEnergySesq_self_eq, Complex.ofReal_re]

/-- Orthogonal bulk–deviatoric diagonalization of the planar strain-energy density:
`W_{λ,μ}(E) = (λ + μ) ‖tr(symPart E)‖^2 + 2 μ ‖devPart(symPart E)‖_F^2`. -/
theorem strainEnergyDensity_eq_bulk_add_dev (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    strainEnergyDensity lam mu E =
      (lam + mu) * ‖(symPart E).trace‖ ^ 2 + 2 * mu * frobeniusNormSq (devPart (symPart E)) := by
  rw [strainEnergyDensity_eq, frobeniusNormSq_symPart_eq]; ring

/-- The strain-energy density depends on `E` only through `symPart E`. -/
@[simp, grind =] lemma strainEnergyDensity_symPart (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    strainEnergyDensity lam mu (symPart E) = strainEnergyDensity lam mu E := by
  rw [strainEnergyDensity_eq, strainEnergyDensity_eq, symPart_symPart]

/-- The strain-energy density vanishes on skew-symmetric matrices (`Eᵀ = -E`). -/
theorem strainEnergyDensity_eq_zero_of_skew (lam mu : ℝ) {E : Matrix (Fin 2) (Fin 2) ℂ}
    (hE : E.transpose = -E) : strainEnergyDensity lam mu E = 0 := by
  rw [strainEnergyDensity_eq, symPart_eq_zero_of_skew hE, Matrix.trace_zero, norm_zero,
    frobeniusNormSq_zero]
  ring

/-- Planar strain-energy coercivity regime: `0 < μ` and `0 < λ + μ`. -/
def IsPlanarEnergyCoercive (lam mu : ℝ) : Prop := 0 < mu ∧ 0 < lam + mu

/-- Characterization of `IsPlanarEnergyCoercive lam mu` as `0 < μ ∧ 0 < λ + μ`. -/
@[simp, grind =] lemma isPlanarEnergyCoercive_iff (lam mu : ℝ) :
    IsPlanarEnergyCoercive lam mu ↔ 0 < mu ∧ 0 < lam + mu := Iff.rfl

/-- Planar Legendre–Hadamard strong ellipticity regime: `0 < μ` and `0 < λ + 2 μ`. -/
def IsPlanarStronglyElliptic (lam mu : ℝ) : Prop := 0 < mu ∧ 0 < lam + 2 * mu

/-- Characterization of `IsPlanarStronglyElliptic lam mu` as `0 < μ ∧ 0 < λ + 2 μ`. -/
@[simp, grind =] lemma isPlanarStronglyElliptic_iff (lam mu : ℝ) :
    IsPlanarStronglyElliptic lam mu ↔ 0 < mu ∧ 0 < lam + 2 * mu := Iff.rfl

/-- Planar strain-energy coercivity (`0 < μ` and `0 < λ + μ`) strictly implies planar strong
ellipticity (`0 < μ` and `0 < λ + 2 μ`). -/
theorem IsPlanarEnergyCoercive.isPlanarStronglyElliptic {lam mu : ℝ}
    (h : IsPlanarEnergyCoercive lam mu) : IsPlanarStronglyElliptic lam mu :=
  ⟨h.1, by linarith [h.1, h.2]⟩

/-- Non-vacuity witness for `IsPlanarEnergyCoercive` at `(λ, μ) = (1, 1)`. -/
theorem isPlanarEnergyCoercive_one_one : IsPlanarEnergyCoercive 1 1 := by
  norm_num [IsPlanarEnergyCoercive]

/-- Non-vacuity and separation witness: `(λ, μ) = (-3 / 2, 1)` is planar strongly elliptic. -/
theorem isPlanarStronglyElliptic_neg_three_halves_one : IsPlanarStronglyElliptic (-3 / 2) 1 := by
  norm_num [IsPlanarStronglyElliptic]

/-- Strict separation witness: `(λ, μ) = (-3 / 2, 1)` is not planar energy-coercive. -/
theorem not_isPlanarEnergyCoercive_neg_three_halves_one :
    ¬ IsPlanarEnergyCoercive (-3 / 2) 1 := by norm_num [IsPlanarEnergyCoercive]

/-- Non-vacuity negative witness: `(λ, μ) = (-3, 1)` is not planar strongly elliptic. -/
theorem not_isPlanarStronglyElliptic_neg_three_one : ¬ IsPlanarStronglyElliptic (-3) 1 := by
  norm_num [IsPlanarStronglyElliptic]

private def pureShearMatrix : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma isSymm_pureShearMatrix : pureShearMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pureShearMatrix]

private lemma symPart_pureShearMatrix : symPart pureShearMatrix = pureShearMatrix :=
  symPart_eq_self_of_isSymm isSymm_pureShearMatrix

private lemma pureShearMatrix_ne_zero : pureShearMatrix ≠ 0 := by
  intro h; have h01 : pureShearMatrix 0 1 = 0 := by rw [h]; rfl
  norm_num [pureShearMatrix] at h01

private lemma trace_pureShearMatrix : pureShearMatrix.trace = 0 := by
  simp [pureShearMatrix, Matrix.trace_fin_two]

private lemma frobeniusNormSq_pureShearMatrix : frobeniusNormSq pureShearMatrix = 2 := by
  rw [frobeniusNormSq, Fin.sum_univ_two]; norm_num [Fin.sum_univ_two, pureShearMatrix]

/-- Lower Frobenius coercivity bound: for every `λ, μ ∈ ℝ` and `E ∈ M_2(ℂ)`,
`min (2 (λ + μ)) (2 μ) * ‖symPart E‖_F^2 ≤ W_{λ,μ}(E)`. -/
theorem min_mul_frobeniusNormSq_le_strainEnergyDensity (lam mu : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℂ) :
    min (2 * (lam + mu)) (2 * mu) * frobeniusNormSq (symPart E) ≤
      strainEnergyDensity lam mu E := by
  have h1 : min (2 * (lam + mu)) (2 * mu) ≤ 2 * (lam + mu) := min_le_left _ _
  have h2 : min (2 * (lam + mu)) (2 * mu) ≤ 2 * mu := min_le_right _ _
  have ht : 0 ≤ 2⁻¹ * ‖(symPart E).trace‖ ^ 2 := by positivity
  have hd : 0 ≤ frobeniusNormSq (devPart (symPart E)) := frobeniusNormSq_nonneg _
  rw [frobeniusNormSq_symPart_eq, strainEnergyDensity_eq_bulk_add_dev]; nlinarith

/-- Upper Frobenius bound: for every `λ, μ ∈ ℝ` and `E ∈ M_2(ℂ)`,
`W_{λ,μ}(E) ≤ max (2 (λ + μ)) (2 μ) * ‖symPart E‖_F^2`. -/
theorem strainEnergyDensity_le_max_mul_frobeniusNormSq (lam mu : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℂ) :
    strainEnergyDensity lam mu E ≤
      max (2 * (lam + mu)) (2 * mu) * frobeniusNormSq (symPart E) := by
  have h1 : 2 * (lam + mu) ≤ max (2 * (lam + mu)) (2 * mu) := le_max_left _ _
  have h2 : 2 * mu ≤ max (2 * (lam + mu)) (2 * mu) := le_max_right _ _
  have ht : 0 ≤ 2⁻¹ * ‖(symPart E).trace‖ ^ 2 := by positivity
  have hd : 0 ≤ frobeniusNormSq (devPart (symPart E)) := frobeniusNormSq_nonneg _
  rw [frobeniusNormSq_symPart_eq, strainEnergyDensity_eq_bulk_add_dev]; nlinarith

/-- Sharp **iff** characterization of planar strain-energy positive definiteness:
`W_{λ,μ}(E) > 0` for all `E ∈ M_2(ℂ)` with `symPart E ≠ 0` if and only if
`IsPlanarEnergyCoercive lam mu` (`0 < μ` and `0 < λ + μ`). -/
theorem strainEnergyDensity_pos_forall_iff (lam mu : ℝ) :
    (∀ E : Matrix (Fin 2) (Fin 2) ℂ, symPart E ≠ 0 → 0 < strainEnergyDensity lam mu E) ↔
      IsPlanarEnergyCoercive lam mu := by
  constructor
  · intro hpos
    have hI_ne : symPart (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
      rw [symPart_one]; intro h0
      have h00 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by rw [h0]; rfl
      norm_num at h00
    have hI := hpos 1 hI_ne
    rw [strainEnergyDensity_eq_bulk_add_dev, symPart_one, devPart_one, frobeniusNormSq_zero,
      Matrix.trace_fin_two] at hI
    norm_num at hI
    have hS := hpos pureShearMatrix (by rw [symPart_pureShearMatrix]; exact pureShearMatrix_ne_zero)
    rw [strainEnergyDensity_eq, symPart_pureShearMatrix, trace_pureShearMatrix,
      frobeniusNormSq_pureShearMatrix] at hS
    norm_num at hS
    exact ⟨by linarith, by linarith⟩
  · intro hcoerc E hE
    have hmin : 0 < min (2 * (lam + mu)) (2 * mu) :=
      lt_min (by linarith [hcoerc.2]) (by linarith [hcoerc.1])
    exact lt_of_lt_of_le (mul_pos hmin (frobeniusNormSq_pos_iff.mpr hE))
      (min_mul_frobeniusNormSq_le_strainEnergyDensity lam mu E)

/-- Planar isotropic compliance tensor
`Σ ↦ (2 μ)⁻¹ Σ - (λ / (4 μ (λ + μ))) (tr Σ) I_2` on `2 × 2` complex matrices. -/
noncomputable def complianceTensor (lam mu : ℝ) (Sigma : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := ((2 * mu : ℂ)⁻¹) • Sigma -
    ((lam / (4 * mu * (lam + mu)) : ℝ) : ℂ) • Sigma.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional unfolding of `complianceTensor`. -/
lemma complianceTensor_def (lam mu : ℝ) (Sigma : Matrix (Fin 2) (Fin 2) ℂ) :
    complianceTensor lam mu Sigma =
      ((2 * mu : ℂ)⁻¹) • Sigma -
        ((lam / (4 * mu * (lam + mu)) : ℝ) : ℂ) • Sigma.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

/-- Entrywise evaluation of `complianceTensor lam mu Sigma`. -/
@[simp, grind =] lemma complianceTensor_apply (lam mu : ℝ) (Sigma : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) : complianceTensor lam mu Sigma i j =
      (2 * mu : ℂ)⁻¹ * Sigma i j -
        ((lam / (4 * mu * (lam + mu)) : ℝ) : ℂ) * Sigma.trace *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by simp [complianceTensor_def, mul_assoc]

/-- The compliance tensor preserves symmetry of `2 × 2` matrices. -/
lemma isSymm_complianceTensor (lam mu : ℝ) {Sigma : Matrix (Fin 2) (Fin 2) ℂ}
    (hSigma : Sigma.IsSymm) : (complianceTensor lam mu Sigma).IsSymm := by
  rw [Matrix.IsSymm, complianceTensor_def, Matrix.transpose_sub, Matrix.transpose_smul, hSigma.eq,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one]

/-- Right compliance inversion on symmetric matrices: `hookeTensor (complianceTensor Σ) = Σ`
when `μ ≠ 0` and `λ + μ ≠ 0`. -/
theorem hookeTensor_complianceTensor {lam mu : ℝ} {Sigma : Matrix (Fin 2) (Fin 2) ℂ}
    (hSigma : Sigma.IsSymm) (hmu : mu ≠ 0) (hbulk : lam + mu ≠ 0) :
    hookeTensor lam mu (complianceTensor lam mu Sigma) = Sigma := by
  have hsym : symPart (complianceTensor lam mu Sigma) = complianceTensor lam mu Sigma :=
    symPart_eq_self_of_isSymm (isSymm_complianceTensor lam mu hSigma)
  have hmuC : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu
  have hbulkC : (lam : ℂ) + (mu : ℂ) ≠ 0 := by
    simpa [Complex.ofReal_add] using Complex.ofReal_ne_zero.mpr hbulk
  have htr : (complianceTensor lam mu Sigma).trace =
      (2 * ((lam : ℂ) + (mu : ℂ)))⁻¹ * Sigma.trace := by
    rw [Matrix.trace_fin_two]
    simp only [complianceTensor_apply, Matrix.one_apply_eq, mul_one]
    rw [Matrix.trace_fin_two]; push_cast; field_simp [hmuC, hbulkC]; ring
  ext i j
  rw [hookeTensor_apply, hsym, htr, complianceTensor_apply]
  push_cast; field_simp [hmuC, hbulkC]; ring

/-- Left compliance inversion on symmetric matrices: `complianceTensor (hookeTensor S) = S`
when `μ ≠ 0` and `λ + μ ≠ 0`. -/
theorem complianceTensor_hookeTensor {lam mu : ℝ} {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.IsSymm) (hmu : mu ≠ 0) (hbulk : lam + mu ≠ 0) :
    complianceTensor lam mu (hookeTensor lam mu S) = S := by
  have hsym : symPart S = S := symPart_eq_self_of_isSymm hS
  have hmuC : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu
  have hbulkC : (lam : ℂ) + (mu : ℂ) ≠ 0 := by
    simpa [Complex.ofReal_add] using Complex.ofReal_ne_zero.mpr hbulk
  ext i j
  rw [complianceTensor_apply, trace_hookeTensor, hookeTensor_apply, hsym]
  push_cast; field_simp [hmuC, hbulkC]; ring

/-- Action of `hookeTensor lam mu` restricted to `{S : Matrix (Fin 2) (Fin 2) ℂ // S.IsSymm}`. -/
noncomputable def hookeTensorSymmRestrict (lam mu : ℝ)
    (S : {S : Matrix (Fin 2) (Fin 2) ℂ // S.IsSymm}) :
    {S : Matrix (Fin 2) (Fin 2) ℂ // S.IsSymm} :=
  ⟨hookeTensor lam mu S.val, isSymm_hookeTensor lam mu S.val⟩

/-- Underlying matrix of `hookeTensorSymmRestrict lam mu S`. -/
@[simp, grind =] lemma coe_hookeTensorSymmRestrict (lam mu : ℝ)
    (S : {S : Matrix (Fin 2) (Fin 2) ℂ // S.IsSymm}) :
    (hookeTensorSymmRestrict lam mu S : Matrix (Fin 2) (Fin 2) ℂ) = hookeTensor lam mu S.val := rfl

/-- Sharp **iff** characterization of bijectivity of `hookeTensor` restricted to symmetric `2 × 2`
complex matrices: `hookeTensorSymmRestrict lam mu` is bijective if and only if
`μ ≠ 0 ∧ λ + μ ≠ 0`. -/
theorem bijective_hookeTensor_restrict_isSymm_iff (lam mu : ℝ) :
    Function.Bijective (hookeTensorSymmRestrict lam mu) ↔ mu ≠ 0 ∧ lam + mu ≠ 0 := by
  constructor
  · rintro ⟨hinj, _⟩
    have hzero : hookeTensorSymmRestrict lam mu ⟨0, Matrix.isSymm_zero⟩ =
        ⟨0, Matrix.isSymm_zero⟩ := by ext i j; simp [hookeTensorSymmRestrict]
    refine ⟨fun hmu ↦ ?_, fun hbulk ↦ ?_⟩
    · have hS : hookeTensorSymmRestrict lam mu ⟨pureShearMatrix, isSymm_pureShearMatrix⟩ =
          ⟨0, Matrix.isSymm_zero⟩ := by
        apply Subtype.ext; ext i j
        rw [coe_hookeTensorSymmRestrict, hookeTensor_apply, trace_pureShearMatrix,
          symPart_pureShearMatrix, hmu]
        simp
      exact pureShearMatrix_ne_zero (congr_arg Subtype.val (hinj (hS.trans hzero.symm)))
    · have hI : hookeTensorSymmRestrict lam mu ⟨1, Matrix.isSymm_one⟩ =
          ⟨0, Matrix.isSymm_zero⟩ := by
        apply Subtype.ext
        rw [coe_hookeTensorSymmRestrict, hookeTensor_one]
        have hc : (2 * (lam + mu) : ℂ) = 0 := by
          simpa using (show ((2 * (lam + mu) : ℝ) : ℂ) = 0 by rw [hbulk]; norm_num)
        rw [hc, zero_smul]
      have hv : (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
        congr_arg Subtype.val (hinj (hI.trans hzero.symm))
      have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
        simpa using congr_fun (congr_fun hv 0) 0
      norm_num at h10
  · rintro ⟨hmu, hbulk⟩
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun Sigma ↦ ⟨complianceTensor lam mu Sigma.val,
        isSymm_complianceTensor lam mu Sigma.property⟩,
        fun S ↦ Subtype.ext (complianceTensor_hookeTensor S.property hmu hbulk),
        fun Sigma ↦ Subtype.ext (hookeTensor_complianceTensor Sigma.property hmu hbulk)⟩

end ConstitutiveAlgebra

end Elasticity
