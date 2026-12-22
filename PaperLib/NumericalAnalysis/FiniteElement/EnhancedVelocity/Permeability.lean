module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Uniformly Elliptic Permeability Tensors and L² Inverse Permeability Operators

This module formalizes symmetric, uniformly positive definite measurable permeability tensors
$\mathbf{K} : \Omega \to \mathbb{R}^{(n+1)\times(n+1)}$ on an open domain
$\Omega \subset \mathbb{R}^{n+1}$ with uniform spectral bounds
$0 < k_{\min} \le k_{\max}$, together with their pointwise inverse matrix properties and the
induced bounded, symmetric, coercive linear operator $\mathbf{K}^{-1}$ on
$L^2(\Omega; \mathbb{R}^{n+1})$.

## Main declarations

* `PaperLib.FiniteElement.posDef_of_isSymm_lower_bound`,
  `PaperLib.FiniteElement.inv_quadForm_bounds_of_isSymm`,
  `PaperLib.FiniteElement.norm_inv_mulVec_le_of_isSymm`,
  `PaperLib.FiniteElement.coercive_inv_mulVec_of_isSymm`:
  pointwise spectral and norm bounds for the inverse of a symmetric uniformly positive definite
  real matrix.
* `PaperLib.FiniteElement.PermeabilityTensor`: symmetric, uniformly positive definite
  measurable permeability tensor on an open domain $\Omega \subset \mathbb{R}^{n+1}$.
* `PaperLib.FiniteElement.PermeabilityTensor.invMatrix_isSymm`,
  `PaperLib.FiniteElement.PermeabilityTensor.invMatrix_bounds`,
  `PaperLib.FiniteElement.PermeabilityTensor.aestronglyMeasurable_inv`:
  pointwise symmetry, two-sided quadratic-form bounds, and entrywise measurability of
  $\mathbf{K}^{-1}$.
* `PaperLib.FiniteElement.PermeabilityTensor.invApply`,
  `PaperLib.FiniteElement.PermeabilityTensor.norm_invApply_le`,
  `PaperLib.FiniteElement.PermeabilityTensor.invApply_mulVec_eq`:
  pointwise application $\mathbf{v} \mapsto \mathbf{K}(x)^{-1}\mathbf{v}$ on
  $\mathbb{R}^{n+1}$ and its norm and inversion identities.
* `PaperLib.FiniteElement.PermeabilityTensor.kInvOp`,
  `PaperLib.FiniteElement.PermeabilityTensor.kInvOp_coeFn_ae`,
  `PaperLib.FiniteElement.PermeabilityTensor.kInvOp_inner_eq`,
  `PaperLib.FiniteElement.PermeabilityTensor.kInvOp_symm`,
  `PaperLib.FiniteElement.PermeabilityTensor.coercive_kInvOp`,
  `PaperLib.FiniteElement.PermeabilityTensor.norm_kInvOp_le`:
  continuous linear inverse permeability operator on $L^2(\Omega; \mathbb{R}^{n+1})$, its
  symmetry, coercivity, and operator norm bound.
* `PaperLib.FiniteElement.PermeabilityTensor.identity`,
  `PaperLib.FiniteElement.PermeabilityTensor.kInvOp_identity`:
  canonical identity permeability tensor.
* `PaperLib.FiniteElement.anisotropicPiecewisePermeability`,
  `PaperLib.FiniteElement.anisotropicPiecewisePermeability_kInvOp_ne_id`,
  `PaperLib.FiniteElement.singularSymmMatrix_not_uniformly_posDef`:
  anisotropic discontinuous witness on $(0, 1)^2$ and singular negative witness.

## References

* Yerlan Amanbek, Mary F. Wheeler, *A priori error analysis for transient problems using
  Enhanced Velocity approach in the discrete-time setting*, arXiv:1812.04809 (2018) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

namespace PaperLib.FiniteElement

/-! ### Pointwise Spectral Properties of Uniformly Positive Definite Real Matrices -/

section PointwiseMatrix

variable {d : ℕ}

private lemma dotProduct_self_eq_norm_sq (ξ : EuclideanSpace ℝ (Fin d)) :
    dotProduct ξ.ofLp ξ.ofLp = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

private lemma inner_toLp_eq_dotProduct (v : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 v, ξ⟫_ℝ = dotProduct ξ.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp

private lemma dotProduct_self_pos_of_ne_zero {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    0 < dotProduct ξ ξ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (ξ j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- A real symmetric matrix satisfying a uniform positive lower quadratic-form bound is positive
definite. -/
theorem posDef_of_isSymm_lower_bound {A : Matrix (Fin d) (Fin d) ℝ} {kMin : ℝ}
    (hkMin : 0 < kMin) (hSymm : A.IsSymm)
    (hLow : ∀ ξ : Fin d → ℝ, kMin * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ)) :
    A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hSymm, ?_⟩
  intro ξ hξ
  have hpos : 0 < kMin * dotProduct ξ ξ := mul_pos hkMin (dotProduct_self_pos_of_ne_zero hξ)
  simpa using lt_of_lt_of_le hpos (hLow ξ)

private lemma eigenvalues_lower_bound {A : Matrix (Fin d) (Fin d) ℝ} {kMin : ℝ}
    (hSymm : A.IsSymm)
    (hLow : ∀ ξ : Fin d → ℝ, kMin * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ))
    (i : Fin d) :
    kMin ≤ (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues i := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
  set v : Fin d → ℝ := (hH.eigenvectorBasis i).ofLp
  have hv_norm : dotProduct v v = 1 := by
    rw [dotProduct_self_eq_norm_sq (hH.eigenvectorBasis i),
      hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hv_quad : dotProduct v (A.mulVec v) = hH.eigenvalues i := by
    simpa [v] using (hH.eigenvalues_eq i).symm
  have h1 := hLow v
  rwa [hv_norm, mul_one, hv_quad] at h1

private lemma eigenvalues_upper_bound {A : Matrix (Fin d) (Fin d) ℝ} {kMax : ℝ}
    (hSymm : A.IsSymm)
    (hHigh : ∀ ξ : Fin d → ℝ, dotProduct ξ (A.mulVec ξ) ≤ kMax * dotProduct ξ ξ)
    (i : Fin d) :
    (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues i ≤ kMax := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
  set v : Fin d → ℝ := (hH.eigenvectorBasis i).ofLp
  have hv_norm : dotProduct v v = 1 := by
    rw [dotProduct_self_eq_norm_sq (hH.eigenvectorBasis i),
      hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hv_quad : dotProduct v (A.mulVec v) = hH.eigenvalues i := by
    simpa [v] using (hH.eigenvalues_eq i).symm
  have h2 := hHigh v
  rwa [hv_norm, mul_one, hv_quad] at h2

private lemma spectral_inv_eq {A : Matrix (Fin d) (Fin d) ℝ} {kMin : ℝ}
    (hkMin : 0 < kMin) (hSymm : A.IsSymm)
    (hLow : ∀ ξ : Fin d → ℝ, kMin * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ)) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
    let U := hH.eigenvectorUnitary
    A⁻¹ = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) *
      star (U : Matrix (Fin d) (Fin d) ℝ) := by
  intro hH U
  have hPos : A.PosDef := posDef_of_isSymm_lower_bound hkMin hSymm hLow
  have hEigPos : ∀ i, 0 < hH.eigenvalues i := fun i ↦ hPos.eigenvalues_pos i
  set B : Matrix (Fin d) (Fin d) ℝ :=
    (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) *
      star (U : Matrix (Fin d) (Fin d) ℝ)
  have hA : A = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal hH.eigenvalues *
      star (U : Matrix (Fin d) (Fin d) ℝ) := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hBA : B * A = 1 := by
    calc
      B * A = B * ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal hH.eigenvalues *
          star (U : Matrix (Fin d) (Fin d) ℝ)) := congrArg (B * ·) hA
      _ = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) *
          (star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)) *
          Matrix.diagonal hH.eigenvalues * star (U : Matrix (Fin d) (Fin d) ℝ) := by
        simp only [B, Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℝ) * (Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) *
          Matrix.diagonal hH.eigenvalues) * star (U : Matrix (Fin d) (Fin d) ℝ) := by
        rw [Unitary.coe_star_mul_self U, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℝ) * 1 * star (U : Matrix (Fin d) (Fin d) ℝ) := by
        rw [Matrix.diagonal_mul_diagonal]
        have hDiag : Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹ * hH.eigenvalues i) = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1
          ext i
          exact inv_mul_cancel₀ (hEigPos i).ne'
        rw [hDiag]
      _ = 1 := by
        rw [Matrix.mul_one]
        exact Unitary.coe_mul_star_self U
  exact Matrix.inv_eq_left_inv hBA

private lemma dotProduct_unitary_mulVec (U : Matrix.unitaryGroup (Fin d) ℝ) (ξ : Fin d → ℝ) :
    dotProduct ((U : Matrix (Fin d) (Fin d) ℝ).mulVec ξ)
      ((U : Matrix (Fin d) (Fin d) ℝ).mulVec ξ) = dotProduct ξ ξ := by
  have hT : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ = star (U : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hT, Unitary.coe_star_mul_self U,
    Matrix.vecMul_one]

private lemma dotProduct_star_unitary_mulVec (U : Matrix.unitaryGroup (Fin d) ℝ) (ξ : Fin d → ℝ) :
    dotProduct ((star (U : Matrix (Fin d) (Fin d) ℝ)).mulVec ξ)
      ((star (U : Matrix (Fin d) (Fin d) ℝ)).mulVec ξ) = dotProduct ξ ξ := by
  simpa using dotProduct_unitary_mulVec (star U) ξ

/-- For a real symmetric matrix with uniform quadratic-form bounds `0 < kMin ≤ A ≤ kMax`,
the inverse matrix satisfies the reversed bounds `kMax⁻¹ ≤ A⁻¹ ≤ kMin⁻¹`. -/
theorem inv_quadForm_bounds_of_isSymm {A : Matrix (Fin d) (Fin d) ℝ} {kMin kMax : ℝ}
    (hkMin : 0 < kMin) (hSymm : A.IsSymm)
    (hLow : ∀ ξ : Fin d → ℝ, kMin * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ))
    (hHigh : ∀ ξ : Fin d → ℝ, dotProduct ξ (A.mulVec ξ) ≤ kMax * dotProduct ξ ξ)
    (ξ : Fin d → ℝ) :
    kMax⁻¹ * dotProduct ξ ξ ≤ dotProduct ξ (A⁻¹.mulVec ξ) ∧
      dotProduct ξ (A⁻¹.mulVec ξ) ≤ kMin⁻¹ * dotProduct ξ ξ := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
  set U := hH.eigenvectorUnitary
  set η : Fin d → ℝ := (star (U : Matrix (Fin d) (Fin d) ℝ)).mulVec ξ
  have hInv : A⁻¹ = (U : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) *
      star (U : Matrix (Fin d) (Fin d) ℝ) :=
    spectral_inv_eq hkMin hSymm hLow
  have hT : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ = star (U : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQuad : dotProduct ξ (A⁻¹.mulVec ξ) = ∑ i, (hH.eigenvalues i)⁻¹ * (η i * η i) := by
    rw [hInv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change dotProduct ξ ((U : Matrix (Fin d) (Fin d) ℝ).mulVec
      ((Matrix.diagonal fun i ↦ (hH.eigenvalues i)⁻¹).mulVec η)) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT]
    simp only [η, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hNorm : dotProduct ξ ξ = ∑ i, η i * η i := by
    rw [← dotProduct_star_unitary_mulVec U ξ]
    rfl
  rw [hQuad, hNorm, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · have hLowI : kMin ≤ hH.eigenvalues i := eigenvalues_lower_bound hSymm hLow i
    have hHighI : hH.eigenvalues i ≤ kMax := eigenvalues_upper_bound hSymm hHigh i
    have hPos : 0 < hH.eigenvalues i := lt_of_lt_of_le hkMin hLowI
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hPos hHighI) (mul_self_nonneg (η i))
  · have hLowI : kMin ≤ hH.eigenvalues i := eigenvalues_lower_bound hSymm hLow i
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hkMin hLowI) (mul_self_nonneg (η i))

/-- Euclidean operator norm bound `‖A⁻¹ ξ‖ ≤ kMin⁻¹ * ‖ξ‖` for a real symmetric matrix with
uniform lower bound `kMin > 0`. -/
theorem norm_inv_mulVec_le_of_isSymm {A : Matrix (Fin d) (Fin d) ℝ} {kMin : ℝ}
    (hkMin : 0 < kMin) (hSymm : A.IsSymm)
    (hLow : ∀ ξ : Fin d → ℝ, kMin * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (A⁻¹.mulVec ξ.ofLp)‖ ≤ kMin⁻¹ * ‖ξ‖ := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
  set U := hH.eigenvectorUnitary
  set η : Fin d → ℝ := (star (U : Matrix (Fin d) (Fin d) ℝ)).mulVec ξ.ofLp
  have hInv : A⁻¹ = (U : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) *
      star (U : Matrix (Fin d) (Fin d) ℝ) :=
    spectral_inv_eq hkMin hSymm hLow
  have hSq : ‖WithLp.toLp 2 (A⁻¹.mulVec ξ.ofLp)‖ ^ 2 ≤ (kMin⁻¹ * ‖ξ‖) ^ 2 := by
    rw [← dotProduct_self_eq_norm_sq, WithLp.ofLp_toLp, mul_pow, ← dotProduct_self_eq_norm_sq]
    rw [hInv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change dotProduct ((U : Matrix (Fin d) (Fin d) ℝ).mulVec
        ((Matrix.diagonal fun i ↦ (hH.eigenvalues i)⁻¹).mulVec η))
      ((U : Matrix (Fin d) (Fin d) ℝ).mulVec
        ((Matrix.diagonal fun i ↦ (hH.eigenvalues i)⁻¹).mulVec η)) ≤ _
    rw [dotProduct_unitary_mulVec, ← dotProduct_star_unitary_mulVec U ξ.ofLp]
    simp only [η, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hLowI : kMin ≤ hH.eigenvalues i := eigenvalues_lower_bound hSymm hLow i
    have hPos : 0 < hH.eigenvalues i := lt_of_lt_of_le hkMin hLowI
    have hInvLe : (hH.eigenvalues i)⁻¹ ≤ kMin⁻¹ := inv_anti₀ hkMin hLowI
    have hSqLe : ((hH.eigenvalues i)⁻¹) ^ 2 ≤ (kMin⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hPos.le) hInvLe 2
    have hTerm : ((hH.eigenvalues i)⁻¹ * η i) * ((hH.eigenvalues i)⁻¹ * η i) =
        ((hH.eigenvalues i)⁻¹) ^ 2 * (η i * η i) := by ring
    rw [hTerm]
    exact mul_le_mul_of_nonneg_right hSqLe (mul_self_nonneg (η i))
  exact le_of_sq_le_sq hSq (mul_nonneg (inv_nonneg.mpr hkMin.le) (norm_nonneg ξ))

/-- Pointwise Euclidean coercivity bound `kMax⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪A⁻¹ ξ, ξ⟫_ℝ` for a real symmetric
matrix with uniform quadratic-form bounds `0 < kMin ≤ A ≤ kMax`. -/
theorem coercive_inv_mulVec_of_isSymm {A : Matrix (Fin d) (Fin d) ℝ} {kMin kMax : ℝ}
    (hkMin : 0 < kMin) (hSymm : A.IsSymm)
    (hLow : ∀ ξ : Fin d → ℝ, kMin * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ))
    (hHigh : ∀ ξ : Fin d → ℝ, dotProduct ξ (A.mulVec ξ) ≤ kMax * dotProduct ξ ξ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    kMax⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪WithLp.toLp 2 (A⁻¹.mulVec ξ.ofLp), ξ⟫_ℝ := by
  rw [inner_toLp_eq_dotProduct, ← dotProduct_self_eq_norm_sq]
  exact (inv_quadForm_bounds_of_isSymm hkMin hSymm hLow hHigh ξ.ofLp).1

end PointwiseMatrix

/-! ### Uniformly Positive Definite Measurable Permeability Tensors -/

/-- A symmetric, uniformly positive definite measurable permeability tensor
$\mathbf{K} : \Omega \to \mathbb{R}^{(n+1)\times(n+1)}$ on an open domain
$\Omega \subset \mathbb{R}^{n+1}$ with uniform spectral bounds $0 < k_{\min} \le k_{\max}$. -/
@[ext]
structure PermeabilityTensor (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) where
  /-- Pointwise permeability matrix $\mathbf{K}(x) \in \mathbb{R}^{(n+1)\times(n+1)}$. -/
  K : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  /-- Uniform lower ellipticity constant $k_{\min} > 0$. -/
  kMin : ℝ
  /-- Uniform upper ellipticity constant $k_{\max} \ge k_{\min}$. -/
  kMax : ℝ
  /-- Positivity of the uniform lower ellipticity constant. -/
  kMin_pos : 0 < kMin
  /-- Ordering $k_{\min} \le k_{\max}$ of the ellipticity constants. -/
  kMin_le_kMax : kMin ≤ kMax
  /-- Almost-everywhere strong measurability of each matrix entry on $\Omega$. -/
  aestronglyMeasurable :
    ∀ i j, AEStronglyMeasurable (fun x ↦ K x i j) (volume.restrict (Ω : Set _))
  /-- Symmetry of $\mathbf{K}(x)$ at every point $x \in \Omega$. -/
  isSymm : ∀ x ∈ (Ω : Set _), (K x).IsSymm
  /-- Uniform lower quadratic-form bound on $\Omega$. -/
  lower_bound : ∀ x ∈ (Ω : Set _), ∀ ξ : Fin (n + 1) → ℝ,
    kMin * dotProduct ξ ξ ≤ dotProduct ξ ((K x).mulVec ξ)
  /-- Uniform upper quadratic-form bound on $\Omega$. -/
  upper_bound : ∀ x ∈ (Ω : Set _), ∀ ξ : Fin (n + 1) → ℝ,
    dotProduct ξ ((K x).mulVec ξ) ≤ kMax * dotProduct ξ ξ

namespace PermeabilityTensor

section Pointwise

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (P : PermeabilityTensor n Ω)

/-- Positivity of the upper ellipticity constant $k_{\max} > 0$. -/
theorem kMax_pos : 0 < P.kMax :=
  lt_of_lt_of_le P.kMin_pos P.kMin_le_kMax

/-- Pointwise positive definiteness of $\mathbf{K}(x)$ for every $x \in \Omega$. -/
theorem posDef {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _)) :
    (P.K x).PosDef :=
  posDef_of_isSymm_lower_bound P.kMin_pos (P.isSymm x hx) (P.lower_bound x hx)

/-- Pointwise invertibility of $\det(\mathbf{K}(x))$ for every $x \in \Omega$. -/
theorem isUnit_det {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _)) :
    IsUnit (P.K x).det :=
  (P.posDef hx).det_pos.ne'.isUnit

/-- Left matrix inverse identity $\mathbf{K}(x)^{-1} \mathbf{K}(x) = I$ for every $x \in \Omega$. -/
theorem inv_mul_self {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _)) :
    (P.K x)⁻¹ * P.K x = 1 :=
  Matrix.nonsing_inv_mul (P.K x) (P.isUnit_det hx)

/-- Right matrix inverse identity $\mathbf{K}(x) \mathbf{K}(x)^{-1} = I$ for every
$x \in \Omega$. -/
theorem mul_inv_self {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _)) :
    P.K x * (P.K x)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (P.K x) (P.isUnit_det hx)

/-- Symmetry of the pointwise inverse matrix $\mathbf{K}(x)^{-1}$ for every $x \in \Omega$. -/
theorem invMatrix_isSymm {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _)) :
    (P.K x)⁻¹.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (P.posDef hx).inv.isHermitian

/-- Two-sided quadratic-form bounds for the pointwise inverse matrix $\mathbf{K}(x)^{-1}$ for
every $x \in \Omega$. -/
theorem invMatrix_bounds {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _))
    (ξ : Fin (n + 1) → ℝ) :
    P.kMax⁻¹ * dotProduct ξ ξ ≤ dotProduct ξ ((P.K x)⁻¹.mulVec ξ) ∧
      dotProduct ξ ((P.K x)⁻¹.mulVec ξ) ≤ P.kMin⁻¹ * dotProduct ξ ξ :=
  inv_quadForm_bounds_of_isSymm P.kMin_pos (P.isSymm x hx)
    (P.lower_bound x hx) (P.upper_bound x hx) ξ

private lemma aestronglyMeasurable_det :
    AEStronglyMeasurable (fun x ↦ (P.K x).det)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  simp_rw [Matrix.det_apply]
  refine Finset.aestronglyMeasurable_fun_sum _ fun σ _ ↦ ?_
  refine AEStronglyMeasurable.const_smul ?_ _
  exact Finset.aestronglyMeasurable_fun_prod _ fun k _ ↦ P.aestronglyMeasurable (σ k) k

private lemma aestronglyMeasurable_adjugate (i j : Fin (n + 1)) :
    AEStronglyMeasurable (fun x ↦ (P.K x).adjugate i j)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.aestronglyMeasurable_fun_sum _ fun σ _ ↦ ?_
  refine AEStronglyMeasurable.const_smul ?_ _
  refine Finset.aestronglyMeasurable_fun_prod _ fun k _ ↦ ?_
  by_cases h : σ k = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact aestronglyMeasurable_const
  · simp only [Matrix.updateRow_ne h]
    exact P.aestronglyMeasurable (σ k) k

/-- Entrywise almost-everywhere strong measurability of the inverse permeability tensor
$x \mapsto (\mathbf{K}(x)^{-1})_{ij}$ on $\Omega$. -/
theorem aestronglyMeasurable_inv (i j : Fin (n + 1)) :
    AEStronglyMeasurable (fun x ↦ (P.K x)⁻¹ i j) (volume.restrict (Ω : Set _)) := by
  have hEq : (fun x ↦ (P.K x)⁻¹ i j) =
      fun x ↦ (P.K x).det⁻¹ * (P.K x).adjugate i j := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hEq]
  exact P.aestronglyMeasurable_det.inv₀.mul (P.aestronglyMeasurable_adjugate i j)

/-- Pointwise application $\mathbf{v} \mapsto \mathbf{K}(x)^{-1}\mathbf{v}$ on
$\mathbb{R}^{n+1}$. -/
def invApply (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 ((P.K x)⁻¹.mulVec v.ofLp)

/-- Definitional unfolding of `PermeabilityTensor.invApply`. -/
theorem invApply_def (x v : EuclideanSpace ℝ (Fin (n + 1))) :
    P.invApply x v = WithLp.toLp 2 ((P.K x)⁻¹.mulVec v.ofLp) := by
  rfl

@[simp, grind =]
theorem invApply_apply (x v : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    P.invApply x v i = ((P.K x)⁻¹.mulVec v.ofLp) i := by
  rfl

@[simp, grind =]
theorem invApply_zero (x : EuclideanSpace ℝ (Fin (n + 1))) :
    P.invApply x 0 = 0 := by
  ext i
  simp [invApply_def]

@[simp, grind =]
theorem invApply_add (x u v : EuclideanSpace ℝ (Fin (n + 1))) :
    P.invApply x (u + v) = P.invApply x u + P.invApply x v := by
  ext i
  simp [invApply_def, Matrix.mulVec_add]

@[simp, grind =]
theorem invApply_smul (x : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    P.invApply x (c • v) = c • P.invApply x v := by
  ext i
  simp [invApply_def, Matrix.mulVec_smul]

@[simp, grind =]
theorem invApply_neg (x v : EuclideanSpace ℝ (Fin (n + 1))) :
    P.invApply x (-v) = -P.invApply x v := by
  ext i
  simp [invApply_def, Matrix.mulVec_neg]

@[simp, grind =]
theorem invApply_sub (x u v : EuclideanSpace ℝ (Fin (n + 1))) :
    P.invApply x (u - v) = P.invApply x u - P.invApply x v := by
  ext i
  simp [invApply_def, Matrix.mulVec_sub]

/-- Pointwise symmetry of `invApply` with respect to the Euclidean inner product at $x \in \Omega$.
-/
theorem invApply_symm {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _))
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪P.invApply x u, v⟫_ℝ = ⟪u, P.invApply x v⟫_ℝ := by
  rw [invApply_def, invApply_def, inner_toLp_eq_dotProduct, real_inner_comm,
    inner_toLp_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (P.invMatrix_isSymm hx).eq, dotProduct_comm]

/-- Pointwise Euclidean norm bound `‖P.invApply x v‖ ≤ P.kMin⁻¹ * ‖v‖` for every $x \in \Omega$. -/
theorem norm_invApply_le {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖P.invApply x v‖ ≤ P.kMin⁻¹ * ‖v‖ :=
  norm_inv_mulVec_le_of_isSymm P.kMin_pos (P.isSymm x hx) (P.lower_bound x hx) v

/-- Pointwise coercivity `P.kMax⁻¹ * ‖v‖ ^ 2 ≤ ⟪P.invApply x v, v⟫_ℝ` for every $x \in \Omega$. -/
theorem coercive_invApply {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    P.kMax⁻¹ * ‖v‖ ^ 2 ≤ ⟪P.invApply x v, v⟫_ℝ :=
  coercive_inv_mulVec_of_isSymm P.kMin_pos (P.isSymm x hx)
    (P.lower_bound x hx) (P.upper_bound x hx) v

/-- Pointwise upper inner-product bound `⟪P.invApply x v, v⟫_ℝ ≤ P.kMin⁻¹ * ‖v‖ ^ 2` for every
$x \in \Omega$. -/
theorem inner_invApply_le {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪P.invApply x v, v⟫_ℝ ≤ P.kMin⁻¹ * ‖v‖ ^ 2 := by
  rw [invApply_def, inner_toLp_eq_dotProduct, ← dotProduct_self_eq_norm_sq]
  exact (P.invMatrix_bounds hx v.ofLp).2

/-- Left cancellation `K(x)⁻¹ (K(x) ξ) = ξ` for every $x \in \Omega$. -/
theorem invApply_mulVec_eq {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    P.invApply x (WithLp.toLp 2 ((P.K x).mulVec ξ.ofLp)) = ξ := by
  ext i
  simp [invApply_def, Matrix.mulVec_mulVec, P.inv_mul_self hx]

/-- Right cancellation `K(x) (K(x)⁻¹ ξ) = ξ` for every $x \in \Omega$. -/
theorem mulVec_invApply_eq {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    WithLp.toLp 2 ((P.K x).mulVec (P.invApply x ξ).ofLp) = ξ := by
  ext i
  simp [invApply_def, Matrix.mulVec_mulVec, P.mul_inv_self hx]

end Pointwise

/-! ### Continuous Linear Inverse Permeability Operator on $L^2(\Omega; \mathbb{R}^{n+1})$ -/

section L2Operator

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (P : PermeabilityTensor n Ω)

private lemma aestronglyMeasurable_invApply_comp
    (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    AEStronglyMeasurable (fun x ↦ P.invApply x (u x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hCoord : ∀ i : Fin (n + 1),
      AEStronglyMeasurable (fun x ↦ ((P.K x)⁻¹.mulVec (u x).ofLp) i)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    have hu_j : AEStronglyMeasurable (fun x ↦ (u x).ofLp j)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    exact (P.aestronglyMeasurable_inv i j).mul hu_j
  have hPi : AEStronglyMeasurable (fun x ↦ (P.K x)⁻¹.mulVec (u x).ofLp)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    aestronglyMeasurable_iff_aemeasurable.mpr
      (AEMeasurable.of_eval fun i ↦ (hCoord i).aemeasurable)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp_aestronglyMeasurable hPi

/-- Pointwise inverse permeability preserves square-integrability on $\Omega$. -/
theorem memLp_invApply
    (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    MemLp (fun x ↦ P.invApply x (u x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hDom : MemLp (fun x ↦ P.kMin⁻¹ * ‖u x‖) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (Lp.memLp u).norm.const_mul P.kMin⁻¹
  refine hDom.mono' (P.aestronglyMeasurable_invApply_comp u) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact P.norm_invApply_le hx (u x)

private lemma norm_toLp_invApply_le
    (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ‖(P.memLp_invApply u).toLp (fun x ↦ P.invApply x (u x))‖ ≤ P.kMin⁻¹ * ‖u‖ := by
  have hkNonneg : 0 ≤ P.kMin⁻¹ := inv_nonneg.mpr P.kMin_pos.le
  rw [Lp.norm_toLp, Lp.norm_def]
  have hMono : eLpNorm (fun x ↦ P.invApply x (u x)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤
      eLpNorm (fun x ↦ P.kMin⁻¹ • u x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    refine eLpNorm_mono_ae (P.aestronglyMeasurable_invApply_comp u) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [norm_smul, Real.norm_of_nonneg hkNonneg]
    exact P.norm_invApply_le hx (u x)
  have hSmul : eLpNorm (fun x ↦ P.kMin⁻¹ • u x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      ENNReal.ofReal P.kMin⁻¹ *
        eLpNorm u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [show (fun x ↦ P.kMin⁻¹ • u x) = P.kMin⁻¹ • (u : _ → _) from rfl,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal hkNonneg]
  calc
    (eLpNorm (fun x ↦ P.invApply x (u x)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal
      ≤ (eLpNorm (fun x ↦ P.kMin⁻¹ • u x) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal :=
        ENNReal.toReal_mono ((Lp.memLp u).const_smul P.kMin⁻¹).eLpNorm_ne_top hMono
    _ = (ENNReal.ofReal P.kMin⁻¹ *
          eLpNorm u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal := by
        rw [hSmul]
    _ = P.kMin⁻¹ *
          (eLpNorm u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hkNonneg]

private def kInvLinearMap :
    Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) where
  toFun u := (P.memLp_invApply u).toLp (fun x ↦ P.invApply x (u x))
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(P.memLp_invApply (u + v)).coeFn_toLp,
      Lp.coeFn_add ((P.memLp_invApply u).toLp _) ((P.memLp_invApply v).toLp _),
      (P.memLp_invApply u).coeFn_toLp, (P.memLp_invApply v).coeFn_toLp,
      Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4, h5, P.invApply_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(P.memLp_invApply (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((P.memLp_invApply u).toLp _),
      (P.memLp_invApply u).coeFn_toLp, Lp.coeFn_smul c u] with x h1 h2 h3 h4
    simp only [Pi.smul_apply, RingHom.id_apply] at h2 h4 ⊢
    rw [h1, h2, h3, h4, P.invApply_smul]

/-- The bounded linear inverse permeability operator
$\mathbf{K}^{-1} : L^2(\Omega; \mathbb{R}^{n+1}) \to L^2(\Omega; \mathbb{R}^{n+1})$ defined
almost everywhere by $(\mathbf{K}^{-1}\mathbf{u})(x) = \mathbf{K}(x)^{-1}\mathbf{u}(x)$. -/
def kInvOp :
    Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  P.kInvLinearMap.mkContinuous P.kMin⁻¹ P.norm_toLp_invApply_le

/-- Definitional unfolding of `PermeabilityTensor.kInvOp`. -/
theorem kInvOp_def
    (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    P.kInvOp u = (P.memLp_invApply u).toLp (fun x ↦ P.invApply x (u x)) := by
  rfl

/-- Almost-everywhere pointwise characterization of `P.kInvOp u` on $\Omega$. -/
theorem kInvOp_coeFn_ae
    (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    (P.kInvOp u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x ↦ P.invApply x (u x) :=
  (P.memLp_invApply u).coeFn_toLp

/-- Integral formula for the $L^2(\Omega)$ inner product $\langle \mathbf{K}^{-1}\mathbf{u},
\mathbf{v}\rangle_{L^2(\Omega)}$. -/
theorem kInvOp_inner_eq
    (u v : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ⟪P.kInvOp u, v⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ⟪P.invApply x (u x), v x⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [P.kInvOp_coeFn_ae u] with x hx
  rw [hx]

/-- Symmetry of the $L^2(\Omega)$ inverse permeability operator $\mathbf{K}^{-1}$. -/
theorem kInvOp_symm
    (u v : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ⟪P.kInvOp u, v⟫_ℝ = ⟪u, P.kInvOp v⟫_ℝ := by
  rw [P.kInvOp_inner_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, P.kInvOp_coeFn_ae v] with x hx hv
  rw [hv, P.invApply_symm hx]

/-- Coercivity of $\mathbf{K}^{-1}$ on $L^2(\Omega; \mathbb{R}^{n+1})$:
$k_{\max}^{-1} \|\mathbf{v}\|_{L^2(\Omega)}^2 \le \langle \mathbf{K}^{-1}\mathbf{v},
\mathbf{v}\rangle_{L^2(\Omega)}$. -/
theorem coercive_kInvOp
    (v : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    P.kMax⁻¹ * ‖v‖ ^ 2 ≤ ⟪P.kInvOp v, v⟫_ℝ := by
  have hNormSq : ‖v‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖v x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [hNormSq, ← integral_const_mul, P.kInvOp_inner_eq]
  have hIntL : Integrable (fun x ↦ P.kMax⁻¹ * ‖v x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    have hvv : Integrable (fun x ↦ ‖v x‖ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v
    exact hvv.const_mul P.kMax⁻¹
  have hIntR : Integrable (fun x ↦ ⟪P.invApply x (v x), v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (P.kInvOp v) v).congr ?_
    filter_upwards [P.kInvOp_coeFn_ae v] with x hx
    rw [hx]
  refine integral_mono_ae hIntL hIntR ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact P.coercive_invApply hx (v x)

/-- Coercivity of $\mathbf{K}^{-1}$ written in reciprocal-fraction form
$(1 / k_{\max}) \|\mathbf{v}\|_{L^2(\Omega)}^2 \le \langle \mathbf{K}^{-1}\mathbf{v},
\mathbf{v}\rangle_{L^2(\Omega)}$. -/
theorem coercive_kInvOp_div
    (v : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    1 / P.kMax * ‖v‖ ^ 2 ≤ ⟪P.kInvOp v, v⟫_ℝ := by
  rw [one_div]
  exact P.coercive_kInvOp v

/-- Boundedness of $\mathbf{K}^{-1}$ on $L^2(\Omega; \mathbb{R}^{n+1})$:
$\|\mathbf{K}^{-1}\mathbf{v}\|_{L^2(\Omega)} \le k_{\min}^{-1} \|\mathbf{v}\|_{L^2(\Omega)}$. -/
theorem norm_kInvOp_le
    (v : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ‖P.kInvOp v‖ ≤ P.kMin⁻¹ * ‖v‖ :=
  P.norm_toLp_invApply_le v

/-- Operator norm bound $\|\mathbf{K}^{-1}\|_{\mathcal{L}(L^2)} \le k_{\min}^{-1}$. -/
theorem opNorm_kInvOp_le : ‖P.kInvOp‖ ≤ P.kMin⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr P.kMin_pos.le) _

/-- Upper quadratic-form bound
$\langle \mathbf{K}^{-1}\mathbf{v}, \mathbf{v}\rangle_{L^2(\Omega)} \le
k_{\min}^{-1} \|\mathbf{v}\|_{L^2(\Omega)}^2$. -/
theorem inner_kInvOp_le
    (v : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ⟪P.kInvOp v, v⟫_ℝ ≤ P.kMin⁻¹ * ‖v‖ ^ 2 := by
  calc
    ⟪P.kInvOp v, v⟫_ℝ ≤ ‖P.kInvOp v‖ * ‖v‖ := real_inner_le_norm (P.kInvOp v) v
    _ ≤ (P.kMin⁻¹ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (P.norm_kInvOp_le v) (norm_nonneg v)
    _ = P.kMin⁻¹ * ‖v‖ ^ 2 := by ring

end L2Operator

/-! ### Canonical Identity Permeability Tensor -/

section Identity

/-- The isotropic unit permeability tensor $\mathbf{K}(x) = I$ on $\Omega$ with
$k_{\min} = k_{\max} = 1$. -/
def identity (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : PermeabilityTensor n Ω where
  K := fun _ ↦ 1
  kMin := 1
  kMax := 1
  kMin_pos := zero_lt_one
  kMin_le_kMax := le_rfl
  aestronglyMeasurable := fun _ _ ↦ aestronglyMeasurable_const
  isSymm := fun _ _ ↦ Matrix.isSymm_one
  lower_bound := fun _ _ ξ ↦ by simp
  upper_bound := fun _ _ ξ ↦ by simp

@[simp, grind =]
theorem identity_K (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (identity n Ω).K x = 1 := by
  rfl

@[simp, grind =]
theorem identity_kMin (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    (identity n Ω).kMin = 1 := by
  rfl

@[simp, grind =]
theorem identity_kMax (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    (identity n Ω).kMax = 1 := by
  rfl

@[simp, grind =]
theorem invApply_identity (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (x v : EuclideanSpace ℝ (Fin (n + 1))) :
    (identity n Ω).invApply x v = v := by
  ext i
  simp [invApply_def]

/-- The inverse permeability operator of the identity tensor is the identity operator on
$L^2(\Omega; \mathbb{R}^{n+1})$. -/
@[simp, grind =]
theorem kInvOp_identity (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    (identity n Ω).kInvOp = ContinuousLinearMap.id ℝ _ := by
  ext1 u
  apply Lp.ext
  filter_upwards [(identity n Ω).kInvOp_coeFn_ae u] with x hx
  simpa using hx

end Identity

end PermeabilityTensor

/-! ### Concrete Witnesses: Anisotropic Heterogeneous Tensor and Singular Negative Witness -/

section Witnesses

/-- Open unit square $(0, 1)^2 \subset \mathbb{R}^2$. -/
def unitSquare : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | ∀ i : Fin 2, 0 < x i ∧ x i < 1}
  is_open' := by
    have hEq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i ∧ x i < 1} =
        ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Ioo 0 1 := by
      ext x
      simp [mem_Ioo]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Definitional unfolding of `unitSquare`. -/
theorem unitSquare_def :
    (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) = {x | ∀ i : Fin 2, 0 < x i ∧ x i < 1} := by
  rfl

@[grind =]
theorem mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ ∀ i : Fin 2, 0 < x i ∧ x i < 1 := by
  rfl

private def leftAnisoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private def rightAnisoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 4 else 0

private lemma leftAnisoMatrix_quad (ξ : Fin 2 → ℝ) :
    dotProduct ξ (leftAnisoMatrix.mulVec ξ) =
      2 * (ξ 0 * ξ 0) + 2 * (ξ 0 * ξ 1) + 2 * (ξ 1 * ξ 1) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, leftAnisoMatrix, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

private lemma rightAnisoMatrix_quad (ξ : Fin 2 → ℝ) :
    dotProduct ξ (rightAnisoMatrix.mulVec ξ) =
      2 * (ξ 0 * ξ 0) + 4 * (ξ 1 * ξ 1) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, rightAnisoMatrix, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, false_and, and_self]
  ring

private lemma dotProduct_fin2 (ξ : Fin 2 → ℝ) :
    dotProduct ξ ξ = ξ 0 * ξ 0 + ξ 1 * ξ 1 := by
  simp only [dotProduct, Fin.sum_univ_two]

/-- A spatially discontinuous, anisotropic permeability tensor on $(0, 1)^2$:
full symmetric matrix $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ for $x_0 < 1/2$ and
diagonal anisotropic matrix $\mathrm{diag}(2, 4)$ for $x_0 \ge 1/2$, with uniform ellipticity
constants $k_{\min} = 1 < 4 = k_{\max}$. -/
def anisotropicPiecewisePermeability : PermeabilityTensor 1 unitSquare where
  K := fun x ↦ if x 0 < 1 / 2 then leftAnisoMatrix else rightAnisoMatrix
  kMin := 1
  kMax := 4
  kMin_pos := zero_lt_one
  kMin_le_kMax := by norm_num
  aestronglyMeasurable := fun i j ↦ by
    have hMeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 < 1 / 2} :=
      (isOpen_Iio.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet
    have hEq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (if x 0 < 1 / 2 then leftAnisoMatrix else rightAnisoMatrix) i j) =
        Set.piecewise {x : EuclideanSpace ℝ (Fin 2) | x 0 < 1 / 2}
          (fun _ ↦ leftAnisoMatrix i j) (fun _ ↦ rightAnisoMatrix i j) := by
      ext x
      simp only [Set.piecewise, Set.mem_ofPred_eq]
      split_ifs <;> rfl
    rw [hEq]
    exact aestronglyMeasurable_const.piecewise hMeas.nullMeasurableSet aestronglyMeasurable_const
  isSymm := fun x _ ↦ by
    by_cases hx : x 0 < 1 / 2
    · simp only [hx, ↓reduceIte]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [leftAnisoMatrix]
    · simp only [hx, ↓reduceIte]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rightAnisoMatrix]
  lower_bound := fun x _ ξ ↦ by
    have hDot : dotProduct ξ ξ = ξ 0 * ξ 0 + ξ 1 * ξ 1 := dotProduct_fin2 ξ
    by_cases hx : x 0 < 1 / 2
    · simp only [hx, ↓reduceIte]
      rw [hDot, leftAnisoMatrix_quad ξ]
      nlinarith [sq_nonneg (ξ 0 + ξ 1)]
    · simp only [hx, ↓reduceIte]
      rw [hDot, rightAnisoMatrix_quad ξ]
      nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  upper_bound := fun x _ ξ ↦ by
    have hDot : dotProduct ξ ξ = ξ 0 * ξ 0 + ξ 1 * ξ 1 := dotProduct_fin2 ξ
    by_cases hx : x 0 < 1 / 2
    · simp only [hx, ↓reduceIte]
      rw [hDot, leftAnisoMatrix_quad ξ]
      nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 0 - ξ 1)]
    · simp only [hx, ↓reduceIte]
      rw [hDot, rightAnisoMatrix_quad ξ]
      nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]

/-- The anisotropic heterogeneous witness has strictly separated spectral bounds
$k_{\min} < k_{\max}$. -/
theorem anisotropicPiecewisePermeability_kMin_lt_kMax :
    anisotropicPiecewisePermeability.kMin < anisotropicPiecewisePermeability.kMax := by
  change (1 : ℝ) < 4
  norm_num

/-- The anisotropic heterogeneous witness jumps across the interface $x_0 = 1/2$. -/
theorem anisotropicPiecewisePermeability_discontinuous :
    anisotropicPiecewisePermeability.K (WithLp.toLp 2 ![1 / 4, 1 / 2]) ≠
      anisotropicPiecewisePermeability.K (WithLp.toLp 2 ![3 / 4, 1 / 2]) := by
  intro hEq
  have h01 := congr_fun (congr_fun hEq 0) 1
  simp [anisotropicPiecewisePermeability, leftAnisoMatrix, rightAnisoMatrix] at h01
  norm_num at h01

private lemma volume_unitSquare : volume (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have hPre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.univ.pi (fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) := by
    ext x
    simp [mem_unitSquare_iff, mem_pi, mem_Ioo]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    unitSquare.isOpen.measurableSet.nullMeasurableSet, hPre, Real.volume_pi_Ioo]
  simp

/-- The inverse permeability operator of `anisotropicPiecewisePermeability` is distinct from the
identity operator on $L^2((0, 1)^2; \mathbb{R}^2)$. -/
theorem anisotropicPiecewisePermeability_kInvOp_ne_id :
    anisotropicPiecewisePermeability.kInvOp ≠ ContinuousLinearMap.id ℝ _ := by
  intro hEq
  set e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have : Fact (volume (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) < ⊤) :=
    ⟨by rw [volume_unitSquare]; exact ENNReal.one_lt_top⟩
  have hMem : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ e₁) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_const e₁
  set u := hMem.toLp (fun _ ↦ e₁)
  have huEq : anisotropicPiecewisePermeability.kInvOp u = u := by
    simpa using DFunLike.congr_fun hEq u
  have hAE : ∀ᵐ x ∂(volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))),
      x ∈ (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∧
        anisotropicPiecewisePermeability.invApply x e₁ = e₁ := by
    filter_upwards [ae_restrict_mem unitSquare.isOpen.measurableSet,
      anisotropicPiecewisePermeability.kInvOp_coeFn_ae u, hMem.coeFn_toLp] with x hx hOp hu
    refine ⟨hx, ?_⟩
    rw [huEq] at hOp
    rw [← hu, ← hOp, hu]
  have hNeZero : volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
    intro hZero
    have h1 := congr_arg (fun μ ↦ μ Set.univ) hZero
    simp [volume_unitSquare] at h1
  have hNeBot : (ae (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).NeBot :=
    ae_neBot.mpr hNeZero
  obtain ⟨x, hx, hxEq⟩ := hAE.exists
  have hMul := anisotropicPiecewisePermeability.mulVec_invApply_eq hx e₁
  rw [hxEq] at hMul
  have hCoord : ((if x 0 < 1 / 2 then leftAnisoMatrix else rightAnisoMatrix).mulVec e₁.ofLp) 1 =
      1 :=
    congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hMul
  by_cases hHalf : x 0 < 1 / 2
  · simp only [hHalf, ↓reduceIte] at hCoord
    simp [leftAnisoMatrix, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hCoord
  · simp only [hHalf, ↓reduceIte] at hCoord
    simp [rightAnisoMatrix, e₁, Matrix.mulVec, dotProduct] at hCoord

/-- Concrete symmetric singular matrix $\mathrm{diag}(1, 0)$ used as a negative witness against
uniform positive definiteness. -/
def singularSymmMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `singularSymmMatrix`. -/
theorem singularSymmMatrix_def :
    singularSymmMatrix = Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) := by
  rfl

/-- `singularSymmMatrix` is symmetric. -/
theorem singularSymmMatrix_isSymm : singularSymmMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [singularSymmMatrix]

/-- `singularSymmMatrix` is singular (determinant zero). -/
theorem singularSymmMatrix_det : singularSymmMatrix.det = 0 := by
  simp [singularSymmMatrix, Matrix.det_fin_two]

/-- A symmetric singular matrix fails uniform positive definiteness: no constant $k_{\min} > 0$
satisfies $k_{\min} (\xi \cdot \xi) \le \xi \cdot (A \xi)$ for all $\xi \in \mathbb{R}^2$. -/
theorem singularSymmMatrix_not_uniformly_posDef :
    ¬ ∃ kMin : ℝ, 0 < kMin ∧
      ∀ ξ : Fin 2 → ℝ, kMin * dotProduct ξ ξ ≤ dotProduct ξ (singularSymmMatrix.mulVec ξ) := by
  rintro ⟨kMin, hkMin, hLow⟩
  have h := hLow ![0, 1]
  simp [singularSymmMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
  linarith

/-- No `PermeabilityTensor` on $(0, 1)^2$ can evaluate to `singularSymmMatrix` at any interior
point. -/
theorem not_exists_permeabilityTensor_eq_singularSymmMatrix :
    ¬ ∃ (P : PermeabilityTensor 1 unitSquare), ∃ x ∈ (unitSquare : Set _),
      P.K x = singularSymmMatrix := by
  rintro ⟨P, x, hx, hEq⟩
  apply singularSymmMatrix_not_uniformly_posDef
  refine ⟨P.kMin, P.kMin_pos, fun ξ ↦ ?_⟩
  simpa [hEq] using P.lower_bound x hx ξ

end Witnesses

end PaperLib.FiniteElement

end
