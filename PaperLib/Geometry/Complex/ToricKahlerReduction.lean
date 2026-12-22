/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ExteriorCalculus.HodgeStar
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition

import Mathlib.Algebra.Order.Star.Real

/-!
# Toric Kähler Surface Reduction and the Half-Plane Moment Operator

Linear-algebraic, coordinate-reduction, PDE, and four-dimensional curvature-algebra infrastructure
for toric Kähler surfaces in action-angle and isothermal volumetric coordinates. All results hold
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Toric Action-Angle Block Linear Algebra**: for any real matrix `G : Matrix n n ℝ`, the block
   metric `G ⊕ G⁻¹`, block almost complex structure `[[0, -G⁻¹], [G, 0]]`, and canonical
   symplectic form `[[0, -1], [1, 0]]` on `n ⊕ n` satisfy unit determinant, `J² = -1`, and Kähler
   compatibility `g J = ω` whenever `IsUnit G.det`, and positive definiteness and orthogonality
   `Jᵀ g J = g` whenever `G.PosDef`. In dimension two (`n = Fin 2`), the polytope almost complex
   structure `J_Σ = (√(det G))⁻¹ J₀ G` satisfies `J_Σ² = -1`, `J_Σᵀ G J_Σ = G`, `det J_Σ = 1`,
   and `tr J_Σ = 0` for positive definite `G`.
2. **Volumetric Isothermal Coordinates**: for an orientation-preserving `2 × 2` Jacobian `A` and
   radial coordinate `x > 0`, the volumetric metric factor `A.det / x` and fiber Gram matrix
   `(x / A.det) • (A * Aᵀ)` are positive definite with `det = x²`, conformal inverse pullback
   `Aᵀ G⁻¹ A = (A.det / x) • 1`, and volume density `(A.det / x) √(det G) = A.det`.
3. **Half-Plane Moment PDE Operator and Weinstein–Darboux Lift**: the second-order operator
   `L[φ](x, y) = x (φ_xx + φ_yy) - φ_x` is closed under affine combinations of `C²` solutions
   on open sets, admits explicit fundamental solutions (`c`, `y`, `x²`, `y x²`,
   `√(x² + (y - y₀)²)`, `√(x² + y²) ± y`), and conjugates under `φ(x, y) = x² ψ(x, y)` to
   the five-dimensional axisymmetric Laplacian `x³ (ψ_xx + (3 / x) ψ_x + ψ_yy)`.
4. **4D Scalar-Flat Hermitian Curvature Algebra**: on `EuclideanSpace ℝ (Fin 4)` with standard
   almost complex structure `J₀`, the associated 2-form `ρ(u, v) = R(J₀ u, v)` of any symmetric
   `J₀`-invariant trace-free bilinear form `R` is skew-symmetric and anti-self-dual
   (`⋆ρ = -ρ`), satisfying `-(ρ ∧ ρ)(e₀, e₁, e₂, e₃) = (1 / 2) * ‖R‖_HS²`.

## Main declarations

- `PaperLib.Geometry.Complex.toricBlockMetric`,
  `PaperLib.Geometry.Complex.toricBlockAlmostComplex`,
  `PaperLib.Geometry.Complex.toricBlockSymplectic`,
  `PaperLib.Geometry.Complex.toricBlockMetric_posDef`,
  `PaperLib.Geometry.Complex.toricBlockMetric_det`,
  `PaperLib.Geometry.Complex.toricBlockAlmostComplex_sq`,
  `PaperLib.Geometry.Complex.toricBlockAlmostComplex_orthogonal`,
  `PaperLib.Geometry.Complex.toricBlockMetric_mul_almostComplex`,
  `PaperLib.Geometry.Complex.toricBlockSymplectic_skew`,
  `PaperLib.Geometry.Complex.polytopeAlmostComplex`,
  `PaperLib.Geometry.Complex.polytopeAlmostComplex_sq`,
  `PaperLib.Geometry.Complex.polytopeAlmostComplex_orthogonal`,
  `PaperLib.Geometry.Complex.polytopeAlmostComplex_det`,
  `PaperLib.Geometry.Complex.polytopeAlmostComplex_trace`.
- `PaperLib.Geometry.Complex.volumetricMetricFactor`,
  `PaperLib.Geometry.Complex.volumetricFiberGram`,
  `PaperLib.Geometry.Complex.volumetricMetricFactor_pos`,
  `PaperLib.Geometry.Complex.volumetricFiberGram_posDef`,
  `PaperLib.Geometry.Complex.volumetricFiberGram_det`,
  `PaperLib.Geometry.Complex.volumetricFiberGram_inv_pullback`,
  `PaperLib.Geometry.Complex.volumetricVolumeDensity`.
- `PaperLib.Geometry.Complex.halfPlaneMomentOp`,
  `PaperLib.Geometry.Complex.IsHalfPlaneMomentSol`,
  `PaperLib.Geometry.Complex.IsHalfPlaneMomentSol.contDiffOn`,
  `PaperLib.Geometry.Complex.IsHalfPlaneMomentSol.halfPlaneMomentOp_eq_zero`,
  `PaperLib.Geometry.Complex.IsHalfPlaneMomentSol.affine_comb`,
  `PaperLib.Geometry.Complex.isHalfPlaneMomentSol_const`,
  `PaperLib.Geometry.Complex.isHalfPlaneMomentSol_snd`,
  `PaperLib.Geometry.Complex.isHalfPlaneMomentSol_fst_sq`,
  `PaperLib.Geometry.Complex.isHalfPlaneMomentSol_snd_mul_fst_sq`,
  `PaperLib.Geometry.Complex.isHalfPlaneMomentSol_sqrt_sq_add_sub_sq`,
  `PaperLib.Geometry.Complex.isHalfPlaneMomentSol_sqrt_sq_add_sq`,
  `PaperLib.Geometry.Complex.isHalfPlaneMomentSol_sqrt_sq_add_sq_add_snd`,
  `PaperLib.Geometry.Complex.isHalfPlaneMomentSol_sqrt_sq_add_sq_sub_snd`,
  `PaperLib.Geometry.Complex.halfPlaneMomentOp_fst_sq_mul`,
  `PaperLib.Geometry.Complex.isHalfPlaneMomentSol_fst_sq_mul_iff`.
- `PaperLib.Geometry.Complex.stdAlmostComplexFour`,
  `PaperLib.Geometry.Complex.stdOrientationFour`,
  `PaperLib.Geometry.Complex.stdHodgeStarFour`,
  `PaperLib.Geometry.Complex.stdVolumeFormFour`,
  `PaperLib.Geometry.Complex.hermitianAssocForm`,
  `PaperLib.Geometry.Complex.stdHodgeStarFour_hermitianAssocForm`,
  `PaperLib.Geometry.Complex.hermitianAssocForm_mem_antiSelfDualEigenspace`,
  `PaperLib.Geometry.Complex.alternatingFormInner_hermitianAssocForm_self`,
  `PaperLib.Geometry.Complex.wedge_self_hermitianAssocForm_apply`,
  `PaperLib.Geometry.Complex.neg_wedge_self_hermitianAssocForm_basisFun`.

## References

- V. Guillemin, *Kaehler structures on toric varieties*, J. Differential Geom. **40** (1994),
  285--309, doi:10.4310/jdg/1214455538.
- M. Abreu, *Kähler geometry of toric varieties and extremal metrics*, Internat. J. Math. **9**
  (1998), 641--651, doi:10.1142/s0129167x98000282.
- S. K. Donaldson, *Scalar curvature and stability of toric varieties*, J. Differential Geom.
  **62** (2002), 289--349, doi:10.4310/jdg/1090950195.
- G. Székelyhidi, *An Introduction to Extremal Kähler Metrics*, Graduate Studies in Mathematics
  **152**, American Mathematical Society, 2014, doi:10.1090/gsm/152.
- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  **124**, American Mathematical Society, 2011, doi:10.1090/gsm/124.
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics **1764**,
  Springer, 2008, doi:10.1007/978-3-540-45330-7.
-/

public section

noncomputable section

open Matrix TauCeti
open LinearMap (BilinForm)
open scoped RealInnerProductSpace Topology

namespace PaperLib.Geometry.Complex

/-! ### Section 1: Toric Action-Angle Block Linear Algebra -/

section ToricBlockSymplectic

variable {n : Type*} [DecidableEq n]

/-- The canonical action-angle block symplectic matrix `[[0, -1], [1, 0]]` on `n ⊕ n`. -/
def toricBlockSymplectic : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

@[simp, grind =]
theorem toricBlockSymplectic_inl_inl (i j : n) :
    (toricBlockSymplectic (n := n)) (Sum.inl i) (Sum.inl j) = 0 := (rfl)

@[simp, grind =]
theorem toricBlockSymplectic_inl_inr (i j : n) :
    (toricBlockSymplectic (n := n)) (Sum.inl i) (Sum.inr j) = -(1 : Matrix n n ℝ) i j := (rfl)

@[simp, grind =]
theorem toricBlockSymplectic_inr_inl (i j : n) :
    (toricBlockSymplectic (n := n)) (Sum.inr i) (Sum.inl j) = (1 : Matrix n n ℝ) i j := (rfl)

@[simp, grind =]
theorem toricBlockSymplectic_inr_inr (i j : n) :
    (toricBlockSymplectic (n := n)) (Sum.inr i) (Sum.inr j) = 0 := (rfl)

/-- The canonical action-angle symplectic matrix is skew-symmetric. -/
theorem toricBlockSymplectic_skew :
    (toricBlockSymplectic (n := n))ᵀ = -toricBlockSymplectic := by
  rw [toricBlockSymplectic, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

end ToricBlockSymplectic

section ToricBlockAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The action-angle block metric `diag(G, G⁻¹)` on `n ⊕ n` associated to a real matrix `G`. -/
def toricBlockMetric (G : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks G 0 0 G⁻¹

@[simp, grind =]
theorem toricBlockMetric_inl_inl (G : Matrix n n ℝ) (i j : n) :
    toricBlockMetric G (Sum.inl i) (Sum.inl j) = G i j := (rfl)

@[simp, grind =]
theorem toricBlockMetric_inl_inr (G : Matrix n n ℝ) (i j : n) :
    toricBlockMetric G (Sum.inl i) (Sum.inr j) = 0 := (rfl)

@[simp, grind =]
theorem toricBlockMetric_inr_inl (G : Matrix n n ℝ) (i j : n) :
    toricBlockMetric G (Sum.inr i) (Sum.inl j) = 0 := (rfl)

@[simp, grind =]
theorem toricBlockMetric_inr_inr (G : Matrix n n ℝ) (i j : n) :
    toricBlockMetric G (Sum.inr i) (Sum.inr j) = G⁻¹ i j := (rfl)

/-- The toric action-angle block almost complex structure `[[0, -G⁻¹], [G, 0]]` on `n ⊕ n`. -/
def toricBlockAlmostComplex (G : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 (-G⁻¹) G 0

@[simp, grind =]
theorem toricBlockAlmostComplex_inl_inl (G : Matrix n n ℝ) (i j : n) :
    toricBlockAlmostComplex G (Sum.inl i) (Sum.inl j) = 0 := (rfl)

@[simp, grind =]
theorem toricBlockAlmostComplex_inl_inr (G : Matrix n n ℝ) (i j : n) :
    toricBlockAlmostComplex G (Sum.inl i) (Sum.inr j) = -G⁻¹ i j := (rfl)

@[simp, grind =]
theorem toricBlockAlmostComplex_inr_inl (G : Matrix n n ℝ) (i j : n) :
    toricBlockAlmostComplex G (Sum.inr i) (Sum.inl j) = G i j := (rfl)

@[simp, grind =]
theorem toricBlockAlmostComplex_inr_inr (G : Matrix n n ℝ) (i j : n) :
    toricBlockAlmostComplex G (Sum.inr i) (Sum.inr j) = 0 := (rfl)

/-- If `G` is positive definite, then the action-angle block metric `diag(G, G⁻¹)` is positive
definite. -/
theorem toricBlockMetric_posDef {G : Matrix n n ℝ} (hG : G.PosDef) :
    (toricBlockMetric G).PosDef := by
  have hGinv : G⁻¹.PosDef := hG.inv
  rw [toricBlockMetric, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    have h1 : Gᴴ = G := hG.isHermitian
    have h2 : (G⁻¹)ᴴ = G⁻¹ := hGinv.isHermitian
    rw [h1, h2, Matrix.conjTranspose_zero]
  · set v₁ : n → ℝ := v ∘ Sum.inl
    set v₂ : n → ℝ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim v₁ v₂ := (Sum.elim_comp_inl_inr v).symm
    have hquad : star v ⬝ᵥ (Matrix.fromBlocks G 0 0 G⁻¹) *ᵥ v =
        star v₁ ⬝ᵥ G *ᵥ v₁ + star v₂ ⬝ᵥ G⁻¹ *ᵥ v₂ := by
      rw [hv_eq, Matrix.fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hquad]
    have h1 : 0 ≤ star v₁ ⬝ᵥ G *ᵥ v₁ := hG.posSemidef.dotProduct_mulVec_nonneg v₁
    have h2 : 0 ≤ star v₂ ⬝ᵥ G⁻¹ *ᵥ v₂ :=
      hGinv.posSemidef.dotProduct_mulVec_nonneg v₂
    by_cases hv₁ : v₁ = 0
    · have hv₂ : v₂ ≠ 0 := by
        intro hzero
        apply hv
        rw [hv_eq, hv₁, hzero]
        ext x; cases x <;> rfl
      exact add_pos_of_nonneg_of_pos h1 (hGinv.dotProduct_mulVec_pos hv₂)
    · exact add_pos_of_pos_of_nonneg (hG.dotProduct_mulVec_pos hv₁) h2

/-- If `G` has invertible determinant, then `det (toricBlockMetric G) = 1`. -/
theorem toricBlockMetric_det {G : Matrix n n ℝ} (hG : IsUnit G.det) :
    (toricBlockMetric G).det = 1 := by
  rw [toricBlockMetric, Matrix.det_fromBlocks_zero₂₁, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv']
  exact mul_inv_cancel₀ hG.ne_zero

/-- If `G` has invertible determinant, then `(toricBlockAlmostComplex G)² = -1`. -/
theorem toricBlockAlmostComplex_sq {G : Matrix n n ℝ} (hG : IsUnit G.det) :
    toricBlockAlmostComplex G ^ 2 = -1 := by
  rw [pow_two, toricBlockAlmostComplex, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.nonsing_inv_mul G hG, Matrix.mul_nonsing_inv G hG]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]

/-- If `G` is positive definite, then `toricBlockAlmostComplex G` is orthogonal with respect to
`toricBlockMetric G`. -/
theorem toricBlockAlmostComplex_orthogonal {G : Matrix n n ℝ} (hG : G.PosDef) :
    (toricBlockAlmostComplex G)ᵀ * toricBlockMetric G * toricBlockAlmostComplex G =
      toricBlockMetric G := by
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hGsymm : Gᵀ = G := by simpa [Matrix.IsHermitian] using hG.isHermitian
  have hGinvSymm : (G⁻¹)ᵀ = G⁻¹ := by simpa [Matrix.IsHermitian] using hG.inv.isHermitian
  rw [toricBlockAlmostComplex, toricBlockMetric, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero, Matrix.transpose_neg, hGsymm, hGinvSymm,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_nonsing_inv G hdet,
    Matrix.nonsing_inv_mul G hdet, Matrix.one_mul, neg_neg, neg_zero]

/-- Kähler compatibility of the action-angle blocks: `g₄ * J₄ = ω₄` for every invertible
matrix `G`. -/
theorem toricBlockMetric_mul_almostComplex {G : Matrix n n ℝ} (hG : IsUnit G.det) :
    toricBlockMetric G * toricBlockAlmostComplex G = toricBlockSymplectic := by
  rw [toricBlockMetric, toricBlockAlmostComplex, toricBlockSymplectic,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
    Matrix.mul_nonsing_inv G hG, Matrix.nonsing_inv_mul G hG, neg_zero]

end ToricBlockAlgebra

section PolytopeAlmostComplex

/-- The `2 × 2` polytope almost complex structure `J_Σ = (√(det G))⁻¹ J₀ G` induced by a
`2 × 2` matrix `G`, where `J₀ = [[0, -1], [1, 0]]`. When `G` is symmetric positive definite,
`J_Σ` is a positively oriented `G`-orthogonal complex structure on `ℝ²`. -/
def polytopeAlmostComplex (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt G.det)⁻¹ • Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -G 1 0
    | 0, 1 => -G 1 1
    | 1, 0 => G 0 0
    | 1, 1 => G 0 1

@[simp, grind =]
theorem polytopeAlmostComplex_zero_zero (G : Matrix (Fin 2) (Fin 2) ℝ) :
    polytopeAlmostComplex G 0 0 = (Real.sqrt G.det)⁻¹ * (-G 1 0) := (rfl)

@[simp, grind =]
theorem polytopeAlmostComplex_zero_one (G : Matrix (Fin 2) (Fin 2) ℝ) :
    polytopeAlmostComplex G 0 1 = (Real.sqrt G.det)⁻¹ * (-G 1 1) := (rfl)

@[simp, grind =]
theorem polytopeAlmostComplex_one_zero (G : Matrix (Fin 2) (Fin 2) ℝ) :
    polytopeAlmostComplex G 1 0 = (Real.sqrt G.det)⁻¹ * G 0 0 := (rfl)

@[simp, grind =]
theorem polytopeAlmostComplex_one_one (G : Matrix (Fin 2) (Fin 2) ℝ) :
    polytopeAlmostComplex G 1 1 = (Real.sqrt G.det)⁻¹ * G 0 1 := (rfl)

private theorem posDef_fin_two_symm {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) :
    G 1 0 = G 0 1 := by
  have h := congr_fun₂ (by simpa [Matrix.IsHermitian] using hG.isHermitian : Gᵀ = G) 0 1
  simpa [Matrix.transpose_apply] using h

private def stdSymplecticTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0

private theorem polytopeAlmostComplex_eq_smul_mul (G : Matrix (Fin 2) (Fin 2) ℝ) :
    polytopeAlmostComplex G = (Real.sqrt G.det)⁻¹ • (stdSymplecticTwo * G) := by
  ext i j
  rw [polytopeAlmostComplex, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [stdSymplecticTwo]

private theorem stdSymplecticTwo_mul_sq {G : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : G 1 0 = G 0 1) :
    (stdSymplecticTwo * G) * (stdSymplecticTwo * G) =
      (-G.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;> simp [stdSymplecticTwo, hsymm] <;> ring

/-- For every `2 × 2` positive definite matrix `G`, `(polytopeAlmostComplex G)² = -1`. -/
theorem polytopeAlmostComplex_sq {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) :
    polytopeAlmostComplex G ^ 2 = -1 := by
  have hdet : 0 < G.det := hG.det_pos
  rw [pow_two, polytopeAlmostComplex_eq_smul_mul, smul_mul_smul_comm,
    stdSymplecticTwo_mul_sq (posDef_fin_two_symm hG), smul_smul]
  have hc : (Real.sqrt G.det)⁻¹ * (Real.sqrt G.det)⁻¹ * -G.det = -1 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt hdet.le, mul_neg, inv_mul_cancel₀ hdet.ne']
  rw [hc, neg_one_smul]

/-- For every `2 × 2` positive definite matrix `G`, `polytopeAlmostComplex G` preserves `G`. -/
theorem polytopeAlmostComplex_orthogonal {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) :
    (polytopeAlmostComplex G)ᵀ * G * polytopeAlmostComplex G = G := by
  have hdet : 0 < G.det := hG.det_pos
  have hGsymm : Gᵀ = G := by simpa [Matrix.IsHermitian] using hG.isHermitian
  have hJskew : stdSymplecticTwoᵀ = -stdSymplecticTwo := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [stdSymplecticTwo]
  have hcore : (stdSymplecticTwo * G)ᵀ * G * (stdSymplecticTwo * G) = G.det • G := by
    rw [Matrix.transpose_mul, hGsymm, hJskew, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_assoc G, Matrix.mul_assoc G,
      stdSymplecticTwo_mul_sq (posDef_fin_two_symm hG), Matrix.mul_smul, Matrix.mul_one,
      neg_smul, neg_neg]
  rw [polytopeAlmostComplex_eq_smul_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hcore, smul_smul]
  have hc : (Real.sqrt G.det)⁻¹ * (Real.sqrt G.det)⁻¹ * G.det = 1 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt hdet.le, inv_mul_cancel₀ hdet.ne']
  rw [hc, one_smul]

/-- For every `2 × 2` positive definite matrix `G`, `polytopeAlmostComplex G` has
determinant `1`. -/
theorem polytopeAlmostComplex_det {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) :
    (polytopeAlmostComplex G).det = 1 := by
  have hdet : 0 < G.det := hG.det_pos
  have hJdet : stdSymplecticTwo.det = 1 := by
    rw [Matrix.det_fin_two]; simp [stdSymplecticTwo]
  rw [polytopeAlmostComplex_eq_smul_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    hJdet, one_mul, inv_pow, Real.sq_sqrt hdet.le, inv_mul_cancel₀ hdet.ne']

/-- For every `2 × 2` positive definite matrix `G`, `polytopeAlmostComplex G` is trace-free. -/
theorem polytopeAlmostComplex_trace {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) :
    (polytopeAlmostComplex G).trace = 0 := by
  rw [Matrix.trace_fin_two, polytopeAlmostComplex_zero_zero, polytopeAlmostComplex_one_one,
    posDef_fin_two_symm hG]
  ring

end PolytopeAlmostComplex

/-! ### Section 2: Volumetric Isothermal Coordinates & Toric Gram Matrix -/

section VolumetricIsothermal

/-- The conformal factor `A.det / x` in volumetric isothermal coordinates with radial coordinate `x`
and `2 × 2` Jacobian `A`. -/
def volumetricMetricFactor (x : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A.det / x

@[simp, grind =]
theorem volumetricMetricFactor_one (x : ℝ) :
    volumetricMetricFactor x 1 = x⁻¹ := by
  rw [volumetricMetricFactor, Matrix.det_one, one_div]

/-- The `2 × 2` torus-fiber Gram matrix `(x / A.det) • (A * Aᵀ)` in volumetric isothermal
coordinates. -/
def volumetricFiberGram (x : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (x / A.det) • (A * Aᵀ)

@[simp, grind =]
theorem volumetricFiberGram_apply (x : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    volumetricFiberGram x A i j = (x / A.det) * (A * Aᵀ) i j := (rfl)

/-- The volumetric metric factor is strictly positive when `x > 0` and `A.det > 0`. -/
theorem volumetricMetricFactor_pos {x : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hx : 0 < x) (hA : 0 < A.det) : 0 < volumetricMetricFactor x A :=
  div_pos hA hx

/-- The volumetric fiber Gram matrix is positive definite when `x > 0` and `A.det > 0`. -/
theorem volumetricFiberGram_posDef {x : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hx : 0 < x) (hA : 0 < A.det) : (volumetricFiberGram x A).PosDef := by
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.ne')
  have hAAt : (A * Aᵀ).PosDef := by
    have h := Matrix.PosDef.mul_conjTranspose_self A (Matrix.vecMul_injective_of_isUnit hunit)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [volumetricFiberGram]
  exact hAAt.smul (div_pos hx hA)

/-- The determinant of the `2 × 2` volumetric fiber Gram matrix equals `x²` when `A.det ≠ 0`. -/
theorem volumetricFiberGram_det {x : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    (volumetricFiberGram x A).det = x ^ 2 := by
  rw [volumetricFiberGram, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_transpose]
  field_simp [hA]

/-- Conformal inverse-Gram pullback identity: `Aᵀ * (volumetricFiberGram x A)⁻¹ * A` equals
`(volumetricMetricFactor x A) • 1` whenever `x ≠ 0` and `A.det ≠ 0`. -/
theorem volumetricFiberGram_inv_pullback {x : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hx : x ≠ 0) (hA : A.det ≠ 0) :
    Aᵀ * (volumetricFiberGram x A)⁻¹ * A = (volumetricMetricFactor x A) • 1 := by
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAtunit : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  have hAAtunit : IsUnit (A * Aᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact hAunit.mul hAunit
  have hinv : (volumetricFiberGram x A)⁻¹ = (A.det / x) • (A * Aᵀ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [volumetricFiberGram, smul_mul_smul_comm, Matrix.mul_nonsing_inv (A * Aᵀ) hAAtunit]
    have hc : x / A.det * (A.det / x) = 1 := by field_simp [hx, hA]
    rw [hc, one_smul]
  rw [hinv, Matrix.mul_inv_rev, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_assoc Aᵀ⁻¹, Matrix.nonsing_inv_mul A hAunit, Matrix.mul_one,
    Matrix.mul_nonsing_inv Aᵀ hAtunit, volumetricMetricFactor]

/-- Volume density identity: `(volumetricMetricFactor x A) * √(det (volumetricFiberGram x A))`
recovers `A.det` when `x > 0` and `A.det ≠ 0`. -/
theorem volumetricVolumeDensity {x : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hx : 0 < x) (hA : A.det ≠ 0) :
    volumetricMetricFactor x A * Real.sqrt (volumetricFiberGram x A).det = A.det := by
  rw [volumetricFiberGram_det hA, Real.sqrt_sq hx.le, volumetricMetricFactor,
    div_mul_cancel₀ _ hx.ne']

end VolumetricIsothermal

/-! ### Section 3: Half-Plane Moment PDE Operator & Weinstein–Darboux Lift -/

section HalfPlaneMomentPDE

/-- The linear second-order half-plane moment operator
`L[φ](x, y) = x (φ_xx + φ_yy) - φ_x` on `ℝ × ℝ`. -/
def halfPlaneMomentOp (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * (deriv (fun t ↦ deriv (fun s ↦ φ (s, p.2)) t) p.1 +
    deriv (fun t ↦ deriv (fun s ↦ φ (p.1, s)) t) p.2) -
    deriv (fun s ↦ φ (s, p.2)) p.1

/-- A real function `φ` on `ℝ × ℝ` solves the half-plane moment equation on `U` if `φ` is `C²`
on `U` and `halfPlaneMomentOp φ p = 0` for all `p ∈ U`. -/
def IsHalfPlaneMomentSol (U : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ U ∧ ∀ p ∈ U, halfPlaneMomentOp φ p = 0

/-- Characterization of `IsHalfPlaneMomentSol`. -/
theorem isHalfPlaneMomentSol_iff (U : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) :
    IsHalfPlaneMomentSol U φ ↔ ContDiffOn ℝ 2 φ U ∧ ∀ p ∈ U, halfPlaneMomentOp φ p = 0 :=
  Iff.rfl

/-- A half-plane moment solution on `U` is `C²` on `U`. -/
theorem IsHalfPlaneMomentSol.contDiffOn {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (h : IsHalfPlaneMomentSol U φ) : ContDiffOn ℝ 2 φ U :=
  h.1

/-- A half-plane moment solution on `U` satisfies `halfPlaneMomentOp φ p = 0` at every `p ∈ U`. -/
theorem IsHalfPlaneMomentSol.halfPlaneMomentOp_eq_zero {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (h : IsHalfPlaneMomentSol U φ) {p : ℝ × ℝ} (hp : p ∈ U) :
    halfPlaneMomentOp φ p = 0 :=
  h.2 p hp

private theorem contDiffAt_slice_fst {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) : ContDiffAt ℝ 2 (fun s ↦ φ (s, p.2)) p.1 :=
  hφ.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem contDiffAt_slice_snd {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) : ContDiffAt ℝ 2 (fun s ↦ φ (p.1, s)) p.2 :=
  hφ.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

private theorem eventually_differentiableAt_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
  (hf.eventually (by decide)).mono fun _ ht ↦ ht.differentiableAt (by simp)

private theorem differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by decide)).differentiableAt (by simp)

private theorem deriv_deriv_add_of_contDiffAt_two {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (fun t ↦ deriv (fun s ↦ f s + g s) t) x =
      deriv (deriv f) x + deriv (deriv g) x := by
  have hev : (fun t ↦ deriv (fun s ↦ f s + g s) t) =ᶠ[𝓝 x]
      (fun t ↦ deriv f t + deriv g t) :=
    ((eventually_differentiableAt_of_contDiffAt_two hf).and
      (eventually_differentiableAt_of_contDiffAt_two hg)).mono fun t ⟨hft, hgt⟩ ↦
      deriv_fun_add hft hgt
  rw [hev.deriv_eq, deriv_fun_add (differentiableAt_deriv_of_contDiffAt_two hf)
    (differentiableAt_deriv_of_contDiffAt_two hg)]

private theorem deriv_deriv_const_mul_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (fun t ↦ deriv (fun s ↦ a * f s) t) x = a * deriv (deriv f) x := by
  have hev : (fun t ↦ deriv (fun s ↦ a * f s) t) =ᶠ[𝓝 x] (fun t ↦ a * deriv f t) :=
    (eventually_differentiableAt_of_contDiffAt_two hf).mono fun t hft ↦
      deriv_const_mul a hft
  rw [hev.deriv_eq, deriv_const_mul a (differentiableAt_deriv_of_contDiffAt_two hf)]

/-- Every constant function lies in the kernel of `halfPlaneMomentOp`. -/
@[simp]
theorem halfPlaneMomentOp_const (c : ℝ) (p : ℝ × ℝ) :
    halfPlaneMomentOp (fun _ ↦ c) p = 0 := by
  simp [halfPlaneMomentOp]

/-- Pointwise additivity of `halfPlaneMomentOp` on `C²` functions. -/
theorem halfPlaneMomentOp_add {φ₁ φ₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h₁ : ContDiffAt ℝ 2 φ₁ p) (h₂ : ContDiffAt ℝ 2 φ₂ p) :
    halfPlaneMomentOp (fun q ↦ φ₁ q + φ₂ q) p =
      halfPlaneMomentOp φ₁ p + halfPlaneMomentOp φ₂ p := by
  have hx₁ := contDiffAt_slice_fst h₁
  have hx₂ := contDiffAt_slice_fst h₂
  have hy₁ := contDiffAt_slice_snd h₁
  have hy₂ := contDiffAt_slice_snd h₂
  rw [halfPlaneMomentOp, halfPlaneMomentOp, halfPlaneMomentOp,
    deriv_deriv_add_of_contDiffAt_two hx₁ hx₂,
    deriv_deriv_add_of_contDiffAt_two hy₁ hy₂,
    deriv_fun_add (hx₁.differentiableAt (by simp)) (hx₂.differentiableAt (by simp))]
  ring

/-- Pointwise homogeneity of `halfPlaneMomentOp` on `C²` functions. -/
theorem halfPlaneMomentOp_const_mul {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (a : ℝ)
    (hφ : ContDiffAt ℝ 2 φ p) :
    halfPlaneMomentOp (fun q ↦ a * φ q) p = a * halfPlaneMomentOp φ p := by
  have hx := contDiffAt_slice_fst hφ
  have hy := contDiffAt_slice_snd hφ
  rw [halfPlaneMomentOp, halfPlaneMomentOp,
    deriv_deriv_const_mul_of_contDiffAt_two a hx,
    deriv_deriv_const_mul_of_contDiffAt_two a hy,
    deriv_const_mul a (hx.differentiableAt (by simp))]
  ring

/-- Pointwise affine-combination formula for `halfPlaneMomentOp` on `C²` functions. -/
theorem halfPlaneMomentOp_affine {φ₁ φ₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (a b c : ℝ)
    (h₁ : ContDiffAt ℝ 2 φ₁ p) (h₂ : ContDiffAt ℝ 2 φ₂ p) :
    halfPlaneMomentOp (fun q ↦ a * φ₁ q + b * φ₂ q + c) p =
      a * halfPlaneMomentOp φ₁ p + b * halfPlaneMomentOp φ₂ p := by
  have h1a : ContDiffAt ℝ 2 (fun q ↦ a * φ₁ q) p := contDiffAt_const.mul h₁
  have h2b : ContDiffAt ℝ 2 (fun q ↦ b * φ₂ q) p := contDiffAt_const.mul h₂
  rw [halfPlaneMomentOp_add (h1a.add h2b) contDiffAt_const, halfPlaneMomentOp_const, add_zero,
    halfPlaneMomentOp_add h1a h2b, halfPlaneMomentOp_const_mul a h₁,
    halfPlaneMomentOp_const_mul b h₂]

/-- Solutions of the half-plane moment equation on an open set `U` are closed under affine
combinations. -/
theorem IsHalfPlaneMomentSol.affine_comb {U : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hsol₁ : IsHalfPlaneMomentSol U φ₁)
    (hsol₂ : IsHalfPlaneMomentSol U φ₂) (a b c : ℝ) :
    IsHalfPlaneMomentSol U (fun p ↦ a * φ₁ p + b * φ₂ p + c) := by
  refine ⟨((contDiffOn_const.mul hsol₁.contDiffOn).add
    (contDiffOn_const.mul hsol₂.contDiffOn)).add contDiffOn_const, fun p hp ↦ ?_⟩
  rw [halfPlaneMomentOp_affine a b c (hsol₁.contDiffOn.contDiffAt (hU.mem_nhds hp))
    (hsol₂.contDiffOn.contDiffAt (hU.mem_nhds hp)),
    hsol₁.halfPlaneMomentOp_eq_zero hp, hsol₂.halfPlaneMomentOp_eq_zero hp]
  ring

/-- Every constant function is a solution of the half-plane moment equation on any set `U`. -/
theorem isHalfPlaneMomentSol_const (U : Set (ℝ × ℝ)) (c : ℝ) :
    IsHalfPlaneMomentSol U (fun _ ↦ c) :=
  ⟨contDiffOn_const, fun p _ ↦ halfPlaneMomentOp_const c p⟩

/-- The linear function `(x, y) ↦ y` solves the half-plane moment equation on any set `U`. -/
theorem isHalfPlaneMomentSol_snd (U : Set (ℝ × ℝ)) :
    IsHalfPlaneMomentSol U (fun p ↦ p.2) :=
  ⟨contDiff_snd.contDiffOn, fun p _ ↦ by simp [halfPlaneMomentOp]⟩

/-- The quadratic function `(x, y) ↦ x²` solves the half-plane moment equation on any set `U`. -/
theorem isHalfPlaneMomentSol_fst_sq (U : Set (ℝ × ℝ)) :
    IsHalfPlaneMomentSol U (fun p ↦ p.1 ^ 2) := by
  refine ⟨(contDiff_fst.pow 2).contDiffOn, fun p _ ↦ ?_⟩
  have h1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ s ^ 2) t) = fun t ↦ 2 * t := by
    funext t; simp
  have h2 : deriv (fun t : ℝ ↦ 2 * t) p.1 = 2 := by simp
  rw [halfPlaneMomentOp]
  simp only [deriv_const', add_zero]
  rw [h1, h2, congr_fun h1 p.1]
  ring

/-- The cubic function `(x, y) ↦ y * x²` solves the half-plane moment equation on any set `U`. -/
theorem isHalfPlaneMomentSol_snd_mul_fst_sq (U : Set (ℝ × ℝ)) :
    IsHalfPlaneMomentSol U (fun p ↦ p.2 * p.1 ^ 2) := by
  refine ⟨(contDiff_snd.mul (contDiff_fst.pow 2)).contDiffOn, fun p _ ↦ ?_⟩
  have h1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ p.2 * s ^ 2) t) = fun t ↦ 2 * p.2 * t := by
    funext t
    have hd : HasDerivAt (fun s : ℝ ↦ p.2 * s ^ 2) (p.2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul p.2
    rw [hd.deriv]; ring
  have h2 : deriv (fun t : ℝ ↦ 2 * p.2 * t) p.1 = 2 * p.2 := by simp
  have h3 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ s * p.1 ^ 2) t) = fun _ ↦ p.1 ^ 2 := by
    funext t; simp
  rw [halfPlaneMomentOp, h1, h2, h3, deriv_const', add_zero, congr_fun h1 p.1]
  ring

private theorem hasDerivAt_sqrt_sq_add_const {a t : ℝ} (hpos : 0 < t ^ 2 + a) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + a)) (t / Real.sqrt (t ^ 2 + a)) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ s ^ 2 + a) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const a
  convert hinner.sqrt hpos.ne' using 1
  field_simp [Real.sqrt_ne_zero'.mpr hpos]

/-- For every boundary shift `y₀ : ℝ`, the shifted radial potential
`(x, y) ↦ √(x² + (y - y₀)²)` solves the half-plane moment equation on `{p | 0 < p.1}`. -/
theorem isHalfPlaneMomentSol_sqrt_sq_add_sub_sq (y₀ : ℝ) :
    IsHalfPlaneMomentSol {p : ℝ × ℝ | 0 < p.1}
      (fun p ↦ Real.sqrt (p.1 ^ 2 + (p.2 - y₀) ^ 2)) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hpos : p.1 ^ 2 + (p.2 - y₀) ^ 2 ≠ 0 := by have : 0 < p.1 := hp; positivity
    exact (((contDiffAt_fst.pow 2).add
      ((contDiffAt_snd.sub contDiffAt_const).pow 2)).sqrt hpos).contDiffWithinAt
  · have hx : 0 < p.1 := hp
    have hrad : 0 < p.1 ^ 2 + (p.2 - y₀) ^ 2 := by positivity
    have hrad_ne : Real.sqrt (p.1 ^ 2 + (p.2 - y₀) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hrad
    have hsqrt_sq : (Real.sqrt (p.1 ^ 2 + (p.2 - y₀) ^ 2)) ^ 2 = p.1 ^ 2 + (p.2 - y₀) ^ 2 :=
      Real.sq_sqrt hrad.le
    have hdx1 : deriv (fun s : ℝ ↦ Real.sqrt (s ^ 2 + (p.2 - y₀) ^ 2)) p.1 =
        p.1 / Real.sqrt (p.1 ^ 2 + (p.2 - y₀) ^ 2) :=
      (hasDerivAt_sqrt_sq_add_const hrad).deriv
    have hdx_ev :
        (fun t ↦ deriv (fun s : ℝ ↦ Real.sqrt (s ^ 2 + (p.2 - y₀) ^ 2)) t) =ᶠ[𝓝 p.1]
          fun t ↦ t / Real.sqrt (t ^ 2 + (p.2 - y₀) ^ 2) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)) fun t ht ↦ by
        have ht' : 0 < t := ht
        exact (hasDerivAt_sqrt_sq_add_const (by positivity : 0 < t ^ 2 + (p.2 - y₀) ^ 2)).deriv
    have hdx2 : deriv (fun t ↦ deriv (fun s : ℝ ↦ Real.sqrt (s ^ 2 + (p.2 - y₀) ^ 2)) t) p.1 =
        (p.2 - y₀) ^ 2 / (Real.sqrt (p.1 ^ 2 + (p.2 - y₀) ^ 2)) ^ 3 := by
      have hd := (hasDerivAt_id' p.1).fun_div (hasDerivAt_sqrt_sq_add_const hrad) hrad_ne
      rw [hdx_ev.deriv_eq, hd.deriv]
      field_simp [hrad_ne]
      nlinarith [hsqrt_sq]
    have hdy2 : deriv (fun t ↦ deriv (fun s : ℝ ↦ Real.sqrt (p.1 ^ 2 + (s - y₀) ^ 2)) t) p.2 =
        p.1 ^ 2 / (Real.sqrt (p.1 ^ 2 + (p.2 - y₀) ^ 2)) ^ 3 := by
      have hshift : (fun t ↦ deriv (fun s : ℝ ↦ Real.sqrt (p.1 ^ 2 + (s - y₀) ^ 2)) t) =
          fun t ↦ (t - y₀) / Real.sqrt ((t - y₀) ^ 2 + p.1 ^ 2) := by
        funext t
        have heq : (fun s : ℝ ↦ Real.sqrt (p.1 ^ 2 + (s - y₀) ^ 2)) =
            fun s ↦ Real.sqrt ((s - y₀) ^ 2 + p.1 ^ 2) := by funext s; rw [add_comm]
        rw [heq]
        have hd := (hasDerivAt_sqrt_sq_add_const
          (by positivity : 0 < (t - y₀) ^ 2 + p.1 ^ 2)).comp t ((hasDerivAt_id t).sub_const y₀)
        simpa [Function.comp_def] using hd.deriv
      rw [hshift]
      have hpos' : 0 < (p.2 - y₀) ^ 2 + p.1 ^ 2 := by positivity
      have hd_outer := (hasDerivAt_id' (p.2 - y₀)).fun_div
        (hasDerivAt_sqrt_sq_add_const hpos') (Real.sqrt_ne_zero'.mpr hpos')
      have hd_comp := hd_outer.comp p.2 ((hasDerivAt_id p.2).sub_const y₀)
      have hcomp_deriv :
          deriv (fun t ↦ (t - y₀) / Real.sqrt ((t - y₀) ^ 2 + p.1 ^ 2)) p.2 = _ :=
        hd_comp.deriv
      rw [hcomp_deriv, mul_one, add_comm ((p.2 - y₀) ^ 2) (p.1 ^ 2)]
      field_simp [hrad_ne]
      nlinarith [hsqrt_sq]
    rw [halfPlaneMomentOp, hdx1, hdx2, hdy2]
    field_simp [hrad_ne]
    nlinarith [hsqrt_sq]

/-- The fundamental radial solution `(x, y) ↦ √(x² + y²)` solves the half-plane moment
equation on `{p : ℝ × ℝ | 0 < p.1}`. -/
theorem isHalfPlaneMomentSol_sqrt_sq_add_sq :
    IsHalfPlaneMomentSol {p : ℝ × ℝ | 0 < p.1} (fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
  simpa only [sub_zero] using isHalfPlaneMomentSol_sqrt_sq_add_sub_sq 0

/-- The fundamental upper-ray solution `(x, y) ↦ √(x² + y²) + y` solves the half-plane moment
equation on `{p : ℝ × ℝ | 0 < p.1}`. -/
theorem isHalfPlaneMomentSol_sqrt_sq_add_sq_add_snd :
    IsHalfPlaneMomentSol {p : ℝ × ℝ | 0 < p.1}
      (fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + p.2) := by
  have h := IsHalfPlaneMomentSol.affine_comb (isOpen_lt continuous_const continuous_fst)
    isHalfPlaneMomentSol_sqrt_sq_add_sq (isHalfPlaneMomentSol_snd _) 1 1 0
  simpa only [one_mul, add_zero] using h

/-- The fundamental lower-ray solution `(x, y) ↦ √(x² + y²) - y` solves the half-plane moment
equation on `{p : ℝ × ℝ | 0 < p.1}`. -/
theorem isHalfPlaneMomentSol_sqrt_sq_add_sq_sub_snd :
    IsHalfPlaneMomentSol {p : ℝ × ℝ | 0 < p.1}
      (fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.2) := by
  have h := IsHalfPlaneMomentSol.affine_comb (isOpen_lt continuous_const continuous_fst)
    isHalfPlaneMomentSol_sqrt_sq_add_sq (isHalfPlaneMomentSol_snd _) 1 (-1) 0
  simpa only [one_mul, neg_one_mul, add_zero, ← sub_eq_add_neg] using h

/-- **Weinstein–Darboux 5D Axisymmetric Harmonic Conjugation**: for any `C²` function `ψ` at
`p = (x, y)` with `x ≠ 0`, setting `φ(x, y) = x² ψ(x, y)` conjugates the half-plane moment
operator to the 5-dimensional axisymmetric Laplacian:
`L[x² ψ](x, y) = x³ (ψ_xx + (3 / x) ψ_x + ψ_yy)`. -/
theorem halfPlaneMomentOp_fst_sq_mul {ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p.1 ≠ 0) (hψ : ContDiffAt ℝ 2 ψ p) :
    halfPlaneMomentOp (fun q ↦ q.1 ^ 2 * ψ q) p =
      p.1 ^ 3 * (deriv (fun t ↦ deriv (fun s ↦ ψ (s, p.2)) t) p.1 +
        (3 / p.1) * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        deriv (fun t ↦ deriv (fun s ↦ ψ (p.1, s)) t) p.2) := by
  have hx := contDiffAt_slice_fst hψ
  have hy := contDiffAt_slice_snd hψ
  set fx : ℝ → ℝ := fun s ↦ ψ (s, p.2)
  have hfx_ev := eventually_differentiableAt_of_contDiffAt_two hx
  have hfx_at : DifferentiableAt ℝ fx p.1 := hx.differentiableAt (by simp)
  have hdfx_at : DifferentiableAt ℝ (deriv fx) p.1 := differentiableAt_deriv_of_contDiffAt_two hx
  have hmul_first : ∀ t, DifferentiableAt ℝ fx t →
      deriv (fun s : ℝ ↦ s ^ 2 * fx s) t = 2 * t * fx t + t ^ 2 * deriv fx t := by
    intro t ht
    simpa [pow_one] using ((hasDerivAt_pow 2 t).fun_mul ht.hasDerivAt).deriv
  have hdx1 := hmul_first p.1 hfx_at
  have hdx_ev : (fun t ↦ deriv (fun s : ℝ ↦ s ^ 2 * fx s) t) =ᶠ[𝓝 p.1]
      fun t ↦ 2 * t * fx t + t ^ 2 * deriv fx t := hfx_ev.mono fun t ht ↦ hmul_first t ht
  have hdx2 : deriv (fun t ↦ deriv (fun s : ℝ ↦ s ^ 2 * fx s) t) p.1 =
      2 * fx p.1 + 4 * p.1 * deriv fx p.1 + p.1 ^ 2 * deriv (deriv fx) p.1 := by
    rw [hdx_ev.deriv_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 p.1 := by
      simpa using (hasDerivAt_id p.1).const_mul (2 : ℝ)
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t * fx t)
        (2 * fx p.1 + 2 * p.1 * deriv fx p.1) p.1 := by
      convert hlin.fun_mul hfx_at.hasDerivAt using 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * deriv fx t)
        (2 * p.1 * deriv fx p.1 + p.1 ^ 2 * deriv (deriv fx) p.1) p.1 := by
      convert (hasDerivAt_pow 2 p.1).fun_mul hdfx_at.hasDerivAt using 1; ring
    rw [(hd1.fun_add hd2).deriv]
    ring
  have hdy2 : deriv (fun t ↦ deriv (fun s : ℝ ↦ p.1 ^ 2 * ψ (p.1, s)) t) p.2 =
      p.1 ^ 2 * deriv (fun t ↦ deriv (fun s ↦ ψ (p.1, s)) t) p.2 :=
    deriv_deriv_const_mul_of_contDiffAt_two (p.1 ^ 2) hy
  rw [halfPlaneMomentOp]
  change p.1 * (deriv (fun t ↦ deriv (fun s : ℝ ↦ s ^ 2 * fx s) t) p.1 +
      deriv (fun t ↦ deriv (fun s : ℝ ↦ p.1 ^ 2 * ψ (p.1, s)) t) p.2) -
      deriv (fun s : ℝ ↦ s ^ 2 * fx s) p.1 = _
  rw [hdx1, hdx2, hdy2]
  field_simp [hp]
  ring

/-- On any open subset `U` of `{p | 0 < p.1}`, a `C²` function `ψ` produces a half-plane
moment solution `φ(x, y) = x² ψ(x, y)` if and only if `ψ` is 5D axisymmetric harmonic. -/
theorem isHalfPlaneMomentSol_fst_sq_mul_iff {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hpos : ∀ p ∈ U, 0 < p.1) (hψ : ContDiffOn ℝ 2 ψ U) :
    IsHalfPlaneMomentSol U (fun p ↦ p.1 ^ 2 * ψ p) ↔
      ∀ p ∈ U, deriv (fun t ↦ deriv (fun s ↦ ψ (s, p.2)) t) p.1 +
        (3 / p.1) * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        deriv (fun t ↦ deriv (fun s ↦ ψ (p.1, s)) t) p.2 = 0 := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ ⟨(contDiff_fst.pow 2).contDiffOn.mul hψ, fun p hp ↦ ?_⟩⟩
  · have hx : p.1 ≠ 0 := (hpos p hp).ne'
    have hzero := h.halfPlaneMomentOp_eq_zero hp
    rw [halfPlaneMomentOp_fst_sq_mul hx (hψ.contDiffAt (hU.mem_nhds hp))] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 3 hx)
  · have hx : p.1 ≠ 0 := (hpos p hp).ne'
    rw [halfPlaneMomentOp_fst_sq_mul hx (hψ.contDiffAt (hU.mem_nhds hp)), h p hp, mul_zero]

end HalfPlaneMomentPDE

/-! ### Section 4: 4D Scalar-Flat Hermitian Curvature & Anti-Self-Dual Ricci 2-Form Algebra -/

section ScalarFlatHermitianCurvature

/-- The standard orthogonal almost complex structure `J₀` on `EuclideanSpace ℝ (Fin 4)` sending
`(e₀, e₁, e₂, e₃) ↦ (e₁, -e₀, e₃, -e₂)`, i.e.
`(v₀, v₁, v₂, v₃) ↦ (-v₁, v₀, -v₃, v₂)`. -/
def stdAlmostComplexFour : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := WithLp.toLp 2 fun i : Fin 4 ↦
    match i with
    | 0 => -v 1
    | 1 => v 0
    | 2 => -v 3
    | 3 => v 2
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem stdAlmostComplexFour_apply_zero (v : EuclideanSpace ℝ (Fin 4)) :
    stdAlmostComplexFour v 0 = -v 1 := (rfl)

@[simp, grind =]
theorem stdAlmostComplexFour_apply_one (v : EuclideanSpace ℝ (Fin 4)) :
    stdAlmostComplexFour v 1 = v 0 := (rfl)

@[simp, grind =]
theorem stdAlmostComplexFour_apply_two (v : EuclideanSpace ℝ (Fin 4)) :
    stdAlmostComplexFour v 2 = -v 3 := (rfl)

@[simp, grind =]
theorem stdAlmostComplexFour_apply_three (v : EuclideanSpace ℝ (Fin 4)) :
    stdAlmostComplexFour v 3 = v 2 := (rfl)

/-- `J₀` satisfies `J₀ (J₀ v) = -v`. -/
@[simp, grind =]
theorem stdAlmostComplexFour_apply_apply (v : EuclideanSpace ℝ (Fin 4)) :
    stdAlmostComplexFour (stdAlmostComplexFour v) = -v := by
  ext i; fin_cases i <;> simp

/-- `J₀` preserves the standard Euclidean inner product on `ℝ⁴`. -/
@[simp, grind =]
theorem inner_stdAlmostComplexFour (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪stdAlmostComplexFour u, stdAlmostComplexFour v⟫ = ⟪u, v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four,
    stdAlmostComplexFour_apply_zero, stdAlmostComplexFour_apply_one,
    stdAlmostComplexFour_apply_two, stdAlmostComplexFour_apply_three]
  ring

/-- Action of `J₀` on the first standard basis vector: `J₀ e₀ = e₁`. -/
theorem stdAlmostComplexFour_basisFun_zero :
    stdAlmostComplexFour (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
      EuclideanSpace.basisFun (Fin 4) ℝ 1 := by ext i; fin_cases i <;> simp

/-- Action of `J₀` on the second standard basis vector: `J₀ e₁ = -e₀`. -/
theorem stdAlmostComplexFour_basisFun_one :
    stdAlmostComplexFour (EuclideanSpace.basisFun (Fin 4) ℝ 1) =
      -EuclideanSpace.basisFun (Fin 4) ℝ 0 := by ext i; fin_cases i <;> simp

/-- Action of `J₀` on the third standard basis vector: `J₀ e₂ = e₃`. -/
theorem stdAlmostComplexFour_basisFun_two :
    stdAlmostComplexFour (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
      EuclideanSpace.basisFun (Fin 4) ℝ 3 := by ext i; fin_cases i <;> simp

/-- Action of `J₀` on the fourth standard basis vector: `J₀ e₃ = -e₂`. -/
theorem stdAlmostComplexFour_basisFun_three :
    stdAlmostComplexFour (EuclideanSpace.basisFun (Fin 4) ℝ 3) =
      -EuclideanSpace.basisFun (Fin 4) ℝ 2 := by ext i; fin_cases i <;> simp

/-- The standard orientation on `EuclideanSpace ℝ (Fin 4)` induced by
`EuclideanSpace.basisFun`. -/
def stdOrientationFour : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4) :=
  ExteriorCalculus.stdOrientation 4

/-- The canonical Hodge star `⋆ : Λ²(ℝ⁴) ≃ₗ Λ²(ℝ⁴)` on `EuclideanSpace ℝ (Fin 4)` for
its standard Euclidean metric and orientation. -/
def stdHodgeStarFour :
    (EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) :=
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩
  stdOrientationFour.formHodgeStar (by simp)

/-- The canonical oriented volume 4-form on `EuclideanSpace ℝ (Fin 4)`. -/
def stdVolumeFormFour : EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ :=
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩
  stdOrientationFour.volumeFormL

/-- Agreement of `stdHodgeStarFour` with `Orientation.formHodgeStar` for any `Fact` witness. -/
theorem stdHodgeStarFour_eq_formHodgeStar
    (hf : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4)) :
    stdHodgeStarFour = @Orientation.formHodgeStar _ _ _ _ _ hf stdOrientationFour 2 2 (by simp) :=
  (rfl)

/-- Agreement of `stdVolumeFormFour` with `Orientation.volumeFormL` for any `Fact` witness. -/
theorem stdVolumeFormFour_eq_volumeFormL
    (hf : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4)) :
    stdVolumeFormFour = @Orientation.volumeFormL _ _ _ _ hf stdOrientationFour := (rfl)

/-- The standard volume form evaluates to `1` on the standard orthonormal basis of `ℝ⁴`. -/
@[simp, grind =]
theorem stdVolumeFormFour_basisFun :
    stdVolumeFormFour (EuclideanSpace.basisFun (Fin 4) ℝ) = 1 := by
  let hf : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩
  rw [stdVolumeFormFour_eq_volumeFormL hf]
  exact stdOrientationFour.volumeFormL_apply_orthonormal (EuclideanSpace.basisFun (Fin 4) ℝ)
    (ExteriorCalculus.stdOrientation_def 4).symm

private theorem hermitian_assoc_diag_zero
    (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4))) (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v)
    (u : EuclideanSpace ℝ (Fin 4)) :
    R (stdAlmostComplexFour u) u = 0 := by
  have h1 : R (stdAlmostComplexFour u) u = -R (stdAlmostComplexFour u) u := by
    calc R (stdAlmostComplexFour u) u
        = R (stdAlmostComplexFour (stdAlmostComplexFour u)) (stdAlmostComplexFour u) :=
          (hJ (stdAlmostComplexFour u) u).symm
      _ = R (-u) (stdAlmostComplexFour u) := by rw [stdAlmostComplexFour_apply_apply]
      _ = -R u (stdAlmostComplexFour u) := by rw [map_neg, LinearMap.neg_apply]
      _ = -R (stdAlmostComplexFour u) u := by rw [hSymm.eq]
  linarith

/-- The alternating 2-form `ρ(u, v) = R(J₀ u, v)` associated to a symmetric `J₀`-invariant
bilinear form `R` on `EuclideanSpace ℝ (Fin 4)`. -/
def hermitianAssocForm (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4)))
    (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v) :
    EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    { toFun := fun v ↦ R (stdAlmostComplexFour (v 0)) (v 1)
      map_update_add' := fun m i x y ↦ by fin_cases i <;> simp [map_add]
      map_update_smul' := fun m i c x ↦ by fin_cases i <;> simp [map_smul]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · change R (stdAlmostComplexFour (v 0)) (v 1) = 0
          have hv' : v 0 = v 1 := hv
          rw [hv']
          exact hermitian_assoc_diag_zero R hSymm hJ (v 1)
        · change R (stdAlmostComplexFour (v 0)) (v 1) = 0
          have hv' : v 1 = v 0 := hv
          rw [hv']
          exact hermitian_assoc_diag_zero R hSymm hJ (v 0)
        · exact (hij rfl).elim }

/-- Evaluation of `hermitianAssocForm` on a pair of vectors. -/
@[simp, grind =]
theorem hermitianAssocForm_apply (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4)))
    (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 4)) :
    hermitianAssocForm R hSymm hJ v = R (stdAlmostComplexFour (v 0)) (v 1) := by
  simp [hermitianAssocForm]

/-- Skew-symmetry of the associated 2-form `ρ(u, v) = R(J₀ u, v)`. -/
theorem hermitianAssocForm_skew (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4)))
    (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v)
    (u v : EuclideanSpace ℝ (Fin 4)) :
    hermitianAssocForm R hSymm hJ ![v, u] = -hermitianAssocForm R hSymm hJ ![u, v] := by
  simp only [hermitianAssocForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc R (stdAlmostComplexFour v) u
      = R (stdAlmostComplexFour (stdAlmostComplexFour v)) (stdAlmostComplexFour u) :=
        (hJ (stdAlmostComplexFour v) u).symm
    _ = R (-v) (stdAlmostComplexFour u) := by rw [stdAlmostComplexFour_apply_apply]
    _ = -R v (stdAlmostComplexFour u) := by rw [map_neg, LinearMap.neg_apply]
    _ = -R (stdAlmostComplexFour u) v := by rw [hSymm.eq]

private theorem sum_powersetCard_fin_four_two (f : Fin 4 → Fin 4 → ℝ) :
    ∑ s : Set.powersetCard (Fin 4) 2,
      f (Set.powersetCard.ofFinEmbEquiv.symm s 0)
        (Set.powersetCard.ofFinEmbEquiv.symm s 1) =
    f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  let eqv : Set.powersetCard (Fin 4) 2 ≃ (Fin 2 ↪o Fin 4) := Set.powersetCard.ofFinEmbEquiv.symm
  have hequiv := Fintype.sum_equiv eqv
    (fun s ↦ f (Set.powersetCard.ofFinEmbEquiv.symm s 0)
      (Set.powersetCard.ofFinEmbEquiv.symm s 1))
    (fun g : Fin 2 ↪o Fin 4 ↦ f (g 0) (g 1)) (fun _ ↦ rfl)
  rw [hequiv]
  let pairEquiv : (Fin 2 ↪o Fin 4) ≃ {p : Fin 4 × Fin 4 // p.1 < p.2} :=
    { toFun := fun g ↦ ⟨(g 0, g 1), g.strictMono (by decide)⟩
      invFun := fun p ↦ OrderEmbedding.ofStrictMono ![p.val.1, p.val.2] (by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p.property])
      left_inv := fun g ↦ by ext k; fin_cases k <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv pairEquiv (fun g : Fin 2 ↪o Fin 4 ↦ f (g 0) (g 1))
    (fun p : {p : Fin 4 × Fin 4 // p.1 < p.2} ↦ f p.val.1 p.val.2) (fun _ ↦ rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) (by simp)
    (fun p ↦ f p.1 p.2)]
  have hfilt : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [hfilt]
  simp
  ring

private theorem hermitian_basis_relations
    (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4))) (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v) :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    R (e 1) (e 1) = R (e 0) (e 0) ∧ R (e 3) (e 3) = R (e 2) (e 2) ∧
    R (e 1) (e 3) = R (e 0) (e 2) ∧ R (e 1) (e 2) = -R (e 0) (e 3) ∧
    R (e 0) (e 1) = 0 ∧ R (e 2) (e 3) = 0 := by
  set e := EuclideanSpace.basisFun (Fin 4) ℝ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hJ (e 0) (e 0)
    rwa [stdAlmostComplexFour_basisFun_zero] at h
  · have h := hJ (e 2) (e 2)
    rwa [stdAlmostComplexFour_basisFun_two] at h
  · have h := hJ (e 0) (e 2)
    rwa [stdAlmostComplexFour_basisFun_zero, stdAlmostComplexFour_basisFun_two] at h
  · have h := hJ (e 0) (e 3)
    rw [stdAlmostComplexFour_basisFun_zero, stdAlmostComplexFour_basisFun_three, map_neg] at h
    linarith
  · have h := hJ (e 0) (e 1)
    rw [stdAlmostComplexFour_basisFun_zero, stdAlmostComplexFour_basisFun_one, map_neg] at h
    linarith [hSymm.eq (e 0) (e 1)]
  · have h := hJ (e 2) (e 3)
    rw [stdAlmostComplexFour_basisFun_two, stdAlmostComplexFour_basisFun_three, map_neg] at h
    linarith [hSymm.eq (e 2) (e 3)]

private theorem stdVolumeFormFour_perm (σ : Equiv.Perm (Fin 4)) :
    stdVolumeFormFour (fun k ↦ EuclideanSpace.basisFun (Fin 4) ℝ (σ k)) =
      (Equiv.Perm.sign σ : ℝ) := by
  have h := stdVolumeFormFour.toAlternatingMap.map_perm (EuclideanSpace.basisFun (Fin 4) ℝ) σ
  change stdVolumeFormFour (fun k ↦ EuclideanSpace.basisFun (Fin 4) ℝ (σ k)) =
    Equiv.Perm.sign σ • stdVolumeFormFour (EuclideanSpace.basisFun (Fin 4) ℝ) at h
  rw [stdVolumeFormFour_basisFun, Units.smul_def, zsmul_eq_mul, mul_one] at h
  exact h

private theorem stdVolumeFormFour_zero_of_eq {v : Fin 4 → Fin 4} {p q : Fin 4}
    (hpq : p ≠ q) (hv : v p = v q) :
    stdVolumeFormFour (fun k ↦ EuclideanSpace.basisFun (Fin 4) ℝ (v k)) = 0 :=
  stdVolumeFormFour.map_eq_zero_of_eq _ (i := p) (j := q) (by simp [hv]) hpq

private theorem stdVolumeFormFour_vec_eval (i j k l : Fin 4) :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    stdVolumeFormFour ![e i, e j, e k, e l] =
      if i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l then 0
      else (if i < j then 1 else -1) * (if i < k then 1 else -1) * (if i < l then 1 else -1) *
        (if j < k then 1 else -1) * (if j < l then 1 else -1) * (if k < l then 1 else -1) := by
  dsimp only
  set e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hvec : ![e i, e j, e k, e l] = fun m ↦ e (![i, j, k, l] m) := by
    ext m; fin_cases m <;> rfl
  rw [hvec]
  by_cases hdup : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l
  · simp only [hdup, ↓reduceIte]
    rcases hdup with rfl | rfl | rfl | rfl | rfl | rfl
    · exact stdVolumeFormFour_zero_of_eq (p := 0) (q := 1) (by decide) rfl
    · exact stdVolumeFormFour_zero_of_eq (p := 0) (q := 2) (by decide) rfl
    · exact stdVolumeFormFour_zero_of_eq (p := 0) (q := 3) (by decide) rfl
    · exact stdVolumeFormFour_zero_of_eq (p := 1) (q := 2) (by decide) rfl
    · exact stdVolumeFormFour_zero_of_eq (p := 1) (q := 3) (by decide) rfl
    · exact stdVolumeFormFour_zero_of_eq (p := 2) (q := 3) (by decide) rfl
  · simp only [hdup, ↓reduceIte]
    have hinj : Function.Injective ![i, j, k, l] := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![i, j, k, l]
      (Finite.injective_iff_bijective.mp hinj)
    have hσ : (fun m ↦ e (![i, j, k, l] m)) = fun m ↦ e (σ m) := rfl
    rw [hσ, stdVolumeFormFour_perm σ]
    have hsign : ∀ a b c d : Fin 4,
        (h : Function.Injective ![a, b, c, d]) →
        (Equiv.Perm.sign (Equiv.ofBijective ![a, b, c, d]
          (Finite.injective_iff_bijective.mp h)) : ℤ) =
        (if a < b then 1 else -1) * (if a < c then 1 else -1) * (if a < d then 1 else -1) *
          (if b < c then 1 else -1) * (if b < d then 1 else -1) *
          (if c < d then 1 else -1) := by
      decide
    have hz := congr_arg (Int.cast (R := ℝ)) (hsign i j k l hinj)
    simpa only [Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_neg] using hz

private theorem stdHodgeStarFour_apply_basisFun
    (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) (a b : Fin 4) :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    stdHodgeStarFour α ![e a, e b] =
      α ![e 0, e 1] * stdVolumeFormFour ![e 0, e 1, e a, e b] +
      α ![e 0, e 2] * stdVolumeFormFour ![e 0, e 2, e a, e b] +
      α ![e 0, e 3] * stdVolumeFormFour ![e 0, e 3, e a, e b] +
      α ![e 1, e 2] * stdVolumeFormFour ![e 1, e 2, e a, e b] +
      α ![e 1, e 3] * stdVolumeFormFour ![e 1, e 3, e a, e b] +
      α ![e 2, e 3] * stdVolumeFormFour ![e 2, e 3, e a, e b] := by
  dsimp only
  let hf : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩
  set e := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [stdHodgeStarFour_eq_formHodgeStar hf]
  rw [Orientation.formHodgeStar_apply_eq_sum stdOrientationFour (by simp) e.toBasis]
  have hdual : (LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (Fin 4)))
      nondegenerate_inner e.toBasis : Fin 4 → EuclideanSpace ℝ (Fin 4)) = e.toBasis := by
    funext i
    apply ext_inner_right ℝ
    intro w
    rw [e.toBasis.inner_dualBasis_left i w, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, e.repr_apply_apply]
  rw [hdual]
  have hterm : ∀ s : Set.powersetCard (Fin 4) 2,
      α (e.toBasis ∘ Set.powersetCard.ofFinEmbEquiv.symm s) *
        stdOrientationFour.volumeForm
          (Fin.append (e.toBasis ∘ Set.powersetCard.ofFinEmbEquiv.symm s) ![e a, e b] ∘
            Fin.cast rfl) =
      α ![e (Set.powersetCard.ofFinEmbEquiv.symm s 0),
          e (Set.powersetCard.ofFinEmbEquiv.symm s 1)] *
        stdVolumeFormFour
          ![e (Set.powersetCard.ofFinEmbEquiv.symm s 0),
            e (Set.powersetCard.ofFinEmbEquiv.symm s 1), e a, e b] := by
    intro s
    rw [stdVolumeFormFour_eq_volumeFormL hf, Orientation.volumeFormL_apply]
    congr 1
    · congr 1; ext k; fin_cases k <;> rfl
    · congr 1; ext k; fin_cases k <;> rfl
  simp_rw [hterm]
  exact sum_powersetCard_fin_four_two fun i j ↦
    α ![e i, e j] * stdVolumeFormFour ![e i, e j, e a, e b]

/-- For every symmetric, `J₀`-invariant, trace-free bilinear form `R` on
`EuclideanSpace ℝ (Fin 4)`, its associated 2-form `ρ(u, v) = R(J₀ u, v)` is anti-self-dual:
`⋆ρ = -ρ`. -/
theorem stdHodgeStarFour_hermitianAssocForm
    (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4))) (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v)
    (hTr : LinearMap.BilinMap.metricTrace R = 0) :
    stdHodgeStarFour (hermitianAssocForm R hSymm hJ) = -hermitianAssocForm R hSymm hJ := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  set ρ := hermitianAssocForm R hSymm hJ
  have htr_sum : R (e 0) (e 0) + R (e 1) (e 1) + R (e 2) (e 2) + R (e 3) (e 3) = 0 := by
    have h := LinearMap.BilinMap.metricTrace_eq_sum R e
    rw [hTr, Fin.sum_univ_four] at h
    linarith
  obtain ⟨hr11, hr33, hr02_13, hr03_12, hr01, hr23⟩ := hermitian_basis_relations R hSymm hJ
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating e.toBasis fun v _ ↦ ?_
  have hv_eq : (fun k : Fin 2 ↦ e.toBasis (v k)) = ![e (v 0), e (v 1)] := by
    ext k; fin_cases k <;> rfl
  change stdHodgeStarFour ρ (fun k ↦ e.toBasis (v k)) = -ρ (fun k ↦ e.toBasis (v k))
  rw [hv_eq, stdHodgeStarFour_apply_basisFun]
  generalize v 0 = a
  generalize v 1 = b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stdVolumeFormFour_vec_eval, ρ, e,
      hermitianAssocForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      stdAlmostComplexFour_basisFun_zero, stdAlmostComplexFour_basisFun_one,
      stdAlmostComplexFour_basisFun_two, stdAlmostComplexFour_basisFun_three,
      map_neg, LinearMap.neg_apply, Fin.reduceEq, Fin.reduceLT, or_self, or_true, true_or,
      ↓reduceIte, mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_neg] <;>
    linarith [htr_sum, hr11, hr33, hr02_13, hr03_12, hr01, hr23,
      hSymm.eq (e 0) (e 2), hSymm.eq (e 0) (e 3), hSymm.eq (e 1) (e 2), hSymm.eq (e 1) (e 3),
      hSymm.eq (e 0) (e 1), hSymm.eq (e 2) (e 3)]

/-- The associated 2-form of a symmetric, `J₀`-invariant, trace-free bilinear form on `ℝ⁴`
lies in the `-1`-eigenspace (anti-self-dual subspace) of `stdHodgeStarFour`. -/
theorem hermitianAssocForm_mem_antiSelfDualEigenspace
    (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4))) (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v)
    (hTr : LinearMap.BilinMap.metricTrace R = 0) :
    hermitianAssocForm R hSymm hJ ∈
      Module.End.eigenspace
        (stdHodgeStarFour :
          Module.End ℝ (EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ)) (-1) := by
  rw [Module.End.mem_eigenspace_iff, neg_one_smul]
  exact stdHodgeStarFour_hermitianAssocForm R hSymm hJ hTr

/-- For any symmetric `J₀`-invariant bilinear form `R` on `EuclideanSpace ℝ (Fin 4)`, the
squared 2-form norm of `ρ(u, v) = R(J₀ u, v)` is half `hilbertSchmidtNormSq R`. -/
theorem alternatingFormInner_hermitianAssocForm_self
    (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4))) (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v) :
    alternatingFormInner (EuclideanSpace ℝ (Fin 4)) 2
        (hermitianAssocForm R hSymm hJ) (hermitianAssocForm R hSymm hJ) =
      (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtNormSq R := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  set ρ := hermitianAssocForm R hSymm hJ
  rw [TauCeti.alternatingFormInner_eq_sum e ρ ρ,
    LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum R e]
  have harg : ∀ s : Set.powersetCard (Fin 4) 2,
      ρ (e ∘ Set.powersetCard.ofFinEmbEquiv.symm s) *
        ρ (e ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
      ρ ![e (Set.powersetCard.ofFinEmbEquiv.symm s 0),
          e (Set.powersetCard.ofFinEmbEquiv.symm s 1)] *
        ρ ![e (Set.powersetCard.ofFinEmbEquiv.symm s 0),
            e (Set.powersetCard.ofFinEmbEquiv.symm s 1)] := by
    intro s
    have h : e ∘ Set.powersetCard.ofFinEmbEquiv.symm s =
        ![e (Set.powersetCard.ofFinEmbEquiv.symm s 0),
          e (Set.powersetCard.ofFinEmbEquiv.symm s 1)] := by ext k; fin_cases k <;> rfl
    rw [h]
  simp_rw [harg]
  rw [sum_powersetCard_fin_four_two fun i j ↦ ρ ![e i, e j] * ρ ![e i, e j]]
  obtain ⟨hr11, hr33, hr02_13, hr03_12, hr01, hr23⟩ := hermitian_basis_relations R hSymm hJ
  simp only [Fin.sum_univ_four, ρ, e, hermitianAssocForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [stdAlmostComplexFour_basisFun_zero, stdAlmostComplexFour_basisFun_one,
    stdAlmostComplexFour_basisFun_two, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
    hr11, hr33, hr02_13, hr03_12, hr01, hr23,
    hSymm.eq (e 1) (e 0), hSymm.eq (e 2) (e 0), hSymm.eq (e 3) (e 0),
    hSymm.eq (e 2) (e 1), hSymm.eq (e 3) (e 1), hSymm.eq (e 3) (e 2),
    hr01, hr23, hr02_13, hr03_12]
  dsimp only [e]
  ring

/-- Top-form wedge identity for a scalar-flat Hermitian curvature form:
`(ρ ∧ ρ) v = -((1 / 2) * ‖R‖_HS²) * vol v`. -/
theorem wedge_self_hermitianAssocForm_apply
    (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4))) (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v)
    (hTr : LinearMap.BilinMap.metricTrace R = 0) (v : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    (hermitianAssocForm R hSymm hJ).wedge (hermitianAssocForm R hSymm hJ) v =
      -((1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtNormSq R) *
        stdVolumeFormFour v := by
  let hf : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩
  set ρ := hermitianAssocForm R hSymm hJ
  have hwedge := stdOrientationFour.wedge_formHodgeStar_apply (l := 2) (by simp) ρ ρ v
  rw [← stdHodgeStarFour_eq_formHodgeStar hf, stdHodgeStarFour_hermitianAssocForm R hSymm hJ hTr,
    ← neg_one_smul ℝ ρ, ContinuousAlternatingMap.wedge_smul_right,
    smul_apply, neg_one_smul,
    alternatingFormInner_hermitianAssocForm_self R hSymm hJ] at hwedge
  have hv : v ∘ finCongr (by simp : (2 + 2 : ℕ) = 4).symm = v := by ext k; rfl
  rw [stdVolumeFormFour_eq_volumeFormL hf, Orientation.volumeFormL_apply]
  rw [hv] at hwedge
  linarith

/-- Exact algebraic norm-wedge identity on the standard orthonormal basis of `ℝ⁴`:
`-(ρ ∧ ρ)(e₀, e₁, e₂, e₃) = (1 / 2) * hilbertSchmidtNormSq R`. -/
theorem neg_wedge_self_hermitianAssocForm_basisFun
    (R : BilinForm ℝ (EuclideanSpace ℝ (Fin 4))) (hSymm : R.IsSymm)
    (hJ : ∀ u v, R (stdAlmostComplexFour u) (stdAlmostComplexFour v) = R u v)
    (hTr : LinearMap.BilinMap.metricTrace R = 0) :
    -((hermitianAssocForm R hSymm hJ).wedge (hermitianAssocForm R hSymm hJ)
        (EuclideanSpace.basisFun (Fin 4) ℝ)) =
      (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtNormSq R := by
  rw [wedge_self_hermitianAssocForm_apply R hSymm hJ hTr,
    stdVolumeFormFour_basisFun, mul_one, neg_neg]

end ScalarFlatHermitianCurvature

/-! ### Section 5: Internal Witnesses and Sharpness Examples -/

section Witnesses

private def toricDiagWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 3]

private theorem toricDiagWitness_posDef : toricDiagWitness.PosDef := by
  rw [toricDiagWitness, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

example :
    (toricBlockMetric toricDiagWitness).PosDef ∧
      (toricBlockMetric toricDiagWitness).det = 1 ∧
      toricBlockAlmostComplex toricDiagWitness ^ 2 = -1 ∧
      (toricBlockAlmostComplex toricDiagWitness)ᵀ * toricBlockMetric toricDiagWitness *
        toricBlockAlmostComplex toricDiagWitness = toricBlockMetric toricDiagWitness ∧
      toricBlockMetric toricDiagWitness * toricBlockAlmostComplex toricDiagWitness =
        toricBlockSymplectic ∧
      polytopeAlmostComplex toricDiagWitness ^ 2 = -1 ∧
      (polytopeAlmostComplex toricDiagWitness)ᵀ * toricDiagWitness *
        polytopeAlmostComplex toricDiagWitness = toricDiagWitness :=
  let hunit : IsUnit toricDiagWitness.det :=
    isUnit_iff_ne_zero.mpr toricDiagWitness_posDef.det_pos.ne'
  ⟨toricBlockMetric_posDef toricDiagWitness_posDef,
    toricBlockMetric_det hunit,
    toricBlockAlmostComplex_sq hunit,
    toricBlockAlmostComplex_orthogonal toricDiagWitness_posDef,
    toricBlockMetric_mul_almostComplex hunit,
    polytopeAlmostComplex_sq toricDiagWitness_posDef,
    polytopeAlmostComplex_orthogonal toricDiagWitness_posDef⟩

example : IsHalfPlaneMomentSol {p : ℝ × ℝ | 0 < p.1} (fun p ↦ p.1 ^ 2) :=
  isHalfPlaneMomentSol_fst_sq _

example : ¬ IsHalfPlaneMomentSol {p : ℝ × ℝ | 0 < p.1} (fun p ↦ p.1) := by
  intro h
  have h10 : halfPlaneMomentOp (fun q ↦ q.1) (1, 0) = 0 :=
    h.halfPlaneMomentOp_eq_zero (by norm_num : (0 : ℝ) < (1 : ℝ × ℝ).1)
  rw [halfPlaneMomentOp] at h10
  simp at h10

example :
    ¬ IsHalfPlaneMomentSol {p : ℝ × ℝ | 0 < p.1} (fun p : ℝ × ℝ ↦ if p.1 = 1 then 1 else 0) := by
  intro h
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hcontAt : ContinuousAt (fun p : ℝ × ℝ ↦ if p.1 = 1 then (1 : ℝ) else 0) (1, 0) :=
    h.contDiffOn.continuousOn.continuousAt (hopen.mem_nhds (by norm_num))
  have hg : ContinuousAt (fun t : ℝ ↦ (t, (0 : ℝ))) 1 :=
    continuousAt_id.prodMk continuousAt_const
  have hcont1 :
      ContinuousAt ((fun p : ℝ × ℝ ↦ if p.1 = 1 then (1 : ℝ) else 0) ∘
        fun t : ℝ ↦ (t, (0 : ℝ))) 1 :=
    hcontAt.comp (x := (1 : ℝ)) hg
  have h0 : Filter.Tendsto (fun t : ℝ ↦ if t = 1 then (1 : ℝ) else 0) (𝓝[≠] 1) (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
      simp [Set.mem_compl_singleton_iff.mp ht]
  have h1 : Filter.Tendsto (fun t : ℝ ↦ if t = 1 then (1 : ℝ) else 0) (𝓝[≠] 1) (𝓝 1) := by
    simpa [Function.comp_def] using hcont1.tendsto.mono_left nhdsWithin_le_nhds
  exact absurd (tendsto_nhds_unique h0 h1) (by norm_num)

private def scalarFlatDiagBilinFour : BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

private theorem scalarFlatDiagBilinFour_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    scalarFlatDiagBilinFour u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := (rfl)

private theorem scalarFlatDiagBilinFour_isSymm : scalarFlatDiagBilinFour.IsSymm :=
  ⟨fun u v ↦ by simp only [scalarFlatDiagBilinFour_apply]; ring⟩

private theorem scalarFlatDiagBilinFour_invariant (u v : EuclideanSpace ℝ (Fin 4)) :
    scalarFlatDiagBilinFour (stdAlmostComplexFour u) (stdAlmostComplexFour v) =
      scalarFlatDiagBilinFour u v := by
  simp only [scalarFlatDiagBilinFour_apply, stdAlmostComplexFour_apply_zero,
    stdAlmostComplexFour_apply_one, stdAlmostComplexFour_apply_two,
    stdAlmostComplexFour_apply_three]
  ring

private theorem metricTrace_scalarFlatDiagBilinFour :
    LinearMap.BilinMap.metricTrace scalarFlatDiagBilinFour = 0 := by
  rw [LinearMap.BilinMap.metricTrace_eq_sum scalarFlatDiagBilinFour
    (EuclideanSpace.basisFun (Fin 4) ℝ)]
  simp [Fin.sum_univ_four, scalarFlatDiagBilinFour_apply]

example :
    LinearMap.BilinForm.hilbertSchmidtNormSq scalarFlatDiagBilinFour = 4 ∧
      -((hermitianAssocForm scalarFlatDiagBilinFour scalarFlatDiagBilinFour_isSymm
          scalarFlatDiagBilinFour_invariant).wedge
        (hermitianAssocForm scalarFlatDiagBilinFour scalarFlatDiagBilinFour_isSymm
          scalarFlatDiagBilinFour_invariant) (EuclideanSpace.basisFun (Fin 4) ℝ)) = 2 := by
  have hnorm : LinearMap.BilinForm.hilbertSchmidtNormSq scalarFlatDiagBilinFour = 4 := by
    rw [LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum _ (EuclideanSpace.basisFun (Fin 4) ℝ)]
    simp [Fin.sum_univ_four, scalarFlatDiagBilinFour_apply]
    norm_num
  refine ⟨hnorm, ?_⟩
  rw [neg_wedge_self_hermitianAssocForm_basisFun scalarFlatDiagBilinFour
    scalarFlatDiagBilinFour_isSymm scalarFlatDiagBilinFour_invariant
    metricTrace_scalarFlatDiagBilinFour, hnorm]
  norm_num

example :
    stdHodgeStarFour
        (hermitianAssocForm (innerₗ (EuclideanSpace ℝ (Fin 4)))
          ⟨fun u v ↦ by simp only [innerₗ_apply_apply]; exact real_inner_comm v u⟩
          (fun u v ↦ by
            simp only [innerₗ_apply_apply]; exact inner_stdAlmostComplexFour u v)) ≠
      -hermitianAssocForm (innerₗ (EuclideanSpace ℝ (Fin 4)))
        ⟨fun u v ↦ by simp only [innerₗ_apply_apply]; exact real_inner_comm v u⟩
        (fun u v ↦ by
          simp only [innerₗ_apply_apply]; exact inner_stdAlmostComplexFour u v) := by
  intro h
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have h01 := DFunLike.congr_fun h ![e 0, e 1]
  rw [stdHodgeStarFour_apply_basisFun] at h01
  simp only [stdVolumeFormFour_vec_eval, neg_apply, e,
    hermitianAssocForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, innerₗ_apply_apply,
    Fin.reduceEq, Fin.reduceLT, or_self, or_true, true_or, ↓reduceIte, mul_zero, mul_one, mul_neg,
    add_zero, zero_add, neg_neg] at h01
  rw [stdAlmostComplexFour_basisFun_zero, stdAlmostComplexFour_basisFun_two] at h01
  simp only [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal,
    ↓reduceIte] at h01
  norm_num at h01

end Witnesses

end PaperLib.Geometry.Complex
