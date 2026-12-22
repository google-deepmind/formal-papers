module

public import PaperLib.NumericalAnalysis.FiniteDifference.ContinuousSBP.SingleBlock

import Mathlib.Algebra.Order.Star.Real

/-!
# Multi-Block Continuous Summation-by-Parts Operators

Reusable infrastructure for multi-block continuous summation-by-parts (CSBP) operators on
conforming curvilinear grids:

1. **Deduplication embedding and reduced norm** (
 ): `embeddingMatrix`, `reducedNorm`,
   `reducedNorm_embeddingMatrix_eq_diagonal`, `reducedNorm_posDef_of_surjective`.
2. **Interface quadrature matching**:
   `faceNormEast_eq_faceNormWest`, `faceNormNorth_eq_faceNormSouth`.
3. **Reduced Laplacian and Green's first identity** (
 ): `reducedLaplacian`, `BlockFace`, `blockRestr`,
   `blockDiag`, `InterfacePair`, `MultiBlockGrid`, `IsConformingMultiBlock`,
   `multiBlockModifiedLaplacian`, `multiBlock_discrete_greens_first`, `subsetBdryExtract`,
   `subsetBdryNormalDeriv`, `subsetBdryNorm`.
4. **Non-vacuity and sharpness witnesses**:
   two-block `P = 2` curved GLL `twoBlockCurvedGrid` (`twoBlockCurvedGrid_conforming`) and
   non-surjective `φ` counterexample.

## Main declarations

- `PaperLib.NumericalAnalysis.SummationByParts`: `embeddingMatrix`, `reducedNorm`,
  `reducedNorm_embeddingMatrix_eq_diagonal`, `reducedNorm_posDef_of_surjective`,
  `faceNormEast_eq_faceNormWest`, `faceNormNorth_eq_faceNormSouth`, `reducedLaplacian`,
  `BlockFace`, `blockRestr`, `blockDiag`, `InterfacePair`, `MultiBlockGrid`,
  `IsConformingMultiBlock`, `multiBlockModifiedLaplacian`, `multiBlock_discrete_greens_first`,
  `subsetBdryExtract`, `subsetBdryNormalDeriv`, `subsetBdryNorm`,
  `multiBlock_discrete_greens_first_stacked`, `twoBlockCurvedGrid`.

## References

- M. Svärd and J. Nordström, *Review of summation-by-parts schemes for initial–boundary-value
  problems*, J. Comput. Phys. **268** (2014), 17–38, DOI `10.1016/j.jcp.2014.02.031`.
- D. C. Del Rey Fernández, J. E. Hicken, and D. W. Zingg, *Review of summation-by-parts operators
  with simultaneous approximation terms for the numerical solution of partial differential
  equations*, Comput. & Fluids **95** (2014), 171–196, DOI `10.1016/j.compfluid.2014.02.016`.
- J. E. Hicken, D. C. Del Rey Fernández, and D. W. Zingg, *Multidimensional summation-by-parts
  operators: general theory and application to simplex elements*, SIAM J. Sci. Comput. **38**
  (2016), no. 4, A1935–A1958, DOI `10.1137/15m1038360`.
* Gustav Eriksson, *Efficient discretization of the Laplacian on complex geometries*,
  arXiv:2404.09050 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumericalAnalysis.SummationByParts

open _root_.NumericalAnalysis _root_.NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Node-Deduplication Embedding and Reduced Volume Norm -/

section EmbeddingAndNorm

/-- Node-deduplication embedding matrix `E ∈ ℝ^{N × Nhat}` associated with `φ : Fin N → Fin Nhat`.
-/
@[expose] def embeddingMatrix {N Nhat : ℕ} (φ : Fin N → Fin Nhat) : Matrix (Fin N) (Fin Nhat) ℝ :=
  Matrix.of fun i j ↦ if φ i = j then 1 else 0

theorem embeddingMatrix_def {N Nhat : ℕ} (φ : Fin N → Fin Nhat) :
    embeddingMatrix φ = Matrix.of fun i j ↦ if φ i = j then 1 else 0 := rfl

@[simp, grind =] theorem embeddingMatrix_apply {N Nhat : ℕ} (φ : Fin N → Fin Nhat)
    (i : Fin N) (j : Fin Nhat) : embeddingMatrix φ i j = if φ i = j then 1 else 0 := rfl

/-- Multiplying a deduplicated vector `v` by `embeddingMatrix φ` evaluates `v ∘ φ`. -/
theorem embeddingMatrix_mulVec {N Nhat : ℕ} (φ : Fin N → Fin Nhat) (v : Fin Nhat → ℝ)
    (i : Fin N) : (embeddingMatrix φ *ᵥ v) i = v (φ i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (φ i)]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Coordinate-vector form `S = E *ᵥ Ŝ` when `S i = Ŝ (φ i)` for all `i`. -/
theorem embeddingMatrix_mulVec_coord {N Nhat : ℕ} (φ : Fin N → Fin Nhat) {S : Fin N → ℝ}
    {Shat : Fin Nhat → ℝ} (hS : ∀ i, S i = Shat (φ i)) : S = embeddingMatrix φ *ᵥ Shat := by
  ext i; rw [embeddingMatrix_mulVec, hS i]

/-- Surjectivity of `φ` implies injectivity of `(embeddingMatrix φ).mulVec`. -/
theorem embeddingMatrix_mulVec_injective_of_surjective {N Nhat : ℕ} {φ : Fin N → Fin Nhat}
    (hφ : Function.Surjective φ) : Function.Injective (embeddingMatrix φ).mulVec := by
  intro u v huv; ext j; obtain ⟨i, rfl⟩ := hφ j
  simpa [embeddingMatrix_mulVec] using congr_fun huv i

/-- `Eᵀ * diag w * E` is diagonal with `j`-th entry equal to the fiber sum over `φ⁻¹(j)`. -/
theorem embeddingMatrix_transpose_mul_diagonal_mul {N Nhat : ℕ} (φ : Fin N → Fin Nhat)
    (w : Fin N → ℝ) : (embeddingMatrix φ)ᵀ * Matrix.diagonal w * embeddingMatrix φ =
      Matrix.diagonal (fun j ↦ ∑ i : Fin N, if φ i = j then w i else 0) := by
  ext j k; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, embeddingMatrix_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  · simp only [hjk, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : φ i = j <;> simp [h1, hjk]

/-- Reduced volume norm matrix `H_Ω = Eᵀ * H⁺ * E` on deduplicated nodes `Fin Nhat`. -/
@[expose] def reducedNorm {N Nhat : ℕ} (E : Matrix (Fin N) (Fin Nhat) ℝ)
    (Hplus : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin Nhat) (Fin Nhat) ℝ := Eᵀ * Hplus * E

theorem reducedNorm_def {N Nhat : ℕ} (E : Matrix (Fin N) (Fin Nhat) ℝ)
    (Hplus : Matrix (Fin N) (Fin N) ℝ) : reducedNorm E Hplus = Eᵀ * Hplus * E := rfl

@[simp, grind =] theorem reducedNorm_apply {N Nhat : ℕ} (E : Matrix (Fin N) (Fin Nhat) ℝ)
    (Hplus : Matrix (Fin N) (Fin N) ℝ) (j k : Fin Nhat) :
    reducedNorm E Hplus j k = (Eᵀ * Hplus * E) j k := rfl

/-- Symmetry of `reducedNorm E Hplus` whenever `Hplus` is symmetric. -/
theorem reducedNorm_isSymm {N Nhat : ℕ} (E : Matrix (Fin N) (Fin Nhat) ℝ)
    {Hplus : Matrix (Fin N) (Fin N) ℝ} (hH : Hplus.IsSymm) : (reducedNorm E Hplus).IsSymm := by
  rw [reducedNorm_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

/-- Isometric embedding identity `(u, v)_{H_Ω} = (E u, E v)_{H⁺}`. -/
theorem reducedNorm_isometry {N Nhat : ℕ} (E : Matrix (Fin N) (Fin Nhat) ℝ)
    (Hplus : Matrix (Fin N) (Fin N) ℝ) (u v : Fin Nhat → ℝ) :
    u ⬝ᵥ (reducedNorm E Hplus *ᵥ v) = (E *ᵥ u) ⬝ᵥ (Hplus *ᵥ (E *ᵥ v)) := by
  rw [reducedNorm_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Explicit diagonal representation of `reducedNorm (embeddingMatrix φ) (Matrix.diagonal w)`. -/
theorem reducedNorm_embeddingMatrix_eq_diagonal {N Nhat : ℕ} (φ : Fin N → Fin Nhat)
    (w : Fin N → ℝ) : reducedNorm (embeddingMatrix φ) (Matrix.diagonal w) =
      Matrix.diagonal (fun j ↦ ∑ i : Fin N, if φ i = j then w i else 0) :=
  embeddingMatrix_transpose_mul_diagonal_mul φ w

/-- Positive definiteness of `reducedNorm E Hplus` for `Hplus.PosDef` and injective `E.mulVec`. -/
theorem reducedNorm_posDef_of_injective {N Nhat : ℕ} {E : Matrix (Fin N) (Fin Nhat) ℝ}
    {Hplus : Matrix (Fin N) (Fin N) ℝ} (hH : Hplus.PosDef) (hE : Function.Injective E.mulVec) :
    (reducedNorm E Hplus).PosDef := by
  simpa [reducedNorm_def] using hH.conjTranspose_mul_mul_same hE

/-- Positive definiteness of `reducedNorm (embeddingMatrix φ) (Matrix.diagonal w)` for positive
`w` and surjective `φ`. -/
theorem reducedNorm_posDef_of_surjective {N Nhat : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {φ : Fin N → Fin Nhat} (hφ : Function.Surjective φ) :
    (reducedNorm (embeddingMatrix φ) (Matrix.diagonal w)).PosDef :=
  reducedNorm_posDef_of_injective (Matrix.posDef_diagonal_iff.mpr hw)
    (embeddingMatrix_mulVec_injective_of_surjective hφ)

/-- Invertibility (`IsUnit det`) of the reduced diagonal norm for positive `w` and surjective `φ`.
-/
theorem isUnit_det_reducedNorm_of_surjective {N Nhat : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {φ : Fin N → Fin Nhat} (hφ : Function.Surjective φ) :
    IsUnit (reducedNorm (embeddingMatrix φ) (Matrix.diagonal w)).det :=
  isUnit_iff_ne_zero.mpr (reducedNorm_posDef_of_surjective hw hφ).det_pos.ne'

private lemma reducedNorm_mul_inv {Nhat : ℕ} {HΩ : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    (hHΩ : HΩ.PosDef) : HΩ * HΩ⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hHΩ.det_pos.ne')

/-- Explicit diagonal inverse of `reducedNorm (embeddingMatrix φ) (Matrix.diagonal w)`. -/
theorem reducedNorm_embeddingMatrix_inv_eq_diagonal {N Nhat : ℕ} {w : Fin N → ℝ}
    (hw : ∀ i, 0 < w i) {φ : Fin N → Fin Nhat} (hφ : Function.Surjective φ) :
    (reducedNorm (embeddingMatrix φ) (Matrix.diagonal w))⁻¹ =
      Matrix.diagonal (fun j ↦ (∑ i : Fin N, if φ i = j then w i else 0)⁻¹) := by
  have hpos := reducedNorm_posDef_of_surjective hw hφ
  rw [reducedNorm_embeddingMatrix_eq_diagonal, Matrix.posDef_diagonal_iff] at hpos
  rw [reducedNorm_embeddingMatrix_eq_diagonal]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]; ext j k; simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hjk; · exact mul_inv_cancel₀ (hpos j).ne'
  · rfl

end EmbeddingAndNorm

/-! ### 2. Two-Block Interface Boundary Quadrature Matching -/

section InterfaceQuadrature

/-- Matching east/west coordinates with shared `D₁` yields matching tangential scales `W₂`. -/
theorem faceEast_mulVec_boundaryScale2_eq_faceWest {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    {x_l y_l x_r y_r : Fin m × Fin m → ℝ}
    (hx : faceEast m *ᵥ x_l = faceWest m *ᵥ x_r) (hy : faceEast m *ᵥ y_l = faceWest m *ᵥ y_r) :
    faceEast m *ᵥ boundaryScale2 D₁ x_l y_l = faceWest m *ᵥ boundaryScale2 D₁ x_r y_r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext j; exact Fin.elim0 j
  · have hstep : ∀ {f_l f_r : Fin m × Fin m → ℝ}, faceEast m *ᵥ f_l = faceWest m *ᵥ f_r →
        ∀ (j : Fin m), (tensorDη D₁ *ᵥ f_l) (⟨m - 1, by omega⟩, j) =
          (tensorDη D₁ *ᵥ f_r) (⟨0, hm⟩, j) := fun hf j ↦ by
      rw [← faceEast_mulVec hm (tensorDη D₁ *ᵥ _), ← faceWest_mulVec hm (tensorDη D₁ *ᵥ _),
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, faceEast_mul_tensorDη, faceWest_mul_tensorDη,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf]
    ext j; rw [faceEast_mulVec hm, faceWest_mulVec hm, boundaryScale2_apply, boundaryScale2_apply,
      metricXη_def, metricXη_def, metricYη_def, metricYη_def, hstep hx j, hstep hy j]

/-- **East–west interface boundary quadrature equality**: `H_e^{(l)} = H_w^{(r)}`. -/
theorem faceNormEast_eq_faceNormWest {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    {x_l y_l x_r y_r : Fin m × Fin m → ℝ}
    (hx : faceEast m *ᵥ x_l = faceWest m *ᵥ x_r) (hy : faceEast m *ᵥ y_l = faceWest m *ᵥ y_r) :
    faceNormEast ω D₁ x_l y_l = faceNormWest ω D₁ x_r y_r := by
  rw [faceNormEast_def, faceNormWest_def, faceEast_mulVec_boundaryScale2_eq_faceWest D₁ hx hy]

/-- Matching north/south coordinates with shared `D₁` yields matching tangential scales `W₁`. -/
theorem faceNorth_mulVec_boundaryScale1_eq_faceSouth {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    {x_b y_b x_t y_t : Fin m × Fin m → ℝ}
    (hx : faceNorth m *ᵥ x_b = faceSouth m *ᵥ x_t) (hy : faceNorth m *ᵥ y_b = faceSouth m *ᵥ y_t) :
    faceNorth m *ᵥ boundaryScale1 D₁ x_b y_b = faceSouth m *ᵥ boundaryScale1 D₁ x_t y_t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  · have hstep : ∀ {f_b f_t : Fin m × Fin m → ℝ}, faceNorth m *ᵥ f_b = faceSouth m *ᵥ f_t →
        ∀ (i : Fin m), (tensorDξ D₁ *ᵥ f_b) (i, ⟨m - 1, by omega⟩) =
          (tensorDξ D₁ *ᵥ f_t) (i, ⟨0, hm⟩) := fun hf i ↦ by
      rw [← faceNorth_mulVec hm (tensorDξ D₁ *ᵥ _), ← faceSouth_mulVec hm (tensorDξ D₁ *ᵥ _),
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, faceNorth_mul_tensorDξ, faceSouth_mul_tensorDξ,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf]
    ext i; rw [faceNorth_mulVec hm, faceSouth_mulVec hm, boundaryScale1_apply, boundaryScale1_apply,
      metricXξ_def, metricXξ_def, metricYξ_def, metricYξ_def, hstep hx i, hstep hy i]

/-- **North–south interface boundary quadrature equality**: `H_n^{(b)} = H_s^{(t)}`. -/
theorem faceNormNorth_eq_faceNormSouth {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    {x_b y_b x_t y_t : Fin m × Fin m → ℝ}
    (hx : faceNorth m *ᵥ x_b = faceSouth m *ᵥ x_t) (hy : faceNorth m *ᵥ y_b = faceSouth m *ᵥ y_t) :
    faceNormNorth ω D₁ x_b y_b = faceNormSouth ω D₁ x_t y_t := by
  rw [faceNormNorth_def, faceNormSouth_def, faceNorth_mulVec_boundaryScale1_eq_faceSouth D₁ hx hy]

end InterfaceQuadrature

/-! ### 3. Reduced Laplace Operator and Multi-Block Discrete Green's First Identity -/

section MultiBlockGreens

/-- Reduced continuous SBP Laplace operator `D_L = H_Ω⁻¹ * Eᵀ * H⁺ * D̃_L⁺ * E`. -/
@[expose] noncomputable def reducedLaplacian {N Nhat : ℕ} (HΩ : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (E : Matrix (Fin N) (Fin Nhat) ℝ) (Hplus DL_tilde_plus : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin Nhat) (Fin Nhat) ℝ := HΩ⁻¹ * Eᵀ * Hplus * DL_tilde_plus * E

theorem reducedLaplacian_def {N Nhat : ℕ} (HΩ : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (E : Matrix (Fin N) (Fin Nhat) ℝ) (Hplus DL_tilde_plus : Matrix (Fin N) (Fin N) ℝ) :
    reducedLaplacian HΩ E Hplus DL_tilde_plus = HΩ⁻¹ * Eᵀ * Hplus * DL_tilde_plus * E := rfl

@[simp, grind =] theorem reducedLaplacian_apply {N Nhat : ℕ}
    (HΩ : Matrix (Fin Nhat) (Fin Nhat) ℝ) (E : Matrix (Fin N) (Fin Nhat) ℝ)
    (Hplus DL_tilde_plus : Matrix (Fin N) (Fin N) ℝ) (j k : Fin Nhat) :
    reducedLaplacian HΩ E Hplus DL_tilde_plus j k =
      (HΩ⁻¹ * Eᵀ * Hplus * DL_tilde_plus * E) j k := rfl

/-- Pullback identity `(u, D_L v)_{H_Ω} = (E u, D̃_L⁺ (E v))_{H⁺}` whenever `H_Ω.PosDef`. -/
theorem dotProduct_reducedLaplacian {N Nhat : ℕ} {HΩ : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    (hHΩ : HΩ.PosDef) (E : Matrix (Fin N) (Fin Nhat) ℝ)
    (Hplus DL_tilde_plus : Matrix (Fin N) (Fin N) ℝ) (u v : Fin Nhat → ℝ) :
    u ⬝ᵥ (HΩ *ᵥ (reducedLaplacian HΩ E Hplus DL_tilde_plus *ᵥ v)) =
      (E *ᵥ u) ⬝ᵥ (Hplus *ᵥ (DL_tilde_plus *ᵥ (E *ᵥ v))) := by
  rw [reducedLaplacian_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc HΩ, ← Matrix.mul_assoc HΩ,
    ← Matrix.mul_assoc HΩ, ← Matrix.mul_assoc HΩ, reducedNorm_mul_inv hHΩ, Matrix.one_mul,
    Matrix.mul_assoc Eᵀ Hplus, Matrix.mul_assoc Eᵀ, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mul_assoc Hplus,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Abstract bridge lifting an unreduced SAT-modified Green's first identity on `(E u, E v)` to
the reduced discrete Green's first identity for `reducedLaplacian`. -/
theorem reducedLaplacian_discrete_greens_first {N Nhat M_bdry : ℕ}
    {HΩ : Matrix (Fin Nhat) (Fin Nhat) ℝ} {E : Matrix (Fin N) (Fin Nhat) ℝ}
    {Hplus DL_tilde_plus Dx_plus Dy_plus : Matrix (Fin N) (Fin N) ℝ}
    {e_bdry d_bdry : Matrix (Fin M_bdry) (Fin Nhat) ℝ}
    {H_bdry : Matrix (Fin M_bdry) (Fin M_bdry) ℝ} (hHΩ : HΩ.PosDef)
    (hgreen : ∀ u v : Fin Nhat → ℝ, (E *ᵥ u) ⬝ᵥ (Hplus *ᵥ (DL_tilde_plus *ᵥ (E *ᵥ v))) =
      -((Dx_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dx_plus *ᵥ (E *ᵥ v)))) -
        ((Dy_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dy_plus *ᵥ (E *ᵥ v)))) +
        (e_bdry *ᵥ u) ⬝ᵥ (H_bdry *ᵥ (d_bdry *ᵥ v))) (u v : Fin Nhat → ℝ) :
    u ⬝ᵥ (HΩ *ᵥ (reducedLaplacian HΩ E Hplus DL_tilde_plus *ᵥ v)) =
      -((Dx_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dx_plus *ᵥ (E *ᵥ v)))) -
        ((Dy_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dy_plus *ᵥ (E *ᵥ v)))) +
        (e_bdry *ᵥ u) ⬝ᵥ (H_bdry *ᵥ (d_bdry *ᵥ v)) := by
  rw [dotProduct_reducedLaplacian hHΩ, hgreen u v]

/-- Four faces of a two-dimensional quadrilateral block. -/
inductive BlockFace : Type | west | east | south | north deriving DecidableEq, Repr

/-- Equivalence identifying `BlockFace` with `Fin 4`. -/
@[expose] def blockFaceEquivFin4 : BlockFace ≃ Fin 4 where
  toFun | .west => 0 | .east => 1 | .south => 2 | .north => 3
  invFun | ⟨0, _⟩ => .west | ⟨1, _⟩ => .east | ⟨2, _⟩ => .south | ⟨3, _⟩ => .north
  left_inv f := by cases f <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype BlockFace := Fintype.ofEquiv (Fin 4) blockFaceEquivFin4.symm

/-- Expanding a sum over `BlockFace` into its four faces. -/
theorem BlockFace.sum_univ {α : Type*} [AddCommMonoid α] (g : BlockFace → α) :
    ∑ f : BlockFace, g f = g .west + g .east + g .south + g .north := by
  rw [Fintype.sum_equiv blockFaceEquivFin4 g (fun i ↦ g (blockFaceEquivFin4.symm i))
    (fun f ↦ by simp), Fin.sum_univ_four]; rfl

/-- Face extraction matrix on `Fin m × Fin m` associated with a `BlockFace`. -/
@[expose]
def BlockFace.extract (f : BlockFace) (m : ℕ) : Matrix (Fin m) (Fin m × Fin m) ℝ := match f with
  | .west => faceWest m | .east => faceEast m | .south => faceSouth m | .north => faceNorth m

theorem BlockFace.extract_def (f : BlockFace) (m : ℕ) : f.extract m = match f with
    | .west => faceWest m | .east => faceEast m
    | .south => faceSouth m | .north => faceNorth m := rfl

@[simp, grind =] theorem BlockFace.extract_apply (f : BlockFace) (m : ℕ) (j : Fin m)
    (kl : Fin m × Fin m) : f.extract m j kl = match f with
      | .west => if j = kl.2 ∧ kl.1.val = 0 then 1 else 0
      | .east => if j = kl.2 ∧ kl.1.val = m - 1 then 1 else 0
      | .south => if j = kl.1 ∧ kl.2.val = 0 then 1 else 0
      | .north => if j = kl.1 ∧ kl.2.val = m - 1 then 1 else 0 := by
  cases f <;> simp [BlockFace.extract]

/-- Physical boundary quadrature matrix associated with a `BlockFace`. -/
@[expose] noncomputable def BlockFace.faceNorm (f : BlockFace) {m : ℕ} (ω : Fin m → ℝ)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  match f with
  | .west => faceNormWest ω D₁ x y | .east => faceNormEast ω D₁ x y
  | .south => faceNormSouth ω D₁ x y | .north => faceNormNorth ω D₁ x y

theorem BlockFace.faceNorm_def (f : BlockFace) {m : ℕ} (ω : Fin m → ℝ)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) : f.faceNorm ω D₁ x y = match f with
      | .west => faceNormWest ω D₁ x y | .east => faceNormEast ω D₁ x y
      | .south => faceNormSouth ω D₁ x y | .north => faceNormNorth ω D₁ x y := rfl

@[simp, grind =] theorem BlockFace.faceNorm_apply (f : BlockFace) {m : ℕ} (ω : Fin m → ℝ)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) (j k : Fin m) :
    f.faceNorm ω D₁ x y j k = match f with
      | .west => if j = k then ω j * (faceWest m *ᵥ boundaryScale2 D₁ x y) j else 0
      | .east => if j = k then ω j * (faceEast m *ᵥ boundaryScale2 D₁ x y) j else 0
      | .south => if j = k then ω j * (faceSouth m *ᵥ boundaryScale1 D₁ x y) j else 0
      | .north => if j = k then ω j * (faceNorth m *ᵥ boundaryScale1 D₁ x y) j else 0 := by
  cases f <;> simp [BlockFace.faceNorm]

/-- Every `BlockFace.faceNorm` matrix is symmetric (diagonal). -/
theorem BlockFace.faceNorm_isSymm (f : BlockFace) {m : ℕ} (ω : Fin m → ℝ)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    (f.faceNorm ω D₁ x y).IsSymm := by cases f <;> exact Matrix.isSymm_diagonal _

/-- Outward normal derivative matrix associated with a `BlockFace`. -/
@[expose]
noncomputable def BlockFace.normalDeriv (f : BlockFace) {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m × Fin m) ℝ := match f with
  | .west => normalDerivWest D₁ x y | .east => normalDerivEast D₁ x y
  | .south => normalDerivSouth D₁ x y | .north => normalDerivNorth D₁ x y

theorem BlockFace.normalDeriv_def (f : BlockFace) {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : f.normalDeriv D₁ x y = match f with
      | .west => normalDerivWest D₁ x y | .east => normalDerivEast D₁ x y
      | .south => normalDerivSouth D₁ x y | .north => normalDerivNorth D₁ x y := rfl

@[simp, grind =] theorem BlockFace.normalDeriv_apply (f : BlockFace) {m : ℕ}
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) (j : Fin m) (kl : Fin m × Fin m) :
    f.normalDeriv D₁ x y j kl = match f with
      | .west => normalDerivWest D₁ x y j kl | .east => normalDerivEast D₁ x y j kl
      | .south => normalDerivSouth D₁ x y j kl | .north => normalDerivNorth D₁ x y j kl := by
  cases f <;> rfl

/-- Canonical node bijection flattening `K` blocks of sizes `m : Fin K → ℕ` into
`Fin (∑ b, m b * m b)`. -/
@[expose] def multiBlockNodeEquiv {K : ℕ} (m : Fin K → ℕ) :
    ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin (∑ b : Fin K, m b * m b) :=
  (Equiv.sigmaCongrRight fun _ ↦ finProdFinEquiv).trans finSigmaFinEquiv

theorem multiBlockNodeEquiv_def {K : ℕ} (m : Fin K → ℕ) : multiBlockNodeEquiv m =
    (Equiv.sigmaCongrRight fun _ ↦ finProdFinEquiv).trans finSigmaFinEquiv := rfl

@[simp, grind =] theorem multiBlockNodeEquiv_apply {K : ℕ} (m : Fin K → ℕ)
    (x : (b : Fin K) × (Fin (m b) × Fin (m b))) :
    multiBlockNodeEquiv m x = finSigmaFinEquiv ⟨x.1, finProdFinEquiv x.2⟩ := rfl

/-- Block-coordinate restriction matrix `B_b : (Fin (m b) × Fin (m b)) × Fin N`. -/
@[expose] def blockRestr {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (b : Fin K) :
    Matrix (Fin (m b) × Fin (m b)) (Fin N) ℝ := Matrix.of fun ij p ↦ if e ⟨b, ij⟩ = p then 1 else 0

theorem blockRestr_def {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (b : Fin K) :
    blockRestr e b = Matrix.of fun ij p ↦ if e ⟨b, ij⟩ = p then 1 else 0 := rfl

@[simp, grind =] theorem blockRestr_apply {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (b : Fin K)
    (ij : Fin (m b) × Fin (m b)) (p : Fin N) :
    blockRestr e b ij p = if e ⟨b, ij⟩ = p then 1 else 0 := rfl

/-- Block restrictions satisfy `B_b * B_bᵀ = 1`. -/
theorem blockRestr_mul_transpose {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (b : Fin K) :
    blockRestr e b * (blockRestr e b)ᵀ = 1 := by
  ext ij kl; rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.transpose_apply, blockRestr_apply]
  by_cases h : ij = kl
  · subst h; simp only [↓reduceIte]; rw [Finset.sum_eq_single (e ⟨b, ij⟩)]
    · simp
    · intro p _ hp; simp [hp.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases h1 : e ⟨b, ij⟩ = p
    · simp [h1, show e ⟨b, kl⟩ ≠ p from fun h2 ↦
        h (eq_of_heq (Sigma.mk.inj (e.injective (h1.trans h2.symm))).2)]
    · simp [h1]

/-- Distinct blocks have orthogonal restrictions `B_b * B_{b'}ᵀ = 0` for `b ≠ b'`. -/
theorem blockRestr_mul_transpose_of_ne {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) {b b' : Fin K} (hbb' : b ≠ b') :
    blockRestr e b * (blockRestr e b')ᵀ = 0 := by
  ext ij kl; rw [Matrix.mul_apply, Matrix.zero_apply]
  simp_rw [Matrix.transpose_apply, blockRestr_apply]; refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases h1 : e ⟨b, ij⟩ = p
  · simp [h1, show e ⟨b', kl⟩ ≠ p from fun h2 ↦
      hbb' (congrArg Sigma.fst (e.injective (h1.trans h2.symm)))]
  · simp [h1]

/-- Block-diagonal assembly `∑ b, B_bᵀ * M b * B_b` of blockwise operators on `Fin N`. -/
@[expose]
def blockDiag {K N : ℕ} {m : Fin K → ℕ} (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (M : ∀ b : Fin K, Matrix (Fin (m b) × Fin (m b)) (Fin (m b) × Fin (m b)) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := ∑ b : Fin K, (blockRestr e b)ᵀ * M b * blockRestr e b

theorem blockDiag_def {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (M : ∀ b : Fin K, Matrix (Fin (m b) × Fin (m b)) (Fin (m b) × Fin (m b)) ℝ) :
    blockDiag e M = ∑ b : Fin K, (blockRestr e b)ᵀ * M b * blockRestr e b := rfl

@[simp, grind =] theorem blockDiag_apply {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (M : ∀ b : Fin K, Matrix (Fin (m b) × Fin (m b)) (Fin (m b) × Fin (m b)) ℝ) (p q : Fin N) :
    blockDiag e M p q = ∑ b : Fin K, ((blockRestr e b)ᵀ * M b * blockRestr e b) p q := by
  rw [blockDiag_def, Matrix.sum_apply]

/-- Transpose of a block-diagonal operator equals the block-diagonal assembly of transposes. -/
theorem blockDiag_transpose {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (M : ∀ b : Fin K, Matrix (Fin (m b) × Fin (m b)) (Fin (m b) × Fin (m b)) ℝ) :
    (blockDiag e M)ᵀ = blockDiag e (fun b ↦ (M b)ᵀ) := by
  rw [blockDiag_def, blockDiag_def, Matrix.transpose_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Multiplication of two block-diagonal operators acts blockwise. -/
theorem blockDiag_mul {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (A B : ∀ b : Fin K, Matrix (Fin (m b) × Fin (m b)) (Fin (m b) × Fin (m b)) ℝ) :
    blockDiag e A * blockDiag e B = blockDiag e (fun b ↦ A b * B b) := by
  rw [blockDiag_def, blockDiag_def, blockDiag_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_eq_single b]
  · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (blockRestr e b) (blockRestr e b)ᵀ,
      blockRestr_mul_transpose, Matrix.one_mul]
  · intro b' _ hb'; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blockRestr e b) (blockRestr e b')ᵀ,
      blockRestr_mul_transpose_of_ne e hb'.symm, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Quadratic form evaluation of `blockDiag e M` splits as a sum over blocks. -/
theorem dotProduct_blockDiag_mulVec {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (M : ∀ b : Fin K, Matrix (Fin (m b) × Fin (m b)) (Fin (m b) × Fin (m b)) ℝ) (u v : Fin N → ℝ) :
    u ⬝ᵥ (blockDiag e M *ᵥ v) =
      ∑ b : Fin K, (blockRestr e b *ᵥ u) ⬝ᵥ (M b *ᵥ (blockRestr e b *ᵥ v)) := by
  rw [blockDiag_def, Matrix.sum_mulVec, dotProduct_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Block-diagonal assembly of diagonal matrices is diagonal on `Fin N`. -/
theorem blockDiag_diagonal {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (d : ∀ b : Fin K, Fin (m b) × Fin (m b) → ℝ) : blockDiag e (fun b ↦ Matrix.diagonal (d b)) =
      Matrix.diagonal (fun p ↦ d (e.symm p).1 (e.symm p).2) := by
  ext p q; rw [blockDiag_apply, Matrix.diagonal_apply]
  have hterm : ∀ b : Fin K, ((blockRestr e b)ᵀ * Matrix.diagonal (d b) * blockRestr e b) p q =
      ∑ ij : Fin (m b) × Fin (m b), (if e ⟨b, ij⟩ = p then (1 : ℝ) else 0) * d b ij *
        (if e ⟨b, ij⟩ = q then (1 : ℝ) else 0) := fun b ↦ by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, blockRestr_apply]
  simp_rw [hterm]; by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]
    have hsum : ∑ b : Fin K, ∑ ij : Fin (m b) × Fin (m b), (if e ⟨b, ij⟩ = p then (1 : ℝ) else 0)
          * d b ij * (if e ⟨b, ij⟩ = p then (1 : ℝ) else 0) =
        ∑ x : (b : Fin K) × (Fin (m b) × Fin (m b)), if e x = p then d x.1 x.2 else 0 := by
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
        fun ij _ ↦ ?_; split_ifs <;> ring
    rw [hsum, Finset.sum_eq_single (e.symm p)]
    · simp
    · intro x _ hx; rw [ite_eq_right_iff]; intro h; exact absurd (e.eq_symm_apply.mpr h) hx
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hpq, ↓reduceIte]; refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero
      fun ij _ ↦ ?_; by_cases h1 : e ⟨b, ij⟩ = p <;> simp [h1, hpq]

/-- Permutation matrix `Π ∈ ℝ^{m₁ × m₂}` induced by `σ : Fin m₁ ≃ Fin m₂`. -/
@[expose] def permMatrix {m₁ m₂ : ℕ} (σ : Fin m₁ ≃ Fin m₂) : Matrix (Fin m₁) (Fin m₂) ℝ :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

theorem permMatrix_def {m₁ m₂ : ℕ} (σ : Fin m₁ ≃ Fin m₂) :
    permMatrix σ = Matrix.of fun i j ↦ if σ i = j then 1 else 0 := rfl

@[simp, grind =] theorem permMatrix_apply {m₁ m₂ : ℕ} (σ : Fin m₁ ≃ Fin m₂)
    (i : Fin m₁) (j : Fin m₂) : permMatrix σ i j = if σ i = j then 1 else 0 := rfl

/-- Orthogonality `Πᵀ * Π = 1` for permutation matrices. -/
theorem permMatrix_transpose_mul {m₁ m₂ : ℕ} (σ : Fin m₁ ≃ Fin m₂) :
    (permMatrix σ)ᵀ * permMatrix σ = 1 := by
  ext j l; rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.transpose_apply, permMatrix_apply]
  by_cases hjl : j = l
  · subst hjl; simp only [↓reduceIte]; rw [Finset.sum_eq_single (σ.symm j)]
    · simp
    · intro i _ hi; simp [show σ i ≠ j from fun h ↦ hi (σ.eq_symm_apply.mpr h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hjl, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : σ i = j <;> simp [h1, hjl]

/-- Conforming interior interface pair connecting block face `left` to `right` via `align`. -/
structure InterfacePair (K : ℕ) (m : Fin K → ℕ) where
  /-- Left block-face endpoint. -/
  left : Fin K × BlockFace
  /-- Right block-face endpoint. -/
  right : Fin K × BlockFace
  /-- Boundary node alignment bijection between `left` and `right`. -/
  align : Fin (m left.1) ≃ Fin (m right.1)

/-- Map indexing the `2 * R` endpoints of `R` interface pairs. -/
@[expose] def interfaceFace {K R : ℕ} {m : Fin K → ℕ} (pairs : Fin R → InterfacePair K m) :
    Fin R × Bool → Fin K × BlockFace
  | (r, false) => (pairs r).left | (r, true) => (pairs r).right

theorem interfaceFace_def {K R : ℕ} {m : Fin K → ℕ} (pairs : Fin R → InterfacePair K m) :
    interfaceFace pairs = fun rb ↦
      match rb with | (r, false) => (pairs r).left | (r, true) => (pairs r).right := rfl

@[simp, grind =] theorem interfaceFace_apply {K R : ℕ} {m : Fin K → ℕ}
    (pairs : Fin R → InterfacePair K m) (r : Fin R) (b : Bool) :
    interfaceFace pairs (r, b) = if b then (pairs r).right else (pairs r).left := by
  cases b <;> rfl

/-- Lifted face extraction matrix `e_p⁺ = e_f^{(b)} B_b` on unmerged nodes `Fin N`. -/
@[expose] def liftedFaceExtract {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (p : Fin K × BlockFace) :
    Matrix (Fin (m p.1)) (Fin N) ℝ := p.2.extract (m p.1) * blockRestr e p.1

theorem liftedFaceExtract_def {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (p : Fin K × BlockFace) :
    liftedFaceExtract e p = p.2.extract (m p.1) * blockRestr e p.1 := rfl

@[simp, grind =] theorem liftedFaceExtract_apply {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (p : Fin K × BlockFace)
    (i : Fin (m p.1)) (q : Fin N) :
    liftedFaceExtract e p i q = (p.2.extract (m p.1) * blockRestr e p.1) i q := rfl

/-- Lifted outward normal derivative matrix `d_p⁺ = d_f^{(b)} B_b` on unmerged nodes `Fin N`. -/
@[expose] noncomputable def liftedNormalDeriv {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (blocks : ∀ b, CurvilinearBlock (m b)) (p : Fin K × BlockFace) :
    Matrix (Fin (m p.1)) (Fin N) ℝ :=
  p.2.normalDeriv (blocks p.1).D₁ (blocks p.1).x (blocks p.1).y * blockRestr e p.1

theorem liftedNormalDeriv_def {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (blocks : ∀ b, CurvilinearBlock (m b))
    (p : Fin K × BlockFace) : liftedNormalDeriv e blocks p =
      p.2.normalDeriv (blocks p.1).D₁ (blocks p.1).x (blocks p.1).y * blockRestr e p.1 := rfl

@[simp, grind =] theorem liftedNormalDeriv_apply {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (blocks : ∀ b, CurvilinearBlock (m b))
    (p : Fin K × BlockFace) (i : Fin (m p.1)) (q : Fin N) : liftedNormalDeriv e blocks p i q =
      (p.2.normalDeriv (blocks p.1).D₁ (blocks p.1).x (blocks p.1).y * blockRestr e p.1) i q := rfl

/-- Physical boundary quadrature matrix `H_p` on block face `p : Fin K × BlockFace`. -/
@[expose]
noncomputable def blockFaceNorm {K : ℕ} {m : Fin K → ℕ} (blocks : ∀ b, CurvilinearBlock (m b))
    (p : Fin K × BlockFace) : Matrix (Fin (m p.1)) (Fin (m p.1)) ℝ :=
  p.2.faceNorm (blocks p.1).ω (blocks p.1).D₁ (blocks p.1).x (blocks p.1).y

theorem blockFaceNorm_def {K : ℕ} {m : Fin K → ℕ} (blocks : ∀ b, CurvilinearBlock (m b))
    (p : Fin K × BlockFace) : blockFaceNorm blocks p =
      p.2.faceNorm (blocks p.1).ω (blocks p.1).D₁ (blocks p.1).x (blocks p.1).y := rfl

@[grind =] theorem blockFaceNorm_apply {K : ℕ} {m : Fin K → ℕ}
    (blocks : ∀ b, CurvilinearBlock (m b)) (p : Fin K × BlockFace) (i j : Fin (m p.1)) :
    blockFaceNorm blocks p i j =
      p.2.faceNorm (blocks p.1).ω (blocks p.1).D₁ (blocks p.1).x (blocks p.1).y i j := rfl

/-- Pure-data specification of a multi-block curvilinear grid with `K` blocks, `N` unmerged
nodes, `Nhat` deduplicated nodes, and `R` interior interface pairs. -/
structure MultiBlockGrid (K N Nhat R : ℕ) where
  /-- Number of grid points per coordinate direction in each block. -/
  m : Fin K → ℕ
  /-- Individual curvilinear block operators and nodal coordinates. -/
  blocks : ∀ b, CurvilinearBlock (m b)
  /-- Canonical bijection flattening blockwise nodes into `Fin N`. -/
  nodeEquiv : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N
  /-- Deduplication map assigning each unmerged node to a global index in `Fin Nhat`. -/
  φ : Fin N → Fin Nhat
  /-- Conforming interior interface pairs and alignment permutations. -/
  pairs : Fin R → InterfacePair K m

namespace MultiBlockGrid

/-- Deduplication embedding matrix `E` of a `MultiBlockGrid`. -/
@[expose] def E {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) : Matrix (Fin N) (Fin Nhat) ℝ :=
  embeddingMatrix G.φ

theorem E_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) : G.E = embeddingMatrix G.φ := rfl

/-- Unmerged block-diagonal volume weights `w_p = ω_i ω_j J_{i, j}` indexed by `Fin N`. -/
@[expose]
def volumeWeightsPlus {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) : Fin N → ℝ := fun p ↦
  let x := G.nodeEquiv.symm p; (G.blocks x.1).ω x.2.1 * (G.blocks x.1).ω x.2.2 *
    (G.blocks x.1).jacobian x.2

theorem volumeWeightsPlus_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    G.volumeWeightsPlus = fun p ↦ let x := G.nodeEquiv.symm p
      (G.blocks x.1).ω x.2.1 * (G.blocks x.1).ω x.2.2 * (G.blocks x.1).jacobian x.2 := rfl

/-- Unmerged block-diagonal physical volume norm `H⁺`. -/
@[expose]
def volumeNormPlus {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) : Matrix (Fin N) (Fin N) ℝ :=
  blockDiag G.nodeEquiv (fun b ↦ (G.blocks b).volumeNorm)

theorem volumeNormPlus_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    G.volumeNormPlus = blockDiag G.nodeEquiv (fun b ↦ (G.blocks b).volumeNorm) := rfl

/-- Diagonal equality `volumeNormPlus = Matrix.diagonal volumeWeightsPlus`. -/
theorem volumeNormPlus_eq_diagonal {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    G.volumeNormPlus = Matrix.diagonal G.volumeWeightsPlus := by
  rw [volumeNormPlus_def]; simp_rw [CurvilinearBlock.volumeNorm_def, physVolumeNorm_def]
  rw [blockDiag_diagonal]; rfl

/-- Reduced multi-block volume norm `H_Ω = Eᵀ H⁺ E`. -/
@[expose] def reducedVolumeNorm {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    Matrix (Fin Nhat) (Fin Nhat) ℝ := reducedNorm G.E G.volumeNormPlus

theorem reducedVolumeNorm_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    G.reducedVolumeNorm = reducedNorm G.E G.volumeNormPlus := rfl

/-- Unmerged block-diagonal `x`-derivative matrix `D_x⁺`. -/
@[expose] noncomputable def physDxPlus {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    Matrix (Fin N) (Fin N) ℝ :=
  blockDiag G.nodeEquiv (fun b ↦ physDx (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y)

theorem physDxPlus_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) : G.physDxPlus =
    blockDiag G.nodeEquiv (fun b ↦ physDx (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y) := rfl

/-- Unmerged block-diagonal `y`-derivative matrix `D_y⁺`. -/
@[expose] noncomputable def physDyPlus {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    Matrix (Fin N) (Fin N) ℝ :=
  blockDiag G.nodeEquiv (fun b ↦ physDy (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y)

theorem physDyPlus_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) : G.physDyPlus =
    blockDiag G.nodeEquiv (fun b ↦ physDy (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y) := rfl

/-- Unmerged block-diagonal discrete Laplacian `D_L⁺`. -/
@[expose] noncomputable def physLaplacianPlus {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    Matrix (Fin N) (Fin N) ℝ :=
  blockDiag G.nodeEquiv (fun b ↦ physLaplacian (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y)

theorem physLaplacianPlus_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    G.physLaplacianPlus = blockDiag G.nodeEquiv
      (fun b ↦ physLaplacian (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y) := rfl

/-- Finset of all interior interface block faces. -/
@[expose]
def interiorFaces {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) : Finset (Fin K × BlockFace) :=
  Finset.univ.image (interfaceFace G.pairs)

theorem interiorFaces_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    G.interiorFaces = Finset.univ.image (interfaceFace G.pairs) := rfl

/-- Finset of all physical exterior boundary faces. -/
@[expose]
def boundaryFaces {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) : Finset (Fin K × BlockFace) :=
  Finset.univ \ G.interiorFaces

theorem boundaryFaces_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    G.boundaryFaces = Finset.univ \ G.interiorFaces := rfl

/-- Single-interface SAT contribution on unmerged nodes `Fin N`. -/
@[expose]
noncomputable def interfaceSAT {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) (r : Fin R) :
    Matrix (Fin N) (Fin N) ℝ :=
  let pL := (G.pairs r).left; let pR := (G.pairs r).right; let perm := permMatrix (G.pairs r).align
  let eL := liftedFaceExtract G.nodeEquiv pL; let eR := liftedFaceExtract G.nodeEquiv pR
  let dL := liftedNormalDeriv G.nodeEquiv G.blocks pL
  let dR := liftedNormalDeriv G.nodeEquiv G.blocks pR
  G.volumeNormPlus⁻¹ * (eLᵀ * blockFaceNorm G.blocks pL * (dL + perm * dR) +
    eRᵀ * blockFaceNorm G.blocks pR * (permᵀ * dL + dR))

theorem interfaceSAT_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) (r : Fin R) :
    G.interfaceSAT r = let pL := (G.pairs r).left; let pR := (G.pairs r).right
      let perm := permMatrix (G.pairs r).align; let eL := liftedFaceExtract G.nodeEquiv pL
      let eR := liftedFaceExtract G.nodeEquiv pR
      let dL := liftedNormalDeriv G.nodeEquiv G.blocks pL
      let dR := liftedNormalDeriv G.nodeEquiv G.blocks pR
      G.volumeNormPlus⁻¹ * (eLᵀ * blockFaceNorm G.blocks pL * (dL + perm * dR) +
        eRᵀ * blockFaceNorm G.blocks pR * (permᵀ * dL + dR)) := rfl

end MultiBlockGrid

/-- Predicate asserting that a `MultiBlockGrid` satisfies all conforming continuous SBP
conditions: `2 ≤ G.m b`, 1D SBP per block, positive weights and Jacobians, surjective
deduplication `G.φ`, disjoint interface face endpoints, continuous trace compatibility
`e_L⁺ E = Π e_R⁺ E`, and aligned interface quadrature matching `H_L = Π H_R Πᵀ`. -/
@[expose] def IsConformingMultiBlock {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) : Prop :=
  (∀ b, 2 ≤ G.m b) ∧
    (∀ b, IsFirstDerivSBP (Matrix.diagonal (G.blocks b).ω) (G.blocks b).D₁) ∧
    (∀ b i, 0 < (G.blocks b).ω i) ∧ (∀ b ij, 0 < (G.blocks b).jacobian ij) ∧
    Function.Surjective G.φ ∧ Function.Injective (interfaceFace G.pairs) ∧
    (∀ r, liftedFaceExtract G.nodeEquiv (G.pairs r).left * G.E =
      permMatrix (G.pairs r).align *
        (liftedFaceExtract G.nodeEquiv (G.pairs r).right * G.E)) ∧
    (∀ r, blockFaceNorm G.blocks (G.pairs r).left =
      permMatrix (G.pairs r).align * blockFaceNorm G.blocks (G.pairs r).right *
        (permMatrix (G.pairs r).align)ᵀ)

theorem isConformingMultiBlock_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    IsConformingMultiBlock G = ((∀ b, 2 ≤ G.m b) ∧
      (∀ b, IsFirstDerivSBP (Matrix.diagonal (G.blocks b).ω) (G.blocks b).D₁) ∧
      (∀ b i, 0 < (G.blocks b).ω i) ∧ (∀ b ij, 0 < (G.blocks b).jacobian ij) ∧
      Function.Surjective G.φ ∧ Function.Injective (interfaceFace G.pairs) ∧
      (∀ r, liftedFaceExtract G.nodeEquiv (G.pairs r).left * G.E =
        permMatrix (G.pairs r).align *
          (liftedFaceExtract G.nodeEquiv (G.pairs r).right * G.E)) ∧
      (∀ r, blockFaceNorm G.blocks (G.pairs r).left =
        permMatrix (G.pairs r).align * blockFaceNorm G.blocks (G.pairs r).right *
          (permMatrix (G.pairs r).align)ᵀ)) := rfl

@[grind =] theorem isConformingMultiBlock_iff {K N Nhat R : ℕ}
    (G : MultiBlockGrid K N Nhat R) : IsConformingMultiBlock G ↔ (∀ b, 2 ≤ G.m b) ∧
      (∀ b, IsFirstDerivSBP (Matrix.diagonal (G.blocks b).ω) (G.blocks b).D₁) ∧
      (∀ b i, 0 < (G.blocks b).ω i) ∧ (∀ b ij, 0 < (G.blocks b).jacobian ij) ∧
      Function.Surjective G.φ ∧ Function.Injective (interfaceFace G.pairs) ∧
      (∀ r, liftedFaceExtract G.nodeEquiv (G.pairs r).left * G.E =
        permMatrix (G.pairs r).align *
          (liftedFaceExtract G.nodeEquiv (G.pairs r).right * G.E)) ∧
      (∀ r, blockFaceNorm G.blocks (G.pairs r).left =
        permMatrix (G.pairs r).align * blockFaceNorm G.blocks (G.pairs r).right *
          (permMatrix (G.pairs r).align)ᵀ) := Iff.rfl

namespace IsConformingMultiBlock
variable {K N Nhat R : ℕ} {G : MultiBlockGrid K N Nhat R}
/-- Minimum block grid size `2 ≤ G.m b`. -/
theorem hm (hG : IsConformingMultiBlock G) (b : Fin K) : 2 ≤ G.m b := hG.1 b

/-- Blockwise 1D SBP property. -/
theorem hsbp (hG : IsConformingMultiBlock G) (b : Fin K) :
    IsFirstDerivSBP (Matrix.diagonal (G.blocks b).ω) (G.blocks b).D₁ := hG.2.1 b

/-- Strict positivity of blockwise quadrature weights. -/
theorem hω (hG : IsConformingMultiBlock G) (b : Fin K) (i : Fin (G.m b)) :
    0 < (G.blocks b).ω i := hG.2.2.1 b i

/-- Strict positivity of blockwise metric Jacobians. -/
theorem hJ (hG : IsConformingMultiBlock G) (b : Fin K) (ij : Fin (G.m b) × Fin (G.m b)) :
    0 < (G.blocks b).jacobian ij := hG.2.2.2.1 b ij

/-- Surjectivity of deduplication `G.φ`. -/
theorem hφ (hG : IsConformingMultiBlock G) : Function.Surjective G.φ := hG.2.2.2.2.1

/-- Disjointness of interior interface face endpoints. -/
theorem h_disjoint (hG : IsConformingMultiBlock G) :
    Function.Injective (interfaceFace G.pairs) := hG.2.2.2.2.2.1

/-- Continuous trace compatibility along each interface pair. -/
theorem h_extract (hG : IsConformingMultiBlock G) (r : Fin R) :
    liftedFaceExtract G.nodeEquiv (G.pairs r).left * G.E =
      permMatrix (G.pairs r).align * (liftedFaceExtract G.nodeEquiv (G.pairs r).right * G.E) :=
  hG.2.2.2.2.2.2.1 r

/-- Aligned interface boundary quadrature matching. -/
theorem h_norm (hG : IsConformingMultiBlock G) (r : Fin R) :
    blockFaceNorm G.blocks (G.pairs r).left = permMatrix (G.pairs r).align *
      blockFaceNorm G.blocks (G.pairs r).right * (permMatrix (G.pairs r).align)ᵀ :=
  hG.2.2.2.2.2.2.2 r
end IsConformingMultiBlock

/-- Every unmerged volume weight of a conforming `MultiBlockGrid` is strictly positive. -/
theorem MultiBlockGrid.volumeWeightsPlus_pos {K N Nhat R : ℕ} {G : MultiBlockGrid K N Nhat R}
    (hG : IsConformingMultiBlock G) (p : Fin N) : 0 < G.volumeWeightsPlus p :=
  mul_pos (mul_pos (hG.hω _ _) (hG.hω _ _)) (hG.hJ _ _)

/-- Positive definiteness of `G.volumeNormPlus` for a conforming `MultiBlockGrid`. -/
theorem MultiBlockGrid.volumeNormPlus_posDef {K N Nhat R : ℕ} {G : MultiBlockGrid K N Nhat R}
    (hG : IsConformingMultiBlock G) : G.volumeNormPlus.PosDef := by
  rw [G.volumeNormPlus_eq_diagonal, Matrix.posDef_diagonal_iff]; exact G.volumeWeightsPlus_pos hG

/-- Positive definiteness of `G.reducedVolumeNorm` for a conforming `MultiBlockGrid`. -/
theorem MultiBlockGrid.reducedVolumeNorm_posDef {K N Nhat R : ℕ} {G : MultiBlockGrid K N Nhat R}
    (hG : IsConformingMultiBlock G) : G.reducedVolumeNorm.PosDef := by
  rw [MultiBlockGrid.reducedVolumeNorm_def, MultiBlockGrid.E_def, G.volumeNormPlus_eq_diagonal]
  exact reducedNorm_posDef_of_surjective (G.volumeWeightsPlus_pos hG) hG.hφ

/-- SAT-modified unmerged multi-block Laplace operator `D̃_L⁺`. -/
@[expose]
noncomputable def multiBlockModifiedLaplacian {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    Matrix (Fin N) (Fin N) ℝ := G.physLaplacianPlus - (1 / 2 : ℝ) • ∑ r : Fin R, G.interfaceSAT r

theorem multiBlockModifiedLaplacian_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    multiBlockModifiedLaplacian G =
      G.physLaplacianPlus - (1 / 2 : ℝ) • ∑ r : Fin R, G.interfaceSAT r := rfl

@[simp, grind =] theorem multiBlockModifiedLaplacian_apply {K N Nhat R : ℕ}
    (G : MultiBlockGrid K N Nhat R) (p q : Fin N) : multiBlockModifiedLaplacian G p q =
      G.physLaplacianPlus p q - (1 / 2 : ℝ) * ∑ r : Fin R, G.interfaceSAT r p q := by
  rw [multiBlockModifiedLaplacian_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]

/-- Reduced multi-block continuous SBP Laplace operator `D_L`. -/
@[expose] noncomputable def MultiBlockGrid.reducedLaplacian {K N Nhat R : ℕ}
    (G : MultiBlockGrid K N Nhat R) : Matrix (Fin Nhat) (Fin Nhat) ℝ :=
  SummationByParts.reducedLaplacian G.reducedVolumeNorm G.E G.volumeNormPlus
    (multiBlockModifiedLaplacian G)

theorem MultiBlockGrid.reducedLaplacian_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R) :
    G.reducedLaplacian = SummationByParts.reducedLaplacian G.reducedVolumeNorm G.E
      G.volumeNormPlus (multiBlockModifiedLaplacian G) := rfl

private lemma dotProduct_blockDiag_quad {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (A H : ∀ b, Matrix (Fin (m b) × Fin (m b)) (Fin (m b) × Fin (m b)) ℝ) (u v : Fin N → ℝ) :
    (blockDiag e A *ᵥ u) ⬝ᵥ (blockDiag e H *ᵥ (blockDiag e A *ᵥ v)) = ∑ b : Fin K,
      (A b *ᵥ (blockRestr e b *ᵥ u)) ⬝ᵥ (H b *ᵥ (A b *ᵥ (blockRestr e b *ᵥ v))) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, blockDiag_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, blockDiag_mul, blockDiag_mul,
    dotProduct_blockDiag_mulVec]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_assoc (A b)ᵀ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

/-- **Multi-block discrete Green's first identity** proved directly from single-block
`CurvilinearBlock.discrete_greens_first` and interface SAT cancellation. -/
theorem multiBlock_discrete_greens_first {K N Nhat R : ℕ} {G : MultiBlockGrid K N Nhat R}
    (hG : IsConformingMultiBlock G) (u v : Fin Nhat → ℝ) :
    u ⬝ᵥ (G.reducedVolumeNorm *ᵥ (G.reducedLaplacian *ᵥ v)) =
      -((G.physDxPlus *ᵥ (G.E *ᵥ u)) ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physDxPlus *ᵥ (G.E *ᵥ v)))) -
        ((G.physDyPlus *ᵥ (G.E *ᵥ u)) ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physDyPlus *ᵥ (G.E *ᵥ v)))) +
        ∑ p ∈ G.boundaryFaces, (liftedFaceExtract G.nodeEquiv p *ᵥ (G.E *ᵥ u)) ⬝ᵥ
          (blockFaceNorm G.blocks p *ᵥ
            (liftedNormalDeriv G.nodeEquiv G.blocks p *ᵥ (G.E *ᵥ v))) := by
  rw [MultiBlockGrid.reducedLaplacian_def,
    dotProduct_reducedLaplacian (G.reducedVolumeNorm_posDef hG)]
  set uP := G.E *ᵥ u; set vP := G.E *ᵥ v
  have hHP_inv : G.volumeNormPlus * G.volumeNormPlus⁻¹ = 1 :=
    reducedNorm_mul_inv (G.volumeNormPlus_posDef hG)
  let B (p : Fin K × BlockFace) : ℝ := (liftedFaceExtract G.nodeEquiv p *ᵥ uP) ⬝ᵥ
    (blockFaceNorm G.blocks p *ᵥ (liftedNormalDeriv G.nodeEquiv G.blocks p *ᵥ vP))
  have hSAT_term : ∀ r : Fin R, uP ⬝ᵥ (G.volumeNormPlus *ᵥ (G.interfaceSAT r *ᵥ vP)) =
      2 * (B (G.pairs r).left + B (G.pairs r).right) := by
    intro r; set pL := (G.pairs r).left; set pR := (G.pairs r).right
    set perm := permMatrix (G.pairs r).align
    set eL := liftedFaceExtract G.nodeEquiv pL; set eR := liftedFaceExtract G.nodeEquiv pR
    set dL := liftedNormalDeriv G.nodeEquiv G.blocks pL
    set dR := liftedNormalDeriv G.nodeEquiv G.blocks pR
    set HL := blockFaceNorm G.blocks pL; set HR := blockFaceNorm G.blocks pR
    rw [MultiBlockGrid.interfaceSAT_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc G.volumeNormPlus,
      hHP_inv, Matrix.one_mul, Matrix.add_mulVec, dotProduct_add]
    have hF : ∀ (m₁ : ℕ) (e : Matrix (Fin m₁) (Fin N) ℝ) (H : Matrix (Fin m₁) (Fin m₁) ℝ)
        (d : Matrix (Fin m₁) (Fin N) ℝ),
        uP ⬝ᵥ ((eᵀ * H * d) *ᵥ vP) = (e *ᵥ uP) ⬝ᵥ (H *ᵥ (d *ᵥ vP)) := fun _ e H d ↦ by
      rw [Matrix.mul_assoc eᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hF _ eL HL (dL + perm * dR), hF _ eR HR (permᵀ * dL + dR)]
    have he_eq : eL *ᵥ uP = perm *ᵥ (eR *ᵥ uP) := by
      simpa [uP, eL, eR, perm, G.E_def, Matrix.mulVec_mulVec] using
        congrArg (fun M ↦ M *ᵥ u) (hG.h_extract r)
    have he_symm : permᵀ *ᵥ (eL *ᵥ uP) = eR *ᵥ uP := by
      rw [he_eq, Matrix.mulVec_mulVec, permMatrix_transpose_mul, Matrix.one_mulVec]
    have hHL : HL = perm * HR * permᵀ := hG.h_norm r
    have hcross1 : (eL *ᵥ uP) ⬝ᵥ (HL *ᵥ ((perm * dR) *ᵥ vP)) = B pR := by
      rw [he_eq, hHL, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec ((perm * dR) *ᵥ vP), Matrix.mulVec_mulVec vP]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc permᵀ perm, permMatrix_transpose_mul, Matrix.one_mul,
        ← Matrix.mul_assoc permᵀ perm, permMatrix_transpose_mul, Matrix.one_mul,
        ← Matrix.mulVec_mulVec]
    have hcross2 : (eR *ᵥ uP) ⬝ᵥ (HR *ᵥ ((permᵀ * dL) *ᵥ vP)) = B pL := by
      rw [← he_symm, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec ((permᵀ * dL) *ᵥ vP),
        Matrix.mulVec_mulVec vP, ← Matrix.mul_assoc (perm * HR) permᵀ dL, ← hHL,
        ← Matrix.mulVec_mulVec]
    rw [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add, hcross1, Matrix.add_mulVec,
      Matrix.mulVec_add, dotProduct_add, hcross2]; dsimp only [B]; ring
  have hSAT : uP ⬝ᵥ (G.volumeNormPlus *ᵥ (multiBlockModifiedLaplacian G *ᵥ vP)) =
      uP ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physLaplacianPlus *ᵥ vP)) -
        ∑ r : Fin R, (B (G.pairs r).left + B (G.pairs r).right) := by
    rw [multiBlockModifiedLaplacian_def, Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub,
      Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, Matrix.sum_mulVec, Matrix.mulVec_sum,
      dotProduct_sum]; simp_rw [hSAT_term, smul_eq_mul, ← Finset.mul_sum]; ring
  have hgreens : uP ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physLaplacianPlus *ᵥ vP)) =
      -((G.physDxPlus *ᵥ uP) ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physDxPlus *ᵥ vP))) -
        ((G.physDyPlus *ᵥ uP) ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physDyPlus *ᵥ vP))) +
        ∑ p : Fin K × BlockFace, B p := by
    rw [MultiBlockGrid.volumeNormPlus_def, MultiBlockGrid.physLaplacianPlus_def,
      Matrix.mulVec_mulVec, blockDiag_mul, dotProduct_blockDiag_mulVec,
      MultiBlockGrid.physDxPlus_def, MultiBlockGrid.physDyPlus_def, dotProduct_blockDiag_quad,
      dotProduct_blockDiag_quad]
    have hbg : ∀ b : Fin K, (blockRestr G.nodeEquiv b *ᵥ uP) ⬝ᵥ (((G.blocks b).volumeNorm *
          physLaplacian (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y) *ᵥ
          (blockRestr G.nodeEquiv b *ᵥ vP)) = -((physDx (G.blocks b).D₁ (G.blocks b).x
          (G.blocks b).y *ᵥ (blockRestr G.nodeEquiv b *ᵥ uP)) ⬝ᵥ ((G.blocks b).volumeNorm *ᵥ
          (physDx (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y *ᵥ
            (blockRestr G.nodeEquiv b *ᵥ vP)))) - ((physDy (G.blocks b).D₁ (G.blocks b).x
          (G.blocks b).y *ᵥ (blockRestr G.nodeEquiv b *ᵥ uP)) ⬝ᵥ ((G.blocks b).volumeNorm *ᵥ
          (physDy (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y *ᵥ
            (blockRestr G.nodeEquiv b *ᵥ vP)))) + ∑ f : BlockFace, B (b, f) := fun b ↦ by
      rw [← Matrix.mulVec_mulVec, (G.blocks b).discrete_greens_first (hG.hm b) (hG.hsbp b)
        (hG.hJ b)]
      dsimp only [B]; simp_rw [liftedFaceExtract_def, liftedNormalDeriv_def, blockFaceNorm_def,
        Matrix.mulVec_mulVec]; rw [BlockFace.sum_univ]; rfl
    simp_rw [hbg, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Fintype.sum_prod_type]
  have hint : ∑ p ∈ G.interiorFaces, B p =
      ∑ r : Fin R, (B (G.pairs r).left + B (G.pairs r).right) := by
    rw [MultiBlockGrid.interiorFaces_def, Finset.sum_image (fun _ _ _ _ h ↦ hG.h_disjoint h),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Fintype.sum_bool, add_comm]; rfl
  have hsplit : ∑ p : Fin K × BlockFace, B p =
      ∑ p ∈ G.interiorFaces, B p + ∑ p ∈ G.boundaryFaces, B p := by
    rw [MultiBlockGrid.boundaryFaces_def,
      ← Finset.sum_sdiff (Finset.subset_univ G.interiorFaces), add_comm]
  rw [hSAT, hgreens, hsplit, hint]; dsimp only [B]; ring

/-- Total number of boundary nodal entries across a subset `F` of block faces. -/
@[expose] def subsetBdrySize {K : ℕ} (m : Fin K → ℕ) (F : Finset (Fin K × BlockFace)) : ℕ :=
  Fintype.card ((p : { p : Fin K × BlockFace // p ∈ F }) × Fin (m p.val.1))

theorem subsetBdrySize_def {K : ℕ} (m : Fin K → ℕ) (F : Finset (Fin K × BlockFace)) :
    subsetBdrySize m F =
        Fintype.card ((p : { p : Fin K × BlockFace // p ∈ F }) × Fin (m p.val.1)) :=
  rfl

/-- Indexing bijection for stacked boundary degrees of freedom over `F`. -/
@[expose]
noncomputable def subsetBdryEquiv {K : ℕ} (m : Fin K → ℕ) (F : Finset (Fin K × BlockFace)) :
    ((p : { p : Fin K × BlockFace // p ∈ F }) × Fin (m p.val.1)) ≃ Fin (subsetBdrySize m F) :=
  Fintype.equivFin _

theorem subsetBdryEquiv_def {K : ℕ} (m : Fin K → ℕ) (F : Finset (Fin K × BlockFace)) :
    subsetBdryEquiv m F = Fintype.equivFin _ := rfl

/-- Stacked deduplicated boundary trace operator on a subset of block faces `F`. -/
@[expose] noncomputable def subsetBdryExtract {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R)
    (F : Finset (Fin K × BlockFace)) : Matrix (Fin (subsetBdrySize G.m F)) (Fin Nhat) ℝ :=
  Matrix.of fun k q ↦ (liftedFaceExtract G.nodeEquiv ((subsetBdryEquiv G.m F).symm k).1.val * G.E)
    ((subsetBdryEquiv G.m F).symm k).2 q

theorem subsetBdryExtract_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R)
    (F : Finset (Fin K × BlockFace)) : subsetBdryExtract G F = Matrix.of fun k q ↦
      (liftedFaceExtract G.nodeEquiv ((subsetBdryEquiv G.m F).symm k).1.val * G.E)
        ((subsetBdryEquiv G.m F).symm k).2 q := rfl

@[simp, grind =] theorem subsetBdryExtract_apply {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R)
    (F : Finset (Fin K × BlockFace)) (k : Fin (subsetBdrySize G.m F)) (q : Fin Nhat) :
    subsetBdryExtract G F k q = (liftedFaceExtract G.nodeEquiv
      ((subsetBdryEquiv G.m F).symm k).1.val * G.E) ((subsetBdryEquiv G.m F).symm k).2 q := rfl

/-- Stacked deduplicated outward normal derivative operator on a subset of block faces `F`. -/
@[expose] noncomputable def subsetBdryNormalDeriv {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R)
    (F : Finset (Fin K × BlockFace)) : Matrix (Fin (subsetBdrySize G.m F)) (Fin Nhat) ℝ :=
  Matrix.of fun k q ↦ (liftedNormalDeriv G.nodeEquiv G.blocks
    ((subsetBdryEquiv G.m F).symm k).1.val * G.E) ((subsetBdryEquiv G.m F).symm k).2 q

theorem subsetBdryNormalDeriv_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R)
    (F : Finset (Fin K × BlockFace)) : subsetBdryNormalDeriv G F = Matrix.of fun k q ↦
      (liftedNormalDeriv G.nodeEquiv G.blocks ((subsetBdryEquiv G.m F).symm k).1.val * G.E)
        ((subsetBdryEquiv G.m F).symm k).2 q := rfl

@[simp, grind =] theorem subsetBdryNormalDeriv_apply {K N Nhat R : ℕ}
    (G : MultiBlockGrid K N Nhat R) (F : Finset (Fin K × BlockFace))
    (k : Fin (subsetBdrySize G.m F)) (q : Fin Nhat) : subsetBdryNormalDeriv G F k q =
      (liftedNormalDeriv G.nodeEquiv G.blocks ((subsetBdryEquiv G.m F).symm k).1.val * G.E)
        ((subsetBdryEquiv G.m F).symm k).2 q := rfl

/-- Stacked diagonal boundary quadrature matrix on a subset of block faces `F`. -/
@[expose] noncomputable def subsetBdryNorm {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R)
    (F : Finset (Fin K × BlockFace)) :
    Matrix (Fin (subsetBdrySize G.m F)) (Fin (subsetBdrySize G.m F)) ℝ :=
  Matrix.diagonal fun k ↦ blockFaceNorm G.blocks ((subsetBdryEquiv G.m F).symm k).1.val
    ((subsetBdryEquiv G.m F).symm k).2 ((subsetBdryEquiv G.m F).symm k).2

theorem subsetBdryNorm_def {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R)
    (F : Finset (Fin K × BlockFace)) : subsetBdryNorm G F = Matrix.diagonal fun k ↦
      blockFaceNorm G.blocks ((subsetBdryEquiv G.m F).symm k).1.val
        ((subsetBdryEquiv G.m F).symm k).2 ((subsetBdryEquiv G.m F).symm k).2 := rfl

@[simp, grind =] theorem subsetBdryNorm_apply {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R)
    (F : Finset (Fin K × BlockFace)) (k l : Fin (subsetBdrySize G.m F)) :
    subsetBdryNorm G F k l = if k = l then blockFaceNorm G.blocks
      ((subsetBdryEquiv G.m F).symm k).1.val ((subsetBdryEquiv G.m F).symm k).2
      ((subsetBdryEquiv G.m F).symm k).2 else 0 := by rw [subsetBdryNorm_def, Matrix.diagonal_apply]

/-- Positive definiteness of `subsetBdryNorm G F` from positive block weights and Jacobians. -/
theorem subsetBdryNorm_posDef {K N Nhat R : ℕ} {G : MultiBlockGrid K N Nhat R}
    (hG : IsConformingMultiBlock G) (F : Finset (Fin K × BlockFace)) :
    (subsetBdryNorm G F).PosDef := by
  rw [subsetBdryNorm_def, Matrix.posDef_diagonal_iff]; intro k
  set pk := (subsetBdryEquiv G.m F).symm k; set b := pk.1.val.1; set j := pk.2
  have hm0 : 0 < G.m b := lt_of_lt_of_le (by decide) (hG.hm b)
  have h2 : ∀ p, 0 < boundaryScale2 (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y p :=
    fun p ↦ boundaryScale2_pos_of_jacobian_ne_zero (hG.hJ b p).ne'
  have h1 : ∀ p, 0 < boundaryScale1 (G.blocks b).D₁ (G.blocks b).x (G.blocks b).y p :=
    fun p ↦ boundaryScale1_pos_of_jacobian_ne_zero (hG.hJ b p).ne'
  cases hf : pk.1.val.2 <;> simp only [blockFaceNorm_apply, BlockFace.faceNorm_apply, hf,
      ↓reduceIte]
  · rw [faceWest_mulVec hm0]; exact mul_pos (hG.hω b j) (h2 _)
  · rw [faceEast_mulVec hm0]; exact mul_pos (hG.hω b j) (h2 _)
  · rw [faceSouth_mulVec hm0]; exact mul_pos (hG.hω b j) (h1 _)
  · rw [faceNorth_mulVec hm0]; exact mul_pos (hG.hω b j) (h1 _)

/-- Boundary pairing identity rewriting the stacked pairing as a sum over `F`. -/
theorem subsetBdry_pairing_eq_sum {K N Nhat R : ℕ} (G : MultiBlockGrid K N Nhat R)
    (F : Finset (Fin K × BlockFace)) (u v : Fin Nhat → ℝ) :
    (subsetBdryExtract G F *ᵥ u) ⬝ᵥ (subsetBdryNorm G F *ᵥ (subsetBdryNormalDeriv G F *ᵥ v)) =
      ∑ p ∈ F, (liftedFaceExtract G.nodeEquiv p *ᵥ (G.E *ᵥ u)) ⬝ᵥ
        (blockFaceNorm G.blocks p *ᵥ (liftedNormalDeriv G.nodeEquiv G.blocks p *ᵥ (G.E *ᵥ v))) := by
  rw [subsetBdryNorm_def, dotProduct, Fintype.sum_equiv (subsetBdryEquiv G.m F).symm _
    (fun pk ↦ ((liftedFaceExtract G.nodeEquiv pk.1.val * G.E) *ᵥ u) pk.2 *
      (blockFaceNorm G.blocks pk.1.val pk.2 pk.2 *
        ((liftedNormalDeriv G.nodeEquiv G.blocks pk.1.val * G.E) *ᵥ v) pk.2))]
  · rw [Fintype.sum_sigma]; dsimp only
    rw [Finset.sum_coe_sort F (fun p ↦ ∑ j : Fin (G.m p.1),
      ((liftedFaceExtract G.nodeEquiv p * G.E) *ᵥ u) j * (blockFaceNorm G.blocks p j j *
        ((liftedNormalDeriv G.nodeEquiv G.blocks p * G.E) *ᵥ v) j))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hdiag : ∀ x y : Fin (G.m p.1) → ℝ, ∑ j : Fin (G.m p.1),
        x j * (blockFaceNorm G.blocks p j j * y j) = x ⬝ᵥ (blockFaceNorm G.blocks p *ᵥ y) :=
      fun x y ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · intro k _ hk; have hz : blockFaceNorm G.blocks p j k = 0 := by
            cases hf : p.2 <;> simp [blockFaceNorm_apply, hf, hk.symm]
          rw [hz, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hdiag, ← Matrix.mulVec_mulVec u, ← Matrix.mulVec_mulVec v]
  · intro k; rw [Matrix.mulVec_diagonal]; rfl

/-- Stacked matrix form of `multiBlock_discrete_greens_first`. -/
theorem multiBlock_discrete_greens_first_stacked {K N Nhat R : ℕ} {G : MultiBlockGrid K N Nhat R}
    (hG : IsConformingMultiBlock G) (u v : Fin Nhat → ℝ) :
    u ⬝ᵥ (G.reducedVolumeNorm *ᵥ (G.reducedLaplacian *ᵥ v)) =
      -((G.physDxPlus *ᵥ (G.E *ᵥ u)) ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physDxPlus *ᵥ (G.E *ᵥ v)))) -
        ((G.physDyPlus *ᵥ (G.E *ᵥ u)) ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physDyPlus *ᵥ (G.E *ᵥ v)))) +
        (subsetBdryExtract G G.boundaryFaces *ᵥ u) ⬝ᵥ (subsetBdryNorm G G.boundaryFaces *ᵥ
          (subsetBdryNormalDeriv G G.boundaryFaces *ᵥ v)) := by
  rw [multiBlock_discrete_greens_first hG u v, subsetBdry_pairing_eq_sum]

end MultiBlockGreens

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Curved two-block `P = 2` (`m = 3`) GLL `x`-coordinate on block `0`. -/
@[expose] noncomputable def twoBlockCurvedX0 : Fin 3 × Fin 3 → ℝ :=
  fun ij ↦ gllRefNodes 2 ij.1 + (1 / 10 : ℝ) * (1 + gllRefNodes 2 ij.1) * gllRefNodes 2 ij.2

theorem twoBlockCurvedX0_def : twoBlockCurvedX0 = fun ij ↦
    gllRefNodes 2 ij.1 + (1 / 10 : ℝ) * (1 + gllRefNodes 2 ij.1) * gllRefNodes 2 ij.2 := rfl

/-- Curved two-block `P = 2` (`m = 3`) GLL `x`-coordinate on block `1`. -/
@[expose] noncomputable def twoBlockCurvedX1 : Fin 3 × Fin 3 → ℝ :=
  fun ij ↦ (gllRefNodes 2 ij.1 + 2) + (1 / 10 : ℝ) * (1 - gllRefNodes 2 ij.1) * gllRefNodes 2 ij.2

theorem twoBlockCurvedX1_def : twoBlockCurvedX1 = fun ij ↦
    (gllRefNodes 2 ij.1 + 2) + (1 / 10 : ℝ) * (1 - gllRefNodes 2 ij.1) * gllRefNodes 2 ij.2 := rfl

/-- Shared `y`-coordinate `y(ξ, η) = η` for the curved two-block GLL witness. -/
@[expose] noncomputable def twoBlockCurvedY : Fin 3 × Fin 3 → ℝ := fun ij ↦ gllRefNodes 2 ij.2

theorem twoBlockCurvedY_def : twoBlockCurvedY = fun ij ↦ gllRefNodes 2 ij.2 := rfl

private lemma gll2_mulVec_one : gllDiffMatrix 2 *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
  have hm := gllDiffMatrix_mulVec_eval_poly (P := 2) (p := 1) (by simp)
  ext i; simpa using congr_fun hm i

private lemma gll2_mulVec_id : gllDiffMatrix 2 *ᵥ gllRefNodes 2 = fun _ ↦ (1 : ℝ) := by
  simpa using gllDiffMatrix_mulVec_eval_poly (P := 2) (p := Polynomial.X)
    (Polynomial.natDegree_X_le.trans (by decide))

private lemma twoBlockCurved_jacobian_pos (a s : ℝ) (hs : -1 < s * (1 / 10 : ℝ) ∧ s * (1 / 10) < 1)
    (ij : Fin 3 × Fin 3) : 0 < metricJacobian (gllDiffMatrix 2) (fun p ↦ (gllRefNodes 2 p.1 + a) +
      (1 / 10 : ℝ) * (1 + s * gllRefNodes 2 p.1) * gllRefNodes 2 p.2) twoBlockCurvedY ij := by
  have h1 := congr_fun gll2_mulVec_one; have hid := congr_fun gll2_mulVec_id
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one] at h1 hid
  have hxξ : metricXξ (gllDiffMatrix 2) (fun p ↦ (gllRefNodes 2 p.1 + a) +
      (1 / 10 : ℝ) * (1 + s * gllRefNodes 2 p.1) * gllRefNodes 2 p.2) ij =
      1 + s * (1 / 10 : ℝ) * gllRefNodes 2 ij.2 := by
    rw [metricXξ_apply, tensorDξ_mulVec]
    have hsum : ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k * ((gllRefNodes 2 k + a) + (1 / 10 : ℝ) *
        (1 + s * gllRefNodes 2 k) * gllRefNodes 2 ij.2) = (1 + s * (1 / 10 : ℝ) *
        gllRefNodes 2 ij.2) * ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k * gllRefNodes 2 k +
        (a + (1 / 10 : ℝ) * gllRefNodes 2 ij.2) * ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, hid ij.1, h1 ij.1]; ring
  have hyξ : metricYξ (gllDiffMatrix 2) twoBlockCurvedY ij = 0 := by
    rw [metricYξ_apply, tensorDξ_mulVec, show ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k *
      twoBlockCurvedY (k, ij.2) = gllRefNodes 2 ij.2 * ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k from
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [twoBlockCurvedY]; ring,
      h1 ij.1, mul_zero]
  have hyη : metricYη (gllDiffMatrix 2) twoBlockCurvedY ij = 1 := by
    rw [metricYη_apply, tensorDη_mulVec]; exact hid ij.2
  rw [metricJacobian_apply, hxξ, hyξ, hyη, mul_one, mul_zero, sub_zero]
  have h1le : |s * (1 / 10 : ℝ)| * |gllRefNodes 2 ij.2| ≤ |s * (1 / 10 : ℝ)| * 1 :=
    mul_le_mul_of_nonneg_left (abs_le.mpr (gllRefNodes_mem_Icc 2 ij.2)) (abs_nonneg _)
  have hlt : |s * (1 / 10 : ℝ) * gllRefNodes 2 ij.2| < 1 := by
    rw [abs_mul]; linarith [abs_lt.mpr hs, mul_one |s * (1 / 10 : ℝ)|]
  linarith [(abs_lt.mp hlt).1]

/-- Matching interface coordinates on the two-block `P = 2` curved GLL mesh. -/
theorem twoBlockCurved_interface_coords :
    faceEast 3 *ᵥ twoBlockCurvedX0 = faceWest 3 *ᵥ twoBlockCurvedX1 ∧
      faceEast 3 *ᵥ twoBlockCurvedY = faceWest 3 *ᵥ twoBlockCurvedY := by
  constructor
  · ext j; rw [faceEast_mulVec (by decide), faceWest_mulVec (by decide)]
    simp only [twoBlockCurvedX0, twoBlockCurvedX1]
    have h0 : gllRefNodes 2 ⟨0, by decide⟩ = -1 := gllRefNodes_zero 2
    have h2 : gllRefNodes 2 ⟨3 - 1, by decide⟩ = 1 := gllRefNodes_last (P := 2) (by decide)
    rw [h2, h0]; ring
  · ext j; rw [faceEast_mulVec (by decide), faceWest_mulVec (by decide)]; rfl

/-- Interface quadrature match for the curved two-block GLL mesh. -/
theorem twoBlockCurved_faceNorm_eq :
    faceNormEast (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
        twoBlockCurvedX0 twoBlockCurvedY =
      faceNormWest (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
        twoBlockCurvedX1 twoBlockCurvedY :=
  faceNormEast_eq_faceNormWest _ _ twoBlockCurved_interface_coords.1
    twoBlockCurved_interface_coords.2

/-- Deduplication map `φ : Fin 18 → Fin 15` merging `(b=0, i=2, j)` with `(b=1, i=0, j)`. -/
@[expose]
def twoBlockPhi (p : Fin 18) : Fin 15 :=
    ⟨if p.val < 9 then p.val else p.val - 3, by split_ifs <;> omega⟩

theorem twoBlockPhi_def (p : Fin 18) :
    twoBlockPhi p = ⟨if p.val < 9 then p.val else p.val - 3, by split_ifs <;> omega⟩ := rfl

/-- Surjectivity of `twoBlockPhi : Fin 18 → Fin 15`. -/
theorem twoBlockPhi_surjective : Function.Surjective twoBlockPhi := by
  intro q; by_cases hq : q.val < 9
  · exact ⟨⟨q.val, by omega⟩, Fin.ext (by simp [twoBlockPhi, hq])⟩
  · exact ⟨⟨q.val + 3, by omega⟩, Fin.ext (by simp [twoBlockPhi]; omega)⟩

/-- Node bijection between `(b : Fin 2) × (Fin 3 × Fin 3)` and `Fin 18`. -/
@[expose] def twoBlockNodeEquiv : ((_ : Fin 2) × (Fin 3 × Fin 3)) ≃ Fin 18 :=
  (multiBlockNodeEquiv (fun _ : Fin 2 ↦ 3)).trans (finCongr (by decide))

theorem twoBlockNodeEquiv_def : twoBlockNodeEquiv =
    (multiBlockNodeEquiv (fun _ : Fin 2 ↦ 3)).trans (finCongr (by decide)) := rfl

private lemma faceEast_mul_blockRestr_apply {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (b : Fin K) (hm : 0 < m b)
    (j : Fin (m b)) (k : Fin N) : (faceEast (m b) * blockRestr e b) j k =
      if e ⟨b, (⟨m b - 1, by omega⟩, j)⟩ = k then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨m b - 1, by omega⟩]
  · rw [Finset.sum_eq_single j]
    · simp [blockRestr_apply]
    · intro l _ hl; simp [hl.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro a _ ha; exact Finset.sum_eq_zero fun l _ ↦ by simp [Fin.val_ne_of_ne ha]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma faceWest_mul_blockRestr_apply {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N) (b : Fin K) (hm : 0 < m b)
    (j : Fin (m b)) (k : Fin N) : (faceWest (m b) * blockRestr e b) j k =
      if e ⟨b, (⟨0, hm⟩, j)⟩ = k then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hm⟩]
  · rw [Finset.sum_eq_single j]
    · simp [blockRestr_apply]
    · intro l _ hl; simp [hl.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro a _ ha; exact Finset.sum_eq_zero fun l _ ↦ by simp [Fin.val_ne_of_ne ha]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Positive witness: concrete two-block `P = 2` (`m = 3`) curved-interface GLL
`MultiBlockGrid`. -/
@[expose] noncomputable def twoBlockCurvedGrid : MultiBlockGrid 2 18 15 1 where
  m := fun _ ↦ 3
  blocks
    | 0 => { D₁ := gllDiffMatrix 2, ω := DiscontinuousGalerkin.gllRefWeights 2
             x := twoBlockCurvedX0, y := twoBlockCurvedY }
    | 1 => { D₁ := gllDiffMatrix 2, ω := DiscontinuousGalerkin.gllRefWeights 2
             x := twoBlockCurvedX1, y := twoBlockCurvedY }
  nodeEquiv := twoBlockNodeEquiv
  φ := twoBlockPhi
  pairs := fun _ ↦ { left := (0, .east), right := (1, .west), align := Equiv.refl (Fin 3) }

@[simp] theorem twoBlockCurvedGrid_m (b : Fin 2) : twoBlockCurvedGrid.m b = 3 := rfl

theorem twoBlockCurvedGrid_blocks : twoBlockCurvedGrid.blocks = fun b : Fin 2 ↦
    match b with
    | 0 => { D₁ := gllDiffMatrix 2, ω := DiscontinuousGalerkin.gllRefWeights 2
             x := twoBlockCurvedX0, y := twoBlockCurvedY }
    | 1 => { D₁ := gllDiffMatrix 2, ω := DiscontinuousGalerkin.gllRefWeights 2
             x := twoBlockCurvedX1, y := twoBlockCurvedY } := rfl

theorem twoBlockCurvedGrid_nodeEquiv : twoBlockCurvedGrid.nodeEquiv = twoBlockNodeEquiv := rfl

theorem twoBlockCurvedGrid_φ : twoBlockCurvedGrid.φ = twoBlockPhi := rfl

theorem twoBlockCurvedGrid_pairs (r : Fin 1) : twoBlockCurvedGrid.pairs r =
    { left := (0, .east), right := (1, .west), align := Equiv.refl (Fin 3) } := rfl

/-- Conformity proof (`IsConformingMultiBlock`) for `twoBlockCurvedGrid`. -/
theorem twoBlockCurvedGrid_conforming : IsConformingMultiBlock twoBlockCurvedGrid := by
  refine ⟨fun _ ↦ by norm_num, ?_, ?_, ?_, twoBlockPhi_surjective, ?_, ?_, ?_⟩
  · intro b; fin_cases b <;> exact isFirstDerivSBP_gll (by decide)
  · intro b; fin_cases b <;> exact DiscontinuousGalerkin.gllRefWeights_pos (by decide)
  · intro b ij; fin_cases b
    · change 0 < metricJacobian (gllDiffMatrix 2) twoBlockCurvedX0 twoBlockCurvedY ij
      rw [show twoBlockCurvedX0 = fun p ↦ (gllRefNodes 2 p.1 + 0) + (1 / 10 : ℝ) *
          (1 + 1 * gllRefNodes 2 p.1) * gllRefNodes 2 p.2 by
        ext p; simp only [twoBlockCurvedX0]; ring]
      exact twoBlockCurved_jacobian_pos 0 1 (by norm_num) ij
    · change 0 < metricJacobian (gllDiffMatrix 2) twoBlockCurvedX1 twoBlockCurvedY ij
      rw [show twoBlockCurvedX1 = fun p ↦ (gllRefNodes 2 p.1 + 2) + (1 / 10 : ℝ) *
          (1 + (-1) * gllRefNodes 2 p.1) * gllRefNodes 2 p.2 by
        ext p; simp only [twoBlockCurvedX1]; ring]
      exact twoBlockCurved_jacobian_pos 2 (-1) (by norm_num) ij
  · intro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
    fin_cases r₁; fin_cases r₂; cases b₁ <;> cases b₂ <;>
      simp_all [interfaceFace, twoBlockCurvedGrid_pairs]
  · intro r; fin_cases r
    change (faceEast 3 * blockRestr twoBlockNodeEquiv 0) * embeddingMatrix twoBlockPhi =
      permMatrix (Equiv.refl (Fin 3)) *
        ((faceWest 3 * blockRestr twoBlockNodeEquiv 1) * embeddingMatrix twoBlockPhi)
    rw [show permMatrix (Equiv.refl (Fin 3)) = 1 by ext i k; rfl, Matrix.one_mul]
    ext j q; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∀ k : Fin 18, (faceEast 3 * blockRestr twoBlockNodeEquiv 0) j k =
        if (⟨6 + j.val, by omega⟩ : Fin 18) = k then 1 else 0 := fun k ↦ by
      rw [faceEast_mul_blockRestr_apply twoBlockNodeEquiv 0 (by decide) j k]
      rw [show twoBlockNodeEquiv ⟨0, (⟨3 - 1, by decide⟩, j)⟩ = ⟨6 + j.val, by omega⟩ by
        fin_cases j <;> rfl]
    have hR : ∀ k : Fin 18, (faceWest 3 * blockRestr twoBlockNodeEquiv 1) j k =
        if (⟨9 + j.val, by omega⟩ : Fin 18) = k then 1 else 0 := fun k ↦ by
      rw [faceWest_mul_blockRestr_apply twoBlockNodeEquiv 1 (by decide) j k]
      rw [show twoBlockNodeEquiv ⟨1, (⟨0, by decide⟩, j)⟩ = ⟨9 + j.val, by omega⟩ by
        fin_cases j <;> rfl]
    simp_rw [hL, hR]
    rw [Finset.sum_eq_single ⟨6 + j.val, by omega⟩, Finset.sum_eq_single ⟨9 + j.val, by omega⟩]
    · simp [show twoBlockPhi ⟨9 + j.val, by omega⟩ = twoBlockPhi ⟨6 + j.val, by omega⟩ by
        simp only [twoBlockPhi, Fin.ext_iff]; split_ifs <;> omega]
    · intro k _ hk; simp [eq_comm, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro k _ hk; simp [eq_comm, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro r; fin_cases r
    change faceNormEast (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
        twoBlockCurvedX0 twoBlockCurvedY = permMatrix (Equiv.refl (Fin 3)) *
      faceNormWest (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2)
        twoBlockCurvedX1 twoBlockCurvedY * (permMatrix (Equiv.refl (Fin 3)))ᵀ
    rw [show permMatrix (Equiv.refl (Fin 3)) = 1 by ext i k; rfl, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one]
    exact twoBlockCurved_faceNorm_eq

/-- Positive definiteness of the reduced volume norm on `twoBlockCurvedGrid`. -/
theorem twoBlockCurved_reducedVolumeNorm_posDef : twoBlockCurvedGrid.reducedVolumeNorm.PosDef :=
  twoBlockCurvedGrid.reducedVolumeNorm_posDef twoBlockCurvedGrid_conforming

/-- Negative witness (a): non-surjective deduplication map fails `PosDef` for `reducedNorm`. -/
theorem not_posDef_reducedNorm_of_not_surjective :
    ¬ (reducedNorm (embeddingMatrix (fun _ : Fin 4 ↦ (0 : Fin 3)))
        (Matrix.diagonal (fun _ : Fin 4 ↦ (1 : ℝ)))).PosDef := by
  intro hpos; have h22 := hpos.diag_pos (i := (2 : Fin 3))
  rw [reducedNorm_embeddingMatrix_eq_diagonal, Matrix.diagonal_apply] at h22; simp at h22

end Witnesses

end PaperLib.NumericalAnalysis.SummationByParts
