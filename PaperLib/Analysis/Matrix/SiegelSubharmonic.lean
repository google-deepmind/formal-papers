module

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# Block Schur Complements, Siegel Subharmonicity, and Jacobian Covolume

This module develops three interconnected analytic and geometric tools on the Siegel upper
half-space `Matrix.SiegelUpperHalfSpace`:

1. **Block Schur-complement determinant, inversion, and rank-one bordered quadratic forms**:
   clean `IsUnit`-based block determinant and inverse formulas on `Matrix.fromBlocks A B C D`,
   specialized to real symmetric positive-definite rank-one bordered matrices
   `Matrix.borderedSymm L u V`, yielding the determinant identity, positive-definiteness
   criterion, explicit block inverse, and complex quadratic-form decomposition.
2. **Griffiths–Berndtsson subharmonicity on the Siegel upper half-space**:
   for the inverse-imaginary-part Hermitian quadratic form
   `Matrix.siegelQuadForm Z v = Re (vᴴ (Im Z)⁻¹ v)` along a holomorphic family `Z` in the Siegel
   upper half-space and a nowhere-vanishing holomorphic vector `v` on an open set `U ⊆ ℂ`, the
   logarithm `λ ↦ Real.log (Matrix.siegelQuadForm (Z λ) (v λ))` is `C²`, has nonnegative Levi
   diagonal by an elementary Wirtinger Cauchy–Schwarz identity, and is therefore plurisubharmonic
   on `U` via `Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg`.
3. **Jacobian complex torus lattice, covolume, and Bergman kernel density**:
   for `Z : Matrix.SiegelUpperHalfSpace ι`, the period lattice `Matrix.siegelLattice Z` spanned
   over `ℤ` by the standard basis vectors `Pi.single k 1` and the columns of `Z` is a full
   `ℝ`-lattice in `ι → ℂ` with exact Lebesgue covolume `det (Im Z)`. Every holomorphic function
   invariant under `siegelLattice Z` is constant by compactness and Liouville's theorem, and the
   associated constant Bergman kernel density `Matrix.jacobianBergmanDensity Z = (det (Im Z))⁻¹`
   equals the reciprocal covolume.

## Main declarations

- **Block Schur complements and bordered matrices**:
  `Matrix.det_fromBlocks_eq_det_mul_schur`, `Matrix.isUnit_det_fromBlocks_iff`,
  `Matrix.inv_fromBlocks_eq_of_isUnit`, `Matrix.borderedSymm`, `Matrix.borderedSymm_def`,
  `Matrix.isSymm_borderedSymm_iff`, `Matrix.det_borderedSymm_eq`,
  `Matrix.posDef_borderedSymm_iff`, `Matrix.inv_borderedSymm_eq`,
  `Matrix.inv_borderedSymm_quadForm`.
- **Siegel quadratic form and Griffiths–Berndtsson subharmonicity**:
  `Matrix.siegelQuadForm`, `Matrix.siegelQuadForm_def`, `Matrix.siegelQuadForm_eq_sum`,
  `Matrix.siegelQuadForm_nonneg`, `Matrix.siegelQuadForm_pos`, `Matrix.siegelQuadForm_zero`,
  `Matrix.siegelQuadForm_smul`, `Complex.contDiffOn_log_siegelQuadForm`,
  `Complex.re_leviForm_log_siegelQuadForm_nonneg`,
  `Complex.isPlurisubharmonicOn_log_siegelQuadForm`.
- **Jacobian lattice, covolume, and Bergman density**:
  `Matrix.siegelLattice`, `Matrix.siegelLattice_def`, `Matrix.piSingle_mem_siegelLattice`,
  `Matrix.col_mem_siegelLattice`, `Matrix.siegelLatticeBasis`,
  `Matrix.discreteTopology_siegelLattice`, `Matrix.isZLattice_siegelLattice`,
  `Matrix.covolume_siegelLattice`, `Matrix.periodic_siegelLattice_of_generators`,
  `Matrix.eq_const_of_differentiable_siegelLattice_periodic`,
  `Matrix.apply_eq_apply_of_differentiable_siegelLattice_periodic`,
  `Matrix.jacobianBergmanDensity`, `Matrix.jacobianBergmanDensity_def`,
  `Matrix.jacobianBergmanDensity_eq_inv_covolume`, `Matrix.jacobianBergmanDensity_pos`.
- **Witnesses**:
  `Matrix.borderedSymm_quadForm_witness_fin_two`,
  `Complex.isPlurisubharmonicOn_log_siegelQuadForm_witness_fin_two`,
  `Matrix.covolume_siegelLattice_witness_fin_two`.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate Matrix Topology

namespace Matrix

/-! ### Block Schur-Complement Determinant and Inversion -/

section BlockSchur

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- Determinant of a `2 × 2` block matrix with invertible bottom-right block:
`det (fromBlocks A B C D) = det D * det (A - B * D⁻¹ * C)`. -/
theorem det_fromBlocks_eq_det_mul_schur (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (hD : IsUnit D.det) :
    (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  let : Invertible D := invertibleOfIsUnitDet D hD
  simpa only [invOf_eq_nonsing_inv] using det_fromBlocks₂₂ A B C D

/-- When the bottom-right block `D` has unit determinant, `fromBlocks A B C D` has unit
determinant iff the Schur complement `A - B * D⁻¹ * C` has unit determinant. -/
theorem isUnit_det_fromBlocks_iff (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (hD : IsUnit D.det) :
    IsUnit (fromBlocks A B C D).det ↔ IsUnit (A - B * D⁻¹ * C).det := by
  rw [det_fromBlocks_eq_det_mul_schur A B C D hD, IsUnit.mul_iff, and_iff_right hD]

/-- Explicit block inverse of `fromBlocks A B C D` when both `D` and the Schur complement
`S = A - B * D⁻¹ * C` have unit determinants. -/
theorem inv_fromBlocks_eq_of_isUnit (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (hD : IsUnit D.det)
    (hS : IsUnit (A - B * D⁻¹ * C).det) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks (A - B * D⁻¹ * C)⁻¹ (-((A - B * D⁻¹ * C)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹))
        (D⁻¹ + D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹) := by
  let : Invertible D := invertibleOfIsUnitDet D hD
  have hS' : IsUnit (A - B * ⅟D * C).det := by simpa only [invOf_eq_nonsing_inv] using hS
  let : Invertible (A - B * ⅟D * C) := invertibleOfIsUnitDet _ hS'
  let : Invertible (fromBlocks A B C D) := fromBlocks₂₂Invertible A B C D
  simpa only [invOf_eq_nonsing_inv] using invOf_fromBlocks₂₂_eq A B C D

end BlockSchur

/-! ### Rank-One Bordered Symmetric Matrices -/

section BorderedSymm

/-- Symmetric rank-one bordering of a square matrix `V` by a scalar `L` and vector `u`:
`fromBlocks (of fun _ _ : Fin 1 ↦ L) (replicateRow (Fin 1) u) (replicateCol (Fin 1) u) V`. -/
def borderedSymm {ι R : Type*} (L : R) (u : ι → R) (V : Matrix ι ι R) :
    Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) R :=
  fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ L) (replicateRow (Fin 1) u) (replicateCol (Fin 1) u) V

/-- Unfolding identity for `Matrix.borderedSymm`. -/
theorem borderedSymm_def {ι R : Type*} (L : R) (u : ι → R) (V : Matrix ι ι R) :
    borderedSymm L u V =
      fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ L) (replicateRow (Fin 1) u)
        (replicateCol (Fin 1) u) V := (rfl)

/-- Top-left block entry of `Matrix.borderedSymm`. -/
@[simp, grind =]
theorem borderedSymm_apply₁₁ {ι R : Type*} (L : R) (u : ι → R) (V : Matrix ι ι R) (i j : Fin 1) :
    borderedSymm L u V (Sum.inl i) (Sum.inl j) = L := (rfl)

/-- Top-right block entry of `Matrix.borderedSymm`. -/
@[simp, grind =]
theorem borderedSymm_apply₁₂ {ι R : Type*} (L : R) (u : ι → R) (V : Matrix ι ι R)
    (i : Fin 1) (j : ι) :
    borderedSymm L u V (Sum.inl i) (Sum.inr j) = u j := (rfl)

/-- Bottom-left block entry of `Matrix.borderedSymm`. -/
@[simp, grind =]
theorem borderedSymm_apply₂₁ {ι R : Type*} (L : R) (u : ι → R) (V : Matrix ι ι R)
    (i : ι) (j : Fin 1) :
    borderedSymm L u V (Sum.inr i) (Sum.inl j) = u i := (rfl)

/-- Bottom-right block entry of `Matrix.borderedSymm`. -/
@[simp, grind =]
theorem borderedSymm_apply₂₂ {ι R : Type*} (L : R) (u : ι → R) (V : Matrix ι ι R) (i j : ι) :
    borderedSymm L u V (Sum.inr i) (Sum.inr j) = V i j := (rfl)

/-- A rank-one bordered matrix `borderedSymm L u V` is symmetric iff `V` is symmetric. -/
theorem isSymm_borderedSymm_iff {ι R : Type*} (L : R) (u : ι → R) (V : Matrix ι ι R) :
    (borderedSymm L u V).IsSymm ↔ V.IsSymm := by
  simp only [IsSymm, borderedSymm_def, fromBlocks_transpose, transpose_replicateRow,
    transpose_replicateCol, fromBlocks_inj, true_and]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  ext i j; rfl

/-- Rank-one Schur-complement determinant identity: for invertible `V`,
`(borderedSymm L u V).det = V.det * (L - u ⬝ᵥ (V⁻¹ *ᵥ u))`. -/
theorem det_borderedSymm_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (L : R) (u : ι → R) (V : Matrix ι ι R) (hV : IsUnit V.det) :
    (borderedSymm L u V).det = V.det * (L - u ⬝ᵥ (V⁻¹ *ᵥ u)) := by
  rw [borderedSymm_def, det_fromBlocks_eq_det_mul_schur _ _ _ _ hV, Matrix.mul_assoc,
    ← replicateCol_mulVec, replicateRow_mul_replicateCol, det_fin_one]
  rfl

/-- Positive-definiteness criterion for real symmetric rank-one bordered matrices: assuming
`V.IsSymm`, `borderedSymm L u V` is positive definite iff `V` is positive definite and the scalar
Schur complement `L - u ⬝ᵥ (V⁻¹ *ᵥ u)` is strictly positive. -/
theorem posDef_borderedSymm_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℝ) (u : ι → ℝ) {V : Matrix ι ι ℝ} (hV : V.IsSymm) :
    (borderedSymm L u V).PosDef ↔ V.PosDef ∧ 0 < L - u ⬝ᵥ (V⁻¹ *ᵥ u) := by
  constructor
  · intro hM
    have hVpd : V.PosDef := by
      have hsub : (borderedSymm L u V).submatrix Sum.inr Sum.inr = V := by ext i j; rfl
      exact hsub ▸ hM.submatrix Sum.inr_injective
    have hVdet : 0 < V.det := hVpd.det_pos
    have hMdet : 0 < (borderedSymm L u V).det := hM.det_pos
    rw [det_borderedSymm_eq L u V (isUnit_iff_ne_zero.mpr hVdet.ne')] at hMdet
    exact ⟨hVpd, pos_of_mul_pos_right hMdet hVdet.le⟩
  · rintro ⟨hVpd, hs⟩
    have hMsym : (borderedSymm L u V).IsSymm := (isSymm_borderedSymm_iff L u V).mpr hV
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hMsym) fun x hx ↦ ?_
    let x₀ : ℝ := x (Sum.inl 0)
    let y : ι → ℝ := fun i ↦ x (Sum.inr i)
    let q : ι → ℝ := V⁻¹ *ᵥ u
    let z : ι → ℝ := y + x₀ • q
    have hVq : V *ᵥ q = u := by
      rw [mulVec_mulVec, mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hVpd.det_pos.ne'), one_mulVec]
    have hquad : x ⬝ᵥ (borderedSymm L u V *ᵥ x) =
        (L - u ⬝ᵥ q) * x₀ ^ 2 + z ⬝ᵥ (V *ᵥ z) := by
      have h1 : x ⬝ᵥ (borderedSymm L u V *ᵥ x) =
          L * x₀ ^ 2 + x₀ * (u ⬝ᵥ y) + y ⬝ᵥ (x₀ • u) + y ⬝ᵥ (V *ᵥ y) := by
        simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
          borderedSymm_apply₁₁, borderedSymm_apply₁₂, borderedSymm_apply₂₁, borderedSymm_apply₂₂,
          Pi.smul_apply, smul_eq_mul, x₀, y, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        have hsum1 : ∑ i : ι, x (Sum.inl 0) * (u i * x (Sum.inr i)) =
            ∑ i : ι, x (Sum.inl 0) * u i * x (Sum.inr i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        have hsum2 : ∑ i : ι, x (Sum.inr i) * (u i * x (Sum.inl 0)) =
            ∑ i : ι, x (Sum.inr i) * (x (Sum.inl 0) * u i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        have hsum3 : ∑ i : ι, ∑ j : ι, x (Sum.inr i) * (V i j * x (Sum.inr j)) =
            ∑ i : ι, x (Sum.inr i) * ∑ j : ι, V i j * x (Sum.inr j) := by
          simp_rw [← Finset.mul_sum]
        rw [hsum1, hsum2, hsum3]; ring
      have h2 : z ⬝ᵥ (V *ᵥ z) =
          y ⬝ᵥ (V *ᵥ y) + x₀ * (y ⬝ᵥ u) + x₀ * (q ⬝ᵥ (V *ᵥ y)) + x₀ ^ 2 * (q ⬝ᵥ u) := by
        simp only [z, mulVec_add, mulVec_smul, hVq, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have h3 : q ⬝ᵥ (V *ᵥ y) = u ⬝ᵥ y := by
        rw [hV.dotProduct_mulVec_comm, hVq, dotProduct_comm]
      have h4 : y ⬝ᵥ (x₀ • u) = x₀ * (u ⬝ᵥ y) := by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      rw [h1, h2, h3, h4, dotProduct_comm y u, dotProduct_comm q u]
      ring
    rw [star_trivial, hquad]
    by_cases hx0 : x₀ = 0
    · have hz : z ≠ 0 := by
        intro hz0
        apply hx
        ext (i | i)
        · fin_cases i; exact hx0
        · have hi := congrFun hz0 i
          simpa [z, hx0, y] using hi
      rw [hx0, zero_pow two_ne_zero, mul_zero, zero_add]
      simpa only [star_trivial] using hVpd.dotProduct_mulVec_pos hz
    · exact add_pos_of_pos_of_nonneg (mul_pos hs (sq_pos_of_ne_zero hx0))
        (by simpa only [star_trivial] using hVpd.posSemidef.dotProduct_mulVec_nonneg z)

/-- Explicit block inverse of a symmetric rank-one bordered matrix over a field when both `V` and
the scalar Schur complement `s = L - u ⬝ᵥ (V⁻¹ *ᵥ u)` are invertible. -/
theorem inv_borderedSymm_eq {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (L : K) (u : ι → K) {V : Matrix ι ι K} (hV : V.IsSymm) (hVdet : IsUnit V.det)
    (hs : L - u ⬝ᵥ (V⁻¹ *ᵥ u) ≠ 0) :
    let s := L - u ⬝ᵥ (V⁻¹ *ᵥ u)
    let q := V⁻¹ *ᵥ u
    (borderedSymm L u V)⁻¹ =
      fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹) (-(s⁻¹ • replicateRow (Fin 1) q))
        (-(s⁻¹ • replicateCol (Fin 1) q)) (V⁻¹ + s⁻¹ • vecMulVec q q) := by
  intro s q
  have hSmat : (Matrix.of fun _ _ : Fin 1 ↦ L) -
      replicateRow (Fin 1) u * V⁻¹ * replicateCol (Fin 1) u = Matrix.of fun _ _ : Fin 1 ↦ s := by
    rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol]
    ext i j; rfl
  have hSdet : IsUnit ((Matrix.of fun _ _ : Fin 1 ↦ L) -
      replicateRow (Fin 1) u * V⁻¹ * replicateCol (Fin 1) u).det := by
    rw [hSmat, det_fin_one]; exact isUnit_iff_ne_zero.mpr hs
  have hSinv : (Matrix.of fun _ _ : Fin 1 ↦ s)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ s⁻¹ := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.mul_apply] using mul_inv_cancel₀ hs
  have hVinv_sym : V⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hV.eq]
  have huVinv : u ᵥ* V⁻¹ = q := by
    rw [← transpose_transpose V⁻¹, hVinv_sym.eq, vecMul_transpose]
  have hB12 : (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹) * replicateRow (Fin 1) u * V⁻¹ =
      s⁻¹ • replicateRow (Fin 1) q := by
    rw [Matrix.mul_assoc, ← replicateRow_vecMul, huVinv]
    ext i j; simp [Matrix.mul_apply]
  have hB21 : V⁻¹ * replicateCol (Fin 1) u * (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹) =
      s⁻¹ • replicateCol (Fin 1) q := by
    rw [← replicateCol_mulVec]
    ext i j; simp [Matrix.mul_apply, q, mul_comm]
  have hB22 : V⁻¹ * replicateCol (Fin 1) u * (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹) *
      replicateRow (Fin 1) u * V⁻¹ = s⁻¹ • vecMulVec q q := by
    rw [hB21, Matrix.mul_assoc, ← replicateRow_vecMul, huVinv, Matrix.smul_mul]
    congr 1
    exact (vecMulVec_eq (Fin 1) q q).symm
  rw [borderedSymm_def, inv_fromBlocks_eq_of_isUnit _ _ _ _ hVdet hSdet, hSmat, hSinv, hB12, hB22,
    hB21]

/-- Rank-one Schur-complement quadratic-form identity for the inverse of a real symmetric
positive-definite bordered matrix `M = borderedSymm L u V`: for every `w₀ : ℂ` and `w : ι → ℂ`,
packing `W = Sum.elim (fun _ : Fin 1 ↦ w₀) w` decomposes `Re (Wᴴ M⁻¹ W)` into `Re (wᴴ V⁻¹ w)`
plus a nonnegative square weighted by the reciprocal Schur complement `(L - u ⬝ᵥ (V⁻¹ *ᵥ u))⁻¹`. -/
theorem inv_borderedSymm_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℝ) (u : ι → ℝ) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (hs : 0 < L - u ⬝ᵥ (V⁻¹ *ᵥ u)) (w₀ : ℂ) (w : ι → ℂ) :
    let W : Fin 1 ⊕ ι → ℂ := Sum.elim (fun _ : Fin 1 ↦ w₀) w
    ((star W) ⬝ᵥ ((borderedSymm L u V)⁻¹.map Complex.ofReal *ᵥ W)).re =
      ((star w) ⬝ᵥ (V⁻¹.map Complex.ofReal *ᵥ w)).re +
        (L - u ⬝ᵥ (V⁻¹ *ᵥ u))⁻¹ * ‖w₀ - ∑ i : ι, (((V⁻¹ *ᵥ u) i : ℂ) * w i)‖ ^ 2 := by
  intro W
  set s : ℝ := L - u ⬝ᵥ (V⁻¹ *ᵥ u)
  set q : ι → ℝ := V⁻¹ *ᵥ u
  set α : ℂ := ∑ i : ι, (q i : ℂ) * w i
  have hVsym : V.IsSymm := isHermitian_iff_isSymm.mp hV.isHermitian
  have hinv := inv_borderedSymm_eq L u hVsym (isUnit_iff_ne_zero.mpr hV.det_pos.ne') hs.ne'
  dsimp only at hinv
  have hsum : (star W) ⬝ᵥ ((borderedSymm L u V)⁻¹.map Complex.ofReal *ᵥ W) =
      (star w) ⬝ᵥ (V⁻¹.map Complex.ofReal *ᵥ w) +
        (s⁻¹ : ℂ) * (conj (w₀ - α) * (w₀ - α)) := by
    have hα_conj : conj α = ∑ i : ι, (q i : ℂ) * conj (w i) := by
      simp [α, map_sum, map_mul]
    have hinv' : (borderedSymm L u V)⁻¹ =
        fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹) (-(s⁻¹ • replicateRow (Fin 1) q))
          (-(s⁻¹ • replicateCol (Fin 1) q)) (V⁻¹ + s⁻¹ • vecMulVec q q) := hinv
    rw [hinv']
    have hlhs : (star W) ⬝ᵥ
        ((fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹) (-(s⁻¹ • replicateRow (Fin 1) q))
          (-(s⁻¹ • replicateCol (Fin 1) q)) (V⁻¹ + s⁻¹ • vecMulVec q q)).map Complex.ofReal *ᵥ W) =
        conj w₀ * ((s⁻¹ : ℂ) * w₀ + ∑ j : ι, -((s⁻¹ : ℂ) * (q j : ℂ)) * w j) +
          ∑ i : ι, conj (w i) * (-((s⁻¹ : ℂ) * (q i : ℂ)) * w₀ +
            ∑ j : ι, ((V⁻¹ i j : ℂ) + (s⁻¹ : ℂ) * ((q i : ℂ) * (q j : ℂ))) * w j) := by
      simp only [W, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl,
        Sum.elim_inr, Pi.star_apply, Complex.star_def, Matrix.map_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, replicateRow_apply,
        replicateCol_apply, vecMulVec_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_inv]
    have ht1 : conj w₀ * ((s⁻¹ : ℂ) * w₀ + ∑ j : ι, -((s⁻¹ : ℂ) * (q j : ℂ)) * w j) =
        (s⁻¹ : ℂ) * (conj w₀ * w₀ - conj w₀ * α) := by
      have hsub : ∑ j : ι, -((s⁻¹ : ℂ) * (q j : ℂ)) * w j = -(s⁻¹ : ℂ) * α := by
        simp only [α, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]; ring
    have ht2 : ∑ i : ι, conj (w i) * (-((s⁻¹ : ℂ) * (q i : ℂ)) * w₀ +
          ∑ j : ι, ((V⁻¹ i j : ℂ) + (s⁻¹ : ℂ) * ((q i : ℂ) * (q j : ℂ))) * w j) =
        (star w ⬝ᵥ (V⁻¹.map Complex.ofReal *ᵥ w)) +
          (s⁻¹ : ℂ) * (-(conj α * w₀) + conj α * α) := by
      have hterm : ∀ i : ι,
          conj (w i) * (-((s⁻¹ : ℂ) * (q i : ℂ)) * w₀ +
            ∑ j : ι, ((V⁻¹ i j : ℂ) + (s⁻¹ : ℂ) * ((q i : ℂ) * (q j : ℂ))) * w j) =
          conj (w i) * (∑ j : ι, (V⁻¹ i j : ℂ) * w j) +
            (s⁻¹ : ℂ) * (-((q i : ℂ) * conj (w i) * w₀) + ((q i : ℂ) * conj (w i)) * α) := by
        intro i
        have hinner : ∑ j : ι, ((V⁻¹ i j : ℂ) + (s⁻¹ : ℂ) * ((q i : ℂ) * (q j : ℂ))) * w j =
            (∑ j : ι, (V⁻¹ i j : ℂ) * w j) + (s⁻¹ : ℂ) * ((q i : ℂ) * α) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rfl
        rw [hinner]; ring
      have htail : ∑ i : ι,
          (s⁻¹ : ℂ) * (-((q i : ℂ) * conj (w i) * w₀) + ((q i : ℂ) * conj (w i)) * α) =
          (s⁻¹ : ℂ) * (-(conj α * w₀) + conj α * α) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← hα_conj]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, htail]
      rfl
    rw [hlhs, ht1, ht2, map_sub]
    ring
  have hnorm : conj (w₀ - α) * (w₀ - α) = ((‖w₀ - α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum, hnorm, Complex.add_re, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

end BorderedSymm

/-! ### Siegel Quadratic Form -/

section SiegelQuadForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Siegel Hermitian quadratic form `Re (vᴴ (Im Z)⁻¹ v)` associated to a complex square
matrix `Z` and complex vector `v`. -/
noncomputable def siegelQuadForm (Z : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  ((star v) ⬝ᵥ ((Z.map Complex.im)⁻¹.map Complex.ofReal *ᵥ v)).re

/-- Unfolding identity for `Matrix.siegelQuadForm`. -/
theorem siegelQuadForm_def (Z : Matrix ι ι ℂ) (v : ι → ℂ) :
    siegelQuadForm Z v =
      ((star v) ⬝ᵥ ((Z.map Complex.im)⁻¹.map Complex.ofReal *ᵥ v)).re := (rfl)

/-- Explicit double-sum evaluation of `Matrix.siegelQuadForm`. -/
theorem siegelQuadForm_eq_sum (Z : Matrix ι ι ℂ) (v : ι → ℂ) :
    siegelQuadForm Z v =
      ∑ i : ι, ∑ j : ι, (Z.map Complex.im)⁻¹ i j * (conj (v i) * v j).re := by
  simp only [siegelQuadForm_def, dotProduct, mulVec, Pi.star_apply, Complex.star_def,
    Matrix.map_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show conj (v i) * ((((Z.map Complex.im)⁻¹ i j : ℝ) : ℂ) * v j) =
      (((Z.map Complex.im)⁻¹ i j : ℝ) : ℂ) * (conj (v i) * v j) by ring,
    Complex.re_ofReal_mul]

/-- Real symmetric matrices act as Hermitian forms on `ι → ℂ` with real quadratic values. -/
private lemma star_dotProduct_map_ofReal_mulVec_eq_real {ι' : Type*} [Fintype ι']
    {A : Matrix ι' ι' ℝ} (hA : A.IsSymm) (v : ι' → ℂ) :
    star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v) =
      ((star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)).re : ℂ) := by
  symm; apply Complex.conj_eq_iff_re.mp
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply, map_sum,
    map_mul, Complex.conj_conj, Complex.conj_ofReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := congrFun (congrFun hA.eq i) j
  rw [hij]; ring

/-- Real-and-imaginary splitting of `Re (vᴴ A v)` for a real symmetric matrix `A`. -/
private lemma re_star_dotProduct_map_ofReal_mulVec {ι' : Type*} [Fintype ι']
    {A : Matrix ι' ι' ℝ} (v : ι' → ℂ) :
    (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (A *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (A *ᵥ fun i ↦ (v i).im) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
    Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For `Z` in the Siegel upper half-space, the complex quadratic form
`star v ⬝ᵥ ((Im Z)⁻¹ *ᵥ v)` equals the real coercion `(siegelQuadForm Z v : ℂ)`. -/
theorem ofReal_siegelQuadForm {Z : Matrix ι ι ℂ} (hZ : Z.IsSiegelUpperHalf) (v : ι → ℂ) :
    (siegelQuadForm Z v : ℂ) =
      star v ⬝ᵥ ((Z.map Complex.im)⁻¹.map Complex.ofReal *ᵥ v) :=
  (star_dotProduct_map_ofReal_mulVec_eq_real
    (isHermitian_iff_isSymm.mp hZ.posDef_im.inv.isHermitian) v).symm

/-- `Matrix.siegelQuadForm Z 0 = 0`. -/
@[simp, grind =]
theorem siegelQuadForm_zero (Z : Matrix ι ι ℂ) : siegelQuadForm Z 0 = 0 := by
  simp [siegelQuadForm_def]

/-- `Matrix.siegelQuadForm Z (c • v) = ‖c‖ ^ 2 * Matrix.siegelQuadForm Z v` for `c : ℂ`. -/
theorem siegelQuadForm_smul (Z : Matrix ι ι ℂ) (c : ℂ) (v : ι → ℂ) :
    siegelQuadForm Z (c • v) = ‖c‖ ^ 2 * siegelQuadForm Z v := by
  rw [siegelQuadForm_def, siegelQuadForm_def, star_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, mul_comm (conj c) c,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

/-- Nonnegativity of `Matrix.siegelQuadForm Z v` for `Z` in the Siegel upper half-space. -/
theorem siegelQuadForm_nonneg {Z : Matrix ι ι ℂ} (hZ : Z.IsSiegelUpperHalf) (v : ι → ℂ) :
    0 ≤ siegelQuadForm Z v := by
  have hK : (Z.map Complex.im)⁻¹.PosDef := hZ.posDef_im.inv
  rw [siegelQuadForm_def, re_star_dotProduct_map_ofReal_mulVec]
  exact add_nonneg
    (by simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg _)
    (by simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg _)

/-- Strict positivity of `Matrix.siegelQuadForm Z v` for `Z` in the Siegel upper half-space and
nonzero `v : ι → ℂ`. -/
theorem siegelQuadForm_pos {Z : Matrix ι ι ℂ} (hZ : Z.IsSiegelUpperHalf) {v : ι → ℂ}
    (hv : v ≠ 0) : 0 < siegelQuadForm Z v := by
  have hK : (Z.map Complex.im)⁻¹.PosDef := hZ.posDef_im.inv
  rw [siegelQuadForm_def, re_star_dotProduct_map_ofReal_mulVec]
  have huv : (fun i ↦ (v i).re) ≠ 0 ∨ (fun i ↦ (v i).im) ≠ 0 := by
    by_contra! h
    exact hv (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  rcases huv with hu | hw
  · exact add_pos_of_pos_of_nonneg
      (by simpa only [star_trivial] using hK.dotProduct_mulVec_pos hu)
      (by simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos
      (by simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hK.dotProduct_mulVec_pos hw)

end SiegelQuadForm

end Matrix

/-! ### Griffiths–Berndtsson Subharmonicity on the Siegel Upper Half-Space -/

namespace Complex

section WirtingerHelpers

private lemma wirtingerDeriv_fun_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {x : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    TauCeti.wirtingerDeriv (fun z ↦ ∑ i ∈ s, g i z) x 1 =
      ∑ i ∈ s, TauCeti.wirtingerDeriv (g i) x 1 := by
  simp only [TauCeti.wirtingerDeriv_apply, fderiv_fun_sum h, sum_apply, Finset.smul_sum,
    ← Finset.sum_sub_distrib]

private lemma wirtingerDeriv_fun_mul {f g : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    TauCeti.wirtingerDeriv (fun z ↦ f z * g z) x 1 =
      f x * TauCeti.wirtingerDeriv g x 1 + g x * TauCeti.wirtingerDeriv f x 1 := by
  simp only [TauCeti.wirtingerDeriv_apply, fderiv_fun_mul hf hg, add_apply, smul_apply,
    smul_eq_mul]
  ring

private lemma wirtingerDeriv_conj_comp {g : ℂ → ℂ} {x : ℂ} (hg : DifferentiableAt ℝ g x) :
    TauCeti.wirtingerDeriv (fun z ↦ conj (g z)) x 1 =
      conj (TauCeti.conjWirtingerDeriv g x 1) := by
  have hd : HasFDerivAt (fun z ↦ conj (g z))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hg.hasFDerivAt
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul, map_mul, map_add, map_inv₀, map_ofNat, Complex.conj_I]
  ring

private lemma conjWirtingerDeriv_conj_comp {g : ℂ → ℂ} {x : ℂ} (hg : DifferentiableAt ℝ g x) :
    TauCeti.conjWirtingerDeriv (fun z ↦ conj (g z)) x 1 =
      conj (TauCeti.wirtingerDeriv g x 1) := by
  have hd : HasFDerivAt (fun z ↦ conj (g z))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hg.hasFDerivAt
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul, map_mul, map_sub, map_inv₀, map_ofNat, Complex.conj_I]
  ring

private lemma wirtingerDeriv_ofReal_im_comp {g : ℂ → ℂ} {x : ℂ} (hg : DifferentiableAt ℂ g x) :
    TauCeti.wirtingerDeriv (fun z ↦ ((g z).im : ℂ)) x 1 = -(I / 2) * deriv g x := by
  have hfun : (fun z ↦ ((g z).im : ℂ)) = fun z ↦ -(I / 2) * (g z - conj (g z)) := by
    funext z; apply Complex.ext <;> simp; ring
  have hgr : DifferentiableAt ℝ g x := hg.restrictScalars ℝ
  have hgc : DifferentiableAt ℝ (fun z ↦ conj (g z)) x :=
    Complex.conjCLE.differentiableAt.comp x hgr
  have hsub_d : DifferentiableAt ℝ (fun z ↦ g z - conj (g z)) x := hgr.sub hgc
  rw [hfun, wirtingerDeriv_fun_mul (differentiableAt_const (-(I / 2))) hsub_d]
  have hsub : TauCeti.wirtingerDeriv (fun z ↦ g z - conj (g z)) x 1 =
      TauCeti.wirtingerDeriv g x 1 - TauCeti.wirtingerDeriv (fun z ↦ conj (g z)) x 1 := by
    change TauCeti.wirtingerDeriv (g - fun z ↦ conj (g z)) x 1 = _
    rw [TauCeti.wirtingerDeriv_sub hgr hgc, sub_apply]
  have hc0 : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ -(I / 2)) x 1 = 0 := by
    rw [TauCeti.wirtingerDeriv_apply, fderiv_const_apply]; simp
  rw [hsub, hc0, wirtingerDeriv_conj_comp hgr, hg.conjWirtingerDeriv_eq_zero,
    hg.wirtingerDeriv_eq_fderiv, zero_apply, map_zero, sub_zero, mul_zero, add_zero,
    fderiv_eq_smul_deriv, smul_eq_mul, one_mul]

private lemma conjWirtingerDeriv_ofReal_im_comp {g : ℂ → ℂ} {x : ℂ} (hg : DifferentiableAt ℂ g x) :
    TauCeti.conjWirtingerDeriv (fun z ↦ ((g z).im : ℂ)) x 1 = (I / 2) * conj (deriv g x) := by
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, wirtingerDeriv_ofReal_im_comp hg,
    map_mul, map_neg, map_div₀, Complex.conj_I, map_ofNat]
  ring

private lemma star_mulVec_dotProduct {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    Complex.star_def, star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma star_dotProduct_ofReal_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (x y : ι → ℂ) :
    star (M.map Complex.ofReal *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (M.map Complex.ofReal *ᵥ y) := by
  rw [star_mulVec_dotProduct]
  congr 2
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hM.eq i) j)

end WirtingerHelpers

section GriffithsBerndtsson

open scoped Matrix Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma contDiffOn_det_of_entrywise {H : ℂ → Matrix ι ι ℝ} {U : Set ℂ} {n : WithTop ℕ∞}
    (hH : ∀ i j, ContDiffOn ℝ n (fun z ↦ H z i j) U) :
    ContDiffOn ℝ n (fun z ↦ (H z).det) U := by
  have heq : (fun z ↦ (H z).det) =
      fun z ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, H z (σ i) i := by
    funext z; exact Matrix.det_apply' (H z)
  rw [heq]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hH (σ i) i)

private lemma contDiffOn_inv_entrywise {H : ℂ → Matrix ι ι ℝ} {U : Set ℂ} {n : WithTop ℕ∞}
    (hH : ∀ i j, ContDiffOn ℝ n (fun z ↦ H z i j) U)
    (hdet : ∀ z ∈ U, (H z).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ n (fun z ↦ (H z)⁻¹ i j) U := by
  have heq : (fun z ↦ (H z)⁻¹ i j) =
      fun z ↦ ((H z).det)⁻¹ * ((H z).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      Matrix.adjugate_apply]
  rw [heq]
  refine (contDiffOn_det_of_entrywise hH).inv hdet |>.mul (contDiffOn_det_of_entrywise fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    simpa [Matrix.updateRow_self] using (contDiffOn_const : ContDiffOn ℝ n (fun _ : ℂ ↦ _) U)
  · simpa [Matrix.updateRow_ne hr] using hH r c

private lemma contDiffOn_siegelQuadForm_infty {U : Set ℂ} (hU : IsOpen U)
    {Z : ℂ → Matrix ι ι ℂ} (hZ : DifferentiableOn ℂ Z U)
    (hZ_mem : ∀ z ∈ U, (Z z).IsSiegelUpperHalf)
    {v : ℂ → (ι → ℂ)} (hv : DifferentiableOn ℂ v U) :
    ContDiffOn ℝ ⊤ (fun z ↦ Matrix.siegelQuadForm (Z z) (v z)) U := by
  have hZc : ContDiffOn ℂ ⊤ Z U := hZ.contDiffOn hU
  have hvc : ContDiffOn ℂ ⊤ v U := hv.contDiffOn hU
  have hZij : ∀ i j, ContDiffOn ℝ ⊤ (fun z ↦ Z z i j) U := fun i j ↦
    ((contDiffOn_pi.mp (contDiffOn_pi.mp hZc i) j).restrict_scalars ℝ)
  have hvi : ∀ i, ContDiffOn ℝ ⊤ (fun z ↦ v z i) U := fun i ↦
    (contDiffOn_pi.mp hvc i).restrict_scalars ℝ
  have hHij : ∀ i j, ContDiffOn ℝ ⊤ (fun z ↦ (Z z).map Complex.im i j) U := fun i j ↦
    Complex.imCLM.contDiff.comp_contDiffOn (hZij i j)
  have hdet : ∀ z ∈ U, ((Z z).map Complex.im).det ≠ 0 := fun z hz ↦
    (hZ_mem z hz).posDef_im.det_pos.ne'
  have heq : (fun z ↦ Matrix.siegelQuadForm (Z z) (v z)) =
      fun z ↦ ∑ i : ι, ∑ j : ι,
        ((Z z).map Complex.im)⁻¹ i j * (conj (v z i) * v z j).re := by
    funext z; exact Matrix.siegelQuadForm_eq_sum (Z z) (v z)
  rw [heq]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (contDiffOn_inv_entrywise hHij hdet i j).mul ?_
  exact Complex.reCLM.contDiff.comp_contDiffOn
    ((Complex.conjCLE.contDiff.comp_contDiffOn (hvi i)).mul (hvi j))

/-- Smoothness (`C²`) of `λ ↦ Real.log (Matrix.siegelQuadForm (Z λ) (v λ))` for holomorphic
`Z` in the Siegel upper half-space and nowhere-vanishing holomorphic `v` on an open set `U ⊆ ℂ`. -/
theorem contDiffOn_log_siegelQuadForm {U : Set ℂ} (hU : IsOpen U)
    {Z : ℂ → Matrix ι ι ℂ} (hZ : DifferentiableOn ℂ Z U)
    (hZ_mem : ∀ z ∈ U, (Z z).IsSiegelUpperHalf)
    {v : ℂ → (ι → ℂ)} (hv : DifferentiableOn ℂ v U)
    (hv_ne : ∀ z ∈ U, v z ≠ 0) :
    ContDiffOn ℝ 2 (fun z ↦ Real.log (Matrix.siegelQuadForm (Z z) (v z))) U :=
  ((contDiffOn_siegelQuadForm_infty hU hZ hZ_mem hv).log
    fun z hz ↦ (Matrix.siegelQuadForm_pos (hZ_mem z hz) (hv_ne z hz)).ne').of_le (by simp)

/-- Positivity of the Levi diagonal of `λ ↦ Real.log (Matrix.siegelQuadForm (Z λ) (v λ))`
(Griffiths–Berndtsson curvature inequality): for holomorphic `Z` in the Siegel upper half-space
and nowhere-vanishing holomorphic `v` on an open set `U ⊆ ℂ`,
`0 ≤ (TauCeti.leviForm (fun z ↦ Real.log (Matrix.siegelQuadForm (Z z) (v z))) λ 1 1).re` for
every `λ ∈ U`. -/
theorem re_leviForm_log_siegelQuadForm_nonneg {U : Set ℂ} (hU : IsOpen U)
    {Z : ℂ → Matrix ι ι ℂ} (hZ : DifferentiableOn ℂ Z U)
    (hZ_mem : ∀ z ∈ U, (Z z).IsSiegelUpperHalf)
    {v : ℂ → (ι → ℂ)} (hv : DifferentiableOn ℂ v U)
    (hv_ne : ∀ z ∈ U, v z ≠ 0) :
    ∀ z ∈ U,
      0 ≤ (TauCeti.leviForm (fun w ↦ Real.log (Matrix.siegelQuadForm (Z w) (v w))) z 1 1).re := by
  let f : ℂ → ℝ := fun z ↦ Matrix.siegelQuadForm (Z z) (v z)
  let HC : ℂ → Matrix ι ι ℂ := fun z ↦ ((Z z).map Complex.im).map Complex.ofReal
  let KC : ℂ → Matrix ι ι ℂ := fun z ↦ ((Z z).map Complex.im)⁻¹.map Complex.ofReal
  let A : ℂ → Matrix ι ι ℂ := fun z ↦
    Matrix.of fun i j ↦ -(I / 2) * deriv (fun ζ ↦ Z ζ i j) z
  let w : ℂ → (ι → ℂ) := fun z ↦ KC z *ᵥ v z
  let u : ℂ → (ι → ℂ) := fun z ↦ (fun i ↦ deriv (fun ζ ↦ v ζ i) z) - A z *ᵥ w z
  have hZij_hol : ∀ i j, DifferentiableOn ℂ (fun z ↦ Z z i j) U := fun i j ↦
    differentiableOn_pi.mp (differentiableOn_pi.mp hZ i) j
  have hvi_hol : ∀ i, DifferentiableOn ℂ (fun z ↦ v z i) U := fun i ↦
    differentiableOn_pi.mp hv i
  have hZij_cinf : ∀ i j, ContDiffOn ℝ ⊤ (fun z ↦ Z z i j) U := fun i j ↦
    ((hZij_hol i j).contDiffOn hU).restrict_scalars ℝ
  have hHij_cinf : ∀ i j, ContDiffOn ℝ ⊤ (fun z ↦ (Z z).map Complex.im i j) U := fun i j ↦
    Complex.imCLM.contDiff.comp_contDiffOn (hZij_cinf i j)
  have hdet_ne : ∀ z ∈ U, ((Z z).map Complex.im).det ≠ 0 := fun z hz ↦
    (hZ_mem z hz).posDef_im.det_pos.ne'
  have hKij_cinf : ∀ i j, ContDiffOn ℝ ⊤ (fun z ↦ ((Z z).map Complex.im)⁻¹ i j) U := fun i j ↦
    contDiffOn_inv_entrywise hHij_cinf hdet_ne i j
  have hHC_diff : ∀ i j, ∀ z ∈ U, DifferentiableAt ℝ (fun ζ ↦ HC ζ i j) z := fun i j z hz ↦
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hHij_cinf i j)).contDiffAt (hU.mem_nhds hz)
      |>.differentiableAt (by simp)
  have hKC_diff : ∀ i j, ∀ z ∈ U, DifferentiableAt ℝ (fun ζ ↦ KC ζ i j) z := fun i j z hz ↦
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hKij_cinf i j)).contDiffAt (hU.mem_nhds hz)
      |>.differentiableAt (by simp)
  have hvi_diff : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (fun ζ ↦ v ζ i) z := fun i z hz ↦
    ((hvi_hol i z hz).differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ
  have hA_hol : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) U := fun i j ↦
    (differentiableOn_const _).mul ((hZij_hol i j).deriv hU)
  have hv'_hol : ∀ i, DifferentiableOn ℂ (fun z ↦ deriv (fun ζ ↦ v ζ i) z) U := fun i ↦
    (hvi_hol i).deriv hU
  have hHC_mul_KC : ∀ z ∈ U, HC z * KC z = 1 := fun z hz ↦ by
    ext i j
    have hij : ∑ k : ι, (Z z i k).im * ((Z z).map Complex.im)⁻¹ k j = (1 : Matrix ι ι ℝ) i j := by
      simpa [Matrix.mul_apply] using congrFun (congrFun
        (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet_ne z hz))) i) j
    simp only [HC, KC, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hij]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hKC_mul_HC : ∀ z ∈ U, KC z * HC z = 1 := fun z hz ↦ by
    ext i j
    have hij : ∑ k : ι, ((Z z).map Complex.im)⁻¹ i k * (Z z k j).im = (1 : Matrix ι ι ℝ) i j := by
      simpa [Matrix.mul_apply] using congrFun (congrFun
        (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet_ne z hz))) i) j
    simp only [HC, KC, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hij]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hK_symm : ∀ z ∈ U, ((Z z).map Complex.im)⁻¹.IsSymm := fun z hz ↦
    Matrix.isHermitian_iff_isSymm.mp (hZ_mem z hz).posDef_im.inv.isHermitian
  have hA_conjTranspose : ∀ z ∈ U, (A z)ᴴ =
      Matrix.of fun i j ↦ (I / 2) * conj (deriv (fun ζ ↦ Z ζ i j) z) := fun z hz ↦ by
    ext i j
    have hEq : (fun ζ ↦ Z ζ j i) =ᶠ[𝓝 z] fun ζ ↦ Z ζ i j := by
      filter_upwards [hU.mem_nhds hz] with ζ hζ
      exact congrFun (congrFun (hZ_mem ζ hζ).isSymm.eq i) j
    simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply, hEq.deriv_eq, star_def, map_mul,
      map_neg, map_div₀, Complex.conj_I, map_ofNat]
    ring
  have hdKC : ∀ z ∈ U, ∀ i j,
      TauCeti.wirtingerDeriv (fun ζ ↦ KC ζ i j) z 1 = -(KC z * A z * KC z) i j := by
    intro z hz
    let dKC : Matrix ι ι ℂ := Matrix.of fun i j ↦ TauCeti.wirtingerDeriv (fun ζ ↦ KC ζ i j) z 1
    have hprod : dKC * HC z + KC z * A z = 0 := by
      ext i j
      have hconst : (fun ζ ↦ ∑ k : ι, KC ζ i k * HC ζ k j) =ᶠ[𝓝 z]
          fun _ ↦ (1 : Matrix ι ι ℂ) i j := by
        filter_upwards [hU.mem_nhds hz] with ζ hζ
        simpa [Matrix.mul_apply] using congrFun (congrFun (hKC_mul_HC ζ hζ) i) j
      have h0 : TauCeti.wirtingerDeriv (fun ζ ↦ ∑ k : ι, KC ζ i k * HC ζ k j) z 1 = 0 := by
        rw [hconst.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply, fderiv_const_apply]; simp
      rw [wirtingerDeriv_fun_sum Finset.univ (g := fun k ζ ↦ KC ζ i k * HC ζ k j)
        (fun k _ ↦ (hKC_diff i k z hz).mul (hHC_diff k j z hz))] at h0
      have hterm : ∀ k : ι, TauCeti.wirtingerDeriv (fun ζ ↦ KC ζ i k * HC ζ k j) z 1 =
          dKC i k * HC z k j + KC z i k * A z k j := fun k ↦ by
        rw [wirtingerDeriv_fun_mul (hKC_diff i k z hz) (hHC_diff k j z hz)]
        have hdk : TauCeti.wirtingerDeriv (fun ζ ↦ HC ζ k j) z 1 = A z k j :=
          wirtingerDeriv_ofReal_im_comp ((hZij_hol k j z hz).differentiableAt (hU.mem_nhds hz))
        rw [hdk]; dsimp [dKC]; ring
      simp_rw [hterm, Finset.sum_add_distrib] at h0
      simpa [Matrix.add_apply, Matrix.mul_apply] using h0
    have hsol : dKC = -(KC z * A z * KC z) := eq_neg_of_add_eq_zero_left <| by
      simpa [Matrix.add_mul, Matrix.mul_assoc, hHC_mul_KC z hz] using congrArg (· * KC z) hprod
    exact fun i j ↦ congrFun (congrFun hsol i) j
  have hdbarKC : ∀ z ∈ U, ∀ i j,
      TauCeti.conjWirtingerDeriv (fun ζ ↦ KC ζ i j) z 1 = -(KC z * (A z)ᴴ * KC z) i j := by
    intro z hz
    let dbKC : Matrix ι ι ℂ :=
      Matrix.of fun i j ↦ TauCeti.conjWirtingerDeriv (fun ζ ↦ KC ζ i j) z 1
    have hprod : dbKC * HC z + KC z * (A z)ᴴ = 0 := by
      ext i j
      have hconst : (fun ζ ↦ ∑ k : ι, KC ζ i k * HC ζ k j) =ᶠ[𝓝 z]
          fun _ ↦ (1 : Matrix ι ι ℂ) i j := by
        filter_upwards [hU.mem_nhds hz] with ζ hζ
        simpa [Matrix.mul_apply] using congrFun (congrFun (hKC_mul_HC ζ hζ) i) j
      have h0 : TauCeti.conjWirtingerDeriv (fun ζ ↦ ∑ k : ι, KC ζ i k * HC ζ k j) z 1 = 0 := by
        rw [hconst.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply, fderiv_const_apply]
        simp
      have hsum_d := congrArg (· (1 : ℂ)) (TauCeti.conjWirtingerDeriv_fun_sum (s := Finset.univ)
        (g := fun k ζ ↦ KC ζ i k * HC ζ k j)
        (fun k _ ↦ (hKC_diff i k z hz).mul (hHC_diff k j z hz)))
      rw [sum_apply] at hsum_d; rw [hsum_d] at h0
      have hterm : ∀ k : ι, TauCeti.conjWirtingerDeriv (fun ζ ↦ KC ζ i k * HC ζ k j) z 1 =
          dbKC i k * HC z k j + KC z i k * (A z)ᴴ k j := fun k ↦ by
        rw [TauCeti.conjWirtingerDeriv_fun_mul (hKC_diff i k z hz) (hHC_diff k j z hz)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        have hdk : TauCeti.conjWirtingerDeriv (fun ζ ↦ HC ζ k j) z 1 = (A z)ᴴ k j := by
          rw [hA_conjTranspose z hz, Matrix.of_apply]
          exact conjWirtingerDeriv_ofReal_im_comp
            ((hZij_hol k j z hz).differentiableAt (hU.mem_nhds hz))
        rw [hdk]; dsimp [dbKC]; ring
      simp_rw [hterm, Finset.sum_add_distrib] at h0
      simpa [Matrix.add_apply, Matrix.mul_apply] using h0
    have hsol : dbKC = -(KC z * (A z)ᴴ * KC z) := eq_neg_of_add_eq_zero_left <| by
      simpa [Matrix.add_mul, Matrix.mul_assoc, hHC_mul_KC z hz] using congrArg (· * KC z) hprod
    exact fun i j ↦ congrFun (congrFun hsol i) j
  have hw_diff : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (fun ζ ↦ w ζ i) z := fun i z hz ↦
    DifferentiableAt.fun_sum fun j _ ↦ (hKC_diff i j z hz).mul (hvi_diff j z hz)
  have hu_diff : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (fun ζ ↦ u ζ i) z := fun i z hz ↦
    (((hv'_hol i z hz).differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ).sub
      (DifferentiableAt.fun_sum fun j _ ↦
        (((hA_hol i j z hz).differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ).mul
          (hw_diff j z hz))
  have hdw : ∀ z ∈ U, ∀ i, TauCeti.wirtingerDeriv (fun ζ ↦ w ζ i) z 1 = (KC z *ᵥ u z) i := by
    intro z hz i
    change TauCeti.wirtingerDeriv (fun ζ ↦ ∑ j : ι, KC ζ i j * v ζ j) z 1 = _
    rw [wirtingerDeriv_fun_sum Finset.univ (g := fun j ζ ↦ KC ζ i j * v ζ j)
      (fun j _ ↦ (hKC_diff i j z hz).mul (hvi_diff j z hz))]
    have hterm : ∀ j : ι, TauCeti.wirtingerDeriv (fun ζ ↦ KC ζ i j * v ζ j) z 1 =
        KC z i j * deriv (fun ζ ↦ v ζ j) z - (KC z * A z * KC z) i j * v z j := fun j ↦ by
      rw [wirtingerDeriv_fun_mul (hKC_diff i j z hz) (hvi_diff j z hz), hdKC z hz i j,
        ((hvi_hol j z hz).differentiableAt (hU.mem_nhds hz)).wirtingerDeriv_eq_fderiv,
        fderiv_eq_smul_deriv, smul_eq_mul, one_mul]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp only [u, w, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]; rfl
  have hdbarw : ∀ z ∈ U, ∀ i,
      TauCeti.conjWirtingerDeriv (fun ζ ↦ w ζ i) z 1 = -((KC z * (A z)ᴴ) *ᵥ w z) i := by
    intro z hz i
    have hsum_d := congrArg (· (1 : ℂ)) (TauCeti.conjWirtingerDeriv_fun_sum (s := Finset.univ)
      (g := fun j ζ ↦ KC ζ i j * v ζ j) (fun j _ ↦ (hKC_diff i j z hz).mul (hvi_diff j z hz)))
    rw [sum_apply] at hsum_d
    change TauCeti.conjWirtingerDeriv (fun ζ ↦ ∑ j : ι, KC ζ i j * v ζ j) z 1 = _
    rw [hsum_d]
    have hterm : ∀ j : ι, TauCeti.conjWirtingerDeriv (fun ζ ↦ KC ζ i j * v ζ j) z 1 =
        -((KC z * (A z)ᴴ * KC z) i j * v z j) := fun j ↦ by
      rw [TauCeti.conjWirtingerDeriv_fun_mul (hKC_diff i j z hz) (hvi_diff j z hz)]
      simp only [add_apply, smul_apply, smul_eq_mul,
        ((hvi_hol j z hz).differentiableAt (hU.mem_nhds hz)).conjWirtingerDeriv_eq_zero,
        zero_apply, mul_zero, zero_add, hdbarKC z hz i j]; ring
    simp_rw [hterm, Finset.sum_neg_distrib]
    congr 1; change ((KC z * (A z)ᴴ * KC z) *ᵥ v z) i = ((KC z * (A z)ᴴ) *ᵥ (KC z *ᵥ v z)) i
    rw [Matrix.mulVec_mulVec]
  have hdbaru : ∀ z ∈ U, ∀ i,
      TauCeti.conjWirtingerDeriv (fun ζ ↦ u ζ i) z 1 = ((A z * KC z * (A z)ᴴ) *ᵥ w z) i := by
    intro z hz i
    have h1 : DifferentiableAt ℝ (fun ζ ↦ deriv (fun ξ ↦ v ξ i) ζ) z :=
      ((hv'_hol i z hz).differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ
    have h2 : DifferentiableAt ℝ (fun ζ ↦ ∑ j : ι, A ζ i j * w ζ j) z :=
      DifferentiableAt.fun_sum fun j _ ↦
        (((hA_hol i j z hz).differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ).mul
          (hw_diff j z hz)
    have hsub := congrArg (· (1 : ℂ)) (TauCeti.conjWirtingerDeriv_sub h1 h2)
    have hsum_d := congrArg (· (1 : ℂ)) (TauCeti.conjWirtingerDeriv_fun_sum (s := Finset.univ)
      (g := fun j ζ ↦ A ζ i j * w ζ j) (fun j _ ↦
        (((hA_hol i j z hz).differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ).mul
          (hw_diff j z hz)))
    rw [sum_apply] at hsum_d
    change TauCeti.conjWirtingerDeriv
      ((fun ζ ↦ deriv (fun ξ ↦ v ξ i) ζ) - (fun ζ ↦ ∑ j : ι, A ζ i j * w ζ j)) z 1 = _
    rw [hsub, sub_apply,
      ((hv'_hol i z hz).differentiableAt (hU.mem_nhds hz)).conjWirtingerDeriv_eq_zero,
      zero_apply, zero_sub, hsum_d]
    have hterm : ∀ j : ι, TauCeti.conjWirtingerDeriv (fun ζ ↦ A ζ i j * w ζ j) z 1 =
        -(A z i j * ((KC z * (A z)ᴴ) *ᵥ w z) j) := fun j ↦ by
      rw [TauCeti.conjWirtingerDeriv_fun_mul
        (((hA_hol i j z hz).differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ) (hw_diff j z hz)]
      simp only [add_apply, smul_apply, smul_eq_mul,
        ((hA_hol i j z hz).differentiableAt (hU.mem_nhds hz)).conjWirtingerDeriv_eq_zero,
        zero_apply, mul_zero, add_zero, hdbarw z hz j]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, neg_neg]
    change (A z *ᵥ ((KC z * (A z)ᴴ) *ᵥ w z)) i = ((A z * KC z * (A z)ᴴ) *ᵥ w z) i
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hdf : ∀ z ∈ U, TauCeti.wirtingerDeriv (fun ζ ↦ (f ζ : ℂ)) z 1 = star (w z) ⬝ᵥ u z := by
    intro z hz
    have hfeq : (fun ζ ↦ (f ζ : ℂ)) =ᶠ[𝓝 z] fun ζ ↦ ∑ i : ι, conj (v ζ i) * w ζ i := by
      filter_upwards [hU.mem_nhds hz] with ζ hζ
      exact Matrix.ofReal_siegelQuadForm (hZ_mem ζ hζ) (v ζ)
    rw [hfeq.wirtingerDeriv_eq, wirtingerDeriv_fun_sum Finset.univ
      (g := fun i ζ ↦ conj (v ζ i) * w ζ i)
      (fun i _ ↦ (Complex.conjCLE.differentiableAt.comp z (hvi_diff i z hz)).mul (hw_diff i z hz))]
    have hterm : ∀ i : ι, TauCeti.wirtingerDeriv (fun ζ ↦ conj (v ζ i) * w ζ i) z 1 =
        conj (v z i) * (KC z *ᵥ u z) i := fun i ↦ by
      have hconj_d : DifferentiableAt ℝ (fun ζ ↦ conj (v ζ i)) z :=
        Complex.conjCLE.differentiableAt.comp z (hvi_diff i z hz)
      rw [wirtingerDeriv_fun_mul hconj_d (hw_diff i z hz),
        wirtingerDeriv_conj_comp (hvi_diff i z hz),
        ((hvi_hol i z hz).differentiableAt (hU.mem_nhds hz)).conjWirtingerDeriv_eq_zero,
        zero_apply, map_zero, mul_zero, add_zero, hdw z hz i]
    simp_rw [hterm]
    exact (star_dotProduct_ofReal_symm (hK_symm z hz) (v z) (u z)).symm
  intro z hz
  have hf_c2 : ContDiffAt ℝ 2 f z :=
    ((contDiffOn_siegelQuadForm_infty hU hZ hZ_mem hv).of_le (by simp)).contDiffAt (hU.mem_nhds hz)
  have hf_pos : 0 < f z := Matrix.siegelQuadForm_pos (hZ_mem z hz) (hv_ne z hz)
  have hlog_c2 : ContDiffAt ℝ 2 Real.log (f z) := Real.contDiffAt_log.mpr hf_pos.ne'
  have hlog_d1 : deriv Real.log (f z) = (f z)⁻¹ := Real.deriv_log (f z)
  have hlog_d2 : iteratedDeriv 2 Real.log (f z) = -((f z) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', deriv_inv]
  have hext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f z) 1 =
      2 * TauCeti.wirtingerDeriv (fun ζ ↦ (f ζ : ℂ)) z 1 := by
    have hof : HasFDerivAt (fun ζ ↦ (f ζ : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hf_c2.differentiableAt two_ne_zero).hasFDerivAt
    rw [TauCeti.wirtingerDeriv_apply, hof.fderiv, StrongDual.extendRCLike_apply]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      RCLike.I_to_complex, mul_one]
    change (((fderiv ℝ f z) 1 : ℝ) : ℂ) - I * (((fderiv ℝ f z) I : ℝ) : ℂ) =
      2 * (2⁻¹ * ((((fderiv ℝ f z) 1 : ℝ) : ℂ) - I * (((fderiv ℝ f z) I : ℝ) : ℂ)))
    ring
  have hlevi_f : TauCeti.leviForm f z 1 1 =
      star (u z) ⬝ᵥ (KC z *ᵥ u z) +
        star ((A z)ᴴ *ᵥ w z) ⬝ᵥ (KC z *ᵥ ((A z)ᴴ *ᵥ w z)) := by
    rw [← TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hf_c2 1 1]
    have hinner : (fun y ↦ TauCeti.wirtingerDeriv (fun ζ ↦ (f ζ : ℂ)) y 1) =ᶠ[𝓝 z]
        fun y ↦ ∑ i : ι, conj (w y i) * u y i := by
      filter_upwards [hU.mem_nhds hz] with y hy; exact hdf y hy
    have hsum_d := congrArg (· (1 : ℂ)) (TauCeti.conjWirtingerDeriv_fun_sum (s := Finset.univ)
      (g := fun i y ↦ conj (w y i) * u y i)
      (fun i _ ↦ (Complex.conjCLE.differentiableAt.comp z (hw_diff i z hz)).mul (hu_diff i z hz)))
    rw [sum_apply] at hsum_d
    rw [hinner.conjWirtingerDeriv_eq, hsum_d]
    have hterm : ∀ i : ι, TauCeti.conjWirtingerDeriv (fun y ↦ conj (w y i) * u y i) z 1 =
        conj ((KC z *ᵥ u z) i) * u z i +
          conj (w z i) * ((A z * KC z * (A z)ᴴ) *ᵥ w z) i := fun i ↦ by
      have hconj_d : DifferentiableAt ℝ (fun y ↦ conj (w y i)) z :=
        Complex.conjCLE.differentiableAt.comp z (hw_diff i z hz)
      rw [TauCeti.conjWirtingerDeriv_fun_mul hconj_d (hu_diff i z hz)]
      simp only [add_apply, smul_apply, smul_eq_mul,
        conjWirtingerDeriv_conj_comp (hw_diff i z hz), hdw z hz i, hdbaru z hz i]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · exact star_dotProduct_ofReal_symm (hK_symm z hz) (u z) (u z)
    · have hmul : (A z * KC z * (A z)ᴴ) *ᵥ w z = A z *ᵥ (KC z *ᵥ ((A z)ᴴ *ᵥ w z)) := by
        simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hmul]
      change star (w z) ⬝ᵥ (A z *ᵥ (KC z *ᵥ ((A z)ᴴ *ᵥ w z))) = _
      simpa [Matrix.conjTranspose_conjTranspose] using
        (star_mulVec_dotProduct (A z)ᴴ (w z) (KC z *ᵥ ((A z)ᴴ *ᵥ w z))).symm
  have hlevi_log : TauCeti.leviForm (Real.log ∘ f) z 1 1 =
      (((f z) ^ 2)⁻¹ : ℂ) *
        ((f z : ℂ) * (star (u z) ⬝ᵥ (KC z *ᵥ u z)) -
            ((‖star (w z) ⬝ᵥ u z‖ ^ 2 : ℝ) : ℂ) +
          (f z : ℂ) * (star ((A z)ᴴ *ᵥ w z) ⬝ᵥ (KC z *ᵥ ((A z)ᴴ *ᵥ w z)))) := by
    rw [TauCeti.leviForm_scalar_comp_apply hlog_c2 hf_c2 1 1, hlog_d1, hlog_d2, hext, hdf z hz,
      hlevi_f]
    have hnorm : conj (2 * (star (w z) ⬝ᵥ u z)) * (2 * (star (w z) ⬝ᵥ u z)) =
        4 * ((‖star (w z) ⬝ᵥ u z‖ ^ 2 : ℝ) : ℂ) := by
      have hc : conj (star (w z) ⬝ᵥ u z) * (star (w z) ⬝ᵥ u z) =
          ((‖star (w z) ⬝ᵥ u z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [map_mul, map_ofNat]; linear_combination 4 * hc
    rw [hnorm]
    have hf0 : (f z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
    push_cast; field_simp [hf0]; ring
  set b : ℂ := star (w z) ⬝ᵥ u z
  set y : ι → ℂ := (f z : ℂ) • u z - b • (HC z *ᵥ w z)
  have hKy : KC z *ᵥ y = (f z : ℂ) • (KC z *ᵥ u z) - b • w z := by
    simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hKC_mul_HC z hz, Matrix.one_mulVec]
  have hy_expand : star y ⬝ᵥ (KC z *ᵥ y) =
      (f z : ℂ) * ((f z : ℂ) * (star (u z) ⬝ᵥ (KC z *ᵥ u z)) - (‖b‖ ^ 2 : ℝ)) := by
    have hHCw_KCu : star (HC z *ᵥ w z) ⬝ᵥ (KC z *ᵥ u z) = b := by
      rw [star_dotProduct_ofReal_symm (hZ_mem z hz).isSymm_im, Matrix.mulVec_mulVec,
        hHC_mul_KC z hz, Matrix.one_mulVec]
    have hHw_w : star (HC z *ᵥ w z) ⬝ᵥ w z = (f z : ℂ) := by
      rw [Matrix.ofReal_siegelQuadForm (hZ_mem z hz) (v z)]
      have hvw : HC z *ᵥ w z = v z := by
        rw [Matrix.mulVec_mulVec, hHC_mul_KC z hz, Matrix.one_mulVec]
      rw [hvw]
    have hu_w : star (u z) ⬝ᵥ w z = conj b := by
      simp only [b, dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        Complex.conj_conj]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hstar_y : star y = (f z : ℂ) • star (u z) - conj b • star (HC z *ᵥ w z) := by
      ext i; simp [y]
    have hbb : conj b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hstar_y, hKy, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, hHCw_KCu, hu_w, hHw_w]
    simp only [smul_eq_mul]
    linear_combination (-(f z : ℂ)) * hbb
  have hCS : 0 ≤ f z * (star (u z) ⬝ᵥ (KC z *ᵥ u z)).re - ‖b‖ ^ 2 := by
    have hy_nn : 0 ≤ (star y ⬝ᵥ (KC z *ᵥ y)).re := Matrix.siegelQuadForm_nonneg (hZ_mem z hz) y
    rw [hy_expand, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.ofReal_re] at hy_nn
    exact nonneg_of_mul_nonneg_right hy_nn hf_pos
  have hq_nn : 0 ≤ (star ((A z)ᴴ *ᵥ w z) ⬝ᵥ (KC z *ᵥ ((A z)ᴴ *ᵥ w z))).re :=
    Matrix.siegelQuadForm_nonneg (hZ_mem z hz) ((A z)ᴴ *ᵥ w z)
  change 0 ≤ (TauCeti.leviForm (Real.log ∘ f) z 1 1).re
  rw [hlevi_log, show (((f z) ^ 2)⁻¹ : ℂ) = (((f z ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.ofReal_re, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (add_nonneg hCS (mul_nonneg hf_pos.le hq_nn))

/-- **Griffiths–Berndtsson subharmonicity on the Siegel upper half-space**: for an open set
`U ⊆ ℂ`, a holomorphic map `Z : ℂ → Matrix ι ι ℂ` valued in the Siegel upper half-space on `U`,
and a nowhere-vanishing holomorphic vector `v : ℂ → (ι → ℂ)` on `U`, the function
`λ ↦ (Real.log (Matrix.siegelQuadForm (Z λ) (v λ)) : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_log_siegelQuadForm {U : Set ℂ} (hU : IsOpen U)
    {Z : ℂ → Matrix ι ι ℂ} (hZ : DifferentiableOn ℂ Z U)
    (hZ_mem : ∀ z ∈ U, (Z z).IsSiegelUpperHalf)
    {v : ℂ → (ι → ℂ)} (hv : DifferentiableOn ℂ v U)
    (hv_ne : ∀ z ∈ U, v z ≠ 0) :
    IsPlurisubharmonicOn
      (fun z ↦ (Real.log (Matrix.siegelQuadForm (Z z) (v z)) : EReal)) U := by
  have hc2 := contDiffOn_log_siegelQuadForm hU hZ hZ_mem hv hv_ne
  have hlevi := re_leviForm_log_siegelQuadForm_nonneg hU hZ hZ_mem hv hv_ne
  refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hc2).2 fun z hz ξ ↦ ?_
  have hscale :
      TauCeti.leviForm (fun w ↦ Real.log (Matrix.siegelQuadForm (Z w) (v w))) z ξ ξ =
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
          TauCeti.leviForm (fun w ↦ Real.log (Matrix.siegelQuadForm (Z w) (v w))) z 1 1 := by
    have hξ : ξ = ξ • (1 : ℂ) := by simp
    conv_lhs => rw [hξ]
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hscale, Complex.re_ofReal_mul]
  exact mul_nonneg (sq_nonneg _) (hlevi z hz)

end GriffithsBerndtsson

end Complex

/-! ### Jacobian Complex Torus Lattice, Covolume, and Bergman Kernel Density -/

namespace Matrix

section SiegelLattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The period lattice `Λ_Z ⊆ (ι → ℂ)` of a point `Z : Matrix.SiegelUpperHalfSpace ι`, defined as
the `ℤ`-span of the standard coordinate vectors `Pi.single k 1` and the columns `fun i ↦ Z.val i k`
of `Z`. -/
def siegelLattice (Z : SiegelUpperHalfSpace ι) : Submodule ℤ (ι → ℂ) :=
  Submodule.span ℤ
    (Set.range (Sum.elim (fun k : ι ↦ Pi.single k (1 : ℂ)) (fun k i ↦ Z.val i k)))

/-- Unfolding identity for `Matrix.siegelLattice`. -/
theorem siegelLattice_def (Z : SiegelUpperHalfSpace ι) :
    siegelLattice Z =
      Submodule.span ℤ
        (Set.range (Sum.elim (fun k : ι ↦ Pi.single k (1 : ℂ)) (fun k i ↦ Z.val i k))) := (rfl)

/-- Every standard coordinate vector `Pi.single k 1` lies in `Matrix.siegelLattice Z`. -/
theorem piSingle_mem_siegelLattice (Z : SiegelUpperHalfSpace ι) (k : ι) :
    Pi.single k (1 : ℂ) ∈ siegelLattice Z :=
  Submodule.subset_span ⟨Sum.inl k, rfl⟩

/-- Every column `fun i ↦ Z.val i k` of `Z` lies in `Matrix.siegelLattice Z`. -/
theorem col_mem_siegelLattice (Z : SiegelUpperHalfSpace ι) (k : ι) :
    (fun i ↦ Z.val i k) ∈ siegelLattice Z :=
  Submodule.subset_span ⟨Sum.inr k, rfl⟩

/-- Standard `ℝ`-linear equivalence `(ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ)` splitting real and imaginary
parts into the left and right blocks. -/
private def complexPiEquivSumReal (ι : Type*) : (ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun z := Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)
  map_add' z w := by ext (i | i) <;> simp
  map_smul' r z := by ext (i | i) <;> simp
  invFun w i := ⟨w (Sum.inl i), w (Sum.inr i)⟩
  left_inv z := by ext i; rfl
  right_inv w := by ext (i | i) <;> rfl

/-- Standard `ℝ`-basis of `ι → ℂ` given by `Pi.single k 1` and `Pi.single k Complex.I`. -/
private noncomputable def stdComplexRealBasis (ι' : Type*) [Fintype ι'] :
    Module.Basis (ι' ⊕ ι') ℝ (ι' → ℂ) :=
  (Pi.basisFun ℝ (ι' ⊕ ι')).map (complexPiEquivSumReal ι').symm

omit [DecidableEq ι] in
private lemma stdComplexRealBasis_repr_inl (z : ι → ℂ) (i : ι) :
    (stdComplexRealBasis ι).repr z (Sum.inl i) = (z i).re := by
  simp [stdComplexRealBasis, complexPiEquivSumReal]

omit [DecidableEq ι] in
private lemma stdComplexRealBasis_repr_inr (z : ι → ℂ) (i : ι) :
    (stdComplexRealBasis ι).repr z (Sum.inr i) = (z i).im := by
  simp [stdComplexRealBasis, complexPiEquivSumReal]

/-- The real transition matrix `fromBlocks 1 (Re Z) 0 (Im Z)` expressing the `2|ι|` generators of
`Matrix.siegelLattice Z` in the standard real basis of `ι → ℂ`. -/
private def siegelPeriodMatrix (Z : SiegelUpperHalfSpace ι) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 1 (Z.val.map Complex.re) 0 (Z.val.map Complex.im)

private lemma det_siegelPeriodMatrix (Z : SiegelUpperHalfSpace ι) :
    (siegelPeriodMatrix Z).det = (Z.val.map Complex.im).det := by
  rw [siegelPeriodMatrix, det_fromBlocks_zero₂₁, det_one, one_mul]

/-- The `2|ι|` generators `Pi.single k 1` and `fun i ↦ Z.val i k` form an `ℝ`-basis of `ι → ℂ`. -/
noncomputable def siegelLatticeBasis (Z : SiegelUpperHalfSpace ι) :
    Module.Basis (ι ⊕ ι) ℝ (ι → ℂ) :=
  let hdet : IsUnit (siegelPeriodMatrix Z).det := by
    rw [det_siegelPeriodMatrix]
    exact isUnit_iff_ne_zero.mpr Z.posDef_im.det_pos.ne'
  let e : (ι ⊕ ι → ℝ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    Matrix.toLin'OfInv (nonsing_inv_mul (siegelPeriodMatrix Z) hdet)
      (mul_nonsing_inv (siegelPeriodMatrix Z) hdet)
  (stdComplexRealBasis ι).map
    (((complexPiEquivSumReal ι).trans e).trans (complexPiEquivSumReal ι).symm)

/-- The left block of `Matrix.siegelLatticeBasis Z` consists of the standard vectors
`Pi.single k 1`. -/
@[simp, grind =]
theorem siegelLatticeBasis_inl (Z : SiegelUpperHalfSpace ι) (k : ι) :
    siegelLatticeBasis Z (Sum.inl k) = Pi.single k (1 : ℂ) := by
  ext i
  by_cases hik : i = k
  · subst hik
    apply Complex.ext <;>
      simp [siegelLatticeBasis, stdComplexRealBasis, complexPiEquivSumReal, siegelPeriodMatrix,
        Matrix.toLin'OfInv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply,
        Matrix.one_apply]
  · apply Complex.ext <;>
      simp [siegelLatticeBasis, stdComplexRealBasis, complexPiEquivSumReal, siegelPeriodMatrix,
        Matrix.toLin'OfInv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply,
        Matrix.one_apply, hik]

/-- The right block of `Matrix.siegelLatticeBasis Z` consists of the columns `fun i ↦ Z.val i k`
of `Z`. -/
@[simp, grind =]
theorem siegelLatticeBasis_inr (Z : SiegelUpperHalfSpace ι) (k : ι) :
    siegelLatticeBasis Z (Sum.inr k) = fun i ↦ Z.val i k := by
  ext i
  apply Complex.ext <;>
    simp [siegelLatticeBasis, stdComplexRealBasis, complexPiEquivSumReal, siegelPeriodMatrix,
      Matrix.toLin'OfInv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply]

/-- `Matrix.siegelLattice Z` equals the `ℤ`-span of `Matrix.siegelLatticeBasis Z`. -/
theorem siegelLattice_eq_span_siegelLatticeBasis (Z : SiegelUpperHalfSpace ι) :
    siegelLattice Z = Submodule.span ℤ (Set.range (siegelLatticeBasis Z)) := by
  rw [siegelLattice_def]
  congr 2
  funext a
  cases a with
  | inl k => exact (siegelLatticeBasis_inl Z k).symm
  | inr k => exact (siegelLatticeBasis_inr Z k).symm

/-- `Matrix.siegelLattice Z` carries the discrete subspace topology in `ι → ℂ`. -/
instance discreteTopology_siegelLattice (Z : SiegelUpperHalfSpace ι) :
    DiscreteTopology (siegelLattice Z) := by
  rw [siegelLattice_eq_span_siegelLatticeBasis]
  infer_instance

/-- `Matrix.siegelLattice Z` is a full `ℤ`-lattice in `ι → ℂ` over `ℝ`. -/
instance isZLattice_siegelLattice (Z : SiegelUpperHalfSpace ι) :
    IsZLattice ℝ (siegelLattice Z) := by
  have heq := siegelLattice_eq_span_siegelLatticeBasis Z
  exact ⟨by rw [heq]; exact ZSpan.span_top (siegelLatticeBasis Z)⟩

omit [DecidableEq ι] in
private lemma volume_real_fundamentalDomain_stdComplexRealBasis :
    MeasureTheory.volume.real (ZSpan.fundamentalDomain (stdComplexRealBasis ι)) = 1 := by
  let S : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)
  have hfd : ZSpan.fundamentalDomain (stdComplexRealBasis ι) = Set.pi Set.univ fun _ : ι ↦ S := by
    ext z
    simp only [ZSpan.mem_fundamentalDomain, Sum.forall, stdComplexRealBasis_repr_inl,
      stdComplexRealBasis_repr_inr, Set.mem_pi, Set.mem_univ, forall_true_left, S,
      Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_prod, forall_and]
  have hS : MeasureTheory.volume S = 1 := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ico,
      sub_zero, ENNReal.ofReal_one, mul_one]
  rw [MeasureTheory.measureReal_def, hfd, MeasureTheory.volume_pi_pi]
  simp [hS]

/-- Exact Lebesgue covolume of `Matrix.siegelLattice Z` in `ι → ℂ`:
`ZLattice.covolume (siegelLattice Z) MeasureTheory.volume = (Z.val.map Complex.im).det`. -/
theorem covolume_siegelLattice (Z : SiegelUpperHalfSpace ι) :
    ZLattice.covolume (siegelLattice Z) MeasureTheory.volume = (Z.val.map Complex.im).det := by
  have hfd : MeasureTheory.IsAddFundamentalDomain (siegelLattice Z)
      (ZSpan.fundamentalDomain (siegelLatticeBasis Z)) MeasureTheory.volume := by
    rw [siegelLattice_eq_span_siegelLatticeBasis]
    exact ZSpan.isAddFundamentalDomain (siegelLatticeBasis Z) MeasureTheory.volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (siegelLattice Z) MeasureTheory.volume hfd,
    ZSpan.measureReal_fundamentalDomain (siegelLatticeBasis Z) MeasureTheory.volume
      (stdComplexRealBasis ι),
    volume_real_fundamentalDomain_stdComplexRealBasis, mul_one]
  have hmat : (stdComplexRealBasis ι).toMatrix (siegelLatticeBasis Z) = siegelPeriodMatrix Z := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij
        simp [Module.Basis.toMatrix_apply, stdComplexRealBasis_repr_inl, siegelLatticeBasis_inl,
          siegelPeriodMatrix]
      · simp [Module.Basis.toMatrix_apply, stdComplexRealBasis_repr_inl, siegelLatticeBasis_inl,
          siegelPeriodMatrix, hij]
    · simp [Module.Basis.toMatrix_apply, stdComplexRealBasis_repr_inl, siegelLatticeBasis_inr,
        siegelPeriodMatrix]
    · by_cases hij : i = j
      · subst hij
        simp [Module.Basis.toMatrix_apply, stdComplexRealBasis_repr_inr, siegelLatticeBasis_inl,
          siegelPeriodMatrix]
      · simp [Module.Basis.toMatrix_apply, stdComplexRealBasis_repr_inr, siegelLatticeBasis_inl,
          siegelPeriodMatrix, hij]
    · simp [Module.Basis.toMatrix_apply, stdComplexRealBasis_repr_inr, siegelLatticeBasis_inr,
        siegelPeriodMatrix]
  rw [Module.Basis.det_apply, hmat, det_siegelPeriodMatrix, abs_of_pos Z.posDef_im.det_pos]

/-- Invariance of a function under the `2|ι|` basis generators of `Matrix.siegelLattice Z` implies
invariance under the entire period lattice `Matrix.siegelLattice Z`. -/
theorem periodic_siegelLattice_of_generators {α : Type*} (Z : SiegelUpperHalfSpace ι)
    {f : (ι → ℂ) → α}
    (h1 : ∀ z k, f (z + Pi.single k 1) = f z)
    (h2 : ∀ z k, f (z + fun i ↦ Z.val i k) = f z) :
    ∀ z w, w ∈ siegelLattice Z → f (z + w) = f z := by
  intro z w hw
  revert z
  refine Submodule.span_induction ?_ (fun z ↦ by simp) ?_ ?_ hw
  · rintro _ ⟨k | k, rfl⟩ z
    · exact h1 z k
    · exact h2 z k
  · intro x y _ _ hx hy z
    rw [← add_assoc, hy, hx]
  · intro n x _ hx z
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [add_smul, one_smul, ← add_assoc, hx, ih]
    | pred m ih =>
      have hneg : ∀ y, f (y + (-x)) = f y := fun y ↦ by
        have := hx (y + (-x))
        rw [add_assoc, neg_add_cancel, add_zero] at this
        exact this.symm
      rw [sub_smul, one_smul, sub_eq_add_neg, ← add_assoc, hneg, ih]

/-- **Complex torus Liouville rigidity**: every entire holomorphic map `f : (ι → ℂ) → F` invariant
under the period lattice `Matrix.siegelLattice Z` is constant. -/
theorem eq_const_of_differentiable_siegelLattice_periodic {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (Z : SiegelUpperHalfSpace ι)
    {f : (ι → ℂ) → F} (hf : Differentiable ℂ f)
    (hper : ∀ z w, w ∈ siegelLattice Z → f (z + w) = f z) :
    f = Function.const (ι → ℂ) (f 0) := by
  have hcomp : IsCompact (Set.range f) :=
    IsZLattice.isCompact_range_of_periodic (siegelLattice Z) f hf.continuous hper
  funext z
  exact hf.apply_eq_apply_of_bounded hcomp.isBounded z 0

/-- Pointwise form of complex torus Liouville rigidity: every entire holomorphic map invariant
under `Matrix.siegelLattice Z` takes the same value at any two points `z, w : ι → ℂ`. -/
theorem apply_eq_apply_of_differentiable_siegelLattice_periodic {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (Z : SiegelUpperHalfSpace ι)
    {f : (ι → ℂ) → F} (hf : Differentiable ℂ f)
    (hper : ∀ z w, w ∈ siegelLattice Z → f (z + w) = f z) (z w : ι → ℂ) :
    f z = f w := by
  have hc := eq_const_of_differentiable_siegelLattice_periodic Z hf hper
  rw [hc]; rfl

/-- The constant Bergman kernel density `(det (Im Z))⁻¹` on the compact complex torus
`(ι → ℂ) / Matrix.siegelLattice Z`. -/
noncomputable def jacobianBergmanDensity (Z : SiegelUpperHalfSpace ι) : ℝ :=
  ((Z.val.map Complex.im).det)⁻¹

/-- Unfolding identity for `Matrix.jacobianBergmanDensity`. -/
theorem jacobianBergmanDensity_def (Z : SiegelUpperHalfSpace ι) :
    jacobianBergmanDensity Z = ((Z.val.map Complex.im).det)⁻¹ := (rfl)

/-- The Bergman kernel density of the complex torus `(ι → ℂ) / siegelLattice Z` equals the
reciprocal of the lattice covolume. -/
theorem jacobianBergmanDensity_eq_inv_covolume (Z : SiegelUpperHalfSpace ι) :
    jacobianBergmanDensity Z = (ZLattice.covolume (siegelLattice Z) MeasureTheory.volume)⁻¹ := by
  rw [jacobianBergmanDensity_def, covolume_siegelLattice]

/-- The Bergman kernel density `Matrix.jacobianBergmanDensity Z` is strictly positive. -/
theorem jacobianBergmanDensity_pos (Z : SiegelUpperHalfSpace ι) :
    0 < jacobianBergmanDensity Z :=
  inv_pos.mpr Z.posDef_im.det_pos

end SiegelLattice

/-! ### Concrete Nontrivial `Fin 2` Witnesses -/

section Witnesses

private lemma posDef_twoOneOneTwo :
    (Matrix.of ![![2, 1], ![1, (2 : ℝ)]]).PosDef := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hsym : V.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun x hx ↦ ?_
  have hval : x ⬝ᵥ (V *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, V, of_apply, cons_val_zero, cons_val_one]
    ring
  rw [star_trivial, hval]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]

private lemma inv_twoOneOneTwo :
    (Matrix.of ![![2, 1], ![1, (2 : ℝ)]])⁻¹ =
      Matrix.of ![![2 / 3, -(1 / 3)], ![-(1 / 3), (2 / 3 : ℝ)]] := by
  refine inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete non-diagonal `Fin 2` witness for `Matrix.det_borderedSymm_eq`,
`Matrix.posDef_borderedSymm_iff`, and `Matrix.inv_borderedSymm_quadForm`: with
`V = ![![2, 1], ![1, 2]]`, `u = ![1, 1]`, `L = 2`, `w₀ = 1 + i`, and `w = ![1, i]`, the bordered
matrix is positive definite with determinant `4`, and the inverse quadratic form evaluates
to `2`. -/
theorem borderedSymm_quadForm_witness_fin_two :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let u : Fin 2 → ℝ := ![1, 1]
    let L : ℝ := 2
    let W : Fin 1 ⊕ Fin 2 → ℂ := Sum.elim (fun _ : Fin 1 ↦ 1 + Complex.I) ![1, Complex.I]
    V.PosDef ∧ (borderedSymm L u V).PosDef ∧ (borderedSymm L u V).det = 4 ∧
      ((star W) ⬝ᵥ ((borderedSymm L u V)⁻¹.map Complex.ofReal *ᵥ W)).re = 2 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let u : Fin 2 → ℝ := ![1, 1]
  let L : ℝ := 2
  have hV : V.PosDef := posDef_twoOneOneTwo
  have hVinv : V⁻¹ = Matrix.of ![![2 / 3, -(1 / 3)], ![-(1 / 3), (2 / 3 : ℝ)]] := inv_twoOneOneTwo
  have hVu : V⁻¹ *ᵥ u = ![1 / 3, (1 / 3 : ℝ)] := by
    ext i; fin_cases i <;> norm_num [hVinv, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs_val : L - u ⬝ᵥ (V⁻¹ *ᵥ u) = 4 / 3 := by
    rw [hVu]; norm_num [L, u, dotProduct, Fin.sum_univ_two]
  have hs : 0 < L - u ⬝ᵥ (V⁻¹ *ᵥ u) := by rw [hs_val]; norm_num
  have hVdet : V.det = 3 := by norm_num [V, det_fin_two]
  refine ⟨hV, (posDef_borderedSymm_iff L u (isHermitian_iff_isSymm.mp hV.isHermitian)).mpr ⟨hV, hs⟩,
    ?_, ?_⟩
  · rw [det_borderedSymm_eq L u V (isUnit_iff_ne_zero.mpr (by rw [hVdet]; norm_num)), hVdet, hs_val]
    norm_num
  · rw [inv_borderedSymm_quadForm L u hV hs (1 + Complex.I) ![1, Complex.I], hs_val, hVu, hVinv]
    have hq1 : ((star (![1, Complex.I] : Fin 2 → ℂ)) ⬝ᵥ
        ((Matrix.of ![![2 / 3, -(1 / 3)], ![-(1 / 3), (2 / 3 : ℝ)]]).map Complex.ofReal *ᵥ
          ![1, Complex.I])).re = 4 / 3 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
        Matrix.map_apply, of_apply, cons_val_zero, cons_val_one, Complex.add_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, Complex.add_im]
      norm_num
    have hq2 : ‖(1 + Complex.I) -
        ∑ i : Fin 2, (((![1 / 3, (1 / 3 : ℝ)] : Fin 2 → ℝ) i : ℂ) *
          (![1, Complex.I] : Fin 2 → ℂ) i)‖ ^ 2 = 8 / 9 := by
      rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    rw [hq1, hq2]; norm_num

/-- Concrete non-diagonal `Fin 2` witness for `Matrix.covolume_siegelLattice` and
`Matrix.jacobianBergmanDensity`: the period matrix `![![1 + 2i, i], ![i, 3 + 2i]]` lies in
`Matrix.SiegelUpperHalfSpace (Fin 2)`, has covolume `3`, and Bergman kernel density `1 / 3`. -/
theorem covolume_siegelLattice_witness_fin_two :
    let Z₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![1 + 2 * Complex.I, Complex.I], ![Complex.I, 3 + 2 * Complex.I]]
    ∃ hZ : Z₀.IsSiegelUpperHalf,
      let Z : SiegelUpperHalfSpace (Fin 2) := SiegelUpperHalfSpace.ofIsSiegelUpperHalf hZ
      ZLattice.covolume (siegelLattice Z) MeasureTheory.volume = 3 ∧
        jacobianBergmanDensity Z = 1 / 3 := by
  let Z₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![1 + 2 * Complex.I, Complex.I], ![Complex.I, 3 + 2 * Complex.I]]
  have hsym : Z₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀]
  have him : Z₀.map Complex.im = Matrix.of ![![2, 1], ![1, (2 : ℝ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀]
  have hZ : Z₀.IsSiegelUpperHalf := isSiegelUpperHalf_iff.mpr ⟨hsym, him ▸ posDef_twoOneOneTwo⟩
  refine ⟨hZ, ?_, ?_⟩
  · rw [covolume_siegelLattice, SiegelUpperHalfSpace.val_ofIsSiegelUpperHalf, him]
    norm_num [det_fin_two]
  · rw [jacobianBergmanDensity_def, SiegelUpperHalfSpace.val_ofIsSiegelUpperHalf, him]
    norm_num [det_fin_two]

end Witnesses

end Matrix

namespace Complex

open scoped Matrix Matrix.Norms.Elementwise

/-- Concrete non-constant, non-diagonal `Fin 2` witness for
`Complex.isPlurisubharmonicOn_log_siegelQuadForm`: on the upper half-plane `{z : ℂ | 0 < z.im}`,
the holomorphic family `Z(z) = ![![2z, z], ![z, 2z]]` and non-constant holomorphic section
`v(z) = ![1, z]` satisfy `siegelQuadForm (Z i) (v i) = 4 / 3` and
`z ↦ log (siegelQuadForm (Z z) (v z))` is plurisubharmonic on `{z : ℂ | 0 < z.im}`. -/
theorem isPlurisubharmonicOn_log_siegelQuadForm_witness_fin_two :
    let U : Set ℂ := {z : ℂ | 0 < z.im}
    let Z : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ Matrix.of ![![2 * z, z], ![z, 2 * z]]
    let v : ℂ → (Fin 2 → ℂ) := fun z ↦ ![1, z]
    IsOpen U ∧ DifferentiableOn ℂ Z U ∧ (∀ z ∈ U, (Z z).IsSiegelUpperHalf) ∧
      Matrix.siegelQuadForm (Z I) (v I) = 4 / 3 ∧
      IsPlurisubharmonicOn (fun z ↦ (Real.log (Matrix.siegelQuadForm (Z z) (v z)) : EReal)) U := by
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let Z : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ Matrix.of ![![2 * z, z], ![z, 2 * z]]
  let v : ℂ → (Fin 2 → ℂ) := fun z ↦ ![1, z]
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hZ : DifferentiableOn ℂ Z U := by
    refine differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [Z] <;> fun_prop
  have hv : DifferentiableOn ℂ v U := by
    refine differentiableOn_pi.mpr fun i ↦ ?_
    fin_cases i <;> dsimp [v] <;> fun_prop
  have hZ_mem : ∀ z ∈ U, (Z z).IsSiegelUpperHalf := fun z hz ↦ by
    refine Matrix.isSiegelUpperHalf_iff.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Z], ?_⟩
    have him : (Z z).map Complex.im = z.im • Matrix.of ![![2, 1], ![1, (2 : ℝ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z] <;> ring
    rw [him]
    exact Matrix.posDef_twoOneOneTwo.smul hz
  have hv_ne : ∀ z ∈ U, v z ≠ 0 := fun z _ h0 ↦ by
    have := congrFun h0 0; simp [v] at this
  have hvalI : Matrix.siegelQuadForm (Z I) (v I) = 4 / 3 := by
    have himI : (Z I).map Complex.im = Matrix.of ![![2, 1], ![1, (2 : ℝ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
    rw [Matrix.siegelQuadForm_def, himI, Matrix.inv_twoOneOneTwo]
    simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.add_im]
    norm_num
  exact ⟨hU, hZ, hZ_mem, hvalI,
    isPlurisubharmonicOn_log_siegelQuadForm hU hZ hZ_mem hv hv_ne⟩

end Complex
