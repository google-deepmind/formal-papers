module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Bourgain–Tzafriri Restricted Invertibility via Spectral Barrier Potentials

Elementary, unconditional proof of the Bourgain–Tzafriri restricted invertibility theorem over any
`[RCLike 𝕜]` (`ℝ` or `ℂ`) using the Spielman–Srivastava spectral barrier potential method on
finite Gram matrices, together with Bessel-bounded restricted invertibility, operator/linear-map
corollaries, and sharpness and non-orthonormal witnesses.

## Main declarations

* **Gram matrices, spectral barrier potential, and arrowhead Schur complements**:
  `Matrix.gramMatrix`, `Matrix.gramMatrix_def`, `Matrix.gramMatrix_apply`,
  `Matrix.isHermitian_gramMatrix`, `Matrix.star_dotProduct_gramMatrix_mulVec`,
  `Matrix.posSemidef_gramMatrix`, `Matrix.posDef_gramMatrix_sub_smul_iff`,
  `Matrix.le_norm_sq_sum_of_posDef_gramMatrix_sub`, `Matrix.spectralBarrierPotential`,
  `Matrix.spectralBarrierPotential_def`, `Matrix.posDef_sub_smul_one_iff_lt_eigenvalues`,
  `Matrix.re_trace_eq_spectralBarrierPotential_of_mul_eq_one`,
  `Matrix.blockUnitLift`, `Matrix.arrowhead`, `Matrix.arrowheadSchur`, `Matrix.arrowheadInv`,
  `Matrix.posDef_arrowhead_of_pos`, `Matrix.arrowhead_mul_arrowheadInv`,
  `Matrix.re_trace_arrowheadInv`, `Matrix.star_blockUnitLift_mul_gramMatrix_sub_mul_blockUnitLift`,
  `Matrix.posDef_gramMatrix_snoc_and_potential_eq`.
* **Bessel-bounded restricted invertibility**:
  `InnerProductSpace.exists_finset_restricted_invertibility_of_bessel`.
* **Bourgain–Tzafriri restricted invertibility**:
  `ContinuousLinearMap.one_le_norm_of_unit_basis`,
  `ContinuousLinearMap.exists_finset_restricted_invertibility`,
  `LinearMap.exists_finset_restricted_invertibility`,
  `EuclideanSpace.exists_bourgain_tzafriri_restricted_invertibility`,
  `EuclideanSpace.exists_bourgain_tzafriri_restricted_invertibility_linearMap`.
* **Sharpness and non-vacuity witnesses**:
  `EuclideanSpace.repeatedColumnOp`, `EuclideanSpace.repeatedColumnOp_def`,
  `EuclideanSpace.repeatedColumnOp_apply`, `EuclideanSpace.repeatedColumnOp_single`,
  `EuclideanSpace.norm_repeatedColumnOp_single`, `EuclideanSpace.sq_norm_repeatedColumnOp`,
  `EuclideanSpace.card_le_one_of_repeatedColumnOp`,
  `EuclideanSpace.exists_repeatedColumnOp_sharpness_witness`,
  `EuclideanSpace.exists_nonorthonormal_fin_two_real_witness`,
  `EuclideanSpace.exists_nonorthonormal_fin_two_complex_witness`.

## References

* K. Mahesh Krishna, *Modular Bourgain-Tzafriri Restricted Invertibility Conjectures and
  Johnson-Lindenstrauss Flattening Conjecture*, arXiv:2208.05223 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Gram matrices and spectral barrier potential -/

section GramMatrix

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The Gram matrix `G(w)` of a family of inner-product vectors `w : ι → H`, with entries
`G(w) p q = ⟪w p, w q⟫_𝕜`. -/
def gramMatrix (w : ι → H) : Matrix ι ι 𝕜 :=
  Matrix.of fun p q ↦ ⟪w p, w q⟫_𝕜

/-- Definitional formula for `Matrix.gramMatrix`. -/
theorem gramMatrix_def (w : ι → H) :
    (gramMatrix w : Matrix ι ι 𝕜) = Matrix.of fun p q ↦ ⟪w p, w q⟫_𝕜 := rfl

/-- Entrywise evaluation of `Matrix.gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply (w : ι → H) (p q : ι) :
    (gramMatrix w : Matrix ι ι 𝕜) p q = ⟪w p, w q⟫_𝕜 := rfl

/-- Every Gram matrix `Matrix.gramMatrix w` is Hermitian. -/
theorem isHermitian_gramMatrix (w : ι → H) : (gramMatrix (𝕜 := 𝕜) w).IsHermitian := by
  ext p q
  simp [Matrix.conjTranspose_apply, RCLike.star_def, inner_conj_symm]

/-- Quadratic form of the Gram matrix: `star a ⬝ᵥ (gramMatrix w *ᵥ a) = ‖∑ p, a p • w p‖ ^ 2`. -/
theorem star_dotProduct_gramMatrix_mulVec [Fintype ι] (w : ι → H) (a : ι → 𝕜) :
    star a ⬝ᵥ (gramMatrix (𝕜 := 𝕜) w *ᵥ a) = ((‖∑ p : ι, a p • w p‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply]
  calc ∑ p : ι, star (a p) * ∑ q : ι, ⟪w p, w q⟫_𝕜 * a q
      = ∑ p : ι, ∑ q : ι, star (a p) * (a q * ⟪w p, w q⟫_𝕜) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p : ι, ∑ q : ι, ⟪a p • w p, a q • w q⟫_𝕜 :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          rw [inner_smul_left, inner_smul_right, RCLike.star_def]
    _ = ⟪∑ p : ι, a p • w p, ∑ q : ι, a q • w q⟫_𝕜 := by simp_rw [sum_inner, inner_sum]
    _ = ((‖∑ p : ι, a p • w p‖ ^ 2 : ℝ) : 𝕜) := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

/-- Every finite Gram matrix `Matrix.gramMatrix w` is positive semidefinite. -/
theorem posSemidef_gramMatrix [Finite ι] (w : ι → H) :
    (gramMatrix (𝕜 := 𝕜) w).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_gramMatrix w) fun a ↦ ?_
  rw [star_dotProduct_gramMatrix_mulVec, RCLike.ofReal_nonneg]; positivity

/-- Quadratic form of the shifted Gram matrix `gramMatrix w - b • 1`. -/
theorem star_dotProduct_gramMatrix_sub_smul_mulVec [Fintype ι] [DecidableEq ι]
    (w : ι → H) (b : ℝ) (a : ι → 𝕜) :
    star a ⬝ᵥ ((gramMatrix (𝕜 := 𝕜) w - (b : 𝕜) • (1 : Matrix ι ι 𝕜)) *ᵥ a) =
      ((‖∑ p : ι, a p • w p‖ ^ 2 - b * ∑ p : ι, ‖a p‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    star_dotProduct_gramMatrix_mulVec]
  have hnorm : star a ⬝ᵥ a = ((∑ p : ι, ‖a p‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]; norm_cast
  rw [hnorm, smul_eq_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub]

/-- Positive definiteness of `gramMatrix w - b • 1` is equivalent to the strict quadratic lower
bound `b * ∑ p, ‖a p‖ ^ 2 < ‖∑ p, a p • w p‖ ^ 2` for all nonzero `a`. -/
theorem posDef_gramMatrix_sub_smul_iff [Fintype ι] [DecidableEq ι] (w : ι → H) (b : ℝ) :
    (gramMatrix (𝕜 := 𝕜) w - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef ↔
      ∀ a : ι → 𝕜, a ≠ 0 → b * ∑ p : ι, ‖a p‖ ^ 2 < ‖∑ p : ι, a p • w p‖ ^ 2 := by
  have hsb : IsSelfAdjoint (b : 𝕜) := by rw [isSelfAdjoint_iff, RCLike.star_def, RCLike.conj_ofReal]
  have hH : (gramMatrix (𝕜 := 𝕜) w - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    (isHermitian_gramMatrix w).sub (hsb.smul Matrix.isHermitian_one)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ a ha ↦ ?_, fun h ↦ ⟨hH, fun a ha ↦ ?_⟩⟩
  · have hlt := hpos ha
    rw [star_dotProduct_gramMatrix_sub_smul_mulVec, RCLike.ofReal_pos] at hlt; linarith
  · rw [star_dotProduct_gramMatrix_sub_smul_mulVec, RCLike.ofReal_pos]; exact sub_pos.mpr (h a ha)

/-- A positive definite shifted Gram matrix yields the weak Riesz lower bound for every vector
`a : ι → 𝕜`. -/
theorem le_norm_sq_sum_of_posDef_gramMatrix_sub [Fintype ι] [DecidableEq ι]
    {w : ι → H} {b : ℝ} (hPD : (gramMatrix (𝕜 := 𝕜) w - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef)
    (a : ι → 𝕜) :
    b * ∑ p : ι, ‖a p‖ ^ 2 ≤ ‖∑ p : ι, a p • w p‖ ^ 2 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact ((posDef_gramMatrix_sub_smul_iff w b).mp hPD a ha).le

end GramMatrix

section SpectralBarrier

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Spectral barrier potential `∑ r, (λ_r - b)⁻¹` of a Hermitian matrix `M` at barrier `b : ℝ`. -/
def spectralBarrierPotential {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (b : ℝ) : ℝ :=
  ∑ r : ι, (hM.eigenvalues r - b)⁻¹

/-- Definitional formula for `Matrix.spectralBarrierPotential`. -/
theorem spectralBarrierPotential_def {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (b : ℝ) :
    spectralBarrierPotential hM b = ∑ r : ι, (hM.eigenvalues r - b)⁻¹ := rfl

private lemma sub_smul_one_eq_conj_diagonal {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (b : ℝ) :
    M - (b : 𝕜) • (1 : Matrix ι ι 𝕜) =
      (hM.eigenvectorUnitary : Matrix ι ι 𝕜) *
        diagonal (fun r ↦ ((hM.eigenvalues r - b : ℝ) : 𝕜)) *
        star (hM.eigenvectorUnitary : Matrix ι ι 𝕜) := by
  let U : Matrix ι ι 𝕜 := hM.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hM.spectral_theorem
  have hdiag : (diagonal (RCLike.ofReal ∘ hM.eigenvalues) : Matrix ι ι 𝕜) - (b : 𝕜) • 1 =
      diagonal (fun r ↦ ((hM.eigenvalues r - b : ℝ) : 𝕜)) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Function.comp_apply, RCLike.ofReal_sub]
    · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hpq, Matrix.smul_apply,
        Matrix.one_apply_ne hpq, smul_eq_mul, mul_zero, sub_self]
  conv_lhs => rw [hspec]
  calc
    U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U - (b : 𝕜) • (1 : Matrix ι ι 𝕜)
      = U * (diagonal (RCLike.ofReal ∘ hM.eigenvalues) - (b : 𝕜) • 1) * star U := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            Matrix.mul_assoc, hUU]
    _ = U * diagonal (fun r ↦ ((hM.eigenvalues r - b : ℝ) : 𝕜)) * star U := by rw [hdiag]

/-- For a Hermitian matrix `M`, `M - b • 1` is positive definite if and only if every eigenvalue of
`M` strictly exceeds `b`. -/
theorem posDef_sub_smul_one_iff_lt_eigenvalues {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (b : ℝ) :
    (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef ↔ ∀ r : ι, b < hM.eigenvalues r := by
  rw [sub_smul_one_eq_conj_diagonal hM b]
  have hU : IsUnit (hM.eigenvectorUnitary : Matrix ι ι 𝕜) := Unitary.isUnit_coe
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hU, Matrix.posDef_diagonal_iff]
  simp only [RCLike.ofReal_pos, sub_pos]

/-- When `M - b • 1` is positive definite, `spectralBarrierPotential hM b` is nonnegative. -/
theorem spectralBarrierPotential_nonneg_of_posDef {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {b : ℝ}
    (hPD : (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef) :
    0 ≤ spectralBarrierPotential hM b :=
  Finset.sum_nonneg fun r _ ↦
    inv_nonneg.mpr (sub_pos.mpr ((posDef_sub_smul_one_iff_lt_eigenvalues hM b).mp hPD r)).le

/-- Any right inverse `N` of `M - b • 1` (when `M - b • 1` is positive definite) has trace real
part equal to `spectralBarrierPotential hM b`. -/
theorem re_trace_eq_spectralBarrierPotential_of_mul_eq_one {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
    {b : ℝ} (hPD : (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef) {N : Matrix ι ι 𝕜}
    (hN : (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)) * N = 1) :
    RCLike.re N.trace = spectralBarrierPotential hM b := by
  let U : Matrix ι ι 𝕜 := hM.eigenvectorUnitary
  let D : Matrix ι ι 𝕜 := diagonal (fun r ↦ ((hM.eigenvalues r - b : ℝ) : 𝕜))
  let Dinv : Matrix ι ι 𝕜 := diagonal (fun r ↦ (((hM.eigenvalues r - b)⁻¹ : ℝ) : 𝕜))
  let Minv : Matrix ι ι 𝕜 := U * Dinv * star U
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hU'U : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hlam : ∀ r : ι, hM.eigenvalues r - b ≠ 0 := fun r ↦
    (sub_pos.mpr ((posDef_sub_smul_one_iff_lt_eigenvalues hM b).mp hPD r)).ne'
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext p q
    by_cases hpq : p = q
    · subst hpq; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← RCLike.ofReal_mul]
      rw [inv_mul_cancel₀ (hlam p), RCLike.ofReal_one]
    · simp [hpq]
  have hMinvM : Minv * (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)) = 1 := by
    rw [sub_smul_one_eq_conj_diagonal hM b]
    calc (U * Dinv * star U) * (U * D * star U)
        = U * Dinv * (star U * U) * (D * star U) := by simp only [Matrix.mul_assoc]
      _ = U * (Dinv * D) * star U := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.mul_one, hUU]
  have hNeq : N = Minv := by
    calc N = 1 * N := (Matrix.one_mul N).symm
      _ = (Minv * (M - (b : 𝕜) • (1 : Matrix ι ι 𝕜))) * N := by rw [hMinvM]
      _ = Minv * ((M - (b : 𝕜) • (1 : Matrix ι ι 𝕜)) * N) := Matrix.mul_assoc _ _ _
      _ = Minv := by rw [hN, Matrix.mul_one]
  have htr : Minv.trace = Dinv.trace := by
    change (U * Dinv * star U).trace = Dinv.trace
    rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]
  rw [hNeq, htr, Matrix.trace_diagonal, map_sum]
  simp only [RCLike.ofReal_re, spectralBarrierPotential_def]

end SpectralBarrier

/-! ### 2. Block-unitary lift and arrowhead Schur complements -/

section BlockUnitLift

variable {𝕜 : Type*} [Semiring 𝕜] {t : ℕ}

/-- Lifts a `t × t` matrix `U` to a `(t + 1) × (t + 1)` block matrix with `U` in the top-left
`Fin t × Fin t` block and `1` at `(Fin.last t, Fin.last t)`. -/
def blockUnitLift (U : Matrix (Fin t) (Fin t) 𝕜) : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (1 : 𝕜) (fun _ ↦ 0) j)
    (fun p ↦ Fin.lastCases 0 (fun q ↦ U p q) j) i

/-- Definitional formula for `Matrix.blockUnitLift`. -/
theorem blockUnitLift_def (U : Matrix (Fin t) (Fin t) 𝕜) :
    blockUnitLift U = Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (1 : 𝕜) (fun _ ↦ 0) j)
      (fun p ↦ Fin.lastCases 0 (fun q ↦ U p q) j) i := rfl

/-- Top-left block entry of `Matrix.blockUnitLift`. -/
@[simp, grind =]
theorem blockUnitLift_castSucc_castSucc (U : Matrix (Fin t) (Fin t) 𝕜) (p q : Fin t) :
    blockUnitLift U p.castSucc q.castSucc = U p q := by simp [blockUnitLift]

/-- Top-right column entry of `Matrix.blockUnitLift`. -/
@[simp, grind =]
theorem blockUnitLift_castSucc_last (U : Matrix (Fin t) (Fin t) 𝕜) (p : Fin t) :
    blockUnitLift U p.castSucc (Fin.last t) = 0 := by simp [blockUnitLift]

/-- Bottom-left row entry of `Matrix.blockUnitLift`. -/
@[simp, grind =]
theorem blockUnitLift_last_castSucc (U : Matrix (Fin t) (Fin t) 𝕜) (q : Fin t) :
    blockUnitLift U (Fin.last t) q.castSucc = 0 := by simp [blockUnitLift]

/-- Bottom-right entry of `Matrix.blockUnitLift`. -/
@[simp, grind =]
theorem blockUnitLift_last_last (U : Matrix (Fin t) (Fin t) 𝕜) :
    blockUnitLift U (Fin.last t) (Fin.last t) = 1 := by simp [blockUnitLift]

/-- Lifting the identity matrix gives the `(t + 1) × (t + 1)` identity matrix. -/
@[simp]
theorem blockUnitLift_one : blockUnitLift (1 : Matrix (Fin t) (Fin t) 𝕜) = 1 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

/-- `Matrix.blockUnitLift` preserves matrix multiplication. -/
@[simp]
theorem blockUnitLift_mul (U V : Matrix (Fin t) (Fin t) 𝕜) :
    blockUnitLift U * blockUnitLift V = blockUnitLift (U * V) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [Matrix.mul_apply]

/-- `Matrix.blockUnitLift` commutes with `star` when `𝕜` is a `StarRing`. -/
@[simp]
theorem star_blockUnitLift {R : Type*} [Ring R] [StarRing R] (U : Matrix (Fin t) (Fin t) R) :
    star (blockUnitLift U) = blockUnitLift (star U) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [Matrix.star_apply]

/-- The block-unitary lift of a unitary matrix is unitary (and in particular a unit). -/
theorem isUnit_blockUnitLift {R : Type*} [CommRing R] [StarRing R]
    (U : Matrix.unitaryGroup (Fin t) R) :
    IsUnit (blockUnitLift (U : Matrix (Fin t) (Fin t) R)) := by
  have h1 : blockUnitLift (U : Matrix (Fin t) (Fin t) R) *
      blockUnitLift (star (U : Matrix (Fin t) (Fin t) R)) = 1 := by
    rw [blockUnitLift_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, blockUnitLift_one]
  have h2 : blockUnitLift (star (U : Matrix (Fin t) (Fin t) R)) *
      blockUnitLift (U : Matrix (Fin t) (Fin t) R) = 1 := by
    rw [blockUnitLift_mul, Unitary.coe_star_mul_self, blockUnitLift_one]
  exact ⟨⟨blockUnitLift (U : Matrix (Fin t) (Fin t) R),
    blockUnitLift (star (U : Matrix (Fin t) (Fin t) R)), h1, h2⟩, rfl⟩

end BlockUnitLift

section Arrowhead

variable {𝕜 : Type*} [RCLike 𝕜] {t : ℕ}

/-- The `(t + 1) × (t + 1)` Hermitian arrowhead matrix with diagonal `μ` on `Fin t`, last column
`y`, last row `star y`, and bottom-right entry `s₀`. -/
def arrowhead (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 :=
  Matrix.of fun i j ↦ Fin.lastCases
    (Fin.lastCases (s₀ : 𝕜) (fun q ↦ star (y q)) j)
    (fun p ↦ Fin.lastCases (y p) (fun q ↦ if p = q then (μ p : 𝕜) else 0) j) i

/-- Definitional formula for `Matrix.arrowhead`. -/
theorem arrowhead_def (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    arrowhead μ y s₀ = Matrix.of fun i j ↦ Fin.lastCases
      (Fin.lastCases (s₀ : 𝕜) (fun q ↦ star (y q)) j)
      (fun p ↦ Fin.lastCases (y p) (fun q ↦ if p = q then (μ p : 𝕜) else 0) j) i := rfl

/-- Top-left block entry of `Matrix.arrowhead`. -/
@[simp, grind =]
theorem arrowhead_castSucc_castSucc (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (p q : Fin t) :
    arrowhead μ y s₀ p.castSucc q.castSucc = if p = q then (μ p : 𝕜) else 0 := by simp [arrowhead]

/-- Last-column entry of `Matrix.arrowhead`. -/
@[simp, grind =]
theorem arrowhead_castSucc_last (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (p : Fin t) :
    arrowhead μ y s₀ p.castSucc (Fin.last t) = y p := by simp [arrowhead]

/-- Last-row entry of `Matrix.arrowhead`. -/
@[simp, grind =]
theorem arrowhead_last_castSucc (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (q : Fin t) :
    arrowhead μ y s₀ (Fin.last t) q.castSucc = star (y q) := by simp [arrowhead]

/-- Bottom-right entry of `Matrix.arrowhead`. -/
@[simp, grind =]
theorem arrowhead_last_last (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    arrowhead μ y s₀ (Fin.last t) (Fin.last t) = (s₀ : 𝕜) := by simp [arrowhead]

/-- Scalar Schur complement `s₀ - ∑ r, ‖y r‖ ^ 2 / μ r` of an arrowhead matrix. -/
def arrowheadSchur (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) : ℝ :=
  s₀ - ∑ r : Fin t, ‖y r‖ ^ 2 / μ r

/-- Definitional formula for `Matrix.arrowheadSchur`. -/
theorem arrowheadSchur_def (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    arrowheadSchur μ y s₀ = s₀ - ∑ r : Fin t, ‖y r‖ ^ 2 / μ r := rfl

/-- Every `Matrix.arrowhead` matrix is Hermitian. -/
theorem isHermitian_arrowhead (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    (arrowhead μ y s₀).IsHermitian := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [Matrix.conjTranspose_apply, RCLike.star_def]
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · rename_i p q
    by_cases h : p = q
    · subst h; simp [Matrix.conjTranspose_apply, RCLike.star_def]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

private lemma star_add_mul_sq_term (μ : ℝ) (z y ξ : 𝕜) (hμ : μ ≠ 0) :
    (μ : 𝕜) * (‖z + (y / (μ : 𝕜)) * ξ‖ : 𝕜) ^ 2 =
      (μ : 𝕜) * (star z * z) + star z * y * ξ + star ξ * star y * z +
        ((‖y‖ : 𝕜) ^ 2 / (μ : 𝕜)) * (star ξ * ξ) := by
  have hμK : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hμ
  have hstar_μ : star (μ : 𝕜) = (μ : 𝕜) := by rw [RCLike.star_def, RCLike.conj_ofReal]
  have hnorm : (‖z + (y / (μ : 𝕜)) * ξ‖ : 𝕜) ^ 2 =
      star (z + (y / (μ : 𝕜)) * ξ) * (z + (y / (μ : 𝕜)) * ξ) := by
    rw [RCLike.star_def, RCLike.conj_mul]
  have hy : (‖y‖ : 𝕜) ^ 2 = star y * y := by rw [RCLike.star_def, RCLike.conj_mul]
  rw [hnorm, star_add, star_mul, star_div₀, hstar_μ, hy]
  field_simp [hμK]; ring

/-- Completing-the-square identity for the quadratic form of `Matrix.arrowhead` when
`∀ r, μ r ≠ 0`. -/
theorem star_dotProduct_arrowhead_mulVec (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ)
    (hμ : ∀ r : Fin t, μ r ≠ 0) (z : Fin (t + 1) → 𝕜) :
    star z ⬝ᵥ (arrowhead μ y s₀ *ᵥ z) =
      ((∑ r : Fin t, μ r * ‖z r.castSucc + (y r / (μ r : 𝕜)) * z (Fin.last t)‖ ^ 2 +
        arrowheadSchur μ y s₀ * ‖z (Fin.last t)‖ ^ 2 : ℝ) : 𝕜) := by
  have hquad : star z ⬝ᵥ (arrowhead μ y s₀ *ᵥ z) =
      (∑ r : Fin t, ((μ r : 𝕜) * (star (z r.castSucc) * z r.castSucc) +
        star (z r.castSucc) * y r * z (Fin.last t) +
        star (z (Fin.last t)) * star (y r) * z r.castSucc)) +
        (s₀ : 𝕜) * (star (z (Fin.last t)) * z (Fin.last t)) := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_castSucc,
      arrowhead_castSucc_castSucc, arrowhead_castSucc_last, arrowhead_last_castSucc,
      arrowhead_last_last, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hsplit : ∀ r : Fin t,
        star (z r.castSucc) * ((μ r : 𝕜) * z r.castSucc + y r * z (Fin.last t)) =
          (μ r : 𝕜) * (star (z r.castSucc) * z r.castSucc) +
            star (z r.castSucc) * y r * z (Fin.last t) := fun r ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hlast : star (z (Fin.last t)) * (∑ x : Fin t, star (y x) * z x.castSucc +
        (s₀ : 𝕜) * z (Fin.last t)) =
        (∑ x : Fin t, star (z (Fin.last t)) * star (y x) * z x.castSucc) +
          (s₀ : 𝕜) * (star (z (Fin.last t)) * z (Fin.last t)) := by
      rw [mul_add, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun x _ ↦ by ring
      · ring
    rw [hlast]; ring
  have hsum :
      ∑ r : Fin t, (μ r : 𝕜) * (‖z r.castSucc + (y r / (μ r : 𝕜)) * z (Fin.last t)‖ : 𝕜) ^ 2 =
        (∑ r : Fin t, ((μ r : 𝕜) * (star (z r.castSucc) * z r.castSucc) +
          star (z r.castSucc) * y r * z (Fin.last t) +
          star (z (Fin.last t)) * star (y r) * z r.castSucc)) +
        (∑ r : Fin t, (‖y r‖ : 𝕜) ^ 2 / (μ r : 𝕜)) * (star (z (Fin.last t)) * z (Fin.last t)) := by
    simp_rw [star_add_mul_sq_term _ _ _ _ (hμ _), Finset.sum_add_distrib, ← Finset.sum_mul]
  have hξ : (‖z (Fin.last t)‖ : 𝕜) ^ 2 = star (z (Fin.last t)) * z (Fin.last t) := by
    rw [RCLike.star_def, RCLike.conj_mul]
  rw [hquad]
  push_cast [arrowheadSchur_def]
  rw [hsum, hξ]
  ring

/-- `Matrix.arrowhead μ y s₀` is positive definite whenever `∀ r, 0 < μ r` and
`0 < arrowheadSchur μ y s₀`. -/
theorem posDef_arrowhead_of_pos (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ)
    (hμ : ∀ r : Fin t, 0 < μ r) (hs : 0 < arrowheadSchur μ y s₀) :
    (arrowhead μ y s₀).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_arrowhead μ y s₀) fun z hz ↦ ?_
  rw [star_dotProduct_arrowhead_mulVec μ y s₀ (fun r ↦ (hμ r).ne') z, RCLike.ofReal_pos]
  by_contra hle; push Not at hle
  have hsum_nn : 0 ≤ ∑ r : Fin t, μ r * ‖z r.castSucc + (y r / (μ r : 𝕜)) * z (Fin.last t)‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hμ r).le (sq_nonneg _)
  have htail_nn : 0 ≤ arrowheadSchur μ y s₀ * ‖z (Fin.last t)‖ ^ 2 := mul_nonneg hs.le (sq_nonneg _)
  have hsum_zero :
      ∑ r : Fin t, μ r * ‖z r.castSucc + (y r / (μ r : 𝕜)) * z (Fin.last t)‖ ^ 2 = 0 := by linarith
  have htail_zero : arrowheadSchur μ y s₀ * ‖z (Fin.last t)‖ ^ 2 = 0 := by linarith
  have hlast_zero : z (Fin.last t) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp htail_zero).resolve_left hs.ne'))
  have hterm_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hμ r).le (sq_nonneg _)).mp hsum_zero
  apply hz; ext i
  cases i using Fin.lastCases with
  | last => exact hlast_zero
  | cast r =>
    have hr := (mul_eq_zero.mp (hterm_zero r (Finset.mem_univ r))).resolve_left (hμ r).ne'
    exact norm_eq_zero.mp (by simpa [hlast_zero] using sq_eq_zero_iff.mp hr)

/-- Explicit block-Schur inverse of `Matrix.arrowhead μ y s₀`. -/
def arrowheadInv (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 :=
  let s : ℝ := arrowheadSchur μ y s₀
  Matrix.of fun i j ↦ Fin.lastCases
    (Fin.lastCases ((s⁻¹ : ℝ) : 𝕜) (fun q ↦ -((s⁻¹ : ℝ) : 𝕜) * star (y q / (μ q : 𝕜))) j)
    (fun p ↦ Fin.lastCases (-((s⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)))
      (fun q ↦ (if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) +
        ((s⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)) * star (y q / (μ q : 𝕜))) j) i

/-- Definitional formula for `Matrix.arrowheadInv`. -/
theorem arrowheadInv_def (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    arrowheadInv μ y s₀ =
      let s : ℝ := arrowheadSchur μ y s₀
      Matrix.of fun i j ↦ Fin.lastCases
        (Fin.lastCases ((s⁻¹ : ℝ) : 𝕜) (fun q ↦ -((s⁻¹ : ℝ) : 𝕜) * star (y q / (μ q : 𝕜))) j)
        (fun p ↦ Fin.lastCases (-((s⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)))
          (fun q ↦ (if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) +
            ((s⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)) * star (y q / (μ q : 𝕜))) j) i := rfl

/-- Top-left block entry of `Matrix.arrowheadInv`. -/
@[simp, grind =]
theorem arrowheadInv_castSucc_castSucc (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (p q : Fin t) :
    arrowheadInv μ y s₀ p.castSucc q.castSucc =
      (if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) +
        (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)) * star (y q / (μ q : 𝕜)) := by
  simp [arrowheadInv]

/-- Last-column entry of `Matrix.arrowheadInv`. -/
@[simp, grind =]
theorem arrowheadInv_castSucc_last (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (p : Fin t) :
    arrowheadInv μ y s₀ p.castSucc (Fin.last t) =
      -(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)) := by simp [arrowheadInv]

/-- Last-row entry of `Matrix.arrowheadInv`. -/
@[simp, grind =]
theorem arrowheadInv_last_castSucc (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) (q : Fin t) :
    arrowheadInv μ y s₀ (Fin.last t) q.castSucc =
      -(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * star (y q / (μ q : 𝕜)) := by simp [arrowheadInv]

/-- Bottom-right entry of `Matrix.arrowheadInv`. -/
@[simp, grind =]
theorem arrowheadInv_last_last (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    arrowheadInv μ y s₀ (Fin.last t) (Fin.last t) = (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) := by
  simp [arrowheadInv]

/-- `Matrix.arrowheadInv` is a right inverse of `Matrix.arrowhead` when `∀ r, μ r ≠ 0` and
`arrowheadSchur μ y s₀ ≠ 0`. -/
theorem arrowhead_mul_arrowheadInv (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ)
    (hμ : ∀ r : Fin t, μ r ≠ 0) (hs : arrowheadSchur μ y s₀ ≠ 0) :
    arrowhead μ y s₀ * arrowheadInv μ y s₀ = 1 := by
  have hμK : ∀ r : Fin t, (μ r : 𝕜) ≠ 0 := fun r ↦ RCLike.ofReal_ne_zero.mpr (hμ r)
  have hsK : (arrowheadSchur μ y s₀ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hs
  have hschur : (s₀ : 𝕜) - ∑ r : Fin t, star (y r) * (y r / (μ r : 𝕜)) =
      (arrowheadSchur μ y s₀ : 𝕜) := by
    rw [arrowheadSchur_def, RCLike.ofReal_sub, RCLike.ofReal_sum]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.ofReal_div, RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.star_def]; ring
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp only [arrowhead_last_castSucc, arrowheadInv_castSucc_last, arrowhead_last_last,
      arrowheadInv_last_last, Matrix.one_apply_eq]
    have hsum :
        ∑ r : Fin t, star (y r) * (-(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y r / (μ r : 𝕜))) =
          -((((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
            ∑ r : Fin t, star (y r) * (y r / (μ r : 𝕜))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hcomb :
        -((((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * ∑ r : Fin t, star (y r) * (y r / (μ r : 𝕜))) +
            (s₀ : 𝕜) * (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) =
          (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
            ((s₀ : 𝕜) - ∑ r : Fin t, star (y r) * (y r / (μ r : 𝕜))) := by ring
    rw [hsum, hcomb, hschur, RCLike.ofReal_inv, inv_mul_cancel₀ hsK]
  · rename_i q
    simp only [arrowhead_last_castSucc, arrowheadInv_castSucc_castSucc, arrowhead_last_last,
      arrowheadInv_last_castSucc, Matrix.one_apply_ne (Fin.castSucc_ne_last q).symm]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have h1 : star (y q) * (((μ q)⁻¹ : ℝ) : 𝕜) = star (y q / (μ q : 𝕜)) := by
      rw [star_div₀, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_inv, div_eq_mul_inv]
    have h2 :
        ∑ x : Fin t, star (y x) *
            ((((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y x / (μ x : 𝕜)) * star (y q / (μ q : 𝕜))) =
          (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (∑ x : Fin t, star (y x) * (y x / (μ x : 𝕜))) *
            star (y q / (μ q : 𝕜)) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hfac :
        star (y q / (μ q : 𝕜)) + (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
            (∑ x : Fin t, star (y x) * (y x / (μ x : 𝕜))) * star (y q / (μ q : 𝕜)) +
          (s₀ : 𝕜) * (-(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * star (y q / (μ q : 𝕜))) =
          (1 - (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
            ((s₀ : 𝕜) - ∑ x : Fin t, star (y x) * (y x / (μ x : 𝕜)))) *
            star (y q / (μ q : 𝕜)) := by ring
    rw [h1, h2, hfac, hschur, RCLike.ofReal_inv, inv_mul_cancel₀ hsK, sub_self, zero_mul]
  · rename_i p
    simp only [arrowhead_castSucc_castSucc, arrowheadInv_castSucc_last, arrowhead_castSucc_last,
      arrowheadInv_last_last, Matrix.one_apply_ne (Fin.castSucc_ne_last p), ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hp : (μ p : 𝕜) * (y p / (μ p : 𝕜)) = y p := mul_div_cancel₀ (y p) (hμK p)
    calc (μ p : 𝕜) * (-(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜))) +
          y p * (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜)
        = -(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * ((μ p : 𝕜) * (y p / (μ p : 𝕜))) +
            y p * (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) := by ring
      _ = 0 := by rw [hp]; ring
  · rename_i p q
    simp only [arrowhead_castSucc_castSucc, arrowheadInv_castSucc_castSucc, arrowhead_castSucc_last,
      arrowheadInv_last_castSucc, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hp : (μ p : 𝕜) * (y p / (μ p : 𝕜)) = y p := mul_div_cancel₀ (y p) (hμK p)
    have hdiag : (μ p : 𝕜) * (if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) =
        (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜) p.castSucc q.castSucc := by
      by_cases hpq : p = q
      · subst hpq; simp [mul_inv_cancel₀ (hμK p)]
      · simp [hpq]
    calc (μ p : 𝕜) * ((if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) +
          (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * (y p / (μ p : 𝕜)) * star (y q / (μ q : 𝕜))) +
          y p * (-(((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * star (y q / (μ q : 𝕜)))
        = (μ p : 𝕜) * (if p = q then (((μ p)⁻¹ : ℝ) : 𝕜) else 0) +
            (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) * ((μ p : 𝕜) * (y p / (μ p : 𝕜)) - y p) *
              star (y q / (μ q : 𝕜)) := by ring
      _ = (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜) p.castSucc q.castSucc := by
          rw [hp, sub_self, mul_zero, zero_mul, add_zero, hdiag]

/-- Trace real part of `Matrix.arrowheadInv`. -/
theorem re_trace_arrowheadInv (μ : Fin t → ℝ) (y : Fin t → 𝕜) (s₀ : ℝ) :
    RCLike.re (arrowheadInv μ y s₀).trace =
      (∑ r : Fin t, (μ r)⁻¹) +
        (1 + ∑ r : Fin t, ‖y r‖ ^ 2 / μ r ^ 2) / arrowheadSchur μ y s₀ := by
  rw [Matrix.trace, Fin.sum_univ_castSucc, map_add, map_sum]
  simp only [Matrix.diag_apply, arrowheadInv_castSucc_castSucc, ↓reduceIte, arrowheadInv_last_last,
    RCLike.ofReal_re]
  have hterm : ∀ r : Fin t,
      RCLike.re ((((μ r)⁻¹ : ℝ) : 𝕜) + (((arrowheadSchur μ y s₀)⁻¹ : ℝ) : 𝕜) *
        (y r / (μ r : 𝕜)) * star (y r / (μ r : 𝕜))) =
        (μ r)⁻¹ + (arrowheadSchur μ y s₀)⁻¹ * (‖y r‖ ^ 2 / μ r ^ 2) := fun r ↦ by
    have hnorm : (y r / (μ r : 𝕜)) * star (y r / (μ r : 𝕜)) =
        ((‖y r‖ ^ 2 / μ r ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, norm_div, RCLike.norm_ofReal,
        div_pow, sq_abs, RCLike.ofReal_div, RCLike.ofReal_pow]
    rw [map_add, RCLike.ofReal_re, mul_assoc, hnorm, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end Arrowhead

section GramArrowheadBridge

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma star_blockUnitLift_mul_mul_blockUnitLift {t : ℕ}
    (U : Matrix (Fin t) (Fin t) 𝕜) (M : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜) :
    let M₀₀ : Matrix (Fin t) (Fin t) 𝕜 := M.submatrix Fin.castSucc Fin.castSucc
    let m₀₁ : Fin t → 𝕜 := fun p ↦ M p.castSucc (Fin.last t)
    let m₁₀ : Fin t → 𝕜 := fun q ↦ M (Fin.last t) q.castSucc
    star (blockUnitLift U) * M * blockUnitLift U =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases (M (Fin.last t) (Fin.last t)) (fun q ↦ (m₁₀ ᵥ* U) q) j)
          (fun p ↦ Fin.lastCases ((star U *ᵥ m₀₁) p) (fun q ↦ (star U * M₀₀ * U) p q) j)
          i := by
  intro M₀₀ m₀₁ m₁₀
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp_rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp
  · rename_i q; simp [Matrix.vecMul, dotProduct, m₁₀]
  · rename_i p; simp [Matrix.mulVec, dotProduct, Matrix.star_apply, m₀₁]
  · rename_i p q; simp [Matrix.star_apply, M₀₀]

/-- Conjugating the shifted extended Gram matrix `gramMatrix (Fin.snoc w v₀) - b' • 1` by
`blockUnitLift (isHermitian_gramMatrix w).eigenvectorUnitary` produces `arrowhead μ y (1 - b')`
with `μ r = (isHermitian_gramMatrix w).eigenvalues r - b'` and
`y r = ⟪∑ p, U p r • w p, v₀⟫_𝕜`. -/
theorem star_blockUnitLift_mul_gramMatrix_sub_mul_blockUnitLift {t : ℕ}
    (w : Fin t → H) {v₀ : H} (hv₀ : ‖v₀‖ = 1) (b' : ℝ) :
    let hG := isHermitian_gramMatrix (𝕜 := 𝕜) w
    let U : Matrix (Fin t) (Fin t) 𝕜 := hG.eigenvectorUnitary
    let μ : Fin t → ℝ := fun r ↦ hG.eigenvalues r - b'
    let y : Fin t → 𝕜 := fun r ↦ ⟪∑ p : Fin t, U p r • w p, v₀⟫_𝕜
    star (blockUnitLift U) * (gramMatrix (Fin.snoc w v₀) - (b' : 𝕜) • 1) * blockUnitLift U =
      arrowhead μ y (1 - b') := by
  intro hG U μ y
  have hdiag : star U * gramMatrix (𝕜 := 𝕜) w * U =
      diagonal (RCLike.ofReal ∘ hG.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply] using hG.conjStarAlgAut_star_eigenvectorUnitary
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hv₀_inner : (⟪v₀, v₀⟫_𝕜 : 𝕜) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv₀]; norm_num
  rw [star_blockUnitLift_mul_mul_blockUnitLift]
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp only [Matrix.of_apply, Fin.lastCases_last, Matrix.sub_apply, gramMatrix_apply,
      Fin.snoc_last, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      arrowhead_last_last, hv₀_inner, RCLike.ofReal_sub, RCLike.ofReal_one]
  · rename_i q
    simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, arrowhead_last_castSucc]
    calc
      ((fun q' : Fin t ↦
          (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) (Fin.last t) q'.castSucc) ᵥ* U)
          q
        = ∑ k : Fin t, ⟪v₀, w k⟫_𝕜 * U k q := by
            simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, gramMatrix_apply,
              Fin.snoc_last, Fin.snoc_castSucc, Matrix.smul_apply,
              Matrix.one_apply_ne (Fin.castSucc_ne_last _).symm, smul_eq_mul, mul_zero, sub_zero]
      _ = ∑ k : Fin t, U k q * ⟪v₀, w k⟫_𝕜 := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = ⟪v₀, ∑ k : Fin t, U k q • w k⟫_𝕜 := by simp [inner_sum, inner_smul_right]
      _ = star (y q) := by simp [y, RCLike.star_def, inner_conj_symm]
  · rename_i p
    simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, arrowhead_castSucc_last]
    calc
      (star U *ᵥ fun k : Fin t ↦
          (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) k.castSucc (Fin.last t)) p
        = ∑ k : Fin t, star (U k p) * ⟪w k, v₀⟫_𝕜 := by
            simp only [Matrix.mulVec, dotProduct, Matrix.star_apply, Matrix.sub_apply,
              gramMatrix_apply, Fin.snoc_castSucc, Fin.snoc_last, Matrix.smul_apply,
              Matrix.one_apply_ne (Fin.castSucc_ne_last _), smul_eq_mul, mul_zero, sub_zero]
      _ = ∑ k : Fin t, ⟪U k p • w k, v₀⟫_𝕜 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, RCLike.star_def]
      _ = y p := by simp [y, sum_inner]
  · rename_i p q
    simp only [Matrix.of_apply, Fin.lastCases_castSucc, arrowhead_castSucc_castSucc]
    have hsub : (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1).submatrix
        Fin.castSucc Fin.castSucc = gramMatrix (𝕜 := 𝕜) w - (b' : 𝕜) • 1 := by
      ext a b; simp [Matrix.one_apply]
    rw [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hdiag, hUU]
    by_cases hpq : p = q
    · subst hpq
      simp only [μ, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Function.comp_apply, RCLike.ofReal_sub,
        ite_true]
    · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hpq, Matrix.smul_apply,
        Matrix.one_apply_ne hpq, smul_eq_mul, mul_zero, sub_self, hpq, ite_false]

/-- Arrowhead extension theorem for shifted Gram matrices: if `gramMatrix w - bt • 1` is positive
definite, `b' < bt` (so `μ r = λ_r - b' > 0`), `‖v₀‖ = 1`, and the Schur complement
`s = (1 - b') - ∑ r, ‖y r‖ ^ 2 / μ r` is positive, then `gramMatrix (Fin.snoc w v₀) - b' • 1` is
positive definite and its spectral barrier potential at `b'` equals
`(∑ r, (μ r)⁻¹) + (1 + ∑ r, ‖y r‖ ^ 2 / μ r ^ 2) / s`. -/
theorem posDef_gramMatrix_snoc_and_potential_eq {t : ℕ}
    (w : Fin t → H) {v₀ : H} (hv₀ : ‖v₀‖ = 1) {bt b' : ℝ} (_hbt : b' < bt)
    (hPD : (gramMatrix (𝕜 := 𝕜) w - (bt : 𝕜) • (1 : Matrix (Fin t) (Fin t) 𝕜)).PosDef)
    (hs :
      0 <
        arrowheadSchur
          (fun r ↦ (isHermitian_gramMatrix (𝕜 := 𝕜) w).eigenvalues r - b')
          (fun r ↦
            ⟪∑ p : Fin t,
              ((isHermitian_gramMatrix (𝕜 := 𝕜) w).eigenvectorUnitary : Matrix _ _ 𝕜) p r • w p,
              v₀⟫_𝕜)
          (1 - b')) :
    let hG := isHermitian_gramMatrix (𝕜 := 𝕜) w
    let U : Matrix (Fin t) (Fin t) 𝕜 := hG.eigenvectorUnitary
    let μ : Fin t → ℝ := fun r ↦ hG.eigenvalues r - b'
    let y : Fin t → 𝕜 := fun r ↦ ⟪∑ p : Fin t, U p r • w p, v₀⟫_𝕜
    (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1).PosDef ∧
      spectralBarrierPotential (isHermitian_gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀)) b' =
        (∑ r : Fin t, (μ r)⁻¹) + (1 + ∑ r : Fin t, ‖y r‖ ^ 2 / μ r ^ 2) /
          arrowheadSchur μ y (1 - b') := by
  intro hG U μ y
  have hμ : ∀ r : Fin t, 0 < μ r := fun r ↦ by
    have hlt := (posDef_sub_smul_one_iff_lt_eigenvalues hG bt).mp hPD r; linarith
  let U₂ : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 := blockUnitLift U
  have hU₂_unit : IsUnit U₂ := isUnit_blockUnitLift hG.eigenvectorUnitary
  have hU₂_mul_star : U₂ * star U₂ = 1 := by
    change blockUnitLift U * star (blockUnitLift U) = 1
    rw [star_blockUnitLift, blockUnitLift_mul,
      show U * star U = 1 from Unitary.coe_mul_star_self hG.eigenvectorUnitary, blockUnitLift_one]
  have hstar_mul_U₂ : star U₂ * U₂ = 1 := by
    change star (blockUnitLift U) * blockUnitLift U = 1
    rw [star_blockUnitLift, blockUnitLift_mul,
      show star U * U = 1 from Unitary.coe_star_mul_self hG.eigenvectorUnitary, blockUnitLift_one]
  have hconj := star_blockUnitLift_mul_gramMatrix_sub_mul_blockUnitLift (𝕜 := 𝕜) w hv₀ b'
  have hG'_eq : gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1 =
      U₂ * arrowhead μ y (1 - b') * star U₂ := calc
    gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1
      = (U₂ * star U₂) * (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) *
          (U₂ * star U₂) := by rw [hU₂_mul_star, Matrix.one_mul, Matrix.mul_one]
    _ = U₂ * (star U₂ * (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) * U₂) *
          star U₂ := by simp only [Matrix.mul_assoc]
    _ = U₂ * arrowhead μ y (1 - b') * star U₂ := by rw [hconj]
  have hG'PD : (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1).PosDef := by
    rw [hG'_eq]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU₂_unit).mpr
      (posDef_arrowhead_of_pos μ y (1 - b') hμ hs)
  refine ⟨hG'PD, ?_⟩
  let B₂ : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 := arrowheadInv μ y (1 - b')
  have hAB : arrowhead μ y (1 - b') * B₂ = 1 :=
    arrowhead_mul_arrowheadInv μ y (1 - b') (fun r ↦ (hμ r).ne') hs.ne'
  let N : Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜 := U₂ * B₂ * star U₂
  have hGN : (gramMatrix (𝕜 := 𝕜) (Fin.snoc w v₀) - (b' : 𝕜) • 1) * N = 1 := by
    rw [hG'_eq]
    calc U₂ * arrowhead μ y (1 - b') * star U₂ * (U₂ * B₂ * star U₂)
        = U₂ * arrowhead μ y (1 - b') * (star U₂ * U₂) * (B₂ * star U₂) := by
          simp only [Matrix.mul_assoc]
      _ = U₂ * (arrowhead μ y (1 - b') * B₂) * star U₂ := by
          rw [hstar_mul_U₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAB, Matrix.mul_one, hU₂_mul_star]
  have hpot := re_trace_eq_spectralBarrierPotential_of_mul_eq_one
    (isHermitian_gramMatrix (Fin.snoc w v₀)) hG'PD hGN
  have htr : N.trace = B₂.trace := by
    change (U₂ * B₂ * star U₂).trace = B₂.trace
    rw [Matrix.trace_mul_cycle, hstar_mul_U₂, Matrix.one_mul]
  rw [← hpot, htr]
  exact re_trace_arrowheadInv μ y (1 - b')

end GramArrowheadBridge

end Matrix

/-! ### 3. Bessel-bounded restricted invertibility -/

namespace InnerProductSpace

section BesselRestrictedInvertibility

private lemma ceil_div_thirtyTwo_le {d : ℕ} {B : ℝ} (_hB : 0 < B) (hdB : 16 ≤ (d : ℝ) / B) :
    (⌈(d : ℝ) / (32 * B)⌉₊ : ℝ) ≤ (d : ℝ) / (16 * B) := by
  have hx : 1 / 2 ≤ (d : ℝ) / (32 * B) := by
    have : (d : ℝ) / (32 * B) = ((d : ℝ) / B) / 32 := by ring
    linarith
  by_cases hle1 : (d : ℝ) / (32 * B) ≤ 1
  · have hceil : (⌈(d : ℝ) / (32 * B)⌉₊ : ℝ) ≤ 1 := by
      exact_mod_cast Nat.ceil_le.mpr (by exact_mod_cast hle1)
    have h2 : 1 ≤ (d : ℝ) / (16 * B) := by
      have : (d : ℝ) / (16 * B) = 2 * ((d : ℝ) / (32 * B)) := by ring
      linarith
    exact hceil.trans h2
  · push Not at hle1
    have hceil : (⌈(d : ℝ) / (32 * B)⌉₊ : ℝ) < (d : ℝ) / (32 * B) + 1 :=
      Nat.ceil_lt_add_one (a := (d : ℝ) / (32 * B)) (by linarith)
    have : (d : ℝ) / (16 * B) = (d : ℝ) / (32 * B) + (d : ℝ) / (32 * B) := by ring
    linarith

private lemma b_bounds_of_le_ceil {d t : ℕ} {B : ℝ} (hd : 1 ≤ d) (hB : 0 < B)
    (hdB : 16 ≤ (d : ℝ) / B) (ht : t ≤ ⌈(d : ℝ) / (32 * B)⌉₊) :
    3 / 8 ≤ 1 / 2 - (t : ℝ) * (2 * B / (d : ℝ)) ∧
      1 / 2 - (t : ℝ) * (2 * B / (d : ℝ)) ≤ 1 / 2 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hδ_pos : 0 < 2 * B / (d : ℝ) := by positivity
  have ht_le : (t : ℝ) ≤ (d : ℝ) / (16 * B) :=
    le_trans (by exact_mod_cast ht) (ceil_div_thirtyTwo_le hB hdB)
  have hprod : (t : ℝ) * (2 * B / (d : ℝ)) ≤ 1 / 8 := by
    calc (t : ℝ) * (2 * B / (d : ℝ)) ≤ ((d : ℝ) / (16 * B)) * (2 * B / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right ht_le hδ_pos.le
      _ = 1 / 8 := by field_simp; ring
  have htδ_nn : 0 ≤ (t : ℝ) * (2 * B / (d : ℝ)) := mul_nonneg (Nat.cast_nonneg t) hδ_pos.le
  exact ⟨by linarith, by linarith⟩

private lemma barrier_sum_score_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {d t : ℕ} {v : Fin d → H} {B δ bt b' : ℝ}
    (hd : 1 ≤ d) (hB : 0 < B) (hδ : δ = 2 * B / (d : ℝ))
    (hb_diff : b' = bt - δ) (hb'_nn : 0 ≤ b') (hb'_le : b' ≤ 1 / 2)
    (htk : (t : ℝ) ≤ (d : ℝ) / (16 * B))
    (hbessel : ∀ x : H, ∑ j : Fin d, ‖⟪x, v j⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (w : Fin t → H) (hPD : (Matrix.gramMatrix (𝕜 := 𝕜) w - (bt : 𝕜) • 1).PosDef)
    (hPot : Matrix.spectralBarrierPotential (Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) w) bt ≤
      4 * (t : ℝ)) :
    let hG := Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) w
    let U : Matrix (Fin t) (Fin t) 𝕜 := hG.eigenvectorUnitary
    let μ : Fin t → ℝ := fun r ↦ hG.eigenvalues r - b'
    let Δ : ℝ := Matrix.spectralBarrierPotential hG bt - ∑ r : Fin t, (μ r)⁻¹
    let c : Fin d → Fin t → 𝕜 := fun j r ↦ ⟪∑ p : Fin t, U p r • w p, v j⟫_𝕜
    (∑ j : Fin d,
      (1 + (∑ r : Fin t, ‖c j r‖ ^ 2 / μ r ^ 2) + (4 + Δ) * ∑ r : Fin t, ‖c j r‖ ^ 2 / μ r)) ≤
      (d : ℝ) * ((4 + Δ) * (1 - b')) := by
  intro hG U μ Δ c
  let ψ' : ℝ := ∑ r : Fin t, (μ r)⁻¹
  let L : ℝ := 4 + Δ
  have hd_pos : (0 : ℝ) < d := by positivity
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hν : ∀ r : Fin t, 0 < hG.eigenvalues r - bt := fun r ↦
    sub_pos.mpr ((Matrix.posDef_sub_smul_one_iff_lt_eigenvalues hG bt).mp hPD r)
  have hμ : ∀ r : Fin t, 0 < μ r := fun r ↦ by
    have : μ r = (hG.eigenvalues r - bt) + δ := by simp [μ, hb_diff]; ring
    linarith [hν r]
  have hψ'_nn : 0 ≤ ψ' := Finset.sum_nonneg fun r _ ↦ inv_nonneg.mpr (hμ r).le
  have hΔ_eq : Δ = ∑ r : Fin t, δ / ((hG.eigenvalues r - bt) * μ r) := by
    simp only [Δ, Matrix.spectralBarrierPotential_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hνr := (hν r).ne'; have hμr := (hμ r).ne'
    have hdiff : μ r - (hG.eigenvalues r - bt) = δ := by simp [μ, hb_diff]
    field_simp; linarith
  have hΔ_nn : 0 ≤ Δ := by
    rw [hΔ_eq]
    exact Finset.sum_nonneg fun r _ ↦ div_nonneg hδ_pos.le (mul_nonneg (hν r).le (hμ r).le)
  have hμ2_le : ∑ r : Fin t, (μ r ^ 2)⁻¹ ≤ Δ / δ := by
    rw [le_div_iff₀ hδ_pos, hΔ_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hνle : hG.eigenvalues r - bt ≤ μ r := by simp [μ, hb_diff]; linarith
    have hprod_le : (hG.eigenvalues r - bt) * μ r ≤ μ r ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hνle (hμ r).le
    rw [inv_mul_eq_div, div_le_div_iff₀ (pow_pos (hμ r) 2) (mul_pos (hν r) (hμ r))]
    exact mul_le_mul_of_nonneg_left hprod_le hδ_pos.le
  have hψ'_le : ψ' ≤ 4 * (t : ℝ) := by
    have : ψ' = Matrix.spectralBarrierPotential hG bt - Δ := by simp [Δ, ψ']
    linarith
  have hx_norm_sq : ∀ r : Fin t, ‖∑ p : Fin t, U p r • w p‖ ^ 2 = μ r + b' := fun r ↦ by
    have hdot : star (Uᵀ r) ⬝ᵥ (Matrix.gramMatrix (𝕜 := 𝕜) w *ᵥ Uᵀ r) =
        ((hG.eigenvalues r : ℝ) : 𝕜) := by
      rw [hG.eigenvectorUnitary_transpose_apply r, hG.mulVec_eigenvectorBasis r,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), dotProduct_smul, smul_eq_mul]
      have hunit_r : star ⇑(hG.eigenvectorBasis r) ⬝ᵥ ⇑(hG.eigenvectorBasis r) = (1 : 𝕜) := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K, hG.eigenvectorBasis.norm_eq_one r]; norm_num
      rw [hunit_r, mul_one]
    have hgram : ((‖∑ p : Fin t, U p r • w p‖ ^ 2 : ℝ) : 𝕜) = ((hG.eigenvalues r : ℝ) : 𝕜) := by
      simpa [Matrix.transpose_apply] using
        (Matrix.star_dotProduct_gramMatrix_mulVec (𝕜 := 𝕜) w (Uᵀ r)).symm.trans hdot
    have hre := congrArg RCLike.re hgram; simp only [RCLike.ofReal_re] at hre
    linarith [show μ r + b' = hG.eigenvalues r by simp [μ]]
  have hc_sum : ∀ r : Fin t, ∑ j : Fin d, ‖c j r‖ ^ 2 ≤ B * (μ r + b') := fun r ↦ by
    simpa [c, hx_norm_sq r] using hbessel (∑ p : Fin t, U p r • w p)
  have hsum_one : ∑ r : Fin t, (∑ j : Fin d, ‖c j r‖ ^ 2) / μ r ≤ B * (t : ℝ) + B * b' * ψ' :=
    calc ∑ r : Fin t, (∑ j : Fin d, ‖c j r‖ ^ 2) / μ r
        ≤ ∑ r : Fin t, (B * (μ r + b')) / μ r :=
          Finset.sum_le_sum fun r _ ↦ div_le_div_of_nonneg_right (hc_sum r) (hμ r).le
      _ = ∑ r : Fin t, (B + B * b' * (μ r)⁻¹) :=
          Finset.sum_congr rfl fun r _ ↦ by field_simp [(hμ r).ne']
      _ = B * (t : ℝ) + B * b' * ψ' := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_comm (t : ℝ) B, ← Finset.mul_sum, ψ']
  have hsum_two :
      ∑ r : Fin t, (∑ j : Fin d, ‖c j r‖ ^ 2) / μ r ^ 2 ≤ B * ψ' + (B * b' / δ) * Δ :=
    calc ∑ r : Fin t, (∑ j : Fin d, ‖c j r‖ ^ 2) / μ r ^ 2
        ≤ ∑ r : Fin t, (B * (μ r + b')) / μ r ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ div_le_div_of_nonneg_right (hc_sum r) (pow_nonneg (hμ r).le 2)
      _ = ∑ r : Fin t, (B * (μ r)⁻¹ + B * b' * (μ r ^ 2)⁻¹) :=
          Finset.sum_congr rfl fun r _ ↦ by have hμr := (hμ r).ne'; field_simp
      _ = B * ψ' + B * b' * ∑ r : Fin t, (μ r ^ 2)⁻¹ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ψ']
      _ ≤ B * ψ' + B * b' * (Δ / δ) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hμ2_le (mul_nonneg hB.le hb'_nn)) _
      _ = B * ψ' + (B * b' / δ) * Δ := by ring
  have hscore_sum :
      ∑ j : Fin d, (1 + (∑ r : Fin t, ‖c j r‖ ^ 2 / μ r ^ 2) + L * ∑ r : Fin t, ‖c j r‖ ^ 2 / μ r) =
        (d : ℝ) + (∑ r : Fin t, (∑ j : Fin d, ‖c j r‖ ^ 2) / μ r ^ 2) +
          L * ∑ r : Fin t, (∑ j : Fin d, ‖c j r‖ ^ 2) / μ r := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    congr 1
    · congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_div]
    · rw [Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_div]
  have hL_nn : 0 ≤ L := by linarith
  have hBψ' : B * ψ' ≤ (d : ℝ) / 4 := calc
    B * ψ' ≤ B * (4 * (t : ℝ)) := mul_le_mul_of_nonneg_left hψ'_le hB.le
    _ ≤ B * (4 * ((d : ℝ) / (16 * B))) := by gcongr
    _ = (d : ℝ) / 4 := by field_simp; ring
  have hBb'δ : B * b' / δ ≤ (d : ℝ) / 4 := by
    have heq : B * b' / δ = b' * (d : ℝ) / 2 := by rw [hδ]; field_simp
    rw [heq]; nlinarith
  have hBt_ψ' : B * (t : ℝ) + B * b' * ψ' ≤ 3 / 16 * (d : ℝ) := by
    have hBt : B * (t : ℝ) ≤ (d : ℝ) / 16 := calc
      B * (t : ℝ) ≤ B * ((d : ℝ) / (16 * B)) := mul_le_mul_of_nonneg_left htk hB.le
      _ = (d : ℝ) / 16 := by field_simp
    have hBb'ψ' : B * b' * ψ' ≤ (d : ℝ) / 8 := calc
      B * b' * ψ' ≤ B * (1 / 2) * (4 * ((d : ℝ) / (16 * B))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hb'_le hB.le) ?_ hψ'_nn (by positivity)
        exact hψ'_le.trans (mul_le_mul_of_nonneg_left htk (by norm_num))
      _ = (d : ℝ) / 8 := by field_simp; ring
    linarith
  have h1 : (B * b' / δ) * Δ ≤ ((d : ℝ) / 4) * Δ := mul_le_mul_of_nonneg_right hBb'δ hΔ_nn
  have h2 : L * (B * (t : ℝ) + B * b' * ψ') ≤ L * (3 / 16 * (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hBt_ψ' hL_nn
  have hΔd : 0 ≤ (d : ℝ) * Δ := mul_nonneg hd_pos.le hΔ_nn
  have hstep3 : (d : ℝ) * (L * (1 / 2)) ≤ (d : ℝ) * (L * (1 - b')) := by gcongr; linarith
  calc ∑ j : Fin d, (1 + (∑ r : Fin t, ‖c j r‖ ^ 2 / μ r ^ 2) + L * ∑ r : Fin t, ‖c j r‖ ^ 2 / μ r)
      = (d : ℝ) + (∑ r : Fin t, (∑ j : Fin d, ‖c j r‖ ^ 2) / μ r ^ 2) +
          L * ∑ r : Fin t, (∑ j : Fin d, ‖c j r‖ ^ 2) / μ r := hscore_sum
    _ ≤ (d : ℝ) + (B * ψ' + (B * b' / δ) * Δ) + L * (B * (t : ℝ) + B * b' * ψ') := by gcongr
    _ ≤ (d : ℝ) + (d : ℝ) / 4 + ((d : ℝ) / 4) * Δ + L * (3 / 16 * (d : ℝ)) := by linarith
    _ ≤ (d : ℝ) * (L * (1 / 2)) := by dsimp only [L]; linarith
    _ ≤ (d : ℝ) * (L * (1 - b')) := hstep3

private lemma barrier_step_j0 {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {d t : ℕ} {v : Fin d → H} {B δ bt b' : ℝ}
    (hd : 1 ≤ d) (hB : 0 < B) (hδ : δ = 2 * B / (d : ℝ))
    (hb_diff : b' = bt - δ) (hb'_nn : 0 ≤ b') (hb'_le : b' ≤ 1 / 2)
    (htk : (t : ℝ) ≤ (d : ℝ) / (16 * B))
    (hbessel : ∀ x : H, ∑ j : Fin d, ‖⟪x, v j⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (w : Fin t → H) (hPD : (Matrix.gramMatrix (𝕜 := 𝕜) w - (bt : 𝕜) • 1).PosDef)
    (hPot : Matrix.spectralBarrierPotential (Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) w) bt ≤
      4 * (t : ℝ)) :
    let hG := Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) w
    let U : Matrix (Fin t) (Fin t) 𝕜 := hG.eigenvectorUnitary
    let μ : Fin t → ℝ := fun r ↦ hG.eigenvalues r - b'
    let y : Fin d → Fin t → 𝕜 := fun j r ↦ ⟪∑ p : Fin t, U p r • w p, v j⟫_𝕜
    ∃ j₀ : Fin d, 0 < Matrix.arrowheadSchur μ (y j₀) (1 - b') ∧
      (∑ r : Fin t, (μ r)⁻¹) +
        (1 + ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2) / Matrix.arrowheadSchur μ (y j₀) (1 - b') ≤
        4 * ((t + 1 : ℕ) : ℝ) := by
  intro hG U μ y
  let ψ' : ℝ := ∑ r : Fin t, (μ r)⁻¹
  let Δ : ℝ := Matrix.spectralBarrierPotential hG bt - ψ'
  let L : ℝ := 4 + Δ
  let score : Fin d → ℝ := fun j ↦
    1 + (∑ r : Fin t, ‖y j r‖ ^ 2 / μ r ^ 2) + L * ∑ r : Fin t, ‖y j r‖ ^ 2 / μ r
  have hsum_le : ∑ j : Fin d, score j ≤ ∑ _j : Fin d, (L * (1 - b')) := by
    simpa [score, L, Δ, ψ', y, μ, U, hG, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using barrier_sum_score_le hd hB hδ hb_diff hb'_nn hb'_le htk hbessel w hPD hPot
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_le_of_sum_le
    (s := (Finset.univ : Finset (Fin d))) ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hsum_le
  have hν : ∀ r : Fin t, 0 < hG.eigenvalues r - bt := fun r ↦
    sub_pos.mpr ((Matrix.posDef_sub_smul_one_iff_lt_eigenvalues hG bt).mp hPD r)
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hμ : ∀ r : Fin t, 0 < μ r := fun r ↦ by
    have : μ r = (hG.eigenvalues r - bt) + δ := by simp [μ, hb_diff]; ring
    linarith [hν r]
  have hΔ_nn : 0 ≤ Δ := by
    have hle : ψ' ≤ Matrix.spectralBarrierPotential hG bt :=
      Finset.sum_le_sum fun r _ ↦ inv_anti₀ (hν r) (by simp [μ, hb_diff]; linarith)
    linarith
  have hL_pos : 0 < L := by linarith
  have hβ_nn : 0 ≤ ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg (hμ r).le 2)
  let s : ℝ := Matrix.arrowheadSchur μ (y j₀) (1 - b')
  have hs_mul : 1 + ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2 ≤ L * s := by
    have hs_eq : s = (1 - b') - ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r := rfl
    rw [hs_eq]
    have hj₀' : 1 + (∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2) + L * ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ≤
        L * (1 - b') := hj₀
    linarith
  have hs_pos : 0 < s := by
    by_contra hs_le; push Not at hs_le
    have hLs_le : L * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL_pos.le hs_le; linarith
  have hdiv_le : (1 + ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2) / s ≤ L :=
    (div_le_iff₀ hs_pos).mpr (by linarith)
  refine ⟨j₀, hs_pos, ?_⟩
  have hL_sum : ψ' + L = Matrix.spectralBarrierPotential hG bt + 4 := by simp only [L, Δ]; ring
  have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  change ψ' + (1 + ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2) / s ≤ 4 * ((t : ℝ) + 1); linarith

private lemma notMem_range_of_posDef_gramMatrix_snoc {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {d t : ℕ} {v : Fin d → H}
    (f : Fin t → Fin d) {j₀ : Fin d} {b' : ℝ} (hb' : 0 < b')
    (hPD : (Matrix.gramMatrix (𝕜 := 𝕜) (Fin.snoc (v ∘ f) (v j₀)) - (b' : 𝕜) • 1).PosDef) :
    j₀ ∉ Set.range f := by
  rintro ⟨p, hp⟩
  let w' : Fin (t + 1) → H := Fin.snoc (v ∘ f) (v j₀)
  let z : Fin (t + 1) → 𝕜 := Fin.snoc (α := fun _ ↦ 𝕜) (Pi.single p (1 : 𝕜)) (-1)
  have hz_ne : z ≠ 0 := fun h0 ↦ by have hlast := congrFun h0 (Fin.last t); simp [z] at hlast
  have hz_sum : ∑ i : Fin (t + 1), z i • w' i = 0 := by rw [Fin.sum_univ_castSucc]; simp [z, w', hp]
  have hlt := (Matrix.posDef_gramMatrix_sub_smul_iff w' b').mp hPD z hz_ne
  rw [hz_sum, norm_zero, zero_pow two_ne_zero] at hlt
  have hnn : 0 ≤ b' * ∑ i : Fin (t + 1), ‖z i‖ ^ 2 :=
    mul_nonneg hb'.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _); linarith

private lemma barrier_induction {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {d : ℕ} (hd : 1 ≤ d) {v : Fin d → H}
    (hunit : ∀ j : Fin d, ‖v j‖ = 1) {B : ℝ} (hB : 0 < B) (hdB : 16 ≤ (d : ℝ) / B)
    (hbessel : ∀ x : H, ∑ j : Fin d, ‖⟪x, v j⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    let δ := 2 * B / (d : ℝ)
    let b : ℕ → ℝ := fun t ↦ 1 / 2 - (t : ℝ) * δ
    ∀ t : ℕ, t ≤ ⌈(d : ℝ) / (32 * B)⌉₊ →
      ∃ f : Fin t ↪ Fin d,
        (Matrix.gramMatrix (𝕜 := 𝕜) (v ∘ f) - (b t : 𝕜) • 1).PosDef ∧
          Matrix.spectralBarrierPotential
            (Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) (v ∘ f)) (b t) ≤ 4 * (t : ℝ) := by
  intro δ b t
  induction t with
  | zero =>
    intro _
    refine ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, ?_, by simp [Matrix.spectralBarrierPotential_def]⟩
    have hsb : IsSelfAdjoint (b 0 : 𝕜) := by
      rw [isSelfAdjoint_iff, RCLike.star_def, RCLike.conj_ofReal]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((Matrix.isHermitian_gramMatrix _).sub (hsb.smul Matrix.isHermitian_one)) fun x hx ↦ ?_
    exact False.elim (hx (funext fun i ↦ i.elim0))
  | succ t ih =>
    intro htsucc
    have ht_le : t ≤ ⌈(d : ℝ) / (32 * B)⌉₊ := Nat.le_of_succ_le htsucc
    obtain ⟨f, hPD, hPot⟩ := ih ht_le
    have hδ_pos : 0 < δ := div_pos (mul_pos zero_lt_two hB) (Nat.cast_pos.mpr hd)
    have hb_diff : b (t + 1) = b t - δ := by simp only [b]; push_cast; ring
    have hb'_bnds := b_bounds_of_le_ceil hd hB hdB htsucc
    have hb'_eq : b (t + 1) = 1 / 2 - ((t + 1 : ℕ) : ℝ) * (2 * B / (d : ℝ)) := rfl
    have hb'_nn : 0 ≤ b (t + 1) := by linarith [hb'_bnds.1, hb'_eq]
    have hb'_pos : 0 < b (t + 1) := by linarith [hb'_bnds.1, hb'_eq]
    have hb'_le : b (t + 1) ≤ 1 / 2 := by linarith [hb'_bnds.2, hb'_eq]
    have htk : (t : ℝ) ≤ (d : ℝ) / (16 * B) :=
      le_trans (by exact_mod_cast ht_le) (ceil_div_thirtyTwo_le hB hdB)
    obtain ⟨j₀, hs_pos, hpot_le⟩ :=
      barrier_step_j0 hd hB rfl hb_diff hb'_nn hb'_le htk hbessel (v ∘ f) hPD hPot
    obtain ⟨hPD', hPot_eq⟩ :=
      Matrix.posDef_gramMatrix_snoc_and_potential_eq (v ∘ f) (hunit j₀) (by linarith) hPD hs_pos
    have hnotMem : j₀ ∉ Set.range f := notMem_range_of_posDef_gramMatrix_snoc f hb'_pos hPD'
    have hinj : Function.Injective (Fin.snoc f j₀) := by
      intro p q hpq
      cases p using Fin.lastCases <;> cases q using Fin.lastCases
      · rfl
      · exact False.elim (hnotMem ⟨_, by simpa using hpq.symm⟩)
      · exact False.elim (hnotMem ⟨_, by simpa using hpq⟩)
      · congr 1; exact f.injective (by simpa using hpq)
    have hcomp : v ∘ (⟨Fin.snoc f j₀, hinj⟩ : Fin (t + 1) ↪ Fin d) = Fin.snoc (v ∘ f) (v j₀) := by
      ext i; cases i using Fin.lastCases <;> simp
    exact ⟨⟨Fin.snoc f j₀, hinj⟩, hcomp ▸ hPD', hcomp ▸ hPot_eq.symm ▸ hpot_le⟩

/-- **Bessel-bounded Bourgain–Tzafriri restricted invertibility.** Given unit vectors
`v : Fin d → H` (`1 ≤ d`) in an inner-product space over `𝕜` (`[RCLike 𝕜]`) satisfying the Bessel
bound `∑ j, ‖⟪x, v j⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2` (`0 < B`), there exists a subset `σ : Finset (Fin d)`
of cardinality at least `(1 / 32) * d / B` on which the Riesz lower bound
`(1 / 4) * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤ ‖∑ j ∈ σ, a j • v j‖ ^ 2` holds for all `a : Fin d → 𝕜`. -/
theorem exists_finset_restricted_invertibility_of_bessel
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {d : ℕ} (hd : 1 ≤ d) {v : Fin d → H} (hunit : ∀ j : Fin d, ‖v j‖ = 1)
    {B : ℝ} (hB : 0 < B) (hbessel : ∀ x : H, ∑ j : Fin d, ‖⟪x, v j⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    ∃ σ : Finset (Fin d),
      (1 / 32 : ℝ) * (d : ℝ) / B ≤ (σ.card : ℝ) ∧
        ∀ a : Fin d → 𝕜, (1 / 4 : ℝ) * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤ ‖∑ j ∈ σ, a j • v j‖ ^ 2 := by
  by_cases hdB : (d : ℝ) / B < 16
  · let j₀ : Fin d := ⟨0, hd⟩
    refine ⟨{j₀}, ?_, fun a ↦ ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      have : (1 / 32 : ℝ) * (d : ℝ) / B = (1 / 32 : ℝ) * ((d : ℝ) / B) := by ring
      linarith
    · simp only [Finset.sum_singleton, norm_smul, hunit j₀, mul_one]
      have hsq : 0 ≤ ‖a j₀‖ ^ 2 := sq_nonneg _; linarith
  · push Not at hdB
    let k : ℕ := ⌈(d : ℝ) / (32 * B)⌉₊
    let b : ℕ → ℝ := fun t ↦ 1 / 2 - (t : ℝ) * (2 * B / (d : ℝ))
    obtain ⟨f, hPD, _⟩ := barrier_induction (𝕜 := 𝕜) hd hunit hB hdB hbessel k le_rfl
    let σ : Finset (Fin d) := Finset.univ.map f
    refine ⟨σ, ?_, fun a ↦ ?_⟩
    · have hcard : σ.card = k := by simp [σ]
      have hk : (d : ℝ) / (32 * B) ≤ (k : ℝ) := Nat.le_ceil _
      have : (1 / 32 : ℝ) * (d : ℝ) / B = (d : ℝ) / (32 * B) := by ring
      rw [hcard]; linarith
    · have hbk : (1 / 4 : ℝ) ≤ b k := by
        have hbnds := b_bounds_of_le_ceil hd hB hdB (le_refl k)
        have hbk_eq : b k = 1 / 2 - (k : ℝ) * (2 * B / (d : ℝ)) := rfl
        linarith [hbnds.1, hbk_eq]
      have hriesz := Matrix.le_norm_sq_sum_of_posDef_gramMatrix_sub hPD (a ∘ f)
      have hsum_v : ∑ j ∈ σ, a j • v j = ∑ p : Fin k, (a ∘ f) p • (v ∘ f) p := by simp [σ]
      have hsum_a : ∑ j ∈ σ, ‖a j‖ ^ 2 = ∑ p : Fin k, ‖(a ∘ f) p‖ ^ 2 := by simp [σ]
      rw [hsum_v, hsum_a]
      exact (mul_le_mul_of_nonneg_right hbk (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hriesz

end BesselRestrictedInvertibility

end InnerProductSpace

/-! ### 4. Bourgain–Tzafriri restricted invertibility for operators on Euclidean space -/

namespace ContinuousLinearMap

/-- If `1 ≤ d` and `T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)` maps every
standard basis vector `EuclideanSpace.single j 1` to a unit vector, then `1 ≤ ‖T‖`. -/
theorem one_le_norm_of_unit_basis {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) (hd : 1 ≤ d)
    (hunit : ∀ j : Fin d, ‖T (EuclideanSpace.single j 1)‖ = 1) : 1 ≤ ‖T‖ := by
  let j₀ : Fin d := ⟨0, hd⟩
  have he : ‖EuclideanSpace.single j₀ (1 : 𝕜)‖ = 1 := by simp
  calc 1 = ‖T (EuclideanSpace.single j₀ 1)‖ := (hunit j₀).symm
    _ ≤ ‖T‖ * ‖EuclideanSpace.single j₀ (1 : 𝕜)‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [he, mul_one]

/-- **Bourgain–Tzafriri restricted invertibility theorem** (Spielman–Srivastava quantitative form)
for bounded linear endomorphisms of `EuclideanSpace 𝕜 (Fin d)` over `[RCLike 𝕜]`. -/
theorem exists_finset_restricted_invertibility {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
    (hunit : ∀ j : Fin d, ‖T (EuclideanSpace.single j 1)‖ = 1) :
    ∃ σ : Finset (Fin d), (1 / 32 : ℝ) * (d : ℝ) / ‖T‖ ^ 2 ≤ (σ.card : ℝ) ∧
      ∀ a : Fin d → 𝕜, (1 / 4 : ℝ) * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
        ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨∅, by simp, fun a ↦ by simp⟩
  · have hT1 : 1 ≤ ‖T‖ := T.one_le_norm_of_unit_basis hd hunit
    have hB : 0 < ‖T‖ ^ 2 := by positivity
    refine InnerProductSpace.exists_finset_restricted_invertibility_of_bessel hd hunit hB fun x ↦ ?_
    have hcoord : ∀ j : Fin d,
        ‖⟪x, T (EuclideanSpace.single j 1)⟫_𝕜‖ ^ 2 = ‖(ContinuousLinearMap.adjoint T x) j‖ ^ 2 :=
      fun j ↦ by
        rw [← ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_right, one_mul,
          RCLike.norm_conj]
    simp_rw [hcoord, ← EuclideanSpace.norm_sq_eq (ContinuousLinearMap.adjoint T x)]
    have hnorm_le : ‖ContinuousLinearMap.adjoint T x‖ ≤ ‖T‖ * ‖x‖ := calc
      ‖ContinuousLinearMap.adjoint T x‖ ≤ ‖ContinuousLinearMap.adjoint T‖ * ‖x‖ :=
        (ContinuousLinearMap.adjoint T).le_opNorm x
      _ = ‖T‖ * ‖x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

end ContinuousLinearMap

namespace LinearMap

/-- **Bourgain–Tzafriri restricted invertibility theorem** for linear endomorphisms
`T : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d)` over `[RCLike 𝕜]`. -/
theorem exists_finset_restricted_invertibility {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (T : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d))
    (hunit : ∀ j : Fin d, ‖T (EuclideanSpace.single j 1)‖ = 1) :
    ∃ σ : Finset (Fin d),
      (1 / 32 : ℝ) * (d : ℝ) / ‖T.toContinuousLinearMap‖ ^ 2 ≤ (σ.card : ℝ) ∧
        ∀ a : Fin d → 𝕜, (1 / 4 : ℝ) * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
          ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2 :=
  T.toContinuousLinearMap.exists_finset_restricted_invertibility hunit

end LinearMap

namespace EuclideanSpace

/-- **Bourgain–Tzafriri restricted invertibility theorem** (existential constants form) for
bounded linear operators on `EuclideanSpace 𝕜 (Fin d)` over `[RCLike 𝕜]`. -/
theorem exists_bourgain_tzafriri_restricted_invertibility (𝕜 : Type*) [RCLike 𝕜] :
    ∃ A > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (d : ℕ) (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
        (∀ j : Fin d, ‖T (EuclideanSpace.single j 1)‖ = 1) →
        ∃ σ : Finset (Fin d), c * (d : ℝ) / ‖T‖ ^ 2 ≤ (σ.card : ℝ) ∧
          ∀ a : Fin d → 𝕜, A * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
            ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2 :=
  ⟨1 / 4, by norm_num, 1 / 32, by norm_num, fun _ T hunit ↦
    T.exists_finset_restricted_invertibility hunit⟩

/-- **Bourgain–Tzafriri restricted invertibility theorem** (existential constants form) for
linear maps on `EuclideanSpace 𝕜 (Fin d)` over `[RCLike 𝕜]`. -/
theorem exists_bourgain_tzafriri_restricted_invertibility_linearMap (𝕜 : Type*) [RCLike 𝕜] :
    ∃ A > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (d : ℕ) (T : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d)),
        (∀ j : Fin d, ‖T (EuclideanSpace.single j 1)‖ = 1) →
        ∃ σ : Finset (Fin d), c * (d : ℝ) / ‖T.toContinuousLinearMap‖ ^ 2 ≤ (σ.card : ℝ) ∧
          ∀ a : Fin d → 𝕜, A * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
            ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2 :=
  ⟨1 / 4, by norm_num, 1 / 32, by norm_num, fun _ T hunit ↦
    T.exists_finset_restricted_invertibility hunit⟩

/-! ### 5. Sharpness and non-vacuity witnesses -/

section SharpnessWitnesses

/-- The rank-one repeated-column operator on `EuclideanSpace 𝕜 (Fin d)` (`1 ≤ d`) mapping every
standard basis vector `EuclideanSpace.single j 1` to `EuclideanSpace.single ⟨0, hd⟩ 1`. -/
def repeatedColumnOp (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  (∑ j : Fin d, EuclideanSpace.proj j).smulRight (EuclideanSpace.single ⟨0, hd⟩ (1 : 𝕜))

/-- Definitional formula for `EuclideanSpace.repeatedColumnOp`. -/
theorem repeatedColumnOp_def (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    repeatedColumnOp 𝕜 hd =
      (∑ j : Fin d, EuclideanSpace.proj j).smulRight (EuclideanSpace.single ⟨0, hd⟩ (1 : 𝕜)) :=
  rfl

/-- Evaluation of `EuclideanSpace.repeatedColumnOp` on an arbitrary vector. -/
@[simp, grind =]
theorem repeatedColumnOp_apply (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace 𝕜 (Fin d)) :
    repeatedColumnOp 𝕜 hd x = (∑ j : Fin d, x j) • EuclideanSpace.single ⟨0, hd⟩ (1 : 𝕜) := by
  simp [repeatedColumnOp]

/-- `EuclideanSpace.repeatedColumnOp` sends every standard basis vector `EuclideanSpace.single j 1`
to `EuclideanSpace.single ⟨0, hd⟩ 1`. -/
theorem repeatedColumnOp_single (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    repeatedColumnOp 𝕜 hd (EuclideanSpace.single j 1) =
      EuclideanSpace.single ⟨0, hd⟩ (1 : 𝕜) := by simp [PiLp.single_apply]

/-- Every column image `repeatedColumnOp 𝕜 hd (EuclideanSpace.single j 1)` has unit norm. -/
theorem norm_repeatedColumnOp_single (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    ‖repeatedColumnOp 𝕜 hd (EuclideanSpace.single j 1)‖ = 1 := by
  rw [repeatedColumnOp_single]; simp

/-- Squared operator norm of `EuclideanSpace.repeatedColumnOp 𝕜 hd` equals `(d : ℝ)`. -/
theorem sq_norm_repeatedColumnOp (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    ‖repeatedColumnOp 𝕜 hd‖ ^ 2 = (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have he : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : 𝕜)‖ = 1 := by simp
  have hle : ‖repeatedColumnOp 𝕜 hd‖ ≤ √(d : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [repeatedColumnOp_apply, norm_smul, he, mul_one]
    have hcs : ‖∑ j : Fin d, x j‖ ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖x j‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h2
      rw [EuclideanSpace.norm_sq_eq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h2
    have hsqrt := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hd_pos.le,
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hge : √(d : ℝ) ≤ ‖repeatedColumnOp 𝕜 hd‖ := by
    let u : EuclideanSpace 𝕜 (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : 𝕜))
    have hu_sq : ‖u‖ ^ 2 = (d : ℝ) := by simp [u, EuclideanSpace.norm_sq_eq]
    have hu_norm : ‖u‖ = √(d : ℝ) := by rw [← hu_sq, Real.sqrt_sq (norm_nonneg _)]
    have hTu : ‖repeatedColumnOp 𝕜 hd u‖ = (d : ℝ) := by
      rw [repeatedColumnOp_apply, norm_smul, he, mul_one]; simp [u]
    have hle_op := (repeatedColumnOp 𝕜 hd).le_opNorm u
    rw [hTu, hu_norm] at hle_op
    have hmul : √(d : ℝ) * √(d : ℝ) ≤ ‖repeatedColumnOp 𝕜 hd‖ * √(d : ℝ) := by
      simpa [Real.mul_self_sqrt hd_pos.le] using hle_op
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr hd_pos)
  rw [le_antisymm hle hge, Real.sq_sqrt hd_pos.le]

/-- Any subset `σ : Finset (Fin d)` admitting a positive Riesz lower bound for
`EuclideanSpace.repeatedColumnOp 𝕜 hd` satisfies `(σ.card : ℝ) ≤ 1`. -/
theorem card_le_one_of_repeatedColumnOp (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d)
    {σ : Finset (Fin d)} {A : ℝ} (hA : 0 < A)
    (hriesz : ∀ a : Fin d → 𝕜,
      A * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
        ‖∑ j ∈ σ, a j • repeatedColumnOp 𝕜 hd (EuclideanSpace.single j 1)‖ ^ 2) :
    (σ.card : ℝ) ≤ 1 := by
  have hcard : σ.card ≤ 1 := by
    by_contra hlt; push Not at hlt
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp hlt
    let a : Fin d → 𝕜 := fun j ↦ if j = j₁ then 1 else if j = j₂ then -1 else 0
    have hsub : ({j₁, j₂} : Finset (Fin d)) ⊆ σ := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hj₁
      · exact (Finset.mem_singleton.mp hj').symm ▸ hj₂
    have ha_sum : ∑ j ∈ σ, a j = 0 := by
      rw [← Finset.sum_subset hsub (fun j _ hjn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjn; simp [a, hjn.1, hjn.2]),
        Finset.sum_pair hj12]
      simp [a, hj12.symm]
    have hnorm_sum : 2 ≤ ∑ j ∈ σ, ‖a j‖ ^ 2 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun j ↦ ‖a j‖ ^ 2)
        (fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_pair hj12] at hle
      simp only [a, hj12.symm, ite_true, ite_false, norm_one, one_pow, norm_neg] at hle; linarith
    have hcontra := hriesz a
    have hrhs : ∑ j ∈ σ, a j • repeatedColumnOp 𝕜 hd (EuclideanSpace.single j 1) = 0 := by
      simp_rw [repeatedColumnOp_single, ← Finset.sum_smul, ha_sum, zero_smul]
    rw [hrhs, norm_zero, zero_pow two_ne_zero] at hcontra; nlinarith
  exact_mod_cast hcard

/-- Sharpness witness for the Bourgain–Tzafriri subset-size scaling: for any `d ≥ 2`, the
repeated-column operator `T` has unit-norm column images, `‖T‖ ^ 2 = d`, and every subset `σ`
with positive Riesz lower bound satisfies `(σ.card : ℝ) ≤ 1 = (d : ℝ) / ‖T‖ ^ 2`. -/
theorem exists_repeatedColumnOp_sharpness_witness (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 2 ≤ d) :
    ∃ T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d),
      (∀ j : Fin d, ‖T (EuclideanSpace.single j 1)‖ = 1) ∧ ‖T‖ ^ 2 = (d : ℝ) ∧
      ∀ (σ : Finset (Fin d)) (A : ℝ), 0 < A →
        (∀ a : Fin d → 𝕜,
          A * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤ ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2) →
        (σ.card : ℝ) ≤ 1 ∧ (1 : ℝ) = (d : ℝ) / ‖T‖ ^ 2 := by
  have hd1 : 1 ≤ d := le_trans (by decide) hd
  refine ⟨repeatedColumnOp 𝕜 hd1, norm_repeatedColumnOp_single 𝕜 hd1,
    sq_norm_repeatedColumnOp 𝕜 hd1, fun σ A hA hriesz ↦ ?_⟩
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  refine ⟨card_le_one_of_repeatedColumnOp 𝕜 hd1 hA hriesz, ?_⟩
  rw [sq_norm_repeatedColumnOp 𝕜 hd1, div_self hd_ne]

private def finTwoWitnessOp {𝕜 : Type*} [RCLike 𝕜] (γ : 𝕜) :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  let proj₀ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := EuclideanSpace.proj 0
  let proj₁ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := EuclideanSpace.proj 1
  (proj₀ + ((3 / 5 : 𝕜) * γ) • proj₁).smulRight (EuclideanSpace.single 0 1) +
    ((4 / 5 : 𝕜) • proj₁).smulRight (EuclideanSpace.single 1 1)

private lemma finTwoWitnessOp_norm_sq {𝕜 : Type*} [RCLike 𝕜] (γ : 𝕜)
    (x : EuclideanSpace 𝕜 (Fin 2)) :
    ‖finTwoWitnessOp γ x‖ ^ 2 = ‖x 0 + (3 / 5 : 𝕜) * γ * x 1‖ ^ 2 + ‖(4 / 5 : 𝕜) * x 1‖ ^ 2 := by
  have he0 : finTwoWitnessOp γ x 0 = x 0 + (3 / 5 : 𝕜) * γ * x 1 := by
    simp [finTwoWitnessOp, smul_eq_mul, mul_assoc]
  have he1 : finTwoWitnessOp γ x 1 = (4 / 5 : 𝕜) * x 1 := by simp [finTwoWitnessOp, smul_eq_mul]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, he0, he1]

private lemma finTwoWitnessOp_quad_id {𝕜 : Type*} [RCLike 𝕜] {γ : 𝕜} (hγ : ‖γ‖ = 1) (z w : 𝕜) :
    (‖z + (3 / 5 : 𝕜) * γ * w‖ ^ 2 + ‖(4 / 5 : 𝕜) * w‖ ^ 2 =
      (8 / 5 : ℝ) * (‖z‖ ^ 2 + ‖w‖ ^ 2) - (3 / 5 : ℝ) * ‖z - γ * w‖ ^ 2) ∧
    (‖z + (3 / 5 : 𝕜) * γ * w‖ ^ 2 + ‖(4 / 5 : 𝕜) * w‖ ^ 2 =
      (2 / 5 : ℝ) * (‖z‖ ^ 2 + ‖w‖ ^ 2) + (3 / 5 : ℝ) * ‖z + γ * w‖ ^ 2) := by
  have hγw : ‖γ * w‖ = ‖w‖ := by rw [norm_mul, hγ, one_mul]
  have hc35 : (3 / 5 : 𝕜) = ((3 / 5 : ℝ) : 𝕜) := by push_cast; rfl
  have hc45 : (4 / 5 : 𝕜) = ((4 / 5 : ℝ) : 𝕜) := by push_cast; rfl
  have hadd1 : ‖z + (3 / 5 : 𝕜) * γ * w‖ ^ 2 =
      ‖z‖ ^ 2 + (6 / 5 : ℝ) * inner ℝ z (γ * w) + (9 / 25 : ℝ) * ‖w‖ ^ 2 := by
    have hsm : (3 / 5 : 𝕜) * γ * w = (3 / 5 : ℝ) • (γ * w) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, ← hc35, mul_assoc]
    rw [hsm, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), hγw,
      real_inner_smul_right]; ring
  have hadd2 : ‖(4 / 5 : 𝕜) * w‖ ^ 2 = (16 / 25 : ℝ) * ‖w‖ ^ 2 := by
    rw [hc45, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by norm_num), mul_pow]; ring
  have hsub : ‖z - γ * w‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z (γ * w) + ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, hγw]
  have hplus : ‖z + γ * w‖ ^ 2 = ‖z‖ ^ 2 + 2 * inner ℝ z (γ * w) + ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, hγw]
  exact ⟨by linarith, by linarith⟩

private lemma finTwoWitnessOp_prop {𝕜 : Type*} [RCLike 𝕜] {γ : 𝕜} (hγ : ‖γ‖ = 1) (hγ_ne : γ ≠ 0) :
    let T := finTwoWitnessOp γ
    (∀ j : Fin 2, ‖T (EuclideanSpace.single j 1)‖ = 1) ∧
      ⟪T (EuclideanSpace.single 0 1), T (EuclideanSpace.single 1 1)⟫_𝕜 ≠ 0 ∧
      ‖T‖ ^ 2 = (8 / 5 : ℝ) ∧
      (1 / 32 : ℝ) * (2 : ℝ) / ‖T‖ ^ 2 ≤ ((Finset.univ : Finset (Fin 2)).card : ℝ) ∧
      ∀ a : Fin 2 → 𝕜, (1 / 4 : ℝ) * ∑ j : Fin 2, ‖a j‖ ^ 2 ≤
        ‖∑ j : Fin 2, a j • T (EuclideanSpace.single j 1)‖ ^ 2 := by
  intro T
  have hc35 : ‖(3 / 5 : 𝕜)‖ = (3 / 5 : ℝ) := by
    have : (3 / 5 : 𝕜) = ((3 / 5 : ℝ) : 𝕜) := by push_cast; rfl
    rw [this, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
  have hc45 : ‖(4 / 5 : 𝕜)‖ = (4 / 5 : ℝ) := by
    have : (4 / 5 : 𝕜) = ((4 / 5 : ℝ) : 𝕜) := by push_cast; rfl
    rw [this, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
  have hunit : ∀ j : Fin 2, ‖T (EuclideanSpace.single j 1)‖ = 1 := fun j ↦ by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, finTwoWitnessOp_norm_sq]
    fin_cases j
    · simp
    · simp [hc35, hc45, hγ]; norm_num
  have hinner : ⟪T (EuclideanSpace.single 0 1), T (EuclideanSpace.single 1 1)⟫_𝕜 ≠ 0 := by
    have hval : ⟪T (EuclideanSpace.single 0 1), T (EuclideanSpace.single 1 1)⟫_𝕜 =
        (3 / 5 : 𝕜) * γ := by
      simp [T, finTwoWitnessOp, PiLp.inner_apply, PiLp.single_apply, smul_eq_mul]
    rw [hval]; exact mul_ne_zero (by norm_num) hγ_ne
  have hnorm_sq : ‖T‖ ^ 2 = (8 / 5 : ℝ) := by
    have hupper : ‖T‖ ≤ √(8 / 5 : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hsq : ‖T x‖ ^ 2 ≤ (8 / 5 : ℝ) * ‖x‖ ^ 2 := by
        rw [finTwoWitnessOp_norm_sq, (finTwoWitnessOp_quad_id hγ (x 0) (x 1)).1,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hpos : 0 ≤ (3 / 5 : ℝ) * ‖x 0 - γ * x 1‖ ^ 2 := by positivity
        linarith
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hlower : √(8 / 5 : ℝ) ≤ ‖T‖ := by
      let u : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![γ, 1]
      have hu_sq : ‖u‖ ^ 2 = 2 := by
        simp [u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hγ]; norm_num
      have hu_norm : ‖u‖ = √2 := by rw [← hu_sq, Real.sqrt_sq (norm_nonneg _)]
      have hTu : ‖T u‖ ^ 2 = (16 / 5 : ℝ) := by
        rw [finTwoWitnessOp_norm_sq, show u 0 = γ from rfl, show u 1 = 1 from rfl,
          (finTwoWitnessOp_quad_id hγ γ 1).1]
        simp [hγ]; norm_num
      have hTu_norm : ‖T u‖ = √(8 / 5 : ℝ) * √2 := by
        rw [← Real.sqrt_mul (by norm_num), show (8 / 5 : ℝ) * 2 = 16 / 5 by norm_num, ← hTu,
          Real.sqrt_sq (norm_nonneg _)]
      have hle := T.le_opNorm u
      rw [hTu_norm, hu_norm] at hle
      exact le_of_mul_le_mul_right hle (Real.sqrt_pos.mpr zero_lt_two)
    rw [le_antisymm hupper hlower, Real.sq_sqrt (by norm_num)]
  refine ⟨hunit, hinner, hnorm_sq, by rw [hnorm_sq]; simp; norm_num, fun a ↦ ?_⟩
  have hcomb : ∑ j : Fin 2, a j • T (EuclideanSpace.single j 1) = T (WithLp.toLp 2 a) := by
    have ha : WithLp.toLp 2 a =
        a 0 • EuclideanSpace.single (0 : Fin 2) 1 + a 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp
    rw [Fin.sum_univ_two, ha, map_add, map_smul, map_smul]
  rw [hcomb, finTwoWitnessOp_norm_sq, (finTwoWitnessOp_quad_id hγ (a 0) (a 1)).2,
    Fin.sum_univ_two]
  have hpos : 0 ≤ (3 / 5 : ℝ) * ‖a 0 + γ * a 1‖ ^ 2 := by positivity
  have hsum_nn : 0 ≤ ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := by positivity
  linarith

/-- Concrete non-orthonormal `2 × 2` real witness for the Bourgain–Tzafriri theorem: the operator
with columns `(1, 0)` and `(3 / 5, 4 / 5)` has unit-norm non-orthogonal columns,
`‖T‖ ^ 2 = 8 / 5`, and satisfies the Bourgain–Tzafriri lower bound on `σ = {0, 1}`. -/
theorem exists_nonorthonormal_fin_two_real_witness :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 2, ‖T (EuclideanSpace.single j 1)‖ = 1) ∧
      ⟪T (EuclideanSpace.single 0 1), T (EuclideanSpace.single 1 1)⟫_ℝ ≠ 0 ∧
      ‖T‖ ^ 2 = (8 / 5 : ℝ) ∧
      ∃ σ : Finset (Fin 2), (1 / 32 : ℝ) * (2 : ℝ) / ‖T‖ ^ 2 ≤ (σ.card : ℝ) ∧
        (∀ a : Fin 2 → ℝ, (1 / 4 : ℝ) * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
          ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2) ∧ σ.card = 2 := by
  obtain ⟨hu, hi, hn, hc, hr⟩ := finTwoWitnessOp_prop (𝕜 := ℝ) (γ := 1) norm_one one_ne_zero
  exact ⟨finTwoWitnessOp 1, hu, hi, hn, Finset.univ, hc, hr, by simp⟩

/-- Concrete non-orthonormal `2 × 2` complex witness for the Bourgain–Tzafriri theorem: the
operator with columns `(1, 0)` and `(3 / 5 * I, 4 / 5)` has unit-norm columns with genuinely
complex nonzero inner product, `‖T‖ ^ 2 = 8 / 5`, and satisfies the Bourgain–Tzafriri lower bound
on `σ = {0, 1}`. -/
theorem exists_nonorthonormal_fin_two_complex_witness :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (∀ j : Fin 2, ‖T (EuclideanSpace.single j 1)‖ = 1) ∧
      ⟪T (EuclideanSpace.single 0 1), T (EuclideanSpace.single 1 1)⟫_ℂ ≠ 0 ∧
      ‖T‖ ^ 2 = (8 / 5 : ℝ) ∧
      ∃ σ : Finset (Fin 2), (1 / 32 : ℝ) * (2 : ℝ) / ‖T‖ ^ 2 ≤ (σ.card : ℝ) ∧
        (∀ a : Fin 2 → ℂ, (1 / 4 : ℝ) * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
          ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2) ∧ σ.card = 2 := by
  obtain ⟨hu, hi, hn, hc, hr⟩ :=
    finTwoWitnessOp_prop (𝕜 := ℂ) (γ := Complex.I) Complex.norm_I Complex.I_ne_zero
  exact ⟨finTwoWitnessOp Complex.I, hu, hi, hn, Finset.univ, hc, hr, by simp⟩

end SharpnessWitnesses

end EuclideanSpace
