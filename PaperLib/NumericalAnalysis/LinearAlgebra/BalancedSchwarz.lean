module

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted, Deflated, and Balanced Two-Level Schwarz Preconditioners

Theory of weighted one-level additive Schwarz operators, algebraic partitions of unity, Nicolaides
coarse spaces, deflated and Mandel balanced two-level Schwarz preconditioners, preconditioned
damped Richardson energy contraction with optimal minimax damping, and symmetric congruence
pre-scaling with energy-norm isometry under standard Lean axioms:

1. **Weighted one-level Schwarz & partitions of unity**: `Matrix.weightedAdditiveSchwarzPrecondInv`
   (recovering `Matrix.additiveSchwarzPrecondInv` at `D_i = 1`),
   `Matrix.IsAlgebraicPartitionOfUnity`, `Matrix.nicolaidesCoarseRestriction`, constant
   reproduction, scalar-weight symmetry/PSD/SPD, and `Fin 2` Galerkin non-symmetry, positive, and
   negative witnesses.
2. **Deflated & balanced two-level Schwarz**: `Matrix.galerkinCoarseInv` (`F`, bridging to
   `Matrix.amgCoarseCorrection`), `Matrix.coarseDeflationProj` (`G`, bridging `Gᵀ` to
   `Matrix.amgErrorPropagation`), `Matrix.twoLevelAdditiveSchwarzInv`,
   `Matrix.twoLevelDeflatedSchwarzInv`, and `Matrix.balancedSchwarzPrecondInv` (`Gᵀ M₁ G + F`),
   oblique projector identities, `A`-orthogonal splitting, quadratic decoupling, positivity, coarse
   unit eigenvalue, `ker(R₀ A)` invariance, and fine-scaling Rayleigh-ratio invariance.
3. **Preconditioned damped Richardson & congruence pre-scaling**: `Matrix.precondRichardsonStep`,
   `Matrix.precondRichardsonFactor`, `Matrix.optimalRichardsonDamping`, `Matrix.energyNorm`
   contraction, unique minimax optimal damping, congruence `PosDef`/system/energy equivalence, and
   Jacobi diagonal normalization `Matrix.diagPreScale`.

## Main declarations

- `Matrix.weightedAdditiveSchwarzPrecondInv`, `Matrix.IsAlgebraicPartitionOfUnity`,
  `Matrix.nicolaidesCoarseRestriction`,
  `Matrix.IsAlgebraicPartitionOfUnity.nicolaidesCoarseRestriction_transpose_mulVec_one`,
  `Matrix.weightedAdditiveSchwarzPrecondInv_smul_one_weight`,
  `Matrix.isSymm_weightedAdditiveSchwarzPrecondInv_scalar`,
  `Matrix.posSemidef_weightedAdditiveSchwarzPrecondInv_scalar`,
  `Matrix.posDef_weightedAdditiveSchwarzPrecondInv_scalar`,
  `Matrix.exists_isAlgebraicPartitionOfUnity_not_isSymm_weightedAdditiveSchwarz_fin_two`,
  `Matrix.exists_isAlgebraicPartitionOfUnity_posDef_scalar_fin_two`,
  `Matrix.exists_not_isAlgebraicPartitionOfUnity_fin_two`.
- `Matrix.galerkinCoarseInv`, `Matrix.coarseDeflationProj`, `Matrix.twoLevelAdditiveSchwarzInv`,
  `Matrix.twoLevelDeflatedSchwarzInv`, `Matrix.balancedSchwarzPrecondInv`,
  `Matrix.galerkinCoarseInv_eq_amgCoarseCorrection`,
  `Matrix.coarseDeflationProj_transpose_eq_amgErrorPropagation`,
  `Matrix.isSymm_galerkinCoarseInv`, `Matrix.posSemidef_galerkinCoarseInv`,
  `Matrix.galerkinCoarseInv_mul_self`, `Matrix.coarseDeflationProj_mul_self`,
  `Matrix.coarseDeflationProj_transpose_mul_self`, `Matrix.restriction_mul_coarseDeflationProj`,
  `Matrix.coarseDeflationProj_transpose_mul_restriction_transpose`,
  `Matrix.coarseDeflationProj_mul_eq_mul_transpose`,
  `Matrix.coarseDeflationProj_mul_mul_restriction_transpose`,
  `Matrix.balancedSchwarz_orthogonal_splitting`,
  `Matrix.dotProduct_balancedSchwarzPrecondInv_mulVec`,
  `Matrix.isSymm_balancedSchwarzPrecondInv`, `Matrix.posSemidef_balancedSchwarzPrecondInv`,
  `Matrix.posDef_balancedSchwarzPrecondInv_of_ker`, `Matrix.posDef_balancedSchwarzPrecondInv`,
  `Matrix.balancedSchwarzPrecondInv_mul_mulVec_restriction_transpose`,
  `Matrix.balancedSchwarzPrecondInv_mul_mulVec_of_mem_ker`, `Matrix.precondRayleighQuotient`,
  `Matrix.balancedSchwarzPrecondInv_smul_rayleigh_bounds`,
  `Matrix.balancedSchwarzPrecondInv_smul_rayleigh_extremes_and_ratio`.
- `Matrix.precondRichardsonStep`, `Matrix.precondRichardsonFactor`,
  `Matrix.optimalRichardsonDamping`, `Matrix.dotProduct_precondRichardson_step_le`,
  `Matrix.energyNorm_pow_precondRichardson_le`,
  `Matrix.energyNorm_pow_precondRichardson_toEuclideanLin_le`,
  `Matrix.energyNorm_iterate_precondRichardsonStep_le`,
  `Matrix.precondRichardsonFactor_lt_one_iff`,
  `Matrix.precondRichardsonFactor_optimalRichardsonDamping`,
  `Matrix.precondRichardsonFactor_optimalRichardsonDamping_eq_cond`,
  `Matrix.optimalRichardsonDamping_le_precondRichardsonFactor`,
  `Matrix.precondRichardsonFactor_eq_optimal_iff`.
- `Matrix.posDef_transpose_mul_mul_iff`, `Matrix.congruence_mulVec_inv_eq_iff`,
  `Matrix.dotProduct_congruence_inv_sub`, `Matrix.energyNorm_congruence_inv_sub`,
  `Matrix.energyNorm_congruence_toEuclideanLin_sub`, `Matrix.diagPreScale`,
  `Matrix.isUnit_diagPreScale`, `Matrix.posDef_diagPreScale_congr`,
  `Matrix.diagPreScale_mul_apply_same`, `Matrix.diagPreScale_congr_apply_same`,
  `Matrix.exists_balancedSchwarz_richardson_witness_fin_two`.

## References

* Michael Griebel, Marc Alexander Schweitzer, Lukas Troska, *A Dimension-Oblivious Domain
  Decomposition Method Based on Space-Filling Curves*, arXiv:2110.11211 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Weighted One-Level Schwarz Operators and Algebraic Partitions of Unity -/

section Helpers
private lemma dotProduct_mulVec_left_real {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) :
    dotProduct (M *ᵥ u) y = dotProduct u (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← transpose_transpose M, vecMul_transpose,
    transpose_transpose, dotProduct_comm]

private lemma energyNorm_toLp_real_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : n → ℝ) :
    A.energyNorm (WithLp.toLp 2 v) = Real.sqrt (dotProduct v (A *ᵥ v)) := by
  rw [energyNorm_def]
  have hinner : ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ =
      dotProduct v (A *ᵥ v) := by
    change ⟪WithLp.toLp 2 v, WithLp.toLp 2 (A *ᵥ v)⟫_ℝ = dotProduct v (A *ᵥ v)
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  rw [hinner, RCLike.re_to_real]
end Helpers

section WeightedPrecondInv
variable {ι n K : Type*} [Fintype ι] [CommRing K]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
/-- The **weighted one-level additive Schwarz preconditioner inverse**
`M_{1, D} = ∑ i, (R i)ᵀ * D i * (Btilde i)⁻¹ * R i`. -/
noncomputable def weightedAdditiveSchwarzPrecondInv (R : ∀ i, Matrix (m i) n K)
    (D Btilde : ∀ i, Matrix (m i) (m i) K) : Matrix n n K :=
  ∑ i, (R i)ᵀ * D i * (Btilde i)⁻¹ * R i

/-- Definitional expansion of `Matrix.weightedAdditiveSchwarzPrecondInv`. -/
theorem weightedAdditiveSchwarzPrecondInv_def (R : ∀ i, Matrix (m i) n K)
    (D Btilde : ∀ i, Matrix (m i) (m i) K) :
    weightedAdditiveSchwarzPrecondInv R D Btilde =
      ∑ i, (R i)ᵀ * D i * (Btilde i)⁻¹ * R i := by rfl

@[simp, grind =] theorem weightedAdditiveSchwarzPrecondInv_zero_left
    (D Btilde : ∀ i, Matrix (m i) (m i) K) :
    weightedAdditiveSchwarzPrecondInv (fun i ↦ (0 : Matrix (m i) n K)) D Btilde = 0 := by
  simp [weightedAdditiveSchwarzPrecondInv_def]

@[simp, grind =] theorem weightedAdditiveSchwarzPrecondInv_zero_mid
    (R : ∀ i, Matrix (m i) n K) (Btilde : ∀ i, Matrix (m i) (m i) K) :
    weightedAdditiveSchwarzPrecondInv R (fun i ↦ (0 : Matrix (m i) (m i) K)) Btilde = 0 := by
  simp [weightedAdditiveSchwarzPrecondInv_def]

@[simp, grind =] theorem weightedAdditiveSchwarzPrecondInv_empty [IsEmpty ι]
    (R : ∀ i, Matrix (m i) n K) (D Btilde : ∀ i, Matrix (m i) (m i) K) :
    weightedAdditiveSchwarzPrecondInv R D Btilde = 0 := by
  simp [weightedAdditiveSchwarzPrecondInv_def]

/-- With unit local weights `D i = 1`, `Matrix.weightedAdditiveSchwarzPrecondInv` recovers
`Matrix.additiveSchwarzPrecondInv`. -/
@[simp, grind =] theorem weightedAdditiveSchwarzPrecondInv_one_weight
    (R : ∀ i, Matrix (m i) n K) (Btilde : ∀ i, Matrix (m i) (m i) K) :
    weightedAdditiveSchwarzPrecondInv R (fun i ↦ (1 : Matrix (m i) (m i) K)) Btilde =
      additiveSchwarzPrecondInv R Btilde := by
  simp [weightedAdditiveSchwarzPrecondInv_def, additiveSchwarzPrecondInv_def]

/-- Uniform scalar local weights `D i = c • 1` rescale `Matrix.additiveSchwarzPrecondInv` by `c`. -/
@[simp] theorem weightedAdditiveSchwarzPrecondInv_smul_one_weight
    (R : ∀ i, Matrix (m i) n K) (c : K) (Btilde : ∀ i, Matrix (m i) (m i) K) :
    weightedAdditiveSchwarzPrecondInv R (fun i ↦ c • (1 : Matrix (m i) (m i) K)) Btilde =
      c • additiveSchwarzPrecondInv R Btilde := by
  rw [weightedAdditiveSchwarzPrecondInv_def, additiveSchwarzPrecondInv_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]

/-- Per-subdomain scalar weights `D i = ω i • 1` expand `Matrix.weightedAdditiveSchwarzPrecondInv`
into `∑ i, ω i • ((R i)ᵀ * (Btilde i)⁻¹ * R i)`. -/
theorem weightedAdditiveSchwarzPrecondInv_smul_one_family (R : ∀ i, Matrix (m i) n K) (ω : ι → K)
    (Btilde : ∀ i, Matrix (m i) (m i) K) :
    weightedAdditiveSchwarzPrecondInv R (fun i ↦ ω i • (1 : Matrix (m i) (m i) K)) Btilde =
      ∑ i, ω i • ((R i)ᵀ * (Btilde i)⁻¹ * R i) := by
  rw [weightedAdditiveSchwarzPrecondInv_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]

/-- Symmetry of `Matrix.weightedAdditiveSchwarzPrecondInv` for scalar weights `D i = ω i • 1` and
symmetric local matrices `Btilde i`. -/
theorem isSymm_weightedAdditiveSchwarzPrecondInv_scalar {R : ∀ i, Matrix (m i) n K} (ω : ι → K)
    {Btilde : ∀ i, Matrix (m i) (m i) K} (hBtilde : ∀ i, (Btilde i).IsSymm) :
    (weightedAdditiveSchwarzPrecondInv R
      (fun i ↦ ω i • (1 : Matrix (m i) (m i) K)) Btilde).IsSymm := by
  rw [IsSymm, weightedAdditiveSchwarzPrecondInv_smul_one_family, transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      (hBtilde i).eq, Matrix.mul_assoc]
end WeightedPrecondInv

section PartitionOfUnity
variable {ι n K : Type*} [Fintype ι] [DecidableEq n] [Semiring K]
  {m : ι → Type*} [∀ i, Fintype (m i)]
/-- An **algebraic partition of unity** `(R_i, D_i)_{i ∈ ι}` satisfies
`∑ i, (R i)ᵀ * D i * R i = 1`. -/
def IsAlgebraicPartitionOfUnity (R : ∀ i, Matrix (m i) n K) (D : ∀ i, Matrix (m i) (m i) K) :
    Prop :=
  ∑ i, (R i)ᵀ * D i * R i = 1

/-- Definitional expansion of `Matrix.IsAlgebraicPartitionOfUnity`. -/
theorem isAlgebraicPartitionOfUnity_def (R : ∀ i, Matrix (m i) n K)
    (D : ∀ i, Matrix (m i) (m i) K) :
    IsAlgebraicPartitionOfUnity R D ↔ ∑ i, (R i)ᵀ * D i * R i = 1 := by rfl

theorem isAlgebraicPartitionOfUnity_iff {R : ∀ i, Matrix (m i) n K}
    {D : ∀ i, Matrix (m i) (m i) K} :
    IsAlgebraicPartitionOfUnity R D ↔ ∑ i, (R i)ᵀ * D i * R i = 1 := by rfl

/-- Vector decomposition `∑ i, ((R i)ᵀ * D i * R i) *ᵥ x = x` for an algebraic partition of
unity. -/
theorem IsAlgebraicPartitionOfUnity.sum_mulVec [Fintype n] {R : ∀ i, Matrix (m i) n K}
    {D : ∀ i, Matrix (m i) (m i) K} (h : IsAlgebraicPartitionOfUnity R D) (x : n → K) :
    ∑ i, ((R i)ᵀ * D i * R i) *ᵥ x = x := by rw [← Matrix.sum_mulVec, h, one_mulVec]
end PartitionOfUnity

section NicolaidesRestriction
variable {ι n K : Type*} [Fintype n] [Semiring K] {m : ι → Type*} [∀ i, Fintype (m i)]
/-- The **Nicolaides partition-of-unity coarse restriction matrix** `R_0^{Nic} : Matrix ι n K`,
whose `i`-th row is `(((R i)ᵀ * D i * R i) *ᵥ (fun _ ↦ 1))ᵀ`. -/
def nicolaidesCoarseRestriction (R : ∀ i, Matrix (m i) n K)
    (D : ∀ i, Matrix (m i) (m i) K) : Matrix ι n K :=
  Matrix.of fun i j ↦ (((R i)ᵀ * D i * R i) *ᵥ fun _ ↦ 1) j

/-- Definitional expansion of `Matrix.nicolaidesCoarseRestriction`. -/
theorem nicolaidesCoarseRestriction_def (R : ∀ i, Matrix (m i) n K)
    (D : ∀ i, Matrix (m i) (m i) K) :
    nicolaidesCoarseRestriction R D =
      Matrix.of fun i j ↦ (((R i)ᵀ * D i * R i) *ᵥ fun _ ↦ 1) j := by rfl

@[simp, grind =] theorem nicolaidesCoarseRestriction_apply (R : ∀ i, Matrix (m i) n K)
    (D : ∀ i, Matrix (m i) (m i) K) (i : ι) (j : n) :
    nicolaidesCoarseRestriction R D i j = (((R i)ᵀ * D i * R i) *ᵥ fun _ ↦ 1) j := by rfl

@[simp, grind =] theorem nicolaidesCoarseRestriction_zero_left (D : ∀ i, Matrix (m i) (m i) K) :
    nicolaidesCoarseRestriction (fun i ↦ (0 : Matrix (m i) n K)) D = 0 := by
  ext i j; simp [nicolaidesCoarseRestriction_apply]

@[simp, grind =] theorem nicolaidesCoarseRestriction_zero_right (R : ∀ i, Matrix (m i) n K) :
    nicolaidesCoarseRestriction R (fun i ↦ (0 : Matrix (m i) (m i) K)) = 0 := by
  ext i j; simp [nicolaidesCoarseRestriction_apply]

/-- **Nicolaides constant reproduction**: if `(R, D)` is an algebraic partition of unity, then
`(nicolaidesCoarseRestriction R D)ᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1`. -/
theorem IsAlgebraicPartitionOfUnity.nicolaidesCoarseRestriction_transpose_mulVec_one [Fintype ι]
    [DecidableEq n] {R : ∀ i, Matrix (m i) n K} {D : ∀ i, Matrix (m i) (m i) K}
    (h : IsAlgebraicPartitionOfUnity R D) :
    (nicolaidesCoarseRestriction R D)ᵀ *ᵥ (fun _ ↦ (1 : K)) = fun _ ↦ 1 := by
  ext j
  calc ((nicolaidesCoarseRestriction R D)ᵀ *ᵥ fun _ ↦ (1 : K)) j
      = ∑ i, (((R i)ᵀ * D i * R i) *ᵥ fun _ ↦ (1 : K)) j := by simp [mulVec, dotProduct]
    _ = (∑ i, ((R i)ᵀ * D i * R i) *ᵥ fun _ ↦ (1 : K)) j := (Finset.sum_apply j _ _).symm
    _ = 1 := by rw [h.sum_mulVec]
end NicolaidesRestriction

/-- Every constant vector `fun _ ↦ c` lies in the column space of
`(nicolaidesCoarseRestriction R D)ᵀ` when `(R, D)` is an algebraic partition of unity. -/
theorem IsAlgebraicPartitionOfUnity.nicolaidesCoarseRestriction_transpose_mulVec_const
    {ι n K : Type*} [Fintype ι] [Fintype n] [DecidableEq n] [CommSemiring K]
    {m : ι → Type*} [∀ i, Fintype (m i)]
    {R : ∀ i, Matrix (m i) n K} {D : ∀ i, Matrix (m i) (m i) K}
    (h : IsAlgebraicPartitionOfUnity R D) (c : K) :
    (nicolaidesCoarseRestriction R D)ᵀ *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  have hc : (fun _ : ι ↦ c) = c • fun _ ↦ (1 : K) := by ext; simp
  rw [hc, mulVec_smul, h.nicolaidesCoarseRestriction_transpose_mulVec_one]; ext; simp

section WeightedSchwarzRealPositivity
variable {ι n : Type*} [Fintype ι] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
/-- Positive semidefiniteness of `Matrix.weightedAdditiveSchwarzPrecondInv` for `0 ≤ ω i` and
positive definite local solvers `Btilde i`. -/
theorem posSemidef_weightedAdditiveSchwarzPrecondInv_scalar [Finite n]
    (R : ∀ i, Matrix (m i) n ℝ) {ω : ι → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} (hBtilde : ∀ i, (Btilde i).PosDef) :
    (weightedAdditiveSchwarzPrecondInv R
      (fun i ↦ ω i • (1 : Matrix (m i) (m i) ℝ)) Btilde).PosSemidef := by
  cases nonempty_fintype n
  rw [weightedAdditiveSchwarzPrecondInv_smul_one_family]
  refine Finset.sum_induction (fun i ↦ ω i • ((R i)ᵀ * (Btilde i)⁻¹ * R i)) PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero fun i _ ↦ ?_
  have hterm : ((R i)ᵀ * (Btilde i)⁻¹ * R i).PosSemidef := by
    rw [show (R i)ᵀ * (Btilde i)⁻¹ * R i = (R i)ᵀ * (Btilde i)⁻¹ * (R i)ᵀᴴ by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
    exact (hBtilde i).inv.posSemidef.mul_mul_conjTranspose_same (R i)ᵀ
  exact hterm.smul (hω i)

/-- Positive definiteness of `Matrix.weightedAdditiveSchwarzPrecondInv` for `0 < ω i`, positive
definite local solvers `Btilde i`, and restrictions with trivial joint kernel. -/
theorem posDef_weightedAdditiveSchwarzPrecondInv_scalar [Fintype n]
    {R : ∀ i, Matrix (m i) n ℝ} {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} (hBtilde : ∀ i, (Btilde i).PosDef)
    (hker : ∀ x : n → ℝ, (∀ i, R i *ᵥ x = 0) → x = 0) :
    (weightedAdditiveSchwarzPrecondInv R
      (fun i ↦ ω i • (1 : Matrix (m i) (m i) ℝ)) Btilde).PosDef := by
  have hsym : ∀ i, (Btilde i).IsSymm := fun i ↦ (hBtilde i).isHermitian.isSymm
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_weightedAdditiveSchwarzPrecondInv_scalar ω hsym))
    fun x hx ↦ ?_
  rw [star_trivial, weightedAdditiveSchwarzPrecondInv_smul_one_family, Matrix.sum_mulVec,
    dotProduct_sum]
  have hex : ∃ i, R i *ᵥ x ≠ 0 := by
    by_contra h_all; push Not at h_all; exact hx (hker x h_all)
  rcases hex with ⟨i₀, hi₀⟩
  have hterm_eq : ∀ i, dotProduct x ((ω i • ((R i)ᵀ * (Btilde i)⁻¹ * R i)) *ᵥ x) =
      ω i * dotProduct (R i *ᵥ x) ((Btilde i)⁻¹ *ᵥ (R i *ᵥ x)) := fun i ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      ← dotProduct_mulVec_left_real]
  simp_rw [hterm_eq]
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hω i).le ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa only [star_trivial] using (hBtilde i).inv.posSemidef.dotProduct_mulVec_nonneg (R i *ᵥ x)
  · exact mul_pos (hω i₀) (by simpa only [star_trivial] using
      (hBtilde i₀).inv.dotProduct_mulVec_pos hi₀)
end WeightedSchwarzRealPositivity

section WeightedSchwarzWitnesses
private def witnessSPD2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (2 : ℝ) else -1

private lemma posDef_witnessSPD2 : witnessSPD2.PosDef := by
  have hsym : witnessSPD2.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessSPD2]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun x hx ↦ ?_
  rw [star_trivial]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hx; ext i; fin_cases i <;> simp [h0]
  have hq : dotProduct x (witnessSPD2 *ᵥ x) = (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
    simp [witnessSPD2, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hq]; rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]

private lemma inv_witnessSPD2 :
    witnessSPD2⁻¹ = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessSPD2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **General diagonal partition-of-unity non-symmetry witness on `Fin 2`**: for
`A = [[2, -1], [-1, 2]] > 0`, coordinate restrictions `R₀ = I₂` and `R₁ = [1, 0]` covering `Fin 2`,
Galerkin `A_i = R_i * A * R_iᵀ > 0`, and positive diagonal weights `D₀ = diag(1/2, 1)`, `D₁ = 1/2`
forming an algebraic partition of unity, `weightedAdditiveSchwarzPrecondInv` is non-symmetric and
remains non-symmetric upon adding any symmetric coarse operator `F`. -/
theorem exists_isAlgebraicPartitionOfUnity_not_isSymm_weightedAdditiveSchwarz_fin_two :
    let m : Fin 2 → Type := fun i ↦ Fin (if i = 0 then 2 else 1)
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (R : ∀ i, Matrix (m i) (Fin 2) ℝ) (d : ∀ i, m i → ℝ),
      let D : ∀ i, Matrix (m i) (m i) ℝ := fun i ↦ diagonal (d i)
      let A_loc : ∀ i, Matrix (m i) (m i) ℝ := fun i ↦ R i * A * (R i)ᵀ
      A.PosDef ∧ (∀ x : Fin 2 → ℝ, (∀ i, R i *ᵥ x = 0) → x = 0) ∧
      (∀ i, (A_loc i).PosDef) ∧ (∀ i k, 0 < d i k) ∧ IsAlgebraicPartitionOfUnity R D ∧
      ¬ (weightedAdditiveSchwarzPrecondInv R D A_loc).IsSymm ∧
      ∀ F : Matrix (Fin 2) (Fin 2) ℝ, F.IsSymm →
        ¬ (F + weightedAdditiveSchwarzPrecondInv R D A_loc).IsSymm := by
  intro m
  let R : ∀ i : Fin 2, Matrix (m i) (Fin 2) ℝ
    | ⟨0, _⟩ => Matrix.of fun a b ↦ if a.val = b.val then (1 : ℝ) else 0
    | ⟨1, _⟩ => Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    | ⟨_ + 2, h⟩ => nomatch h
  let d : ∀ i : Fin 2, m i → ℝ
    | ⟨0, _⟩ => fun k ↦ if k = 0 then (1 / 2 : ℝ) else 1
    | ⟨1, _⟩ => fun _ ↦ (1 / 2 : ℝ)
    | ⟨_ + 2, h⟩ => nomatch h
  let D : ∀ i, Matrix (m i) (m i) ℝ := fun i ↦ diagonal (d i)
  let A_loc : ∀ i, Matrix (m i) (m i) ℝ := fun i ↦ R i * witnessSPD2 * (R i)ᵀ
  have hR_inj : ∀ i, Function.Injective (R i)ᵀ.mulVec := by
    intro i; fin_cases i
    · intro u v huv; ext k; fin_cases k
      · simpa [m, R, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 0
      · simpa [m, R, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 1
    · intro u v huv; ext k; fin_cases k
      simpa [m, R, mulVec, dotProduct] using congr_fun huv 0
  have hAloc_pd : ∀ i, (A_loc i).PosDef :=
    fun i ↦ posDef_galerkinLocalMatrix posDef_witnessSPD2 (hR_inj i)
  have hAloc0 : A_loc 0 = witnessSPD2 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [m, A_loc, R, witnessSPD2, Matrix.mul_apply, Fin.sum_univ_two]
  have hAloc1_inv : (A_loc 1)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ) := by
    have h1 : A_loc 1 = Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ) := by
      ext a b; fin_cases a; fin_cases b
      simp [A_loc, R, witnessSPD2, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1]; refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
  have hpou : IsAlgebraicPartitionOfUnity R D := by
    rw [isAlgebraicPartitionOfUnity_iff, Fin.sum_univ_two]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [m, R, D, d, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hM_entries : weightedAdditiveSchwarzPrecondInv R D A_loc 0 1 = 1 / 6 ∧
      weightedAdditiveSchwarzPrecondInv R D A_loc 1 0 = 1 / 3 := by
    rw [weightedAdditiveSchwarzPrecondInv_def, Fin.sum_univ_two, hAloc0, inv_witnessSPD2,
      hAloc1_inv]
    refine ⟨?_, ?_⟩
    · simp [m, R, D, d, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [m, R, D, d, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨witnessSPD2, R, d, posDef_witnessSPD2, fun x hx ↦ by
      have h0 := hx 0; ext j; fin_cases j
      · simpa [m, R, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h0 0
      · simpa [m, R, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h0 1,
    hAloc_pd, ?_, hpou, fun hs ↦ ?_, fun F hF hsum ↦ ?_⟩
  · intro i k; fin_cases i
    · fin_cases k <;> simp [d]
    · fin_cases k; simp [d]
  · have heq := congr_fun (congr_fun hs.eq 0) 1
    simp only [transpose_apply] at heq; linarith [hM_entries.1, hM_entries.2]
  · have heq := congr_fun (congr_fun hsum.eq 0) 1
    have hFeq : F 1 0 = F 0 1 := congr_fun (congr_fun hF.eq 0) 1
    simp only [transpose_apply, Matrix.add_apply] at heq
    linarith [hM_entries.1, hM_entries.2, hFeq]

/-- **Positive `Fin 2` partition-of-unity witness**: uniform scalar subdomain weights `ω i = 1 / 2`
with full restrictions on `Fin 2` form an algebraic partition of unity and yield a symmetric
positive definite weighted additive Schwarz preconditioner inverse. -/
theorem exists_isAlgebraicPartitionOfUnity_posDef_scalar_fin_two :
    ∃ (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (ω : Fin 2 → ℝ)
      (Btilde : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ ω i • 1
      IsAlgebraicPartitionOfUnity R D ∧
      (weightedAdditiveSchwarzPrecondInv R D Btilde).IsSymm ∧
      (weightedAdditiveSchwarzPrecondInv R D Btilde).PosDef := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1 / 2, fun _ ↦ witnessSPD2, ?_,
    isSymm_weightedAdditiveSchwarzPrecondInv_scalar _
      (fun _ ↦ posDef_witnessSPD2.isHermitian.isSymm),
    posDef_weightedAdditiveSchwarzPrecondInv_scalar (fun _ ↦ by norm_num)
      (fun _ ↦ posDef_witnessSPD2) (fun x hx ↦ by simpa using hx 0)⟩
  rw [isAlgebraicPartitionOfUnity_iff, Fin.sum_univ_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- **Negative `Fin 2` partition-of-unity witness**: unit weights on two full overlapping
restrictions sum to `2 • 1 ≠ 1`, violating `Matrix.IsAlgebraicPartitionOfUnity`. -/
theorem exists_not_isAlgebraicPartitionOfUnity_fin_two :
    ∃ (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsAlgebraicPartitionOfUnity R D := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun h ↦ ?_⟩
  rw [isAlgebraicPartitionOfUnity_iff, Fin.sum_univ_two] at h
  have h00 := congr_fun (congr_fun h 0) 0; simp at h00
end WeightedSchwarzWitnesses

/-! ### 2. Coarse Galerkin Operator, Deflation Projector, and Two-Level Schwarz Preconditioners -/

section TwoLevelSchwarzDefs
variable {m₀ n K : Type*} [Fintype m₀] [DecidableEq m₀] [Fintype n] [CommRing K]
/-- The **coarse Galerkin inverse operator** `F = R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹ * R₀`. -/
noncomputable def galerkinCoarseInv (R₀ : Matrix m₀ n K) (A : Matrix n n K) : Matrix n n K :=
  R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹ * R₀

/-- Definitional expansion of `Matrix.galerkinCoarseInv`. -/
theorem galerkinCoarseInv_def (R₀ : Matrix m₀ n K) (A : Matrix n n K) :
    galerkinCoarseInv R₀ A = R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹ * R₀ := by rfl

@[simp, grind =] theorem galerkinCoarseInv_zero_left (A : Matrix n n K) :
    galerkinCoarseInv (0 : Matrix m₀ n K) A = 0 := by simp [galerkinCoarseInv_def]

@[simp, grind =] theorem galerkinCoarseInv_empty [IsEmpty m₀] (R₀ : Matrix m₀ n K)
    (A : Matrix n n K) : galerkinCoarseInv R₀ A = 0 := by
  ext i j; simp [galerkinCoarseInv_def, Matrix.mul_apply]

/-- Bridge identifying `Matrix.galerkinCoarseInv R₀ A` with
`Matrix.amgCoarseCorrection R₀ A R₀ᵀ`. -/
theorem galerkinCoarseInv_eq_amgCoarseCorrection (R₀ : Matrix m₀ n K) (A : Matrix n n K) :
    galerkinCoarseInv R₀ A = amgCoarseCorrection R₀ A R₀ᵀ := by
  rw [galerkinCoarseInv_def, amgCoarseCorrection_def, amgCoarseMatrix_def]

/-- Symmetry of `Matrix.galerkinCoarseInv R₀ A` whenever `A` is symmetric. -/
theorem isSymm_galerkinCoarseInv (R₀ : Matrix m₀ n K) {A : Matrix n n K} (hA : A.IsSymm) :
    (galerkinCoarseInv R₀ A).IsSymm := by
  have hA0 : (R₀ * A * R₀ᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  rw [IsSymm, galerkinCoarseInv_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hA0.eq, ← Matrix.mul_assoc]

/-- The **additive two-level Schwarz preconditioner inverse** `M₂^{add} = F + M₁`. -/
noncomputable def twoLevelAdditiveSchwarzInv (R₀ : Matrix m₀ n K) (A M₁ : Matrix n n K) :
    Matrix n n K := galerkinCoarseInv R₀ A + M₁

/-- Definitional expansion of `Matrix.twoLevelAdditiveSchwarzInv`. -/
theorem twoLevelAdditiveSchwarzInv_def (R₀ : Matrix m₀ n K) (A M₁ : Matrix n n K) :
    twoLevelAdditiveSchwarzInv R₀ A M₁ = galerkinCoarseInv R₀ A + M₁ := by rfl

@[simp, grind =] theorem twoLevelAdditiveSchwarzInv_zero_fine (R₀ : Matrix m₀ n K)
    (A : Matrix n n K) : twoLevelAdditiveSchwarzInv R₀ A 0 = galerkinCoarseInv R₀ A := by
  simp [twoLevelAdditiveSchwarzInv_def]

@[simp, grind =] theorem twoLevelAdditiveSchwarzInv_zero_coarse (A M₁ : Matrix n n K) :
    twoLevelAdditiveSchwarzInv (0 : Matrix m₀ n K) A M₁ = M₁ := by
  simp [twoLevelAdditiveSchwarzInv_def]

section DecidableFine
variable [DecidableEq n]
/-- The **coarse deflation projector** `G = 1 - A * galerkinCoarseInv R₀ A`. -/
noncomputable def coarseDeflationProj (R₀ : Matrix m₀ n K) (A : Matrix n n K) : Matrix n n K :=
  1 - A * galerkinCoarseInv R₀ A

/-- Definitional expansion of `Matrix.coarseDeflationProj`. -/
theorem coarseDeflationProj_def (R₀ : Matrix m₀ n K) (A : Matrix n n K) :
    coarseDeflationProj R₀ A = 1 - A * galerkinCoarseInv R₀ A := by rfl

@[simp, grind =] theorem coarseDeflationProj_zero_left (A : Matrix n n K) :
    coarseDeflationProj (0 : Matrix m₀ n K) A = 1 := by simp [coarseDeflationProj_def]

@[simp, grind =] theorem coarseDeflationProj_zero_right (R₀ : Matrix m₀ n K) :
    coarseDeflationProj R₀ (0 : Matrix n n K) = 1 := by simp [coarseDeflationProj_def]

@[simp, grind =] theorem coarseDeflationProj_empty [IsEmpty m₀] (R₀ : Matrix m₀ n K)
    (A : Matrix n n K) : coarseDeflationProj R₀ A = 1 := by simp [coarseDeflationProj_def]

/-- For symmetric `A`, `(coarseDeflationProj R₀ A)ᵀ = amgErrorPropagation R₀ A R₀ᵀ`. -/
theorem coarseDeflationProj_transpose_eq_amgErrorPropagation (R₀ : Matrix m₀ n K)
    {A : Matrix n n K} (hA : A.IsSymm) :
    (coarseDeflationProj R₀ A)ᵀ = amgErrorPropagation R₀ A R₀ᵀ := by
  rw [coarseDeflationProj_def, transpose_sub, transpose_one, transpose_mul, hA.eq,
    (isSymm_galerkinCoarseInv R₀ hA).eq, galerkinCoarseInv_eq_amgCoarseCorrection,
    amgErrorPropagation_def]

/-- The **deflated two-level Schwarz preconditioner inverse** `M₂^{def} = Gᵀ * M₁ + F`. -/
noncomputable def twoLevelDeflatedSchwarzInv (R₀ : Matrix m₀ n K) (A M₁ : Matrix n n K) :
    Matrix n n K := (coarseDeflationProj R₀ A)ᵀ * M₁ + galerkinCoarseInv R₀ A

/-- Definitional expansion of `Matrix.twoLevelDeflatedSchwarzInv`. -/
theorem twoLevelDeflatedSchwarzInv_def (R₀ : Matrix m₀ n K) (A M₁ : Matrix n n K) :
    twoLevelDeflatedSchwarzInv R₀ A M₁ =
      (coarseDeflationProj R₀ A)ᵀ * M₁ + galerkinCoarseInv R₀ A := by rfl

@[simp, grind =] theorem twoLevelDeflatedSchwarzInv_zero_fine (R₀ : Matrix m₀ n K)
    (A : Matrix n n K) : twoLevelDeflatedSchwarzInv R₀ A 0 = galerkinCoarseInv R₀ A := by
  simp [twoLevelDeflatedSchwarzInv_def]

@[simp, grind =] theorem twoLevelDeflatedSchwarzInv_zero_coarse (A M₁ : Matrix n n K) :
    twoLevelDeflatedSchwarzInv (0 : Matrix m₀ n K) A M₁ = M₁ := by
  simp [twoLevelDeflatedSchwarzInv_def]

/-- Mandel's **balanced two-level Schwarz preconditioner inverse**
`M₂^{bal} = Gᵀ * M₁ * G + F`. -/
noncomputable def balancedSchwarzPrecondInv (R₀ : Matrix m₀ n K) (A M₁ : Matrix n n K) :
    Matrix n n K :=
  (coarseDeflationProj R₀ A)ᵀ * M₁ * coarseDeflationProj R₀ A + galerkinCoarseInv R₀ A

/-- Definitional expansion of `Matrix.balancedSchwarzPrecondInv`. -/
theorem balancedSchwarzPrecondInv_def (R₀ : Matrix m₀ n K) (A M₁ : Matrix n n K) :
    balancedSchwarzPrecondInv R₀ A M₁ =
      (coarseDeflationProj R₀ A)ᵀ * M₁ * coarseDeflationProj R₀ A + galerkinCoarseInv R₀ A := by
  rfl

@[simp, grind =] theorem balancedSchwarzPrecondInv_zero_fine (R₀ : Matrix m₀ n K)
    (A : Matrix n n K) : balancedSchwarzPrecondInv R₀ A 0 = galerkinCoarseInv R₀ A := by
  simp [balancedSchwarzPrecondInv_def]

@[simp, grind =] theorem balancedSchwarzPrecondInv_zero_coarse (A M₁ : Matrix n n K) :
    balancedSchwarzPrecondInv (0 : Matrix m₀ n K) A M₁ = M₁ := by
  simp [balancedSchwarzPrecondInv_def]

/-- Fine-level scalar rescaling `balancedSchwarzPrecondInv R₀ A (α • M₁) = α • (Gᵀ M₁ G) + F`. -/
theorem balancedSchwarzPrecondInv_smul_fine (R₀ : Matrix m₀ n K) (A M₁ : Matrix n n K) (α : K) :
    balancedSchwarzPrecondInv R₀ A (α • M₁) =
      α • ((coarseDeflationProj R₀ A)ᵀ * M₁ * coarseDeflationProj R₀ A) +
        galerkinCoarseInv R₀ A := by
  rw [balancedSchwarzPrecondInv_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Symmetry of `Matrix.balancedSchwarzPrecondInv` for symmetric `A` and `M₁`. -/
theorem isSymm_balancedSchwarzPrecondInv (R₀ : Matrix m₀ n K) {A M₁ : Matrix n n K}
    (hA : A.IsSymm) (hM₁ : M₁.IsSymm) : (balancedSchwarzPrecondInv R₀ A M₁).IsSymm := by
  rw [IsSymm, balancedSchwarzPrecondInv_def, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, hM₁.eq, (isSymm_galerkinCoarseInv R₀ hA).eq, Matrix.mul_assoc]
end DecidableFine
end TwoLevelSchwarzDefs

/-! ### 3. Algebraic Decomposition, Positivity, and Scaling Invariance of Balanced Schwarz -/

section CoarseGalerkinBasic
variable {m₀ n : Type*} [Fintype m₀] [DecidableEq m₀] [Fintype n]
/-- Positive semidefiniteness of `Matrix.galerkinCoarseInv R₀ A` when `A > 0` and `R₀ᵀ.mulVec` is
injective. -/
theorem posSemidef_galerkinCoarseInv {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) :
    (galerkinCoarseInv R₀ A).PosSemidef := by
  have hA0 : (R₀ * A * R₀ᵀ).PosDef := posDef_galerkinLocalMatrix hA hR₀
  rw [galerkinCoarseInv_def, show R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹ * R₀ = R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹ * R₀ᵀᴴ by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
  exact hA0.inv.posSemidef.mul_mul_conjTranspose_same R₀ᵀ

/-- Generalized inverse identity `F * A * F = F` for `Matrix.galerkinCoarseInv`. -/
theorem galerkinCoarseInv_mul_self {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) :
    galerkinCoarseInv R₀ A * A * galerkinCoarseInv R₀ A = galerkinCoarseInv R₀ A := by
  have hdet := (R₀ * A * R₀ᵀ).isUnit_iff_isUnit_det.mp (posDef_galerkinLocalMatrix hA hR₀).isUnit
  calc galerkinCoarseInv R₀ A * A * galerkinCoarseInv R₀ A
      = R₀ᵀ * (((R₀ * A * R₀ᵀ)⁻¹ * (R₀ * A * R₀ᵀ)) * (R₀ * A * R₀ᵀ)⁻¹) * R₀ := by
        simp only [galerkinCoarseInv_def, Matrix.mul_assoc]
    _ = galerkinCoarseInv R₀ A := by
        rw [nonsing_inv_mul _ hdet, Matrix.one_mul, galerkinCoarseInv_def]

/-- Generalized Rayleigh quotient `((A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x))) / (x ⬝ᵥ (A *ᵥ x))` of `M * A`. -/
noncomputable def precondRayleighQuotient (M A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) / dotProduct x (A *ᵥ x)

/-- Definitional expansion of `Matrix.precondRayleighQuotient`. -/
theorem precondRayleighQuotient_def (M A : Matrix n n ℝ) (x : n → ℝ) :
    precondRayleighQuotient M A x =
      dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) / dotProduct x (A *ᵥ x) := by rfl

@[simp, grind =] theorem precondRayleighQuotient_zero_left (A : Matrix n n ℝ) (x : n → ℝ) :
    precondRayleighQuotient 0 A x = 0 := by simp [precondRayleighQuotient_def]
end CoarseGalerkinBasic

section BalancedSchwarzSpectral
variable {m₀ n : Type*} [Fintype m₀] [DecidableEq m₀] [Fintype n] [DecidableEq n]
/-- Restriction annihilation `R₀ * G = 0` for `Matrix.coarseDeflationProj`. -/
theorem restriction_mul_coarseDeflationProj {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) :
    R₀ * coarseDeflationProj R₀ A = 0 := by
  have hdet := (R₀ * A * R₀ᵀ).isUnit_iff_isUnit_det.mp (posDef_galerkinLocalMatrix hA hR₀).isUnit
  rw [coarseDeflationProj_def, galerkinCoarseInv_def, Matrix.mul_sub, Matrix.mul_one]
  have hprod : R₀ * (A * (R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹ * R₀)) = R₀ := by
    calc R₀ * (A * (R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹ * R₀))
        = ((R₀ * A * R₀ᵀ) * (R₀ * A * R₀ᵀ)⁻¹) * R₀ := by simp only [Matrix.mul_assoc]
      _ = R₀ := by rw [mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [hprod, sub_self]

/-- Prolongation annihilation `Gᵀ * R₀ᵀ = 0` for `Matrix.coarseDeflationProj`. -/
theorem coarseDeflationProj_transpose_mul_restriction_transpose {R₀ : Matrix m₀ n ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) :
    (coarseDeflationProj R₀ A)ᵀ * R₀ᵀ = 0 := by
  rw [← transpose_mul, restriction_mul_coarseDeflationProj hA hR₀, transpose_zero]

/-- Oblique projector idempotence `G * G = G` for `Matrix.coarseDeflationProj`. -/
theorem coarseDeflationProj_mul_self {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) :
    coarseDeflationProj R₀ A * coarseDeflationProj R₀ A = coarseDeflationProj R₀ A := by
  rw [coarseDeflationProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    show A * galerkinCoarseInv R₀ A * (A * galerkinCoarseInv R₀ A) =
      A * (galerkinCoarseInv R₀ A * A * galerkinCoarseInv R₀ A) by simp only [Matrix.mul_assoc],
    galerkinCoarseInv_mul_self hA hR₀, sub_self, sub_zero]

/-- Transposed oblique projector idempotence `Gᵀ * Gᵀ = Gᵀ` for `Matrix.coarseDeflationProj`. -/
theorem coarseDeflationProj_transpose_mul_self {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) :
    (coarseDeflationProj R₀ A)ᵀ * (coarseDeflationProj R₀ A)ᵀ = (coarseDeflationProj R₀ A)ᵀ := by
  rw [← transpose_mul, coarseDeflationProj_mul_self hA hR₀]

/-- `A`-intertwining symmetry `G * A = A * Gᵀ` for `Matrix.coarseDeflationProj`. -/
theorem coarseDeflationProj_mul_eq_mul_transpose {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.IsSymm) : coarseDeflationProj R₀ A * A = A * (coarseDeflationProj R₀ A)ᵀ := by
  rw [coarseDeflationProj_def, transpose_sub, transpose_one, transpose_mul, hA.eq,
    (isSymm_galerkinCoarseInv R₀ hA).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]

/-- Coarse range annihilation `G * A * R₀ᵀ = 0` for `Matrix.coarseDeflationProj`. -/
theorem coarseDeflationProj_mul_mul_restriction_transpose {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) :
    coarseDeflationProj R₀ A * A * R₀ᵀ = 0 := by
  rw [coarseDeflationProj_mul_eq_mul_transpose hA.isHermitian.isSymm, Matrix.mul_assoc,
    coarseDeflationProj_transpose_mul_restriction_transpose hA hR₀, Matrix.mul_zero]

private lemma restriction_mul_mul_coarseDeflationProj_transpose {R₀ : Matrix m₀ n ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) :
    R₀ * A * (coarseDeflationProj R₀ A)ᵀ = 0 := by
  rw [Matrix.mul_assoc, ← coarseDeflationProj_mul_eq_mul_transpose hA.isHermitian.isSymm,
    ← Matrix.mul_assoc, restriction_mul_coarseDeflationProj hA hR₀, Matrix.zero_mul]

/-- **`A`-orthogonal coarse/fine splitting and energy Pythagorean identity**: setting
`x₀ = (F * A) *ᵥ x` and `x_⊥ = Gᵀ *ᵥ x` gives `x₀ ∈ range R₀ᵀ`, `(R₀ * A) *ᵥ x_⊥ = 0`,
`x_⊥ + x₀ = x`, `x_⊥ ⬝ᵥ (A *ᵥ x₀) = 0`, and `x ⬝ᵥ A x = x_⊥ ⬝ᵥ A x_⊥ + x₀ ⬝ᵥ A x₀`. -/
theorem balancedSchwarz_orthogonal_splitting {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) (x : n → ℝ) :
    let x₀ := (galerkinCoarseInv R₀ A * A) *ᵥ x
    let x_perp := (coarseDeflationProj R₀ A)ᵀ *ᵥ x
    x₀ ∈ Set.range R₀ᵀ.mulVec ∧ (R₀ * A) *ᵥ x_perp = 0 ∧ x_perp + x₀ = x ∧
      dotProduct x_perp (A *ᵥ x₀) = 0 ∧
      dotProduct x (A *ᵥ x) = dotProduct x_perp (A *ᵥ x_perp) + dotProduct x₀ (A *ᵥ x₀) := by
  intro x₀ x_perp; have hsym : A.IsSymm := hA.isHermitian.isSymm
  have hrange : x₀ ∈ Set.range R₀ᵀ.mulVec := ⟨(R₀ * A * R₀ᵀ)⁻¹ *ᵥ (R₀ *ᵥ (A *ᵥ x)),
    by simp only [x₀, galerkinCoarseInv_def, mulVec_mulVec, Matrix.mul_assoc]⟩
  have hker : (R₀ * A) *ᵥ x_perp = 0 := by
    rw [show (R₀ * A) *ᵥ x_perp = (R₀ * A * (coarseDeflationProj R₀ A)ᵀ) *ᵥ x by
      simp only [x_perp, mulVec_mulVec],
      restriction_mul_mul_coarseDeflationProj_transpose hA hR₀, zero_mulVec]
  have hsum : x_perp + x₀ = x := by
    have hid : (coarseDeflationProj R₀ A)ᵀ + galerkinCoarseInv R₀ A * A = 1 := by
      rw [coarseDeflationProj_def, transpose_sub, transpose_one, transpose_mul, hsym.eq,
        (isSymm_galerkinCoarseInv R₀ hsym).eq, sub_add_cancel]
    rw [show x_perp + x₀ = ((coarseDeflationProj R₀ A)ᵀ + galerkinCoarseInv R₀ A * A) *ᵥ x by
      rw [add_mulVec], hid, one_mulVec]
  have horth : dotProduct x_perp (A *ᵥ x₀) = 0 := by
    rcases hrange with ⟨u₀, hu₀⟩
    rw [← hu₀, ← hsym.dotProduct_mulVec_comm, dotProduct_mulVec_left_real, transpose_transpose,
      mulVec_mulVec, hker, dotProduct_zero]
  have horth_symm : dotProduct x₀ (A *ᵥ x_perp) = 0 := by
    rw [hsym.dotProduct_mulVec_comm, horth]
  refine ⟨hrange, hker, hsum, horth, ?_⟩
  conv_lhs => rw [← hsum]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, horth_symm, add_zero,
    zero_add]

/-- **Balanced Schwarz quadratic form decoupling**: `(A *ᵥ x) ⬝ᵥ (M₂^{bal} *ᵥ (A *ᵥ x))` equals
`(A *ᵥ x_⊥) ⬝ᵥ (M₁ *ᵥ (A *ᵥ x_⊥)) + x₀ ⬝ᵥ (A *ᵥ x₀)`. -/
theorem dotProduct_balancedSchwarzPrecondInv_mulVec {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) (M₁ : Matrix n n ℝ) (x : n → ℝ) :
    let x₀ := (galerkinCoarseInv R₀ A * A) *ᵥ x
    let x_perp := (coarseDeflationProj R₀ A)ᵀ *ᵥ x
    dotProduct (A *ᵥ x) (balancedSchwarzPrecondInv R₀ A M₁ *ᵥ (A *ᵥ x)) =
      dotProduct (A *ᵥ x_perp) (M₁ *ᵥ (A *ᵥ x_perp)) + dotProduct x₀ (A *ᵥ x₀) := by
  intro x₀ x_perp; have hsym : A.IsSymm := hA.isHermitian.isSymm
  have hGAx : coarseDeflationProj R₀ A *ᵥ (A *ᵥ x) = A *ᵥ x_perp := by
    rw [mulVec_mulVec, coarseDeflationProj_mul_eq_mul_transpose hsym, ← mulVec_mulVec]
  have hfine : dotProduct (A *ᵥ x)
      (((coarseDeflationProj R₀ A)ᵀ * M₁ * coarseDeflationProj R₀ A) *ᵥ (A *ᵥ x)) =
      dotProduct (A *ᵥ x_perp) (M₁ *ᵥ (A *ᵥ x_perp)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← dotProduct_mulVec_left_real, ← mulVec_mulVec, hGAx]
  have hcoarse : dotProduct (A *ᵥ x) (galerkinCoarseInv R₀ A *ᵥ (A *ᵥ x)) =
      dotProduct x₀ (A *ᵥ x₀) := by
    have hx0 : x₀ = galerkinCoarseInv R₀ A *ᵥ (A *ᵥ x) := by simp only [x₀, mulVec_mulVec]
    symm
    calc dotProduct x₀ (A *ᵥ x₀)
        = dotProduct (galerkinCoarseInv R₀ A *ᵥ (A *ᵥ x))
            (A *ᵥ (galerkinCoarseInv R₀ A *ᵥ (A *ᵥ x))) := by rw [hx0]
      _ = dotProduct (A *ᵥ x)
            ((galerkinCoarseInv R₀ A * A * galerkinCoarseInv R₀ A) *ᵥ (A *ᵥ x)) := by
          rw [dotProduct_mulVec_left_real (galerkinCoarseInv R₀ A) (A *ᵥ x),
            (isSymm_galerkinCoarseInv R₀ hsym).eq]
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (A *ᵥ x) (galerkinCoarseInv R₀ A *ᵥ (A *ᵥ x)) := by
          rw [galerkinCoarseInv_mul_self hA hR₀]
  rw [balancedSchwarzPrecondInv_def, add_mulVec, dotProduct_add, hfine, hcoarse]

/-- Positive semidefiniteness of `Matrix.balancedSchwarzPrecondInv` when `A > 0`, `R₀ᵀ.mulVec` is
injective, and `M₁ ≥ 0`. -/
theorem posSemidef_balancedSchwarzPrecondInv {R₀ : Matrix m₀ n ℝ} {A M₁ : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) (hM₁ : M₁.PosSemidef) :
    (balancedSchwarzPrecondInv R₀ A M₁).PosSemidef := by
  rw [balancedSchwarzPrecondInv_def]
  refine PosSemidef.add ?_ (posSemidef_galerkinCoarseInv hA hR₀)
  rw [show (coarseDeflationProj R₀ A)ᵀ * M₁ * coarseDeflationProj R₀ A =
    (coarseDeflationProj R₀ A)ᵀ * M₁ * (coarseDeflationProj R₀ A)ᵀᴴ by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
  exact hM₁.mul_mul_conjTranspose_same (coarseDeflationProj R₀ A)ᵀ

/-- Positive definiteness of `Matrix.balancedSchwarzPrecondInv` when `M₁ ≥ 0` is strictly positive
on `A(ker(R₀ A) \ {0})`. -/
theorem posDef_balancedSchwarzPrecondInv_of_ker {R₀ : Matrix m₀ n ℝ} {A M₁ : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) (hM₁ : M₁.PosSemidef)
    (hker : ∀ w : n → ℝ, w ≠ 0 → (R₀ * A) *ᵥ w = 0 →
      0 < dotProduct (A *ᵥ w) (M₁ *ᵥ (A *ᵥ w))) :
    (balancedSchwarzPrecondInv R₀ A M₁).PosDef := by
  have hsym := isSymm_balancedSchwarzPrecondInv R₀ hA.isHermitian.isSymm hM₁.isHermitian.isSymm
  have hdetA := A.isUnit_iff_isUnit_det.mp hA.isUnit
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun y hy ↦ ?_
  rw [star_trivial]; let x : n → ℝ := A⁻¹ *ᵥ y
  have hAx : A *ᵥ x = y := by rw [mulVec_mulVec, mul_nonsing_inv A hdetA, one_mulVec]
  have hx : x ≠ 0 := fun h0 ↦ hy (by rw [← hAx, h0, mulVec_zero])
  rw [← hAx, dotProduct_balancedSchwarzPrecondInv_mulVec hA hR₀ M₁ x]
  have ⟨_, hRA_perp, hsum, _, _⟩ := balancedSchwarz_orthogonal_splitting hA hR₀ x
  set x₀ := (galerkinCoarseInv R₀ A * A) *ᵥ x; set x_perp := (coarseDeflationProj R₀ A)ᵀ *ᵥ x
  by_cases hx0 : x₀ = 0
  · have hxp_ne : x_perp ≠ 0 := fun h0 ↦ hx (by rw [← hsum, h0, hx0, add_zero])
    have hpos := hker x_perp hxp_ne hRA_perp
    have h0_val : dotProduct x₀ (A *ᵥ x₀) = 0 := by simp [hx0]
    linarith
  · have hpos : 0 < dotProduct x₀ (A *ᵥ x₀) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx0
    have hnonneg : 0 ≤ dotProduct (A *ᵥ x_perp) (M₁ *ᵥ (A *ᵥ x_perp)) := by
      simpa only [star_trivial] using hM₁.dotProduct_mulVec_nonneg (A *ᵥ x_perp)
    linarith

/-- Positive definiteness of `Matrix.balancedSchwarzPrecondInv` when `A > 0`, `M₁ > 0`, and
`R₀ᵀ.mulVec` is injective. -/
theorem posDef_balancedSchwarzPrecondInv {R₀ : Matrix m₀ n ℝ} {A M₁ : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) (hM₁ : M₁.PosDef) :
    (balancedSchwarzPrecondInv R₀ A M₁).PosDef := by
  have hdetA := A.isUnit_iff_isUnit_det.mp hA.isUnit
  refine posDef_balancedSchwarzPrecondInv_of_ker hA hR₀ hM₁.posSemidef fun w hw _ ↦ ?_
  have hAw : A *ᵥ w ≠ 0 := fun h0 ↦
    hw (by simpa [mulVec_mulVec, nonsing_inv_mul A hdetA] using congr_arg (A⁻¹ *ᵥ ·) h0)
  simpa only [star_trivial] using hM₁.dotProduct_mulVec_pos hAw

/-- **Coarse unit eigenvalue**: `balancedSchwarzPrecondInv R₀ A M₁ * A` fixes `R₀ᵀ *ᵥ v₀`. -/
theorem balancedSchwarzPrecondInv_mul_mulVec_restriction_transpose {R₀ : Matrix m₀ n ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec)
    (M₁ : Matrix n n ℝ) (v₀ : m₀ → ℝ) :
    (balancedSchwarzPrecondInv R₀ A M₁ * A) *ᵥ (R₀ᵀ *ᵥ v₀) = R₀ᵀ *ᵥ v₀ := by
  have hdet := (R₀ * A * R₀ᵀ).isUnit_iff_isUnit_det.mp (posDef_galerkinLocalMatrix hA hR₀).isUnit
  have hFAR : galerkinCoarseInv R₀ A * A * R₀ᵀ = R₀ᵀ := by
    calc galerkinCoarseInv R₀ A * A * R₀ᵀ
        = R₀ᵀ * ((R₀ * A * R₀ᵀ)⁻¹ * (R₀ * A * R₀ᵀ)) := by
          simp only [galerkinCoarseInv_def, Matrix.mul_assoc]
      _ = R₀ᵀ := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hprod : balancedSchwarzPrecondInv R₀ A M₁ * A * R₀ᵀ = R₀ᵀ := by
    rw [balancedSchwarzPrecondInv_def, Matrix.add_mul, Matrix.add_mul,
      show (coarseDeflationProj R₀ A)ᵀ * M₁ * coarseDeflationProj R₀ A * A * R₀ᵀ =
        (coarseDeflationProj R₀ A)ᵀ * M₁ * (coarseDeflationProj R₀ A * A * R₀ᵀ) by
          simp only [Matrix.mul_assoc],
      coarseDeflationProj_mul_mul_restriction_transpose hA hR₀, Matrix.mul_zero, zero_add, hFAR]
  rw [mulVec_mulVec, hprod]

/-- **Fine complement invariance**: on `ker(R₀ A)`, `balancedSchwarzPrecondInv R₀ A M₁ * A` acts as
`Gᵀ * M₁ * A` and maps `ker(R₀ A)` into itself. -/
theorem balancedSchwarzPrecondInv_mul_mulVec_of_mem_ker {R₀ : Matrix m₀ n ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) (M₁ : Matrix n n ℝ)
    {w : n → ℝ} (hw : (R₀ * A) *ᵥ w = 0) :
    (balancedSchwarzPrecondInv R₀ A M₁ * A) *ᵥ w =
        ((coarseDeflationProj R₀ A)ᵀ * M₁ * A) *ᵥ w ∧
      (R₀ * A) *ᵥ ((balancedSchwarzPrecondInv R₀ A M₁ * A) *ᵥ w) = 0 := by
  have hFAw : (galerkinCoarseInv R₀ A * A) *ᵥ w = 0 := by
    rw [galerkinCoarseInv_def, show R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹ * R₀ * A =
      (R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹) * (R₀ * A) by simp only [Matrix.mul_assoc],
      ← mulVec_mulVec, hw, mulVec_zero]
  have hGAw : (coarseDeflationProj R₀ A * A) *ᵥ w = A *ᵥ w := by
    rw [coarseDeflationProj_def, Matrix.sub_mul, Matrix.one_mul, sub_mulVec,
      show (A * galerkinCoarseInv R₀ A * A) *ᵥ w = A *ᵥ ((galerkinCoarseInv R₀ A * A) *ᵥ w) by
        simp only [mulVec_mulVec, Matrix.mul_assoc],
      hFAw, mulVec_zero, sub_zero]
  have hact : (balancedSchwarzPrecondInv R₀ A M₁ * A) *ᵥ w =
      ((coarseDeflationProj R₀ A)ᵀ * M₁ * A) *ᵥ w := by
    rw [balancedSchwarzPrecondInv_def, Matrix.add_mul, add_mulVec, hFAw, add_zero,
      show ((coarseDeflationProj R₀ A)ᵀ * M₁ * coarseDeflationProj R₀ A * A) *ᵥ w =
        ((coarseDeflationProj R₀ A)ᵀ * M₁) *ᵥ ((coarseDeflationProj R₀ A * A) *ᵥ w) by
          simp only [mulVec_mulVec, Matrix.mul_assoc],
      hGAw, mulVec_mulVec]
  refine ⟨hact, ?_⟩
  rw [hact, show (R₀ * A) *ᵥ (((coarseDeflationProj R₀ A)ᵀ * M₁ * A) *ᵥ w) =
    ((R₀ * A * (coarseDeflationProj R₀ A)ᵀ) * M₁ * A) *ᵥ w by
      simp only [mulVec_mulVec, Matrix.mul_assoc],
    restriction_mul_mul_coarseDeflationProj_transpose hA hR₀, Matrix.zero_mul, Matrix.zero_mul,
    zero_mulVec]

/-- **Rescaled balanced Schwarz Rayleigh bounds**: if `M₁` satisfies two-sided Rayleigh bounds
`[μ_min, μ_max]` on `ker(R₀ A)` and `0 ≤ α`, then `balancedSchwarzPrecondInv R₀ A (α • M₁)`
satisfies global Rayleigh bounds `[min 1 (α * μ_min), max 1 (α * μ_max)]` on `n → ℝ`. -/
theorem balancedSchwarzPrecondInv_smul_rayleigh_bounds {R₀ : Matrix m₀ n ℝ} {A M₁ : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) {μ_min μ_max α : ℝ} (hα : 0 ≤ α)
    (hlo : ∀ w : n → ℝ, (R₀ * A) *ᵥ w = 0 →
      μ_min * dotProduct w (A *ᵥ w) ≤ dotProduct (A *ᵥ w) (M₁ *ᵥ (A *ᵥ w)))
    (hhi : ∀ w : n → ℝ, (R₀ * A) *ᵥ w = 0 →
      dotProduct (A *ᵥ w) (M₁ *ᵥ (A *ᵥ w)) ≤ μ_max * dotProduct w (A *ᵥ w)) (x : n → ℝ) :
    min 1 (α * μ_min) * dotProduct x (A *ᵥ x) ≤
        dotProduct (A *ᵥ x) (balancedSchwarzPrecondInv R₀ A (α • M₁) *ᵥ (A *ᵥ x)) ∧
      dotProduct (A *ᵥ x) (balancedSchwarzPrecondInv R₀ A (α • M₁) *ᵥ (A *ᵥ x)) ≤
        max 1 (α * μ_max) * dotProduct x (A *ᵥ x) := by
  have ⟨_, hRA_perp, _, _, hpyth⟩ := balancedSchwarz_orthogonal_splitting hA hR₀ x
  have hdec := dotProduct_balancedSchwarzPrecondInv_mulVec hA hR₀ (α • M₁) x
  set x₀ := (galerkinCoarseInv R₀ A * A) *ᵥ x; set x_perp := (coarseDeflationProj R₀ A)ᵀ *ᵥ x
  have hsmul : dotProduct (A *ᵥ x_perp) ((α • M₁) *ᵥ (A *ᵥ x_perp)) =
      α * dotProduct (A *ᵥ x_perp) (M₁ *ᵥ (A *ᵥ x_perp)) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hxp_nn : 0 ≤ dotProduct x_perp (A *ᵥ x_perp) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x_perp
  have hx0_nn : 0 ≤ dotProduct x₀ (A *ᵥ x₀) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x₀
  have hlo_p := mul_le_mul_of_nonneg_left (hlo x_perp hRA_perp) hα
  have hhi_p := mul_le_mul_of_nonneg_left (hhi x_perp hRA_perp) hα
  rw [hdec, hsmul, hpyth]
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 (α * μ_min)) hxp_nn
    have h2 := mul_le_mul_of_nonneg_right (min_le_left 1 (α * μ_min)) hx0_nn; linarith
  · have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 (α * μ_max)) hxp_nn
    have h2 := mul_le_mul_of_nonneg_right (le_max_left 1 (α * μ_max)) hx0_nn; linarith

private lemma isLeast_and_isGreatest_balancedSchwarz_rayleigh {R₀ : Matrix m₀ n ℝ}
    {A M₁ : Matrix n n ℝ} (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec)
    {μ_min μ_max α : ℝ} (hα : 0 ≤ α) (hmin1 : α * μ_min ≤ 1) (hmax1 : 1 ≤ α * μ_max)
    (hlo : ∀ w : n → ℝ, (R₀ * A) *ᵥ w = 0 →
      μ_min * dotProduct w (A *ᵥ w) ≤ dotProduct (A *ᵥ w) (M₁ *ᵥ (A *ᵥ w)))
    (hhi : ∀ w : n → ℝ, (R₀ * A) *ᵥ w = 0 →
      dotProduct (A *ᵥ w) (M₁ *ᵥ (A *ᵥ w)) ≤ μ_max * dotProduct w (A *ᵥ w))
    {w_min w_max : n → ℝ} (hw_min : w_min ≠ 0) (hker_min : (R₀ * A) *ᵥ w_min = 0)
    (hatt_min : dotProduct (A *ᵥ w_min) (M₁ *ᵥ (A *ᵥ w_min)) =
      μ_min * dotProduct w_min (A *ᵥ w_min))
    (hw_max : w_max ≠ 0) (hker_max : (R₀ * A) *ᵥ w_max = 0)
    (hatt_max : dotProduct (A *ᵥ w_max) (M₁ *ᵥ (A *ᵥ w_max)) =
      μ_max * dotProduct w_max (A *ᵥ w_max)) :
    let S := precondRayleighQuotient (balancedSchwarzPrecondInv R₀ A (α • M₁)) A '' {x | x ≠ 0}
    IsLeast S (α * μ_min) ∧ IsGreatest S (α * μ_max) ∧
      sInf S = α * μ_min ∧ sSup S = α * μ_max := by
  intro S
  have eval_ker : ∀ w : n → ℝ, (R₀ * A) *ᵥ w = 0 →
      precondRayleighQuotient (balancedSchwarzPrecondInv R₀ A (α • M₁)) A w =
        α * (dotProduct (A *ᵥ w) (M₁ *ᵥ (A *ᵥ w)) / dotProduct w (A *ᵥ w)) := fun w hkw ↦ by
    have hx0 : (galerkinCoarseInv R₀ A * A) *ᵥ w = 0 := by
      rw [galerkinCoarseInv_def, show R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹ * R₀ * A =
        (R₀ᵀ * (R₀ * A * R₀ᵀ)⁻¹) * (R₀ * A) by simp only [Matrix.mul_assoc],
        ← mulVec_mulVec, hkw, mulVec_zero]
    have hxp : (coarseDeflationProj R₀ A)ᵀ *ᵥ w = w := by
      have ⟨_, _, hsum, _, _⟩ := balancedSchwarz_orthogonal_splitting hA hR₀ w
      simpa [hx0] using hsum
    rw [precondRayleighQuotient_def,
      dotProduct_balancedSchwarzPrecondInv_mulVec hA hR₀ (α • M₁) w, hx0, hxp, mulVec_zero,
      dotProduct_zero, add_zero, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
  have hwmin_pos : 0 < dotProduct w_min (A *ᵥ w_min) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hw_min
  have hwmax_pos : 0 < dotProduct w_max (A *ᵥ w_max) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hw_max
  have hmem_min : α * μ_min ∈ S := ⟨w_min, hw_min, by
    rw [eval_ker w_min hker_min, hatt_min, mul_div_cancel_right₀ _ hwmin_pos.ne']⟩
  have hmem_max : α * μ_max ∈ S := ⟨w_max, hw_max, by
    rw [eval_ker w_max hker_max, hatt_max, mul_div_cancel_right₀ _ hwmax_pos.ne']⟩
  have hleast : IsLeast S (α * μ_min) := ⟨hmem_min, by
    rintro _ ⟨x, hx, rfl⟩
    have hx_pos : 0 < dotProduct x (A *ᵥ x) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
    have hb := (balancedSchwarzPrecondInv_smul_rayleigh_bounds hA hR₀ hα hlo hhi x).1
    rw [min_eq_right hmin1] at hb; exact (le_div_iff₀ hx_pos).mpr hb⟩
  have hgreatest : IsGreatest S (α * μ_max) := ⟨hmem_max, by
    rintro _ ⟨x, hx, rfl⟩
    have hx_pos : 0 < dotProduct x (A *ᵥ x) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
    have hb := (balancedSchwarzPrecondInv_smul_rayleigh_bounds hA hR₀ hα hlo hhi x).2
    rw [max_eq_right hmax1] at hb; exact (div_le_iff₀ hx_pos).mpr hb⟩
  exact ⟨hleast, hgreatest,
    le_antisymm (csInf_le ⟨α * μ_min, hleast.2⟩ hleast.1) (le_csInf ⟨_, hleast.1⟩ hleast.2),
    le_antisymm (csSup_le ⟨_, hgreatest.1⟩ hgreatest.2)
      (le_csSup ⟨α * μ_max, hgreatest.2⟩ hgreatest.1)⟩

/-- **Fine-scaling invariance of balanced Schwarz extreme Rayleigh quotients**: when
`[Nonempty m₀]`, `μ_min` and `μ_max` are attained on `ker(R₀ A) \ {0}`, and
`max μ_min (α * μ_min) ≤ 1 ≤ min μ_max (α * μ_max)` with `0 < μ_min` and `0 < α`, the coarse mode
attains quotient `1`, the extreme generalized Rayleigh quotients of
`balancedSchwarzPrecondInv R₀ A (α • M₁)` are `α * μ_min` and `α * μ_max`, and their ratio equals
`μ_max / μ_min` and coincides with that of `balancedSchwarzPrecondInv R₀ A M₁` (`α = 1`). -/
theorem balancedSchwarzPrecondInv_smul_rayleigh_extremes_and_ratio [Nonempty m₀]
    {R₀ : Matrix m₀ n ℝ} {A M₁ : Matrix n n ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec)
    {μ_min μ_max α : ℝ} (hμ_pos : 0 < μ_min) (hα : 0 < α)
    (hmin1 : max μ_min (α * μ_min) ≤ 1) (hmax1 : 1 ≤ min μ_max (α * μ_max))
    (hlo : ∀ w : n → ℝ, (R₀ * A) *ᵥ w = 0 →
      μ_min * dotProduct w (A *ᵥ w) ≤ dotProduct (A *ᵥ w) (M₁ *ᵥ (A *ᵥ w)))
    (hhi : ∀ w : n → ℝ, (R₀ * A) *ᵥ w = 0 →
      dotProduct (A *ᵥ w) (M₁ *ᵥ (A *ᵥ w)) ≤ μ_max * dotProduct w (A *ᵥ w))
    {w_min w_max : n → ℝ} (hw_min : w_min ≠ 0) (hker_min : (R₀ * A) *ᵥ w_min = 0)
    (hatt_min : dotProduct (A *ᵥ w_min) (M₁ *ᵥ (A *ᵥ w_min)) =
      μ_min * dotProduct w_min (A *ᵥ w_min))
    (hw_max : w_max ≠ 0) (hker_max : (R₀ * A) *ᵥ w_max = 0)
    (hatt_max : dotProduct (A *ᵥ w_max) (M₁ *ᵥ (A *ᵥ w_max)) =
      μ_max * dotProduct w_max (A *ᵥ w_max)) :
    let S_α := precondRayleighQuotient (balancedSchwarzPrecondInv R₀ A (α • M₁)) A '' {x | x ≠ 0}
    let S_1 := precondRayleighQuotient (balancedSchwarzPrecondInv R₀ A M₁) A '' {x | x ≠ 0}
    1 ∈ S_α ∧ IsLeast S_α (α * μ_min) ∧ IsGreatest S_α (α * μ_max) ∧
      sInf S_α = α * μ_min ∧ sSup S_α = α * μ_max ∧
      sSup S_α / sInf S_α = μ_max / μ_min ∧ sSup S_α / sInf S_α = sSup S_1 / sInf S_1 := by
  intro S_α S_1; obtain ⟨i₀⟩ := ‹Nonempty m₀›
  let v₀ : m₀ → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by simpa [v₀] using congr_fun h0 i₀
  have hRv₀ : R₀ᵀ *ᵥ v₀ ≠ 0 := fun h0 ↦ hv₀ (hR₀ (by simpa using h0))
  have h1_mem : 1 ∈ S_α := by
    refine ⟨R₀ᵀ *ᵥ v₀, hRv₀, ?_⟩
    have hpos : 0 < dotProduct (R₀ᵀ *ᵥ v₀) (A *ᵥ (R₀ᵀ *ᵥ v₀)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hRv₀
    have heig := balancedSchwarzPrecondInv_mul_mulVec_restriction_transpose hA hR₀ (α • M₁) v₀
    rw [precondRayleighQuotient_def,
      show balancedSchwarzPrecondInv R₀ A (α • M₁) *ᵥ (A *ᵥ (R₀ᵀ *ᵥ v₀)) =
        (balancedSchwarzPrecondInv R₀ A (α • M₁) * A) *ᵥ (R₀ᵀ *ᵥ v₀) by rw [mulVec_mulVec],
      heig, dotProduct_comm, div_self hpos.ne']
  have ⟨hl_α, hg_α, hinf_α, hsup_α⟩ := isLeast_and_isGreatest_balancedSchwarz_rayleigh
    hA hR₀ hα.le ((le_max_right _ _).trans hmin1) (hmax1.trans (min_le_right _ _))
    hlo hhi hw_min hker_min hatt_min hw_max hker_max hatt_max
  have ⟨_, _, hinf_1, hsup_1⟩ := isLeast_and_isGreatest_balancedSchwarz_rayleigh
    (α := 1) hA hR₀ zero_le_one
    (by simpa only [one_mul] using (le_max_left _ _).trans hmin1)
    (by simpa only [one_mul] using hmax1.trans (min_le_left _ _))
    hlo hhi hw_min hker_min hatt_min hw_max hker_max hatt_max
  have hS1_eq : precondRayleighQuotient (balancedSchwarzPrecondInv R₀ A ((1 : ℝ) • M₁)) A ''
      {x | x ≠ 0} = S_1 := by simp [S_1]
  simp only [hS1_eq, one_mul] at hinf_1 hsup_1
  have hratio : (α * μ_max) / (α * μ_min) = μ_max / μ_min := by field_simp [hα.ne', hμ_pos.ne']
  exact ⟨h1_mem, hl_α, hg_α, hinf_α, hsup_α, by rw [hsup_α, hinf_α, hratio],
    by rw [hsup_α, hinf_α, hsup_1, hinf_1, hratio]⟩
end BalancedSchwarzSpectral

/-! ### 4. Preconditioned Damped Richardson Energy Contraction and Optimal Damping -/

section PrecondRichardsonStep
variable {n K : Type*} [Fintype n] [CommRing K]
/-- One step `x ↦ x + ξ • (M *ᵥ (b - A *ᵥ x))` of the **preconditioned damped Richardson
iteration** for `A *ᵥ x = b` with preconditioner `M` and damping parameter `ξ`. -/
def precondRichardsonStep (M A : Matrix n n K) (b : n → K) (ξ : K) (x : n → K) : n → K :=
  x + ξ • (M *ᵥ (b - A *ᵥ x))

/-- Definitional expansion of `Matrix.precondRichardsonStep`. -/
theorem precondRichardsonStep_def (M A : Matrix n n K) (b : n → K) (ξ : K) (x : n → K) :
    precondRichardsonStep M A b ξ x = x + ξ • (M *ᵥ (b - A *ᵥ x)) := by rfl

@[simp, grind =] theorem precondRichardsonStep_zero_damping (M A : Matrix n n K) (b x : n → K) :
    precondRichardsonStep M A b 0 x = x := by simp [precondRichardsonStep_def]

@[simp, grind =] theorem precondRichardsonStep_zero_precond (A : Matrix n n K) (b : n → K)
    (ξ : K) (x : n → K) : precondRichardsonStep 0 A b ξ x = x := by simp [precondRichardsonStep_def]

@[simp, grind =] theorem precondRichardsonStep_zero_vec (M A : Matrix n n K) (b : n → K) (ξ : K) :
    precondRichardsonStep M A b ξ 0 = ξ • (M *ᵥ b) := by simp [precondRichardsonStep_def]

/-- Single-step error recurrence `x_star - precondRichardsonStep M A b ξ x =
(1 - ξ • (M * A)) *ᵥ (x_star - x)` when `A *ᵥ x_star = b`. -/
theorem sub_precondRichardsonStep_of_mulVec_eq [DecidableEq n] (M : Matrix n n K)
    {A : Matrix n n K} {x_star b : n → K} (hx : A *ᵥ x_star = b) (ξ : K) (x : n → K) :
    x_star - precondRichardsonStep M A b ξ x = (1 - ξ • (M * A)) *ᵥ (x_star - x) := by
  rw [precondRichardsonStep_def, ← hx, ← mulVec_sub, sub_mulVec, one_mulVec, smul_mulVec,
    mulVec_mulVec]; abel

/-- `k`-step error recurrence `x_star - (precondRichardsonStep M A b ξ)^[k] x₀ =
((1 - ξ • (M * A)) ^ k) *ᵥ (x_star - x₀)` when `A *ᵥ x_star = b`. -/
theorem sub_iterate_precondRichardsonStep_of_mulVec_eq [DecidableEq n] (M : Matrix n n K)
    {A : Matrix n n K} {x_star b : n → K} (hx : A *ᵥ x_star = b) (ξ : K) (x₀ : n → K) (k : ℕ) :
    x_star - (precondRichardsonStep M A b ξ)^[k] x₀ =
      ((1 - ξ • (M * A)) ^ k) *ᵥ (x_star - x₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', sub_precondRichardsonStep_of_mulVec_eq M hx ξ, ih,
      mulVec_mulVec, ← pow_succ']
end PrecondRichardsonStep

section PrecondRichardsonOptimal
/-- Worst-case spectral contraction factor `ρ(ξ) = max |1 - ξ * lam_min| |1 - ξ * lam_max|` for
preconditioned damped Richardson on `[lam_min, lam_max]`. -/
def precondRichardsonFactor (ξ lam_min lam_max : ℝ) : ℝ :=
  max |1 - ξ * lam_min| |1 - ξ * lam_max|

/-- Definitional expansion of `Matrix.precondRichardsonFactor`. -/
theorem precondRichardsonFactor_def (ξ lam_min lam_max : ℝ) :
    precondRichardsonFactor ξ lam_min lam_max = max |1 - ξ * lam_min| |1 - ξ * lam_max| := by rfl

@[simp, grind =] theorem precondRichardsonFactor_zero_left (lam_min lam_max : ℝ) :
    precondRichardsonFactor 0 lam_min lam_max = 1 := by simp [precondRichardsonFactor_def]

@[simp, grind =] theorem precondRichardsonFactor_same (ξ lam : ℝ) :
    precondRichardsonFactor ξ lam lam = |1 - ξ * lam| := by simp [precondRichardsonFactor_def]

/-- `Matrix.precondRichardsonFactor` is always nonnegative. -/
theorem precondRichardsonFactor_nonneg (ξ lam_min lam_max : ℝ) :
    0 ≤ precondRichardsonFactor ξ lam_min lam_max := le_trans (abs_nonneg _) (le_max_left _ _)

/-- **Optimal minimax damping parameter** `ξ* = 2 / (lam_min + lam_max)`. -/
noncomputable def optimalRichardsonDamping (lam_min lam_max : ℝ) : ℝ := 2 / (lam_min + lam_max)

/-- Definitional expansion of `Matrix.optimalRichardsonDamping`. -/
theorem optimalRichardsonDamping_def (lam_min lam_max : ℝ) :
    optimalRichardsonDamping lam_min lam_max = 2 / (lam_min + lam_max) := by rfl

/-- Symmetry `optimalRichardsonDamping lam_min lam_max =
optimalRichardsonDamping lam_max lam_min`. -/
theorem optimalRichardsonDamping_comm (lam_min lam_max : ℝ) :
    optimalRichardsonDamping lam_min lam_max = optimalRichardsonDamping lam_max lam_min := by
  rw [optimalRichardsonDamping_def, optimalRichardsonDamping_def, add_comm]

/-- For `0 < lam`, `optimalRichardsonDamping lam lam = lam⁻¹`. -/
theorem optimalRichardsonDamping_same {lam : ℝ} (hlam : 0 < lam) :
    optimalRichardsonDamping lam lam = lam⁻¹ := by
  rw [optimalRichardsonDamping_def]; field_simp [hlam.ne']; ring

private lemma abs_one_sub_mul_le_precondRichardsonFactor {ξ lam_min lam_max t : ℝ}
    (ht_lo : lam_min ≤ t) (ht_hi : t ≤ lam_max) :
    |1 - ξ * t| ≤ precondRichardsonFactor ξ lam_min lam_max := by
  rw [precondRichardsonFactor_def]
  rcases le_or_gt 0 ξ with hξ | hξ
  · have h1 : 1 - ξ * lam_max ≤ 1 - ξ * t := by nlinarith
    have h2 : 1 - ξ * t ≤ 1 - ξ * lam_min := by nlinarith
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (1 - ξ * lam_max),
        le_max_right |1 - ξ * lam_min| |1 - ξ * lam_max|],
      by linarith [le_abs_self (1 - ξ * lam_min), le_max_left |1 - ξ * lam_min| |1 - ξ * lam_max|]⟩
  · have h1 : 1 - ξ * lam_min ≤ 1 - ξ * t := by nlinarith
    have h2 : 1 - ξ * t ≤ 1 - ξ * lam_max := by nlinarith
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (1 - ξ * lam_min),
        le_max_left |1 - ξ * lam_min| |1 - ξ * lam_max|],
      by linarith [le_abs_self (1 - ξ * lam_max), le_max_right |1 - ξ * lam_min| |1 - ξ * lam_max|]⟩

section MatrixContraction
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma dotProduct_one_sub_smul_symm_le {S : Matrix n n ℝ} (hS : S.IsSymm)
    {lam_min lam_max : ℝ}
    (hlo : ∀ z : n → ℝ, lam_min * dotProduct z z ≤ dotProduct z (S *ᵥ z))
    (hhi : ∀ z : n → ℝ, dotProduct z (S *ᵥ z) ≤ lam_max * dotProduct z z)
    (ξ : ℝ) (z : n → ℝ) :
    dotProduct ((1 - ξ • S) *ᵥ z) ((1 - ξ • S) *ᵥ z) ≤
      precondRichardsonFactor ξ lam_min lam_max ^ 2 * dotProduct z z := by
  let hH : S.IsHermitian := isHermitian_iff_isSymm.mpr hS
  let b := hH.eigenvectorBasis
  let z_lp : EuclideanSpace ℝ n := WithLp.toLp 2 z
  let y_lp : EuclideanSpace ℝ n := WithLp.toLp 2 ((1 - ξ • S) *ᵥ z)
  have heig_bounds : ∀ i : n, lam_min ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ lam_max := fun i ↦ by
    let v : n → ℝ := (b i).ofLp
    have hv_norm : dotProduct v v = 1 := by
      have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
      calc dotProduct v v = ∑ j, v j ^ 2 := by simp [dotProduct, sq]
        _ = ‖b i‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq (b i)).symm
        _ = 1 := by rw [h1, one_pow]
    have hv_eig : S *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have hl := hlo v; have hu := hhi v
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, mul_one] at hl hu
    exact ⟨hl, hu⟩
  have hrepr : ∀ i : n, b.repr y_lp i = (1 - ξ * hH.eigenvalues i) * b.repr z_lp i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have h1S_tr : (1 - ξ • S)ᵀ = 1 - ξ • S := (isSymm_one.sub (hS.smul ξ)).eq
    simp only [y_lp, z_lp, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_mulVec_left_real (1 - ξ • S) z (b i).ofLp, h1S_tr, sub_mulVec, one_mulVec,
      smul_mulVec, hH.mulVec_eigenvectorBasis i, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]; ring
  have hz_eq : dotProduct z z = ∑ i, (b.repr z_lp i) ^ 2 := by
    calc dotProduct z z = ∑ i, z i ^ 2 := by simp [dotProduct, sq]
      _ = ‖z_lp‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq z_lp).symm
      _ = ‖b.repr z_lp‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i, (b.repr z_lp i) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr z_lp)
  have hy_eq : dotProduct ((1 - ξ • S) *ᵥ z) ((1 - ξ • S) *ᵥ z) =
      ∑ i, (1 - ξ * hH.eigenvalues i) ^ 2 * (b.repr z_lp i) ^ 2 := by
    calc dotProduct ((1 - ξ • S) *ᵥ z) ((1 - ξ • S) *ᵥ z)
        = ∑ i, ((1 - ξ • S) *ᵥ z) i ^ 2 := by simp [dotProduct, sq]
      _ = ‖y_lp‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq y_lp).symm
      _ = ‖b.repr y_lp‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i, (b.repr y_lp i) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr y_lp)
      _ = ∑ i, (1 - ξ * hH.eigenvalues i) ^ 2 * (b.repr z_lp i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i, mul_pow]
  rw [hy_eq, hz_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have habs := abs_one_sub_mul_le_precondRichardsonFactor (heig_bounds i).1 (heig_bounds i).2
    (ξ := ξ)
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg (precondRichardsonFactor_nonneg ξ lam_min lam_max)])

/-- **Single-step preconditioned damped Richardson `A`-energy quadratic contraction**:
`((1 - ξ • (M * A)) *ᵥ e) ⬝ᵥ (A *ᵥ ((1 - ξ • (M * A)) *ᵥ e)) ≤ ρ(ξ)² * (e ⬝ᵥ (A *ᵥ e))`. -/
theorem dotProduct_precondRichardson_step_le {A M : Matrix n n ℝ} (hA : A.PosDef) (hM : M.IsSymm)
    {lam_min lam_max : ℝ}
    (hlo : ∀ x : n → ℝ, lam_min * dotProduct x (A *ᵥ x) ≤ dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)))
    (hhi : ∀ x : n → ℝ, dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) ≤ lam_max * dotProduct x (A *ᵥ x))
    (ξ : ℝ) (e : n → ℝ) :
    dotProduct ((1 - ξ • (M * A)) *ᵥ e) (A *ᵥ ((1 - ξ • (M * A)) *ᵥ e)) ≤
      precondRichardsonFactor ξ lam_min lam_max ^ 2 * dotProduct e (A *ᵥ e) := by
  let B := CFC.sqrt A
  have hB_sq : B * B = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hB_tr : Bᵀ = B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hB_det := (isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  let S := B * M * B
  have hS_symm : S.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hB_tr, hM.eq, ← Matrix.mul_assoc]
  have hquad_B : ∀ u : n → ℝ, dotProduct (B *ᵥ u) (B *ᵥ u) = dotProduct u (A *ᵥ u) := fun u ↦ by
    rw [dotProduct_mulVec_left_real, hB_tr, mulVec_mulVec, hB_sq]
  have hp : ∀ z : n → ℝ, dotProduct (A *ᵥ (B⁻¹ *ᵥ z)) (M *ᵥ (A *ᵥ (B⁻¹ *ᵥ z))) =
      dotProduct z (S *ᵥ z) ∧ dotProduct (B⁻¹ *ᵥ z) (A *ᵥ (B⁻¹ *ᵥ z)) = dotProduct z z := fun z ↦ by
    have hBz : B *ᵥ (B⁻¹ *ᵥ z) = z := by rw [mulVec_mulVec, mul_nonsing_inv B hB_det, one_mulVec]
    have hAz : A *ᵥ (B⁻¹ *ᵥ z) = B *ᵥ z := by rw [← hB_sq, ← mulVec_mulVec, hBz]
    refine ⟨?_, by rw [← hquad_B, hBz]⟩
    rw [hAz, dotProduct_mulVec_left_real, hB_tr, mulVec_mulVec, mulVec_mulVec]
  have hinter : B * (1 - ξ • (M * A)) = (1 - ξ • S) * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 1; simp only [S, ← hB_sq, Matrix.mul_assoc]
  rw [← hquad_B ((1 - ξ • (M * A)) *ᵥ e), ← hquad_B e, mulVec_mulVec, hinter, ← mulVec_mulVec]
  exact dotProduct_one_sub_smul_symm_le hS_symm
    (fun z ↦ by have ⟨h1, h2⟩ := hp z; rw [← h1, ← h2]; exact hlo _)
    (fun z ↦ by have ⟨h1, h2⟩ := hp z; rw [← h1, ← h2]; exact hhi _) ξ (B *ᵥ e)

/-- **`k`-step preconditioned damped Richardson `Matrix.energyNorm` contraction** (on `n → ℝ`). -/
theorem energyNorm_pow_precondRichardson_le {A M : Matrix n n ℝ} (hA : A.PosDef) (hM : M.IsSymm)
    {lam_min lam_max : ℝ}
    (hlo : ∀ x : n → ℝ, lam_min * dotProduct x (A *ᵥ x) ≤ dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)))
    (hhi : ∀ x : n → ℝ, dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) ≤ lam_max * dotProduct x (A *ᵥ x))
    (ξ : ℝ) (k : ℕ) (e : n → ℝ) :
    A.energyNorm (WithLp.toLp 2 (((1 - ξ • (M * A)) ^ k) *ᵥ e)) ≤
      precondRichardsonFactor ξ lam_min lam_max ^ k * A.energyNorm (WithLp.toLp 2 e) := by
  have h1 : ∀ u : n → ℝ, A.energyNorm (WithLp.toLp 2 ((1 - ξ • (M * A)) *ᵥ u)) ≤
      precondRichardsonFactor ξ lam_min lam_max * A.energyNorm (WithLp.toLp 2 u) := fun u ↦ by
    rw [energyNorm_toLp_real_eq, energyNorm_toLp_real_eq,
      ← Real.sqrt_sq (precondRichardsonFactor_nonneg ξ lam_min lam_max),
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (dotProduct_precondRichardson_step_le hA hM hlo hhi ξ u)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
    exact (h1 _).trans (mul_le_mul_of_nonneg_left ih
      (precondRichardsonFactor_nonneg ξ lam_min lam_max))

/-- **`k`-step preconditioned damped Richardson `Matrix.energyNorm` contraction** (on
`EuclideanSpace ℝ n`): `‖(1 - ξ • (M * A))^k e‖_A ≤ ρ(ξ)^k ‖e‖_A`. -/
theorem energyNorm_pow_precondRichardson_toEuclideanLin_le {A M : Matrix n n ℝ} (hA : A.PosDef)
    (hM : M.IsSymm) {lam_min lam_max : ℝ}
    (hlo : ∀ x : n → ℝ, lam_min * dotProduct x (A *ᵥ x) ≤ dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)))
    (hhi : ∀ x : n → ℝ, dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) ≤ lam_max * dotProduct x (A *ᵥ x))
    (ξ : ℝ) (k : ℕ) (e : EuclideanSpace ℝ n) :
    A.energyNorm (((1 - ξ • (M * A)) ^ k).toEuclideanLin e) ≤
      precondRichardsonFactor ξ lam_min lam_max ^ k * A.energyNorm e :=
  energyNorm_pow_precondRichardson_le hA hM hlo hhi ξ k e.ofLp

/-- **Iterate `Matrix.energyNorm` contraction for `Matrix.precondRichardsonStep`**. -/
theorem energyNorm_iterate_precondRichardsonStep_le {A M : Matrix n n ℝ} (hA : A.PosDef)
    (hM : M.IsSymm) {lam_min lam_max : ℝ}
    (hlo : ∀ x : n → ℝ, lam_min * dotProduct x (A *ᵥ x) ≤ dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)))
    (hhi : ∀ x : n → ℝ, dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) ≤ lam_max * dotProduct x (A *ᵥ x))
    (b x₀ : n → ℝ) (ξ : ℝ) (k : ℕ) :
    A.energyNorm (WithLp.toLp 2 (A⁻¹ *ᵥ b - (precondRichardsonStep M A b ξ)^[k] x₀)) ≤
      precondRichardsonFactor ξ lam_min lam_max ^ k *
        A.energyNorm (WithLp.toLp 2 (A⁻¹ *ᵥ b - x₀)) := by
  have hdetA := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hsol : A *ᵥ (A⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, mul_nonsing_inv A hdetA, one_mulVec]
  rw [sub_iterate_precondRichardsonStep_of_mulVec_eq M hsol ξ x₀ k]
  exact energyNorm_pow_precondRichardson_le hA hM hlo hhi ξ k (A⁻¹ *ᵥ b - x₀)
end MatrixContraction

/-- **Strict contraction characterization**: for `0 < lam_min ≤ lam_max`,
`precondRichardsonFactor ξ lam_min lam_max < 1 ↔ 0 < ξ ∧ ξ < 2 / lam_max`. -/
theorem precondRichardsonFactor_lt_one_iff {ξ lam_min lam_max : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) :
    precondRichardsonFactor ξ lam_min lam_max < 1 ↔ 0 < ξ ∧ ξ < 2 / lam_max := by
  have hmax : 0 < lam_max := lt_of_lt_of_le hmin hle
  rw [precondRichardsonFactor_def, max_lt_iff, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
    exact ⟨by nlinarith, (lt_div_iff₀ hmax).mpr (by linarith)⟩
  · rintro ⟨hξ_pos, hξ_lt⟩
    have hmul_lt : ξ * lam_max < 2 := (lt_div_iff₀ hmax).mp hξ_lt
    have hmul_min_le : ξ * lam_min ≤ ξ * lam_max := mul_le_mul_of_nonneg_left hle hξ_pos.le
    have hmul_min_pos : 0 < ξ * lam_min := mul_pos hξ_pos hmin
    have hmul_max_pos : 0 < ξ * lam_max := mul_pos hξ_pos hmax
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Optimal minimax contraction factor**: `ρ(ξ*) = (lam_max - lam_min) / (lam_max + lam_min)`. -/
theorem precondRichardsonFactor_optimalRichardsonDamping {lam_min lam_max : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) :
    precondRichardsonFactor (optimalRichardsonDamping lam_min lam_max) lam_min lam_max =
      (lam_max - lam_min) / (lam_max + lam_min) := by
  have hsum : 0 < lam_min + lam_max := by linarith
  have hdiff : 0 ≤ (lam_max - lam_min) / (lam_max + lam_min) :=
    div_nonneg (sub_nonneg.mpr hle) (by linarith)
  have h1 : 1 - optimalRichardsonDamping lam_min lam_max * lam_min =
      (lam_max - lam_min) / (lam_max + lam_min) := by
    rw [optimalRichardsonDamping_def]
    field_simp [hsum.ne', (show lam_max + lam_min ≠ 0 by linarith)]; ring
  have h2 : 1 - optimalRichardsonDamping lam_min lam_max * lam_max =
      -((lam_max - lam_min) / (lam_max + lam_min)) := by
    rw [optimalRichardsonDamping_def]
    field_simp [hsum.ne', (show lam_max + lam_min ≠ 0 by linarith)]; ring
  rw [precondRichardsonFactor_def, h1, h2, abs_neg, abs_of_nonneg hdiff, max_self]

/-- Condition-ratio form `ρ(ξ*) = 1 - 2 / (1 + lam_max / lam_min)` for `0 < lam_min ≤ lam_max`. -/
theorem precondRichardsonFactor_optimalRichardsonDamping_eq_cond {lam_min lam_max : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) :
    precondRichardsonFactor (optimalRichardsonDamping lam_min lam_max) lam_min lam_max =
      1 - 2 / (1 + lam_max / lam_min) := by
  have h1 : 1 + lam_max / lam_min = (lam_min + lam_max) / lam_min := by
    field_simp [hmin.ne']
  rw [precondRichardsonFactor_optimalRichardsonDamping hmin hle, h1]
  field_simp [hmin.ne', (show lam_max + lam_min ≠ 0 by linarith),
    (show lam_min + lam_max ≠ 0 by linarith)]; ring

/-- **Minimax optimality of `Matrix.optimalRichardsonDamping`**: `ρ(ξ*) ≤ ρ(ξ)`. -/
theorem optimalRichardsonDamping_le_precondRichardsonFactor {lam_min lam_max : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) (ξ : ℝ) :
    precondRichardsonFactor (optimalRichardsonDamping lam_min lam_max) lam_min lam_max ≤
      precondRichardsonFactor ξ lam_min lam_max := by
  have hmax : 0 < lam_max := lt_of_lt_of_le hmin hle
  have hsum : 0 < lam_max + lam_min := by linarith
  rw [precondRichardsonFactor_optimalRichardsonDamping hmin hle, div_le_iff₀ hsum]
  have hb1 : 1 - ξ * lam_min ≤ precondRichardsonFactor ξ lam_min lam_max :=
    (le_abs_self _).trans (le_max_left _ _)
  have hb2 : ξ * lam_max - 1 ≤ precondRichardsonFactor ξ lam_min lam_max :=
    (neg_le_abs (1 - ξ * lam_max)).trans_eq' (by ring) |>.trans (le_max_right _ _)
  nlinarith

/-- **Uniqueness of optimal Richardson damping**: `ρ(ξ) = ρ(ξ*) ↔ ξ = ξ*`. -/
theorem precondRichardsonFactor_eq_optimal_iff {ξ lam_min lam_max : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) :
    precondRichardsonFactor ξ lam_min lam_max =
        precondRichardsonFactor (optimalRichardsonDamping lam_min lam_max) lam_min lam_max ↔
      ξ = optimalRichardsonDamping lam_min lam_max := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congr_arg (fun t ↦ precondRichardsonFactor t lam_min lam_max) h⟩
  have hmax : 0 < lam_max := lt_of_lt_of_le hmin hle
  have hsum : 0 < lam_min + lam_max := by linarith
  let ξ_opt := optimalRichardsonDamping lam_min lam_max
  have hopt_val : precondRichardsonFactor ξ_opt lam_min lam_max =
      (lam_max - lam_min) / (lam_max + lam_min) :=
    precondRichardsonFactor_optimalRichardsonDamping hmin hle
  have h1 : 1 - ξ_opt * lam_min = (lam_max - lam_min) / (lam_max + lam_min) := by
    change 1 - optimalRichardsonDamping lam_min lam_max * lam_min = _
    rw [optimalRichardsonDamping_def]
    field_simp [hsum.ne', (show lam_max + lam_min ≠ 0 by linarith)]; ring
  have h2 : ξ_opt * lam_max - 1 = (lam_max - lam_min) / (lam_max + lam_min) := by
    change optimalRichardsonDamping lam_min lam_max * lam_max - 1 = _
    rw [optimalRichardsonDamping_def]
    field_simp [hsum.ne', (show lam_max + lam_min ≠ 0 by linarith)]; ring
  rcases lt_trichotomy ξ ξ_opt with hlt | rfl | hgt
  · have hb1 : 1 - ξ * lam_min ≤ precondRichardsonFactor ξ lam_min lam_max :=
      (le_abs_self _).trans (le_max_left _ _)
    nlinarith
  · rfl
  · have hb2 : ξ * lam_max - 1 ≤ precondRichardsonFactor ξ lam_min lam_max :=
      (neg_le_abs (1 - ξ * lam_max)).trans_eq' (by ring) |>.trans (le_max_right _ _)
    nlinarith
end PrecondRichardsonOptimal

/-! ### 5. Symmetric Congruence Pre-Scaling and Energy-Norm Isometry -/

section DiagPreScaleBasic
variable {n : Type*} [DecidableEq n]
/-- **Jacobi diagonal pre-scaling matrix** `diag(A_{i, i}^{-1/2})_{i ∈ n}`. -/
noncomputable def diagPreScale (A : Matrix n n ℝ) : Matrix n n ℝ :=
  diagonal fun i ↦ (Real.sqrt (A i i))⁻¹

/-- Definitional expansion of `Matrix.diagPreScale`. -/
theorem diagPreScale_def (A : Matrix n n ℝ) :
    diagPreScale A = diagonal fun i ↦ (Real.sqrt (A i i))⁻¹ := by rfl

@[simp, grind =] theorem diagPreScale_apply_same (A : Matrix n n ℝ) (i : n) :
    diagPreScale A i i = (Real.sqrt (A i i))⁻¹ := by simp [diagPreScale_def]

/-- Off-diagonal entries of `Matrix.diagPreScale A` vanish. -/
theorem diagPreScale_apply_of_ne (A : Matrix n n ℝ) {i j : n} (hij : i ≠ j) :
    diagPreScale A i j = 0 := by simp [diagPreScale_def, hij]

@[simp, grind =] theorem diagPreScale_zero : diagPreScale (0 : Matrix n n ℝ) = 0 := by
  ext i j; by_cases hij : i = j <;> simp [diagPreScale_def, hij]

@[simp, grind =] theorem diagPreScale_one : diagPreScale (1 : Matrix n n ℝ) = 1 := by
  ext i j; by_cases hij : i = j; · subst hij; simp
  · simp [diagPreScale_def, hij]

@[simp, grind =] theorem diagPreScale_transpose (A : Matrix n n ℝ) :
    (diagPreScale A)ᵀ = diagPreScale A := by rw [diagPreScale_def, diagonal_transpose]
end DiagPreScaleBasic

section CongruenceAndDiagPreScale
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma mulVec_congruence_inv {T : Matrix n n ℝ} (hT : IsUnit T) (A : Matrix n n ℝ)
    (v : n → ℝ) : (Tᵀ * A * T) *ᵥ (T⁻¹ *ᵥ v) = Tᵀ *ᵥ (A *ᵥ v) := by
  have hdet := T.isUnit_iff_isUnit_det.mp hT
  rw [mulVec_mulVec, Matrix.mul_assoc (Tᵀ * A) T T⁻¹, mul_nonsing_inv T hdet, Matrix.mul_one,
    ← mulVec_mulVec]

/-- **Congruence positive-definiteness equivalence**: for invertible `T`, `(Tᵀ * A * T).PosDef`
holds if and only if `A.PosDef`. -/
theorem posDef_transpose_mul_mul_iff {A T : Matrix n n ℝ} (hT : IsUnit T) :
    (Tᵀ * A * T).PosDef ↔ A.PosDef := by
  have hdet := T.isUnit_iff_isUnit_det.mp hT
  have fwd : ∀ {X S : Matrix n n ℝ}, IsUnit S → X.PosDef → (Sᵀ * X * S).PosDef :=
    fun {X S} hS hX ↦ by
      have hdetS := S.isUnit_iff_isUnit_det.mp hS
      have hinj : Function.Injective S.mulVec := fun u v huv ↦ by
        simpa only [mulVec_mulVec, nonsing_inv_mul S hdetS, one_mulVec] using
          congr_arg (S⁻¹ *ᵥ ·) huv
      simpa only [conjTranspose_eq_transpose_of_trivial] using hX.conjTranspose_mul_mul_same hinj
  refine ⟨fun hTAT ↦ ?_, fwd hT⟩
  have hback := fwd (isUnit_nonsing_inv_iff.mpr hT) hTAT
  have heq : (T⁻¹)ᵀ * (Tᵀ * A * T) * T⁻¹ = A := by
    calc (T⁻¹)ᵀ * (Tᵀ * A * T) * T⁻¹
        = (T * T⁻¹)ᵀ * A * (T * T⁻¹) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = A := by rw [mul_nonsing_inv T hdet, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at hback

/-- **Congruence linear-system equivalence**: `(Tᵀ * A * T) *ᵥ (T⁻¹ *ᵥ x) = Tᵀ *ᵥ b ↔ A *ᵥ x = b`
for invertible `T`. -/
theorem congruence_mulVec_inv_eq_iff {T : Matrix n n ℝ} (hT : IsUnit T)
    (A : Matrix n n ℝ) (x b : n → ℝ) :
    (Tᵀ * A * T) *ᵥ (T⁻¹ *ᵥ x) = Tᵀ *ᵥ b ↔ A *ᵥ x = b := by
  have hdet := T.isUnit_iff_isUnit_det.mp hT
  rw [mulVec_congruence_inv hT A x]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hleft : (T⁻¹)ᵀ * Tᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv T hdet, transpose_one]
  have hmul := congr_arg ((T⁻¹)ᵀ *ᵥ ·) h
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hleft, Matrix.one_mul, one_mulVec] at hmul
  exact hmul

/-- **Congruence quadratic-form isometry**: `(T⁻¹ x - T⁻¹ y)ᵀ (Tᵀ A T) (T⁻¹ x - T⁻¹ y) =
(x - y)ᵀ A (x - y)` for invertible `T`. -/
theorem dotProduct_congruence_inv_sub {T : Matrix n n ℝ} (hT : IsUnit T)
    (A : Matrix n n ℝ) (x y : n → ℝ) :
    dotProduct (T⁻¹ *ᵥ x - T⁻¹ *ᵥ y) ((Tᵀ * A * T) *ᵥ (T⁻¹ *ᵥ x - T⁻¹ *ᵥ y)) =
      dotProduct (x - y) (A *ᵥ (x - y)) := by
  have hdet := T.isUnit_iff_isUnit_det.mp hT
  rw [← mulVec_sub, mulVec_congruence_inv hT A (x - y), ← dotProduct_mulVec_left_real,
    mulVec_mulVec, mul_nonsing_inv T hdet, one_mulVec]

/-- **Congruence `Matrix.energyNorm` isometry** (on `n → ℝ`) for invertible `T`. -/
theorem energyNorm_congruence_inv_sub {T : Matrix n n ℝ} (hT : IsUnit T)
    (A : Matrix n n ℝ) (x y : n → ℝ) :
    (Tᵀ * A * T).energyNorm (WithLp.toLp 2 (T⁻¹ *ᵥ x - T⁻¹ *ᵥ y)) =
      A.energyNorm (WithLp.toLp 2 (x - y)) := by
  rw [energyNorm_toLp_real_eq, energyNorm_toLp_real_eq, dotProduct_congruence_inv_sub hT A x y]

/-- **Congruence `Matrix.energyNorm` isometry** (on `EuclideanSpace ℝ n`) for invertible `T`. -/
theorem energyNorm_congruence_toEuclideanLin_sub {T : Matrix n n ℝ} (hT : IsUnit T)
    (A : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    (Tᵀ * A * T).energyNorm (T⁻¹.toEuclideanLin x - T⁻¹.toEuclideanLin y) =
      A.energyNorm (x - y) :=
  energyNorm_congruence_inv_sub hT A x.ofLp y.ofLp

/-- Invertibility of `Matrix.diagPreScale A` when `A` is positive definite. -/
theorem isUnit_diagPreScale {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit (diagPreScale A) := by
  refine isUnit_iff_exists_inv.mpr ⟨diagonal fun i ↦ Real.sqrt (A i i), ?_⟩
  rw [diagPreScale_def, diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; have hdiag_pos : 0 < A i i := by simpa using hA.diag_pos (i := i)
    simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr hdiag_pos).ne']
  · simp [hij]

/-- Positive definiteness of `(diagPreScale A)ᵀ * A * diagPreScale A` when `A > 0`. -/
theorem posDef_diagPreScale_congr {A : Matrix n n ℝ} (hA : A.PosDef) :
    ((diagPreScale A)ᵀ * A * diagPreScale A).PosDef :=
  (posDef_transpose_mul_mul_iff (isUnit_diagPreScale hA)).mpr hA

/-- **Unit diagonal normalization** (`simp`-normal form): when `A > 0`, every diagonal entry of
`diagPreScale A * A * diagPreScale A` equals `1`. -/
@[simp, grind =] theorem diagPreScale_mul_apply_same {A : Matrix n n ℝ} (hA : A.PosDef)
    (i : n) : (diagPreScale A * A * diagPreScale A) i i = 1 := by
  have hdiag_pos : 0 < A i i := by simpa using hA.diag_pos (i := i)
  have hsq : Real.sqrt (A i i) * Real.sqrt (A i i) = A i i := Real.mul_self_sqrt hdiag_pos.le
  have hne : Real.sqrt (A i i) ≠ 0 := (Real.sqrt_pos.mpr hdiag_pos).ne'
  rw [diagPreScale_def, mul_diagonal, diagonal_mul]
  field_simp [hne]; linarith

/-- **Unit diagonal normalization** (congruence form): when `A > 0`, every diagonal entry of
`(diagPreScale A)ᵀ * A * diagPreScale A` equals `1`. -/
theorem diagPreScale_congr_apply_same {A : Matrix n n ℝ} (hA : A.PosDef)
    (i : n) : ((diagPreScale A)ᵀ * A * diagPreScale A) i i = 1 := by simp [hA]
end CongruenceAndDiagPreScale

section BalancedSchwarzAndRichardsonWitnesses
/-- **Concrete `Fin 2` witness for balanced Schwarz, optimal Richardson damping, and Jacobi
diagonal pre-scaling**: on `A = [[2, -1], [-1, 2]] > 0` with coarse space `R₀ = [1, 1]` and fine
operator `M₁ = 1`, `balancedSchwarzPrecondInv R₀ A 1` is positive definite, fixes `[1, 1]` under
`M₂^{bal} A`, `optimalRichardsonDamping 1 3 = 1 / 2` achieves strict contraction `1 / 2 < 1`, and
`diagPreScale A` normalizes the diagonal of `A` to `1`. -/
theorem exists_balancedSchwarz_richardson_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (R₀ : Matrix (Fin 1) (Fin 2) ℝ),
      A.PosDef ∧ Function.Injective R₀ᵀ.mulVec ∧
      (balancedSchwarzPrecondInv R₀ A 1).PosDef ∧
      (balancedSchwarzPrecondInv R₀ A 1 * A) *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
      optimalRichardsonDamping 1 3 = 1 / 2 ∧
      precondRichardsonFactor (optimalRichardsonDamping 1 3) 1 3 = 1 / 2 ∧
      IsUnit (diagPreScale A) ∧
      ∀ i : Fin 2, ((diagPreScale A)ᵀ * A * diagPreScale A) i i = 1 := by
  let R₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hR₀ : Function.Injective R₀ᵀ.mulVec := fun u v huv ↦ by
    ext k; fin_cases k; simpa [R₀, mulVec, dotProduct] using congr_fun huv 0
  have hone_eq : R₀ᵀ *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ : Fin 2 ↦ (1 : ℝ) := by
    ext i; fin_cases i <;> simp [R₀, mulVec, dotProduct]
  refine ⟨witnessSPD2, R₀, posDef_witnessSPD2, hR₀,
    posDef_balancedSchwarzPrecondInv posDef_witnessSPD2 hR₀ PosDef.one,
    (by rw [← hone_eq]
        exact balancedSchwarzPrecondInv_mul_mulVec_restriction_transpose
          posDef_witnessSPD2 hR₀ 1 _),
    by norm_num [optimalRichardsonDamping_def],
    (by rw [precondRichardsonFactor_optimalRichardsonDamping zero_lt_one (by norm_num)]; norm_num),
    isUnit_diagPreScale posDef_witnessSPD2,
    diagPreScale_congr_apply_same posDef_witnessSPD2⟩
end BalancedSchwarzAndRichardsonWitnesses

end Matrix
